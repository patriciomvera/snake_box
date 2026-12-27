import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s30303 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 11140530214) (lf 57349)) (node (lf 15503515783) (lf 13422362640) (lf 15503515783) (lf 15503515783)) (node (lf 12470512453668770955282) (lf 981884780365217846) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16309182643) (lf 15570108511) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033271307) (lf 113260637044752) (lf 909834881834975288) (lf 5033271307)) (node (lf 135801968418983) (lf 9150422813661565763608) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439179) (lf 113258019799104) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084845) (lf 12616957960) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 810731505810817156) (lf 119858848358490) (lf 120959433146436) (lf 810731505810817156)) (node (lf 680003) (lf 12482723868) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 16644014200) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 7231970430594467725324) (lf 3326221) (lf 3326221))) (node (node (lf 18143888187405) (lf 917571) (lf 18143888187405) (lf 18143888187405)) (node (lf 50033081278475) (lf 109959484866606) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255283307) (lf 11409285162) (lf 8255283307) (lf 8255283307)) (node (lf 3473723) (lf 891803990382395428) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597575) (lf 3285391) (lf 11141021734) (lf 1597575)) (node (lf 1941675) (lf 123153624596496) (lf 1941675) (lf 1941675)) (node (lf 103367511432038939215151126) (lf 123157516910646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896951) (lf 76969572139016) (lf 7986896951) (lf 7986896951))) (node (node (lf 15944059559941) (lf 13087473688) (lf 1044946171204288568) (lf 15944059559941)) (node (lf 33539064487979) (lf 9150485864056349065240) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605901) (lf 112163608428616) (lf 68725718605901) (lf 68725718605901)) (node (lf 115457138689183988937637950) (lf 1044943972181000200) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282175639) (lf 900827140340645946) (lf 118760544075846) (lf 12282175639)) (node (lf 1026930679425286276) (lf 109958679560220) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258181) (lf 111063492804616) (lf 7047258181) (lf 7047258181)) (node (lf 3522841) (lf 111060070252556) (lf 3522841) (lf 3522841))) (node (node (lf 778263) (lf 83564762955792) (lf 778263) (lf 778263)) (node (lf 8634004080183119200394) (lf 123153624596526) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941613) (lf 111063492804664) (lf 1941613) (lf 1941613)) (node (lf 3260741) (lf 990889780730806308) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 118758665027626) (lf 4630683653)) (node (lf 11289920815357025861650) (lf 98966247424024) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 66526426882121) (lf 102262903406650) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528440393785) (lf 1062930883167813640) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 113259295359110) (lf 112161125400604) (lf 7969876248729490063420) (lf 113259295359110)) (node (lf 138001260109979) (lf 981868289972715544) (lf 138001260109979) (lf 138001260109979)) (node (lf 15034196172) (lf 1008916276016054344) (lf 15034196172) (lf 15034196172)) (node (lf 8658067569) (lf 1062970465587003400) (lf 8658067569) (lf 8658067569))) (node (node (lf 31338296188937) (lf 123156241842240) (lf 127556905664586) (lf 31338296188937)) (node (lf 8486466157489772093634) (lf 119855089664028) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274535) (lf 882810539720867852) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 8560280119092047478796) (lf 3309861) (lf 3309861))) (node (node (lf 2214830097) (lf 136347495137296) (lf 2214830097) (lf 2214830097)) (node (lf 130305886871749) (lf 1474624) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584211051) (lf 945863686705791044) (lf 7584211051) (lf 7584211051)) (node (lf 3440975) (lf 13153894436) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11208417415) (lf 13086515216) (lf 118759201898546) (lf 11208417415)) (node (lf 12617949362) (lf 98966247964696) (lf 12617949362) (lf 12617949362)) (node (lf 123709622395033) (lf 918844280247222336) (lf 123709622395033) (lf 123709622395033)) (node (lf 140754200477912) (lf 91267250044936) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10403094675) (lf 1597486) (lf 12617416764) (lf 10403094675)) (node (lf 1564735) (lf 12080119836) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 119860592590926) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260675) (lf 1062926485121433612) (lf 3260675) (lf 3260675))) (node (node (lf 3959660571) (lf 963883583041880142) (lf 14764900444) (lf 3959660571)) (node (lf 12101532535098123534404) (lf 1116992771199516718) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 62129454243913) (lf 105015306240036) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440943) (lf 108861583835156) (lf 3440943) (lf 3440943))) (node (node (lf 1368227) (lf 12214255632) (lf 1368227) (lf 1368227)) (node (lf 12322920488879339945998) (lf 14362771542) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657386792662171752) (lf 13556768842) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3359067) (lf 950308) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 90119) (lf 3342691) (lf 7305793449980110340134) (lf 90119)) (node (lf 1400875) (lf 13690830864) (lf 1400875) (lf 1400875)) (node (lf 133605092909203) (lf 100063880151094) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936103172250681444) (lf 15838576735) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10403029131) (lf 119857706909712) (lf 990899676335603768) (lf 10403029131)) (node (lf 1107989974220062870) (lf 10201071640) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 121510733373595) (lf 16643981376) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926889558077) (lf 1062952873400696840) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 98966046916740) (lf 12080930940) (lf 8707809066472044118084) (lf 98966046916740)) (node (lf 1728707) (lf 109955995140124) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 1117012562677792858) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 8707709956493916209164) (lf 3457297) (lf 3457297))) (node (node (lf 51131384569869) (lf 981902379597906006) (lf 51131384569869) (lf 51131384569869)) (node (lf 99740291233316286277107722) (lf 112158508154926) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255266859) (lf 846774592856358962) (lf 8255266859) (lf 8255266859)) (node (lf 3326269) (lf 93462246801444) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1335443) (lf 3482023) (lf 93466273447978) (lf 1335443)) (node (lf 1941645) (lf 819738698689249304) (lf 1941645) (lf 1941645)) (node (lf 119311441748119) (lf 9150566945342316298294) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130791) (lf 9395339272) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887797112474035109892) (lf 107212585173016) (lf 14496235576) (lf 9887797112474035109892)) (node (lf 67623924949035) (lf 918817894384107544) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555702301) (lf 918844282663174216) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105567) (lf 1044946171204288520) (lf 2105567) (lf 2105567))) (node (node (lf 12282159239) (lf 1008908582051905594) (lf 13288505414) (lf 12282159239)) (node (lf 56630687899719) (lf 13690830876) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693605) (lf 120952453586952) (lf 7315693605) (lf 7315693605)) (node (lf 3490077) (lf 115458116829196) (lf 3490077) (lf 3490077))) (node (node (lf 1319055) (lf 83567178874896) (lf 1319055) (lf 1319055)) (node (lf 51132458688581) (lf 12215287862) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722662989) (lf 127556167467064) (lf 62129722662989) (lf 62129722662989)) (node (lf 3211591) (lf 111055640920100) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 846774590507515954) (lf 13221666949)) (node (lf 102816485367955) (lf 10200924184) (lf 102816485367955) (lf 102816485367955)) (node (lf 53332287234073) (lf 112162668904506) (lf 53332287234073) (lf 53332287234073)) (node (lf 66528306077753) (lf 107756703219720) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1224996691971784716) (lf 119857706909724) (lf 882808888842813500) (lf 1224996691971784716)) (node (lf 9224227824150619963546) (lf 1116976278794076184) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 117661435084876) (lf 778319) (lf 778319)) (node (lf 8658034785) (lf 129750157590536) (lf 8658034785) (lf 8658034785))) (node (node (lf 84628054252200188107210772) (lf 13422362659) (lf 8707854105766852788298) (lf 84628054252200188107210772)) (node (lf 8486466157489704943750) (lf 136347495825436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 9396019212) (lf 6912794663) (lf 6912794663)) (node (lf 3227943) (lf 1062926485658894348) (lf 3227943) (lf 3227943))) (node (node (lf 4362346521) (lf 4295344144) (lf 4362346521) (lf 4362346521)) (node (lf 130306960629957) (lf 136351522422848) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960527) (lf 1062957277017636932) (lf 7449960527) (lf 7449960527)) (node (lf 3162451) (lf 107759924707364) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13745036271623) (lf 107212584452112) (lf 11946328114) (lf 13745036271623)) (node (lf 1499191) (lf 7379517368183718068248) (lf 1499191) (lf 1499191)) (node (lf 1008925627905540248) (lf 109958679560256) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056315) (lf 11945787400) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 136352529055790) (lf 1044938475428446268) (lf 14161207443)) (node (lf 516143) (lf 1474588) (lf 516143) (lf 516143)) (node (lf 1153045214564909216) (lf 123159664394326) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326211) (lf 93467883945996) (lf 3326211) (lf 3326211))) (node (node (lf 6107127819) (lf 113260637323342) (lf 8560280160873489334360) (lf 6107127819)) (node (lf 128107668906181) (lf 12482723886) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282160193960349040712) (lf 111063492804644) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162419) (lf 118757188632596) (lf 3162419) (lf 3162419))) (node (node (lf 160535408844834) (lf 12482723856) (lf 160535408844834) (lf 160535408844834)) (node (lf 131405532717199) (lf 16644472952) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 111063493148746) (lf 1990771) (lf 1990771)) (node (lf 3539291) (lf 1044953867785797668) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 882796794214907942) (lf 1106053)) (node (lf 10994736874783047434250) (lf 14362001424) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1089990970752647314) (lf 8043681236124437119030) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1675407238955417700) (lf 1826932) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 11476885643) (lf 13087146000) (lf 13288128568) (lf 11476885643)) (node (lf 66524279136281) (lf 83570400428056) (lf 66524279136281) (lf 66524279136281)) (node (lf 8191345281055680184474) (lf 1117012562409111616) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68726792364093) (lf 945863679390810120) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3691192343) (lf 918834390481076278) (lf 8560280149878373056580) (lf 3691192343)) (node (lf 11953940561512599404548) (lf 123151745286172) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925315) (lf 1564767) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 107761535320076) (lf 3178773) (lf 3178773))) (node (node (lf 85837127663781805736280076) (lf 119857707188314) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 129207314784459) (lf 14630469678) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726091) (lf 12819251250) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 11408850980) (lf 3440961) (lf 3440961)))) (node (node (node (lf 872488965) (lf 3195253) (lf 8560172049193664806954) (lf 872488965)) (node (lf 11142112669538808283150) (lf 927825091356753944) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8191327264458147414166) (lf 1116992771468492854) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880247) (lf 76973598670856) (lf 16577880247) (lf 16577880247))) (node (node (lf 1171471) (lf 12080930844) (lf 950328) (lf 1171471)) (node (lf 94905178124558541550600218) (lf 927825094444171288) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 105181121531399715726917660) (lf 123158724870216) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2023663) (lf 15570108424) (lf 2023663) (lf 2023663))) (node (node (lf 1253401) (lf 112161125400640) (lf 972886378948526150) (lf 1253401)) (node (lf 98531217821732469624815622) (lf 14362001436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 129755190755336) (lf 15906709733) (lf 15906709733)) (node (lf 3440927) (lf 129751768203276) (lf 3440927) (lf 3440927))) (node (node (lf 1269903) (lf 1116976278524854288) (lf 1269903) (lf 1269903)) (node (lf 51132458688525) (lf 100067638738998) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429734148749317144652) (lf 12616982588) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3490121) (lf 127550328602660) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1543577607) (lf 3539325) (lf 7453376416366379712562) (lf 1543577607)) (node (lf 133603213598867) (lf 819754098428919832) (lf 133603213598867) (lf 133603213598867)) (node (lf 12691900407449987383320) (lf 123157785346106) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 113643749955258445950943320) (lf 118753161674760) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1543675923) (lf 13087703086) (lf 111063291478076) (lf 1543675923)) (node (lf 68723839311931) (lf 109955994992668) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827023) (lf 136353133035596) (lf 1827023) (lf 1827023)) (node (lf 8657838145) (lf 8117234002149041668108) (lf 8657838145) (lf 8657838145))) (node (node (lf 87971199107220) (lf 109964249923656) (lf 129756465823826) (lf 87971199107220)) (node (lf 40136939708425) (lf 12080119854) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 1044940126306500620) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 972858889278357524) (lf 3162411) (lf 3162411))) (node (node (lf 6510092321) (lf 12080119824) (lf 6510092321) (lf 6510092321)) (node (lf 1062970472097464516) (lf 1008916279774150728) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449731119) (lf 13289119814) (lf 7449731119) (lf 7449731119)) (node (lf 3342675) (lf 108859436351524) (lf 3342675) (lf 3342675)))) (node (node (node (lf 40133852274697) (lf 13087703056) (lf 909830483788398648) (lf 40133852274697)) (node (lf 65424767508519) (lf 8264961083723387158552) (lf 65424767508519) (lf 65424767508519)) (node (lf 1117015867454455960) (lf 13690830912) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8255332443) (lf 108856349229064) (lf 8255332443) (lf 8255332443))) (node (node (lf 1220629) (lf 112162266964044) (lf 7969885260326791331908) (lf 1220629)) (node (lf 11806208975238779568160) (lf 12080513052) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 876647) (lf 14630649946) (lf 876647) (lf 876647)) (node (lf 3227913) (lf 882782497342423052) (lf 3227913) (lf 3227913))) (node (node (lf 12550627467) (lf 14362894422) (lf 8707908158857985982556) (lf 12550627467)) (node (lf 1044953874296258756) (lf 524334) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16712016103) (lf 120959097602084) (lf 16712016103) (lf 16712016103)) (node (lf 3326259) (lf 9933062164) (lf 3326259) (lf 3326259))) (node (node (lf 1368103) (lf 109955995140112) (lf 1368103) (lf 1368103)) (node (lf 1071978770998050958) (lf 123157382922336) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 14497079384) (lf 7852679219) (lf 7852679219)) (node (lf 3342685) (lf 1062970465587003428) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 8707755006783841157158) (lf 1597573)) (node (lf 15771984011) (lf 16643981328) (lf 15771984011) (lf 15771984011)) (node (lf 65426915254343) (lf 900819989354315830) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147495) (lf 127556167565416) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155085) (lf 107214464548888) (lf 1062958370958917688) (lf 1155085)) (node (lf 11511308769138242404376) (lf 109961363914776) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1810525) (lf 136347495825472) (lf 1810525) (lf 1810525)) (node (lf 1056879) (lf 13288128520) (lf 1056879) (lf 1056879))) (node (node (lf 5838659591) (lf 1008913531129298998) (lf 1062957271984472132) (lf 5838659591)) (node (lf 125907840311429) (lf 918844280247222300) (lf 125907840311429) (lf 125907840311429)) (node (lf 8929278100447367282850) (lf 105015306240008) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 8707745985290935238668) (lf 3326229) (lf 3326229))) (node (node (lf 270351) (lf 123158389555296) (lf 270351) (lf 270351)) (node (lf 129206509461643) (lf 1015854) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250187) (lf 1062954527366152242) (lf 16846250187) (lf 16846250187)) (node (lf 3547567) (lf 93466273333284) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 8560181056392919564330) (lf 1409392645)) (node (lf 1466419) (lf 1008889885857382424) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 12482773050) (lf 1777753) (lf 1777753)) (node (lf 9150697582724241866934) (lf 882786895388639240) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3154239495) (lf 107214597963804) (lf 129750157590584) (lf 3154239495)) (node (lf 138001394393267) (lf 136349643374616) (lf 138001394393267) (lf 138001394393267)) (node (lf 123160135155916) (lf 8265105225299742343240) (lf 123160135155916) (lf 123160135155916)) (node (lf 1958079) (lf 1044953867785797640) (lf 1958079) (lf 1958079))) (node (node (lf 48929945346057) (lf 548928) (lf 1044943972986585158) (lf 48929945346057)) (node (lf 113812943986823) (lf 16643981340) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892455) (lf 105012755988492) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 945832895347048460) (lf 3178789) (lf 3178789))) (node (node (lf 1564815) (lf 109955994845200) (lf 1564815) (lf 1564815)) (node (lf 59928551661581) (lf 102266661994554) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726093) (lf 13153894463) (lf 15906726093) (lf 15906726093)) (node (lf 3293515) (lf 972880879511109668) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2617434119) (lf 3441023) (lf 111062620389426) (lf 2617434119)) (node (lf 8929061900174174208146) (lf 918833290231250968) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 136903762043081) (lf 9150566947541339553850) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775456473) (lf 7784923144) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5570256915) (lf 113262784528430) (lf 118759872987196) (lf 5570256915)) (node (lf 1423205656064114716) (lf 123151745138716) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 12987084341976450695200) (lf 1117004865827897420) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3187075) (lf 9395535884) (lf 3187075) (lf 3187075))) (node (node (lf 118757994471574) (lf 963882481382768716) (lf 129756868477016) (lf 118757994471574)) (node (lf 57730333745221) (lf 123157382692910) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 12819005460) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 97866467393556) (lf 3309867) (lf 3309867))) (node (node (lf 303139) (lf 12080513040) (lf 303139) (lf 303139)) (node (lf 8707854107422429315212) (lf 112162266546252) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946281) (lf 1044943978019749958) (lf 62129856946281) (lf 62129856946281)) (node (lf 3539287) (lf 14496235556) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9740205143287027277828) (lf 107214866432016) (lf 1044938474622779448) (lf 9740205143287027277828)) (node (lf 65424633159703) (lf 7379535382582227583000) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398212635) (lf 112157702848576) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250203) (lf 129749620293640) (lf 16846250203) (lf 16846250203))) (node (node (lf 1243006692703223812) (lf 1474627) (lf 8117477227315245695044) (lf 1243006692703223812)) (node (lf 1597507) (lf 12214255644) (lf 1597507) (lf 1597507)) (node (lf 942147) (lf 136354475212896) (lf 942147) (lf 942147)) (node (lf 3178765) (lf 990868890009927692) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 15033172035) (lf 15944730714125) (lf 15944730714125)) (node (lf 50033081294923) (lf 927851479636181038) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712016073) (lf 12819152934) (lf 16712016073) (lf 16712016073)) (node (lf 3277113) (lf 801731996492808228) (lf 3277113) (lf 3277113))) (node (node (lf 10847144907794593103878) (lf 123151745286160) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 63228026216531) (lf 837769594571014198) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880275) (lf 14765514844) (lf 16577880275) (lf 16577880275)) (node (lf 3440993) (lf 129750157590564) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 7231970444888118886438) (lf 90117)) (node (lf 1035927981061849222) (lf 963880277192015888) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102158438020456222074355730) (lf 1008906378532094006) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1126035163082014898) (lf 15571083368) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 2885902347) (lf 1335312) (lf 13153894456) (lf 2885902347)) (node (lf 855784546461073558) (lf 837753101896597528) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 138003542139091) (lf 14630469696) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084797) (lf 972880879511109640) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 83572884127876) (lf 119859855130714) (lf 127556503011396) (lf 83572884127876)) (node (lf 1614019) (lf 1008908577555300380) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 9150593984532266614870) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 7453331359479384997900) (lf 3375377) (lf 3375377))) (node (node (lf 33537050976269) (lf 1597552) (lf 33537050976269) (lf 33537050976269)) (node (lf 99740291233317385855918146) (lf 13690830894) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315742795) (lf 14966669354) (lf 7315742795) (lf 7315742795)) (node (lf 3506491) (lf 11140382756) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204363) (lf 3375473) (lf 8707836071577133973542) (lf 1204363)) (node (lf 15906349227) (lf 136347764326416) (lf 15906349227) (lf 15906349227)) (node (lf 103367511432038939215052822) (lf 12214730806) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986798679) (lf 846753699786227720) (lf 7986798679) (lf 7986798679))) (node (node (lf 42332338626565) (lf 963859940656201752) (lf 1062960569982206008) (lf 42332338626565)) (node (lf 33539064422427) (lf 900803496679899160) (lf 33539064422427) (lf 33539064422427)) (node (lf 51133398229021) (lf 7896125307828606435400) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105595) (lf 1062958370958917640) (lf 2105595) (lf 2105595))) (node (node (lf 14429659287) (lf 918836589504331834) (lf 120959567364166) (lf 14429659287)) (node (lf 1026932878448541828) (lf 1117002666804314140) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258149) (lf 1564680) (lf 7047258149) (lf 7047258149)) (node (lf 3375389) (lf 7748542315054057996300) (lf 3375389) (lf 3375389))) (node (node (lf 86441664369572614215221262) (lf 83565970915344) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058123378647646346) (lf 136347764326446) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727060930667) (lf 1564728) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293509) (lf 103358120001572) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 127554758180906) (lf 4630814725)) (node (lf 102816619602099) (lf 819738698689396760) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106505241) (lf 109963645616186) (lf 48934106505241) (lf 48934106505241)) (node (lf 66528440295513) (lf 81371645247496) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 9346855575561) (lf 113260637044764) (lf 8117450201319434911804) (lf 9346855575561)) (node (lf 7010609527555859234970) (lf 9150593950447406153752) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 1117002666804641864) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 120954064437256) (lf 8658067553) (lf 8658067553))) (node (node (lf 48932092846089) (lf 10939662400) (lf 129755928952906) (lf 48932092846089)) (node (lf 7896134315035445444742) (lf 123152819290140) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927719) (lf 891817738975625228) (lf 7449927719) (lf 7449927719)) (node (lf 3326245) (lf 8707854071681992327180) (lf 3326245) (lf 3326245))) (node (node (lf 4362346525) (lf 8321728528) (lf 4362346525) (lf 4362346525)) (node (lf 112713566560397) (lf 117659824472128) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211047) (lf 1004418178778546244) (lf 7584211047) (lf 7584211047)) (node (lf 3457359) (lf 972885277557686308) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355901063) (lf 10939293760) (lf 120958225186866) (lf 13355901063)) (node (lf 12148162708) (lf 1116991673835913240) (lf 12148162708) (lf 12148162708)) (node (lf 136904298930329) (lf 13422362688) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905708339416) (lf 882798990016725000) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 12013707411) (lf 117660831105070) (lf 8560262131081817030716) (lf 12013707411)) (node (lf 532543) (lf 109963242962972) (lf 532543) (lf 532543)) (node (lf 1013431976714764448) (lf 123159127523406) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3285391) (lf 76973598867468) (lf 3285391) (lf 3285391))) (node (node (lf 6107144219) (lf 981897981551394894) (lf 129757942218856) (lf 6107144219)) (node (lf 119310502125765) (lf 102258876825646) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129454227529) (lf 12818251812) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457327) (lf 111060607123476) (lf 3457327) (lf 3457327))) (node (node (lf 1400995) (lf 1116992771199516688) (lf 1400995) (lf 1400995)) (node (lf 12322920488879339913230) (lf 14631207002) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200723052) (lf 14966931530) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3391835) (lf 1062964968028782628) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155655) (lf 3178857) (lf 107763280150566) (lf 155655)) (node (lf 32438747488267) (lf 981896874993221648) (lf 32438747488267) (lf 32438747488267)) (node (lf 1089990970954113218) (lf 7527172402059630149686) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13724936103172250681444) (lf 15839518828) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624254603) (lf 123156241842192) (lf 1044942872669356088) (lf 13624254603)) (node (lf 9076653868811560468630) (lf 963853888912883736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855819) (lf 1015872) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366109) (lf 891820483057057800) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 98966248267908) (lf 878304194132918326) (lf 8117540277710028996676) (lf 98966248267908)) (node (lf 1613893) (lf 112155286831132) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 1117015860944175200) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 846753703544717324) (lf 3490065) (lf 3490065))) (node (node (lf 85835946946058649289785356) (lf 1008926176385433690) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 120410416455883) (lf 13825065006) (lf 120410416455883) (lf 120410416455883)) (node (lf 7181262891) (lf 1004410480989077554) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 882798990016725028) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3506545) (lf 8117414162626811232298) (lf 1597587)) (node (lf 129754989936780) (lf 837753097467166744) (lf 129754989936780) (lf 129754989936780)) (node (lf 135804250415303) (lf 9150593966940080570422) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130775) (lf 990868890009567240) (lf 16712130775) (lf 16712130775))) (node (node (lf 13758472331) (lf 1116999920173121560) (lf 14764703800) (lf 13758472331)) (node (lf 67623924949019) (lf 9150503878454858579992) (lf 67623924949019) (lf 67623924949019)) (node (lf 68725987057693) (lf 918844283468480584) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105535) (lf 14093533192) (lf 2105535) (lf 2105535))) (node (node (lf 14429642887) (lf 102265521045562) (lf 8707809067571555745862) (lf 14429642887)) (node (lf 98531217821735768226848834) (lf 112157702848540) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564549) (lf 120959097602056) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 118756651761676) (lf 3522845) (lf 3522845))) (node (node (lf 1564833) (lf 900803493189845008) (lf 1564833) (lf 1564833)) (node (lf 59928551710789) (lf 1008906384169500726) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 12818743352) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260743) (lf 458788) (lf 3260743) (lf 3260743)))) (node (node (node (lf 107762072780933) (lf 3416479) (lf 11945836594) (lf 107762072780933)) (node (lf 133603213615283) (lf 981868287690653720) (lf 133603213615283) (lf 133603213615283)) (node (lf 66526963769369) (lf 918836586081779770) (lf 66526963769369) (lf 66526963769369)) (node (lf 66528305946681) (lf 108856349065224) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1224996691971784712) (lf 123156241842204) (lf 108864268189756) (lf 1224996691971784712)) (node (lf 9224227823600260169882) (lf 12079972380) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 119860458373196) (lf 1843423) (lf 1843423)) (node (lf 8658034753) (lf 666609713080860684) (lf 8658034753) (lf 8658034753))) (node (node (lf 84628054252200188107210760) (lf 13423370312) (lf 118761349382226) (lf 84628054252200188107210760)) (node (lf 1646665) (lf 8322416668) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 945860934504169484) (lf 16040927463) (lf 16040927463)) (node (lf 3260711) (lf 81367618846740) (lf 3260711) (lf 3260711))) (node (node (lf 6509830169) (lf 376848) (lf 6509830169) (lf 6509830169)) (node (lf 121509793800333) (lf 12080611392) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960495) (lf 107764958265412) (lf 7449960495) (lf 7449960495)) (node (lf 3227987) (lf 13288128548) (lf 3227987) (lf 3227987)))) (node (node (node (lf 40133852209159) (lf 10938974224) (lf 8117540267814424346674) (lf 40133852209159)) (node (lf 31339772796967) (lf 7527091320773662916632) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117015867454570648) (lf 1117002666804314176) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8389615723) (lf 1062947375842476040) (lf 8389615723) (lf 8389615723))) (node (node (lf 12013756563) (lf 100067639058486) (lf 7453376426261984362564) (lf 12013756563)) (node (lf 1564859) (lf 117659824472092) (lf 1564859) (lf 1564859)) (node (lf 843877) (lf 14362214486) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 97865930522636) (lf 3350935) (lf 3350935))) (node (node (lf 6107389979) (lf 113262784806990) (lf 8707908156658962727000) (lf 6107389979)) (node (lf 1044953874296258756) (lf 1116994970222805038) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13282196222757368004680) (lf 1564708) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195187) (lf 120956211920916) (lf 3195187) (lf 3195187))) (node (node (lf 1315106069256880132) (lf 1008908577555300368) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405532684431) (lf 1474684) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986913395) (lf 14094426194) (lf 7986913395) (lf 7986913395)) (node (lf 3178845) (lf 1062968266563715108) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 108862791794726) (lf 1138821)) (node (lf 10994736881380117200906) (lf 14630469648) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206034056095482002) (lf 8265042165009354391606) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1675407239156768868) (lf 1044950575089516626) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 13624369291) (lf 10939760656) (lf 945864778902454328) (lf 13624369291)) (node (lf 66524816023577) (lf 1116976278525181976) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675162) (lf 123152819290176) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419772) (lf 972885277557686280) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838675991) (lf 13087719478) (lf 8707854102468317904964) (lf 5838675991)) (node (lf 125907840344261) (lf 7516717084) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 105012755791880) (lf 1925283) (lf 1925283)) (node (lf 3195157) (lf 7748515293456293724172) (lf 3195157) (lf 3195157))) (node (node (lf 85837127663780156267462668) (lf 123158389456992) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 120410282221707) (lf 15033172014) (lf 120410282221707) (lf 120410282221707)) (node (lf 15906726059) (lf 11946156082) (lf 15906726059) (lf 15906726059)) (node (lf 3473729) (lf 945849385739436068) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1409359877) (lf 3277173) (lf 882798993238163498) (lf 1409359877)) (node (lf 11142328850567594852390) (lf 10200776728) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798002144061571222) (lf 900822184887844922) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 81366276538376) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973575) (lf 12080144412) (lf 1062970465587003448) (lf 1140973575)) (node (lf 94905178124557991190806554) (lf 117657945423896) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12839492372788972978204) (lf 13422690376) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2023647) (lf 15838576648) (lf 2023647) (lf 2023647))) (node (node (lf 13745439023113) (lf 112163272884288) (lf 8707854103567829532742) (lf 13745439023113)) (node (lf 98531217821735768159698950) (lf 14630469660) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241477) (lf 12818743304) (lf 15638241477) (lf 15638241477)) (node (lf 3473695) (lf 9396191244) (lf 3473695) (lf 3473695))) (node (node (lf 1237135) (lf 12079824912) (lf 1237135) (lf 1237135)) (node (lf 59928551710733) (lf 102266661503034) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788193594314408012) (lf 12819333180) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3162443) (lf 129749620293668) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 108863597101106) (lf 2617319431)) (node (lf 6863008549520194945170) (lf 837768496938434584) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709622509769) (lf 12483166266) (lf 123709622509769) (lf 123709622509769)) (node (lf 113643749955258445950943288) (lf 120952453365768) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3422724115) (lf 107214597963822) (lf 8117477222917199183932) (lf 3422724115)) (node (lf 68723570860061) (lf 112155286683676) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 13691224140) (lf 1843297) (lf 1843297)) (node (lf 17249018081) (lf 765688905285795852) (lf 17249018081) (lf 17249018081))) (node (node (lf 972865490711134356) (lf 1117002671837872200) (lf 14093811794) (lf 972865490711134356)) (node (lf 57730333745223) (lf 109963242962990) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 1062926485121654796) (lf 16040911047) (lf 16040911047)) (node (lf 3195179) (lf 1062930883167944724) (lf 3195179) (lf 3195179))) (node (node (lf 15100813465) (lf 109963242962960) (lf 15100813465) (lf 15100813465)) (node (lf 990904631520952460) (lf 109963243290696) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943823) (lf 13288333382) (lf 16040943823) (lf 16040943823)) (node (lf 3359063) (lf 13556596772) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9739988966106397196292) (lf 100066497314832) (lf 12616958008) (lf 9739988966106397196292)) (node (lf 30239992635415) (lf 819738702581776408) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 963882476215304256) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 458760) (lf 8255135803) (lf 8255135803))) (node (node (lf 15944596496403) (lf 113261778591822) (lf 8707755023276515573828) (lf 15944596496403)) (node (lf 96718788228421268288241696) (lf 12080611356) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942183) (lf 136354072559706) (lf 942183) (lf 942183)) (node (lf 3260681) (lf 909804095509299212) (lf 3260681) (lf 3260681))) (node (node (lf 14698111115) (lf 14631067738) (lf 1044956067614490716) (lf 14698111115)) (node (lf 127557845983430) (lf 7516717102) (lf 127557845983430) (lf 127557845983430)) (node (lf 15638257865) (lf 127556167467044) (lf 15638257865) (lf 15638257865)) (node (lf 3424567) (lf 8560235087493820203028) (lf 3424567) (lf 3424567))) (node (node (lf 56628540203047) (lf 112155286831120) (lf 56628540203047) (lf 56628540203047)) (node (lf 1071978770998018190) (lf 12080611440) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986896947) (lf 14496292952) (lf 7986896947) (lf 7986896947)) (node (lf 3318163) (lf 120954064437284) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3260781) (lf 891803993469665318) (lf 1138823)) (node (lf 1053944578863022218) (lf 1015824) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48934106488855) (lf 112162400469046) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 129755190820972) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944059559947) (lf 89620398735384) (lf 108859436351544) (lf 15944059559947)) (node (lf 1405189058262908952) (lf 7896107267041817853976) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 53332555817037) (lf 8322416704) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007735) (lf 945864778902454280) (lf 1007735) (lf 1007735))) (node (node (lf 5838921751) (lf 100066497790006) (lf 111063962566726) (lf 5838921751)) (node (lf 1026932878649893058) (lf 927851479636181020) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876069) (lf 12818251784) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 7453376395475658784780) (lf 3375385) (lf 3375385))) (node (node (lf 221207) (lf 136352529055856) (lf 221207) (lf 221207)) (node (lf 129207314768011) (lf 981902372551442478) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846250155) (lf 105015306780722) (lf 16846250155) (lf 16846250155)) (node (lf 3178821) (lf 97860293378084) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 891806192492920874) (lf 2483134469)) (node (lf 32439284424723) (lf 83570400133144) (lf 32439284424723) (lf 32439284424723)) (node (lf 53332287348809) (lf 981886979388473402) (lf 53332287348809) (lf 53332287348809)) (node (lf 2039929) (lf 9932275720) (lf 2039929) (lf 2039929))) (node (node (lf 5301985295) (lf 102265520603164) (lf 7305793462074738245692) (lf 5301985295)) (node (lf 138001394393259) (lf 10201563160) (lf 138001394393259) (lf 138001394393259)) (node (lf 15034196186) (lf 9150548940839411433544) (lf 15034196186) (lf 15034196186)) (node (lf 9445859000902036996286) (lf 1062968266563715080) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 31337759285257) (lf 1597504) (lf 115462277578826) (lf 31337759285257)) (node (lf 127008023060679) (lf 1015836) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 860280996711710732) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 8117540246923703418892) (lf 3195173) (lf 3195173))) (node (node (lf 8191210140627507527822) (lf 112155286536208) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59929625468941) (lf 109963242963008) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906676941) (lf 13154902084) (lf 15906676941) (lf 15906676941)) (node (lf 3342667) (lf 990895278289027108) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4765048839) (lf 3473791) (lf 7969903264829696196658) (lf 4765048839)) (node (lf 8929061901273685835922) (lf 12080840728) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441666201) (lf 1008908579434659898) (lf 119311441666201) (lf 119311441666201)) (node (lf 141303956185305) (lf 882796790993436680) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5570453523) (lf 376867) (lf 120958896275516) (lf 5570453523)) (node (lf 1423205656265465884) (lf 136347495284764) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 12987084341976450662432) (lf 112158508449868) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3195139) (lf 945832893064970252) (lf 3195139) (lf 3195139))) (node (node (lf 118757994471572) (lf 112161125695564) (lf 14496464984) (lf 118757994471572)) (node (lf 48933166948361) (lf 12080611374) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 9932890132) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 9932570644) (lf 3326251) (lf 3326251))) (node (node (lf 319523) (lf 12080611344) (lf 319523) (lf 319523)) (node (lf 1062970472097415308) (lf 112162266644556) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 70926084186217) (lf 108864469893190) (lf 70926084186217) (lf 70926084186217)) (node (lf 3211609) (lf 14764703780) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1138699) (lf 10939269136) (lf 1062952873400696888) (lf 1138699)) (node (lf 93696104730989123407855638) (lf 7527109335172172431384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 50033349713947) (lf 1117004865827602496) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846250171) (lf 7785086984) (lf 16846250171) (lf 16846250171))) (node (node (lf 1243008891726479364) (lf 1597620) (lf 8707773037675025088580) (lf 1243008891726479364)) (node (lf 565315) (lf 1116992771199516700) (lf 565315) (lf 565315)) (node (lf 942115) (lf 15033401440) (lf 942115) (lf 942115)) (node (lf 3195149) (lf 1044912086343680012) (lf 3195149) (lf 3195149))) (node (node (lf 33537051025429) (lf 15033983072) (lf 33537051025429) (lf 33537051025429)) (node (lf 58829174317131) (lf 13422362670) (lf 58829174317131) (lf 58829174317131)) (node (lf 1117020816129425608) (lf 860285396771553322) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309881) (lf 91263223513124) (lf 3309881) (lf 3309881))) (node (node (lf 10847144912192639614982) (lf 136347495432208) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 63227757748243) (lf 900819985864589366) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880243) (lf 14764728412) (lf 16577880243) (lf 16577880243)) (node (lf 3473761) (lf 7231889380094826070054) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 7305757421183091310630) (lf 155653)) (node (lf 1908903) (lf 1117002666804314128) (lf 1908903) (lf 1908903)) (node (lf 133605361377491) (lf 100063074844726) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867123) (lf 15838576703) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5033517067) (lf 1597456) (lf 945863679390810168) (lf 5033517067)) (node (lf 1107989974220161190) (lf 900803493190172696) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 121510733439131) (lf 15033172032) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732019293) (lf 990895278289027080) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 98966248267922) (lf 12080930928) (lf 129755526299716) (lf 98966248267922)) (node (lf 1630403) (lf 102262098051100) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1117010363654537302) (lf 1876163) (lf 1876163)) (node (lf 3408145) (lf 103363488743436) (lf 3408145) (lf 3408145))) (node (node (lf 51129237020685) (lf 16644595832) (lf 51129237020685) (lf 51129237020685)) (node (lf 99739700883462732043010058) (lf 112157702848558) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742763) (lf 1062954526829281322) (lf 7315742763) (lf 7315742763)) (node (lf 3522875) (lf 1062940778772611108) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335435) (lf 3441009) (lf 846770192461004842) (lf 1335435)) (node (lf 1548429) (lf 83565970948120) (lf 1548429) (lf 1548429)) (node (lf 119311441748167) (lf 136351656640566) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 882782497342062600) (lf 7986667575) (lf 7986667575))) (node (node (lf 42333143965709) (lf 963877532842246168) (lf 111058459639864) (lf 42333143965709)) (node (lf 67624059232299) (lf 112160387203096) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725718605853) (lf 8043699260418551283784) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 108859436351496) (lf 2105591) (lf 2105591))) (node (node (lf 12282159251) (lf 13087752250) (lf 127556637229126) (lf 12282159251)) (node (lf 1630279) (lf 109959484866588) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 778248) (lf 7852630117) (lf 7852630117)) (node (lf 3440925) (lf 8117477196528920117260) (lf 3440925) (lf 3440925))) (node (node (lf 1319067) (lf 98966247243792) (lf 1319067) (lf 1319067)) (node (lf 8634058124478159274122) (lf 100067638247478) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722712141) (lf 1826872) (lf 62129722712141) (lf 62129722712141)) (node (lf 3342661) (lf 107756703383588) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 129753781469226) (lf 10000375941)) (node (lf 100617462112403) (lf 83567179055128) (lf 100617462112403) (lf 100617462112403)) (node (lf 66526426882073) (lf 8265042167208377647162) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926621122617) (lf 91262015537160) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 18143082815497) (lf 113262784528412) (lf 8560172059089269456956) (lf 18143082815497)) (node (lf 9224227824150620029098) (lf 1008889887736987672) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778331) (lf 109959485194312) (lf 778331) (lf 778331)) (node (lf 8658067521) (lf 1062977062656868360) (lf 8658067521) (lf 8658067521))) (node (node (lf 84626873552489231146975240) (lf 136350381572160) (lf 13556940874) (lf 84626873552489231146975240)) (node (lf 8486430125394151096454) (lf 1117015860944044060) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986798663) (lf 909832137485139980) (lf 7986798663) (lf 7986798663)) (node (lf 3162407) (lf 8707908114877520871436) (lf 3162407) (lf 3162407))) (node (node (lf 6509830173) (lf 12079972368) (lf 6509830173) (lf 6509830173)) (node (lf 130306960629963) (lf 123157382692928) (lf 130306960629963) (lf 130306960629963)) (node (lf 7584211023) (lf 1004423676336767044) (lf 7584211023) (lf 7584211023)) (node (lf 3490127) (lf 1044942872669356068) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13356032135) (lf 112161125400643) (lf 127555295051826) (lf 13356032135)) (node (lf 103366241173652) (lf 98966248063000) (lf 103366241173652) (lf 103366241173652)) (node (lf 136903761928345) (lf 963880277192015936) (lf 136903761928345) (lf 136903761928345)) (node (lf 1153058410315186392) (lf 11408850952) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14161191059) (lf 123158389325870) (lf 972880881390387260) (lf 14161191059)) (node (lf 516155) (lf 112162266251292) (lf 516155) (lf 516155)) (node (lf 9445746397716005191840) (lf 136353267253326) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293443) (lf 91268860657676) (lf 3293443) (lf 3293443))) (node (node (lf 3959644179) (lf 1008919577168183374) (lf 15570206824) (lf 3959644179)) (node (lf 128106595147973) (lf 918836583665713198) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 107764957872164) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506479) (lf 8560199058696801173524) (lf 3506479) (lf 3506479))) (node (node (lf 1466531) (lf 102258876825616) (lf 1466531) (lf 1466531)) (node (lf 131405532717255) (lf 15033860192) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200723048) (lf 990902981514461258) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3473755) (lf 115456506216484) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 155659) (lf 3211625) (lf 7748515307749944885286) (lf 155659)) (node (lf 58827831894059) (lf 112158508154896) (lf 58827831894059) (lf 58827831894059)) (node (lf 981902380672499858) (lf 109963377180726) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1675407239156768882) (lf 1564788) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 11476787339) (lf 10939662352) (lf 1062957271447273528) (lf 11476787339)) (node (lf 35737953558553) (lf 981868287690801176) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003407790235) (lf 1008923970718318656) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366077) (lf 909834881834975240) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237015) (lf 100066497396790) (lf 8560262135479863541828) (lf 1237015)) (node (lf 97926681079912863791333380) (lf 113254932676636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 123153624727648) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 7305793435686459179020) (lf 3522833) (lf 3522833))) (node (node (lf 85837127537679366701088780) (lf 119857707090010) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 129206509478091) (lf 113258019799086) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040960235) (lf 891817741525762098) (lf 16040960235) (lf 16040960235)) (node (lf 3375425) (lf 891806189405683748) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 7305793452179133595690) (lf 7158066364012550996100)) (node (lf 25841409253391) (lf 83567178907672) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441649815) (lf 1008906380411404342) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130743) (lf 1044912086343319560) (lf 16712130743) (lf 16712130743))) (node (node (lf 13758472325) (lf 13086605340) (lf 15570108472) (lf 13758472325)) (node (lf 94902964506261946789871642) (lf 918817895189413912) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718491165) (lf 117661166649416) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056439) (lf 14496235528) (lf 2056439) (lf 2056439))) (node (node (lf 14429905047) (lf 102265521143866) (lf 8560262136579375169606) (lf 14429905047)) (node (lf 98530627489893313900199942) (lf 1117004865827602460) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564517) (lf 120952655151112) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 120955675049996) (lf 3359007) (lf 3359007))) (node (node (lf 1826977) (lf 10200743952) (lf 1826977) (lf 1826977)) (node (lf 42336231399437) (lf 100067638640694) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824881924623630630988) (lf 882810542942093372) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3293511) (lf 118753161838628) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 3441021) (lf 107764085456946) (lf 1105927)) (node (lf 133603213631667) (lf 1116976278525034520) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426767385) (lf 9150503897146556252218) (lf 66526426767385) (lf 66526426767385)) (node (lf 70926621024313) (lf 294920) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1224996691971768328) (lf 10939662364) (lf 7969885255928744820796) (lf 1224996691971768328)) (node (lf 1548349) (lf 102258474074140) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 123158993305676) (lf 1827035) (lf 1827035)) (node (lf 8657969249) (lf 6272559594774731063308) (lf 8657969249) (lf 8657969249))) (node (node (lf 119307280507029) (lf 963880284506996808) (lf 120960372670546) (lf 119307280507029)) (node (lf 48933166964805) (lf 136347764326428) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577798375) (lf 1004421473555382284) (lf 16577798375) (lf 16577798375)) (node (lf 3309863) (lf 882786895388770324) (lf 3309863) (lf 3309863))) (node (node (lf 4362346513) (lf 136347495284752) (lf 4362346513) (lf 4362346513)) (node (lf 130305886822541) (lf 918844287226576968) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927759) (lf 122608700784708) (lf 7449927759) (lf 7449927759)) (node (lf 3277139) (lf 990900775847247908) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13745036271621) (lf 13086605328) (lf 8707836078174203740210) (lf 13745036271621)) (node (lf 31339772796951) (lf 100065759117336) (lf 31339772796951) (lf 31339772796951)) (node (lf 1117012018962432152) (lf 109959484866624) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8389615707) (lf 103358120001544) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161240211) (lf 102266662314042) (lf 108864805060676) (lf 14161240211)) (node (lf 1564855) (lf 119858847760412) (lf 1564855) (lf 1564855)) (node (lf 876645) (lf 136353804124246) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 8707664920497642422284) (lf 3178761) (lf 3178761))) (node (node (lf 12550627475) (lf 113260637421646) (lf 1044953868591235160) (lf 12550627475)) (node (lf 118760746303684) (lf 109955995140142) (lf 118760746303684) (lf 118760746303684)) (node (lf 13282196226605860044872) (lf 778276) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3227955) (lf 127553281785876) (lf 3227955) (lf 3227955))) (node (node (lf 1315106069256880132) (lf 102262098051088) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1071978770998051014) (lf 117659824783446) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255348851) (lf 14093639762) (lf 8255348851) (lf 8255348851)) (node (lf 3277149) (lf 118755041148964) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 7748524314949199642662) (lf 1204357)) (node (lf 12550758539) (lf 15033171984) (lf 12550758539) (lf 12550758539)) (node (lf 1761367) (lf 900819988549009462) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 115461539659858) (lf 2023543) (lf 2023543))) (node (node (lf 13624500363) (lf 13087244304) (lf 972886377069330488) (lf 13624500363)) (node (lf 1405158271937331224) (lf 83571205734424) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9224371956933029609626) (lf 1117015860944044096) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658288700) (lf 1062957271447273480) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3691175955) (lf 963870386754863158) (lf 8707908145663846449220) (lf 3691175955)) (node (lf 112713432342661) (lf 136347495432220) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 12818087944) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 8117450174931155845132) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736230924) (lf 1117015865977405536) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 129206375243915) (lf 917550) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040943819) (lf 945860937054306354) (lf 16040943819) (lf 16040943819)) (node (lf 3506497) (lf 990885382684229668) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483101701) (lf 3309941) (lf 108863060230186) (lf 2483101701)) (node (lf 11142328850567594852366) (lf 963853888912588824) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061472918) (lf 918836583665762362) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781943) (lf 81367618715656) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154255887) (lf 13087703068) (lf 120954064437304) (lf 3154255887)) (node (lf 103916399648939) (lf 123155503644696) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890977997) (lf 136352864600136) (lf 123709890977997) (lf 123709890977997)) (node (lf 2023615) (lf 950280) (lf 2023615) (lf 2023615))) (node (node (lf 31337759301653) (lf 113260637044800) (lf 990900777458040902) (lf 31337759301653)) (node (lf 118211393167559) (lf 15033171996) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676933) (lf 14966226952) (lf 15906676933) (lf 15906676933)) (node (lf 3490079) (lf 8117513225325939146764) (lf 3490079) (lf 3490079))) (node (node (lf 1564823) (lf 102258473926672) (lf 1564823) (lf 1564823)) (node (lf 59929625468997) (lf 900822192135667770) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788191944845590604) (lf 12617244732) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3195211) (lf 7785087012) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 8117459203021131530290) (lf 4764803079)) (node (lf 8929061901273753084066) (lf 98966247571480) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 136904298930391) (lf 136351925076026) (lf 136904298930391) (lf 136904298930391)) (node (lf 113643749955258445950812216) (lf 127550328438792) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5570207763) (lf 107214866432046) (lf 8707773033276978577468) (lf 5570207763)) (node (lf 68723839311901) (lf 113254932529180) (lf 68723839311901) (lf 68723839311901)) (node (lf 12987084341976450695256) (lf 963882477960216652) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17249009888) (lf 76969572335628) (lf 17249009888) (lf 17249009888))) (node (node (lf 972865490711134356) (lf 109964250021960) (lf 120960775323736) (lf 972865490711134356)) (node (lf 48933166964745) (lf 112162266251310) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 882810540257738772) (lf 16040911015) (lf 16040911015)) (node (lf 3244331) (lf 93468420816916) (lf 3244331) (lf 3244331))) (node (node (lf 15033704600) (lf 1474576) (lf 15033704600) (lf 15033704600)) (node (lf 1062962225558880396) (lf 109963243389000) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040911055) (lf 14966898758) (lf 16040911055) (lf 16040911055)) (node (lf 3424599) (lf 972888576092618788) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205138888510980100) (lf 107214597963792) (lf 972880879511109688) (lf 9740205138888510980100)) (node (lf 65424633258023) (lf 819738703387082776) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 981896874993221696) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 115454224302088) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182728842672787832836) (lf 113262785364046) (lf 111063828348996) (lf 10182728842672787832836)) (node (lf 11806492703664705601568) (lf 100059853537308) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942187) (lf 14630748250) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 9395699724) (lf 3293449) (lf 3293449))) (node (node (lf 14698373275) (lf 14631329882) (lf 1062977063193772136) (lf 14698373275)) (node (lf 127557845983428) (lf 136347495432238) (lf 127557845983428) (lf 127557845983428)) (node (lf 16712016101) (lf 12818743332) (lf 16712016101) (lf 16712016101)) (node (lf 3178809) (lf 8707908119275567382548) (lf 3178809) (lf 3178809))) (node (node (lf 56628540137479) (lf 524304) (lf 56628540137479) (lf 56628540137479)) (node (lf 8781650092016033906830) (lf 837769590544482358) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332403) (lf 14967046232) (lf 8255332403) (lf 8255332403)) (node (lf 3375457) (lf 1062977062656868388) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 118758396592166) (lf 1204359)) (node (lf 1548459) (lf 1117012562409111568) (lf 1548459) (lf 1548459)) (node (lf 47834326425623) (lf 9150503894947532996662) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 666609712007053320) (lf 8121147447) (lf 8121147447))) (node (node (lf 42332338626571) (lf 900827138058944536) (lf 13556596792) (lf 42332338626571)) (node (lf 1405189058732695576) (lf 8265042148516679974936) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 68725987057755) (lf 136347764326464) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007727) (lf 972886377069330440) (lf 1007727) (lf 1007727))) (node (node (lf 10268893331) (lf 100066497888310) (lf 8707773038774536716358) (lf 10268893331)) (node (lf 918844288368394372) (lf 13422362652) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315726437) (lf 107764957872136) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 108861046964236) (lf 3424537) (lf 3424537))) (node (node (lf 221199) (lf 10939760752) (lf 221199) (lf 221199)) (node (lf 8634058124478226456770) (lf 1117012562409111598) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15772246187) (lf 103360468844600) (lf 15772246187) (lf 15772246187)) (node (lf 3195205) (lf 909824986230177828) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 111062083518506) (lf 4630618117)) (node (lf 11289920815357227327522) (lf 1116976278524887064) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 66526963769431) (lf 1008908577555349562) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440393833) (lf 945837291111350280) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892706443) (lf 10939269148) (lf 7453367414664683094076) (lf 13892706443)) (node (lf 102816351084699) (lf 8265105198911463276568) (lf 102816351084699) (lf 102816351084699)) (node (lf 123160135155916) (lf 1008916275210747976) (lf 123160135155916) (lf 123160135155916)) (node (lf 2105473) (lf 118755041148936) (lf 2105473) (lf 2105473))) (node (node (lf 48929945329673) (lf 117658683621440) (lf 118760812511306) (lf 48929945329673)) (node (lf 118210990497927) (lf 119854284357660) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 860285394758287372) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 8560262104693537964044) (lf 3227941) (lf 3227941))) (node (node (lf 1318945) (lf 229392) (lf 1318945) (lf 1318945)) (node (lf 12249124504285601153092) (lf 112162266251328) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 130307833233612) (lf 13154115652) (lf 130307833233612) (lf 130307833233612)) (node (lf 3490125) (lf 1062952873400696868) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 8560199075189475590194) (lf 11208351879)) (node (lf 103915996995733) (lf 963869286505037848) (lf 103915996995733) (lf 103915996995733)) (node (lf 136903762043033) (lf 102262903799866) (lf 136903762043033) (lf 136903762043033)) (node (lf 1153058410315186392) (lf 11140382728) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 82814444134824463330082835) (lf 1335342) (lf 127555966140476) (lf 82814444134824463330082835)) (node (lf 12685107381) (lf 100067638165532) (lf 12685107381) (lf 12685107381)) (node (lf 141302345474265) (lf 1117004866096398412) (lf 141302345474265) (lf 141302345474265)) (node (lf 3219847) (lf 972854491231846412) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 112161125793868) (lf 127558113624156) (lf 1269787)) (node (lf 57729259970569) (lf 100059853537326) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 14966489108) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 103364025614356) (lf 3359023) (lf 3359023))) (node (node (lf 352291) (lf 100059853537296) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 13825900622) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 122608835002438) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3277145) (lf 15570108452) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1812045835) (lf 109964249595920) (lf 103361878130744) (lf 1812045835)) (node (lf 93696104730989123407757334) (lf 7600896311467144855576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 112158508154944) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 882808885621522440) (lf 16846119099) (lf 16846119099))) (node (node (lf 99516071190675) (lf 117659825102934) (lf 115461874925636) (lf 99516071190675)) (node (lf 581699) (lf 100063880069148) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 16643981424) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 1062926485121597452) (lf 3244301) (lf 3244301))) (node (node (lf 33537051025421) (lf 917539) (lf 33537051025421) (lf 33537051025421)) (node (lf 58829979623499) (lf 1008916274136809518) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925227) (lf 909832139498405930) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 846767993437601828) (lf 3359035) (lf 3359035))) (node (node (lf 12282290311) (lf 8322023440) (lf 12282290311) (lf 12282290311)) (node (lf 12470512453668972421186) (lf 918834384642506806) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315731) (lf 14967079004) (lf 16846315731) (lf 16846315731)) (node (lf 3490145) (lf 7305676356389798494246) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3309923) (lf 103365233573926) (lf 286725)) (node (lf 1900710) (lf 109959484866576) (lf 1900710) (lf 1900710)) (node (lf 120410953375891) (lf 1116992771199598646) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867109) (lf 15839256684) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9597722763) (lf 117660831105040) (lf 972885277557686328) (lf 9597722763)) (node (lf 1107989974220161174) (lf 918817891968090136) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 138003542139083) (lf 917568) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926889558125) (lf 1044938474622779400) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 810731505810817156) (lf 13087703152) (lf 13154287684) (lf 810731505810817156)) (node (lf 1663171) (lf 1116994970222805020) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 119855089844314) (lf 1876131) (lf 1876131)) (node (lf 3440913) (lf 8560136003903971360780) (lf 3440913) (lf 3440913))) (node (node (lf 51131384569877) (lf 1597564) (lf 51131384569877) (lf 51131384569877)) (node (lf 99740291179273090748661770) (lf 1117004865827602478) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960491) (lf 105014769909802) (lf 7449960491) (lf 7449960491)) (node (lf 3277117) (lf 91267250044964) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1597579) (lf 3457393) (lf 11408965674) (lf 1597579)) (node (lf 1941693) (lf 98966247276568) (lf 1941693) (lf 1941693)) (node (lf 135804250415315) (lf 12214829110) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130803) (lf 909804095508938760) (lf 16712130803) (lf 16712130803))) (node (node (lf 9887797105876965343236) (lf 1008913529116033048) (lf 14093533240) (lf 9887797105876965343236)) (node (lf 32439015923739) (lf 8265060162915189489688) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057741) (lf 8265060189303468556360) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105583) (lf 13556596744) (lf 2105583) (lf 2105583))) (node (node (lf 14429642899) (lf 981886984287633466) (lf 129755660517446) (lf 14429642899)) (node (lf 47834058006599) (lf 927853678659469340) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693637) (lf 1826824) (lf 7315693637) (lf 7315693637)) (node (lf 3473693) (lf 8707773006888699510796) (lf 3473693) (lf 3473693))) (node (node (lf 1319063) (lf 819738698689216528) (lf 1319063) (lf 1319063)) (node (lf 1679437) (lf 900819993112412214) (lf 1679437) (lf 1679437)) (node (lf 68727060930661) (lf 120959097602104) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162439) (lf 108856349229092) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 11409457194) (lf 13221601413)) (node (lf 133602945179827) (lf 900803493190025240) (lf 133602945179827) (lf 133602945179827)) (node (lf 66526963769417) (lf 900822188377571386) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528306077785) (lf 3758391304) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1224988445433233416) (lf 1597468) (lf 8707746011679214305340) (lf 1224988445433233416)) (node (lf 9224227824150620029082) (lf 1116976278525575192) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778327) (lf 1117002667073142856) (lf 778327) (lf 778327)) (node (lf 8658034801) (lf 127551134302216) (lf 8658034801) (lf 8658034801))) (node (node (lf 84628054144109948558278664) (lf 10939760704) (lf 8707809069770579001418) (lf 84628054144109948558278664)) (node (lf 8486466154191170060422) (lf 123153624596508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 12818939916) (lf 7986798631) (lf 7986798631)) (node (lf 3211559) (lf 1044912087149379596) (lf 3211559) (lf 3211559))) (node (node (lf 2214797329) (lf 102258474074128) (lf 2214797329) (lf 2214797329)) (node (lf 121509793849485) (lf 12080513088) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584210991) (lf 1044942878508122180) (lf 7584210991) (lf 7584210991)) (node (lf 3539279) (lf 1062957271447273508) (lf 3539279) (lf 3539279)))) (node (node (node (lf 891803995751956615) (lf 123156241842243) (lf 129754318340146) (lf 891803995751956615)) (node (lf 12617949332) (lf 819738699360550936) (lf 12617949332) (lf 12617949332)) (node (lf 1117015867454570696) (lf 1008916274136809536) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140754200363224) (lf 990885382684229640) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 12013723795) (lf 13087146030) (lf 8707908141265799938108) (lf 12013723795)) (node (lf 516151) (lf 113261777895452) (lf 516151) (lf 516151)) (node (lf 1153045214564941984) (lf 1008919574550937678) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3318163) (lf 8707610877302113878028) (lf 3318163) (lf 3318163))) (node (node (lf 6107127827) (lf 1008919579315667022) (lf 15838642284) (lf 6107127827)) (node (lf 128107668906183) (lf 927843783054671918) (lf 128107668906183) (lf 128107668906183)) (node (lf 13282196226605860044900) (lf 108864469516324) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522863) (lf 115458653700116) (lf 3522863) (lf 3522863))) (node (node (lf 160531180961796) (lf 900822184887795728) (lf 160531180961796) (lf 160531180961796)) (node (lf 113813078204559) (lf 1474672) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657395039200706664) (lf 1062960575552520266) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3490139) (lf 990910671452045348) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260777) (lf 8707745999584586399782) (lf 77978150488493595035746308)) (node (lf 10994520702000933650442) (lf 13825064976) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1089988771729391762) (lf 7896107283534492270646) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1675405039932162148) (lf 950367) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 13624270987) (lf 7516741648) (lf 107759924707384) (lf 13624270987)) (node (lf 66524816023607) (lf 1008889885857677336) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675210) (lf 117656066375744) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 13153894408) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1677910023) (lf 900827140072210486) (lf 8707836088069808390212) (lf 1677910023)) (node (lf 11953940559313576148996) (lf 524316) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990891) (lf 136347764326512) (lf 1990891) (lf 1990891)) (node (lf 3391763) (lf 7453367388276404027404) (lf 3391763) (lf 3391763))) (node (node (lf 85837127663781805736280084) (lf 1117012567442522202) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 113813212455051) (lf 14362001454) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846266603) (lf 909832140035276850) (lf 16846266603) (lf 16846266603)) (node (lf 3408193) (lf 909820588183601188) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1089541) (lf 3178869) (lf 107763548586026) (lf 1089541)) (node (lf 61026049810471) (lf 900803493189877784) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798002144061571270) (lf 1116992771199991862) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880279) (lf 1062926485121237000) (lf 16577880279) (lf 16577880279))) (node (node (lf 112159649513604) (lf 12079882268) (lf 15838576696) (lf 112159649513604)) (node (lf 94905178124558541550665754) (lf 113259898847256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441861196) (lf 119860189937736) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2056431) (lf 14764703752) (lf 2056431) (lf 2056431))) (node (node (lf 7896026202252887867526) (lf 109955995164736) (lf 8707836089169320017990) (lf 7896026202252887867526)) (node (lf 98531217785703672605851654) (lf 1008919572671741980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 127556167467016) (lf 6778560549) (lf 6778560549)) (node (lf 3408159) (lf 127552744914956) (lf 3408159) (lf 3408159))) (node (node (lf 1269911) (lf 981868287690473488) (lf 1269911) (lf 1269911)) (node (lf 59929625469003) (lf 1116992775226589238) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429788193594314408036) (lf 1004410481660166204) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342663) (lf 120952453529636) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1006706695) (lf 3506557) (lf 8707746006181656166450) (lf 1006706695)) (node (lf 133602945163411) (lf 83571205586968) (lf 133602945163411) (lf 133602945163411)) (node (lf 12691900407449987498056) (lf 119859250413626) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66527500640313) (lf 115454224138248) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1204243) (lf 10939760668) (lf 8560181066288524214332) (lf 1204243)) (node (lf 35738222026781) (lf 4295344156) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827031) (lf 13691125836) (lf 1827031) (lf 1827031)) (node (lf 8657969217) (lf 81373255860236) (lf 8657969217) (lf 8657969217))) (node (node (lf 119307817394325) (lf 1008916280780783688) (lf 127557442535506) (lf 119307817394325)) (node (lf 57729259987013) (lf 102266661453870) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 990896930777956364) (lf 15638257863) (lf 15638257863)) (node (lf 3326247) (lf 9932406804) (lf 3326247) (lf 3326247))) (node (node (lf 6509830161) (lf 102266661453840) (lf 6509830161) (lf 6509830161)) (node (lf 130306960629901) (lf 13423247432) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927727) (lf 909835989198389318) (lf 7449927727) (lf 7449927727)) (node (lf 3293523) (lf 1044943972181000228) (lf 3293523) (lf 3293523)))) (node (node (node (lf 40133852209157) (lf 12080930832) (lf 882808885621522488) (lf 40133852209157)) (node (lf 31339772698647) (lf 8043600154838469885976) (lf 31339772698647) (lf 31339772698647)) (node (lf 9150593986187843141784) (lf 927853678659469376) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8389615675) (lf 107756703383560) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161436819) (lf 12080930880) (lf 7748524331441874059332) (lf 14161436819)) (node (lf 70922862567481) (lf 123157382692892) (lf 70922862567481) (lf 70922862567481)) (node (lf 942181) (lf 123159932829786) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 846753699786588172) (lf 3211529) (lf 3211529))) (node (node (lf 14698111123) (lf 113262784905294) (lf 1062968267100749912) (lf 14698111123)) (node (lf 127556839325892) (lf 112155286831150) (lf 127556839325892) (lf 127556839325892)) (node (lf 13282196226605860028488) (lf 1826852) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3277107) (lf 129752305074196) (lf 3277107) (lf 3277107))) (node (node (lf 1315106069256880132) (lf 102262903357456) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 999912930287337614) (lf 123157382824032) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 14966997074) (lf 7852679251) (lf 7852679251)) (node (lf 3293533) (lf 1044956066809085988) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 7969885243834116915238) (lf 1335429)) (node (lf 15772115115) (lf 917520) (lf 15772115115) (lf 15772115115)) (node (lf 48934106587207) (lf 9150485880549023481910) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147507) (lf 1062968266563715135) (lf 8121147507) (lf 8121147507))) (node (node (lf 7453250302387237781643) (lf 107212584632344) (lf 1044943972181000248) (lf 7453250302387237781643)) (node (lf 1405189058732695606) (lf 7527172385566955733016) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 9224371956382669815962) (lf 123153624596544) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672121417788) (lf 107759924707336) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3691175943) (lf 963877534855512118) (lf 1044942873474957380) (lf 3691175943)) (node (lf 125907571875973) (lf 8322023452) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990819) (lf 105014769303560) (lf 1990819) (lf 1990819)) (node (lf 3293461) (lf 8560172032700990390284) (lf 3293461) (lf 3293461))) (node (node (lf 270363) (lf 123156242071648) (lf 270363) (lf 270363)) (node (lf 129207314800843) (lf 16643981358) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 1044940128856637490) (lf 16040943787) (lf 16040943787)) (node (lf 3522881) (lf 1062942977795899428) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630585349) (lf 3342709) (lf 7748524317148222898218) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 981868287690506264) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798001593970114710) (lf 927843783054721082) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 846758097832804360) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301739535) (lf 100066497314844) (lf 1062977062656868408) (lf 5301739535)) (node (lf 103916399648923) (lf 10201464856) (lf 103916399648923) (lf 103916399648923)) (node (lf 123160135155916) (lf 13422788680) (lf 123160135155916) (lf 123160135155916)) (node (lf 1958111) (lf 990910671452045320) (lf 1958111) (lf 1958111))) (node (node (lf 31337759301641) (lf 524323) (lf 8707908146763358076998) (lf 31337759301641)) (node (lf 127007486189767) (lf 917532) (lf 127007486189767) (lf 127007486189767)) (node (lf 129757943210180) (lf 860268902083624972) (lf 129757943210180) (lf 129757943210180)) (node (lf 3522847) (lf 8707809035685718540300) (lf 3522847) (lf 3522847))) (node (node (lf 1826967) (lf 4295196688) (lf 1826967) (lf 1826967)) (node (lf 51132458639373) (lf 102266661896250) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788193594314358860) (lf 891820491177246788) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3244363) (lf 12616957988) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4764852231) (lf 3408255) (lf 8707755013380910923826) (lf 4764852231)) (node (lf 8929043885775664726162) (lf 900818891721736216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709622509721) (lf 12483264570) (lf 123709622509721) (lf 123709622509721)) (node (lf 113643749955258445145505848) (lf 129749620129800) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3422740499) (lf 109964249595950) (lf 115461338054716) (lf 3422740499)) (node (lf 1423205656265465914) (lf 376860) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 106390194929471084095537184) (lf 9150593979034708475980) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3162371) (lf 882782497342259212) (lf 3162371) (lf 3162371))) (node (node (lf 118757524684948) (lf 13691805772) (lf 127557845188696) (lf 118757524684948)) (node (lf 57729259986953) (lf 1474606) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 909832138022010900) (lf 16577781959) (lf 16577781959)) (node (lf 3260715) (lf 7748398204264028389396) (lf 3260715) (lf 3260715))) (node (node (lf 1335331) (lf 123157382692880) (lf 1335331) (lf 1335331)) (node (lf 1062970472097464460) (lf 13691682892) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131407344877774) (lf 1004418178912763974) (lf 131407344877774) (lf 131407344877774)) (node (lf 3490135) (lf 14093533220) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205143286557491204) (lf 102265520603152) (lf 990895278289027128) (lf 9740205143286557491204)) (node (lf 65424633258007) (lf 837753097870065688) (lf 65424633258007) (lf 65424633258007)) (node (lf 67626206978123) (lf 1008918473160097856) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315707) (lf 118753161838600) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182728842672787832836) (lf 1474595) (lf 7748542345840383574084) (lf 10182728842672787832836)) (node (lf 11806492703664705568800) (lf 900819985864507420) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 876611) (lf 15033303136) (lf 876611) (lf 876611)) (node (lf 3326217) (lf 972854491232010252) (lf 3326217) (lf 3326217))) (node (node (lf 981886983751221386) (lf 15033172003) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1663051) (lf 8322023470) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 846767995786592294) (lf 15638241481) (lf 15638241481)) (node (lf 3211577) (lf 765703198936973348) (lf 3211577) (lf 3211577))) (node (node (lf 10846928735012479320070) (lf 119852807749648) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1728595) (lf 7379535399074901999670) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 14764703807) (lf 7718199347) (lf 7718199347)) (node (lf 3408225) (lf 127551134302244) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 129753513033766) (lf 1335431)) (node (lf 1400973) (lf 1117015860944044048) (lf 1400973) (lf 1400973)) (node (lf 103366625961301253300994070) (lf 918834387863830582) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986896983) (lf 76968229961736) (lf 7986896983) (lf 7986896983))) (node (node (lf 42333143932939) (lf 927848735823216664) (lf 972888576092618808) (lf 42333143932939)) (node (lf 1531963) (lf 900803495874592792) (lf 1531963) (lf 1531963)) (node (lf 53332555816989) (lf 7600977402648716738632) (lf 53332555816989) (lf 53332555816989)) (node (lf 974959) (lf 990900775847247880) (lf 974959) (lf 974959))) (node (node (lf 10268893319) (lf 102265520652346) (lf 115462009143366) (lf 10268893319)) (node (lf 8412634141899923931268) (lf 1008916274136809500) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 108864469516296) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 8707754992490189996044) (lf 3490073) (lf 3490073))) (node (node (lf 188431) (lf 136352529088632) (lf 188431) (lf 188431)) (node (lf 8043708269824413548682) (lf 1117015860944044078) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224444023324234301610) (lf 107764957872184) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227973) (lf 11945787428) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 115460130095146) (lf 2483200005)) (node (lf 11289920813158002606098) (lf 83571205439512) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332287348761) (lf 102262098100282) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528440393817) (lf 990873288056143880) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 13892706439) (lf 109964249595932) (lf 107764756545596) (lf 13892706439)) (node (lf 138001260109995) (lf 9150548914451132366872) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832845004) (lf 9150593976835685220424) (lf 14832845004) (lf 14832845004)) (node (lf 8658067577) (lf 1044956066809085960) (lf 8658067577) (lf 8658067577))) (node (node (lf 48932092846101) (lf 119857706909760) (lf 120959835799626) (lf 48932092846101)) (node (lf 118211393151111) (lf 1117012562409111580) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274567) (lf 105012756152332) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 972854493111320588) (lf 3260709) (lf 3260709))) (node (node (lf 2214830105) (lf 123151744991248) (lf 2214830105) (lf 2214830105)) (node (lf 121509793849541) (lf 113261777895488) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 14966882372) (lf 1957999) (lf 1957999)) (node (lf 3359055) (lf 891820483057057828) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 115460666966066) (lf 13355835527)) (node (lf 103366241173652) (lf 1008905282778824728) (lf 103366241173652) (lf 103366241173652)) (node (lf 136904298930377) (lf 1116994970491748410) (lf 136904298930377) (lf 136904298930377)) (node (lf 140754200477928) (lf 945847186716147720) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10134659219) (lf 548910) (lf 129754989428796) (lf 10134659219)) (node (lf 12685099188) (lf 102266661453852) (lf 12685099188) (lf 12685099188)) (node (lf 123709890961569) (lf 117661569302606) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227907) (lf 990868890009763852) (lf 3227907) (lf 3227907))) (node (node (lf 1946378259) (lf 13826023502) (lf 129757136912476) (lf 1946378259)) (node (lf 57730333745161) (lf 12214255662) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642343) (lf 990896931314827284) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408175) (lf 107762072190996) (lf 3408175) (lf 3408175))) (node (node (lf 417827) (lf 900819985864507408) (lf 417827) (lf 417827)) (node (lf 61028197556239) (lf 113261778272334) (lf 61028197556239) (lf 61028197556239)) (node (lf 13577380161132323242088) (lf 13557555274) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293529) (lf 15838576676) (lf 3293529) (lf 3293529)))) (node (node (node (lf 2885787659) (lf 112161125400592) (lf 891820483057057848) (lf 2885787659)) (node (lf 100617327796375) (lf 102264782405656) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357895706) (lf 13825065024) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1130536563082215610) (lf 891816085010481160) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 99516071190661) (lf 117660831875158) (lf 118760409858116) (lf 99516071190661)) (node (lf 614467) (lf 900822184887795740) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1015920) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 76973599031308) (lf 3293453) (lf 3293453))) (node (node (lf 51129237069837) (lf 1335408) (lf 51129237069837) (lf 51129237069837)) (node (lf 58829979639883) (lf 1117002666804314158) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449976939) (lf 12819185706) (lf 7449976939) (lf 7449976939)) (node (lf 3391803) (lf 882796790993436708) (lf 3391803) (lf 3391803))) (node (node (lf 15503646887) (lf 918844280247222288) (lf 15503646887) (lf 15503646887)) (node (lf 12470512451469747699730) (lf 12214337590) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315699) (lf 15570821224) (lf 16846315699) (lf 16846315699)) (node (lf 3514795) (lf 846767993437749286) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p30303 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13441f643f389a20fca142c2ed05090a26176828885170bb4145440b8612102a165c2eb05950b1617582c485870bac161420383c2080a8c3c1e3230d094e0f2825284af079412b440d861210321a3c305068d10de2678436886b133c21a4433899e10ca141c2ed05050a1e176828684b7079412d425583ca095212cc1e504b1086e0f1821a86930c141a44345860a0d121a0c30506810d0e182834287430c1c1d043a3860e0e8a208c309082110be267842e8863133c21844e58996139224bc4cd092d124e2668492892313342484495899a1252271c4cb09c5138626584e089cf132c2735269860a49a28e4c4cf239147ee0f291faa3af0bb48eb471d907a1c72397c72f03451f5e3ff87d68ee720f43b952738c1e0c3c938c7a3106949be38b8834a4db15642a8865ea4d7074c2308158a4d301942ad8348861f0bec187526785da18b40908286a4cb130c36884d6a2ff05c48bf440f8612103a931c1c3059e49860b0818e90030714400818f0e571e643954e8583a2498226dc4c309b538fe1768121050538de3fc883b907a20ea711ce231c6e061c0c48e1c9c6f38fc0c18e2a9c4738dc71181851d09103e30080ef081d498626186d109ae480c17a525f860e167428c51cf808e473a163c2eb058d49760d281af02a1496e23081d309c91d6e3c5875a86470efc1915259835a06dc0a8525781ca104292ac4cf099611aa929c5590aaa1aea11fc1df047d315659c8c55059e3222928c30901ca103a8dbc309081d44b629f80550ad601dc40886f58fe61bd2886c5e50ebb46dc3ae4f43816a08da793c5470be609d427e81fb0dd62022164c2eb05913c96290856a841f077403f820e9e2b077403f82129e1f3c3c886835721e13c3e1ae8351225932e62268cb8975f111421f8443197d298e5318baf1e2a0eac7a14baf94c62ebc1d48f1897930d74290830e975f0ebc531cf271e4a0ed47874a5194a2298c5d28293175d298e1468291179129465318a51051e2952927c1230865468e17f858b23464922926c3b1075a444a925c03d248d49260ee80850425491e29383108ea30ee4293858505f6077403f803d04261d4418847a38fe61e8a922c1a5035e0562921c0d5007e472c920d1c301f11c5e3f987168e331e2c38c523f8a12142c33f523d8a02140c33f523b8b8e0ba405a8234a4731b14179523789861b3426c52358a4a48ce01a81eaa463149434685b4a45f14a42c281dd00fe477c108922da35a1ce2915c13d01f148a604282108ed3210c3b4415b82b64414295916682b71494293910682af055c0d3815a882703bc209427b85ce09ea913c6ef0f3948061719200a44b00dc186424f805a04941278286a44743fc1dc8f2aa4431e3490fc8550eb948760918158a43717948db87bea43316542eb520fa42e441490790f4a42f485c1d683ab1e61485e8a183b91e4148562cc83a1073a009433a8518a4270674064521182c611fa907c3b307563c42906c08b0745482e7478eb3077238a2904d209220a0edc7985209876a0eec78852079e5a457c1dc9100a40b130c0e8920109b2480e3ca87fd8ffe1ff2900c1d105ed47fe339816b055d47f6024831ea3f718040778256a3c713f48f185b483db148c0f651f98a92016c19851f783d647d603a91f38e761bbe42286eea3e311cc25f466783b21ce40f646638cce1a9433151ef83d647b62d991eb90321cf28f4c045015d479e34583bb0b69479627e91e3902a210c40151e18d1618420f4c1d903d1477e0ec803b03dd47762c185b0a3b70c342da879f8f3e206641c8818a3ab1a3430845a58b4a15a23a8d1d50ea11b9e3d186e723b31d040f546e38dc620cc30851d78c6e04b414351d590861e6a3d9c7b310861ce28e9c52b00820c428e8c5150a06473e1e58322a39b035407d51cb8a5a07ba8e4c637025a10ca8e3c1c50346135c39688550fe9471607d91c38e7e1c564108714a38302a43d988430df120fe023831e82171c7c3ff883e820b042c00a810489d3132c27445b78cb2196c35d45b38b6e13b42d951bf8b060ebc2da432186060da419051bd89e215a2003c007000a46f28d9c0e101be06ea3a2c56b23661d1218ec303063946f62f8823e8e9f04840a843f189a20fc2375c6eb0e9d46ee3a687ad8fe61eb28cfd19f0ea146e635085e510a646de42a8822a36b210c3d947a786060c8a36cc6d90f4d46ce421880aa3630f347ef4feb84523faa8d7c5850b063e3a8d6c8430ea146ae3d487b4a34b16148d247cd8dc61f328d4c53f065d20362b586dd8dba2032304c56b09e618223b7c6e30edd1ea636e87a8a34f0c0c19051a5902a16d28d1c3870f721d628d0c7b3233f210c40a519d8d8217923a3c8450e8d466e01a80311db1466607181088f731b9c3dc51978e8e21143a9519590861d123b6c76d0eab20e43aa519381ca04228c8c7fb0e1320a4384518f824e04ac016412582520494016518d823e0474016518b816a032a8c4c77d10aa211a17ac2e305e9461e046821a9423286450a843d1421428e0908158a103461c85183b92101461e1d983ad211946161dc90bca3070784010850d04053a761a7835d06b23a720f5c1d903d546063278143155545fe35586a3042a0b228bec05d00c206ea8bdd17922f600c401a8ecaa2f745e4719803b1c3945e60198039007e387a8bbc1d105e5) (ReplayFast.packedGroup 6 0x18dc9288492a6870f843e1c7c30ff54d060718252a67f04b421a533d824610d23fbc6c30fed4cee184830709214ce6312827aa66b0e4c0b98494a6231714381870b0f7e20ac98852e387164cd23e0d2e30f814cde39687c6a66b1a8c353849503620fc2999c7290f054cc63bf875ea577058433792bb03214cbe172877d0dd20abc0868239050d4cb636e84fc8f730f8c1f0853f0f720e22995c0a726531c043d253278426014c3728758a64b15ac36e879ca64719ec10b82c8a6070bac98153218e3a1e4417b531f85ea064498ec7290f294c6e05b80c8a633487c91d820904554c5e96a830ea62b16ac97852e982c20b4c97453138222052a988c3e306a61792987c7090e614c3641185e2a6171c0440f5309843608aa983c62f0d750de61bc93058ba20f82981c677058e4c062fd86baa5ff174411a52fd8ad64bee36e873aa5f31e543fe84da8f731ee439952f78b36086a97ac67b05914bce36b8666a5e302d42e39228a55b0b5495652ef816a0322976c4ab0d861362964c2d525914bae104923aa5d319bc15852e78d8a4b9617a869710661e3a971c7d50845487622b921ca5c301c406546fb815215ac36e86faa5bf07449495285a50a178a96ec37707c14b6e023831ca5b31c7438352d7833a4afa96ac7430f494b4e8c884daa5a3487c38152cf83660542966c12505114b2e05d83e2a593070c2559292a58f19f424b52c582420a1a059c82f01661b5a948c5c525214b0e05b83e306ae1792960c0b5257f0bd494b80c8a57b171c94d92890bc54aee34b92b98e56214295bc1a90366054a95ac12105114ace1c584908fef1fdc26c5213a4260642958c53506354abe089814aa55b1b1417a52ab8b8a0f82954c55b068d4a9e0b184a5254b19b423f52a38a5249d4950d1eb0b694a7e1c78096a53b20ac2f2472182ea19f424a4699866a0fba2f3c7210fd117862f386990bc14a6e0e192998d9e0bd294bc70b0f294a5636882f4a5271b4417a920309b14a4605b83e0a51f089c11283daa51b209c2f2528b8b8a0c9c1f152898f2e20b2943c1d308c213a2942d28109b51c7e38f8794a5071364940c7fd105549fe91280caa4fb174411b527b819648942f252738f9a1e82926c66d08f9492e1d68fc0a48f06cc0ac47f78d2e20cc3fb5243a4ee4644065475b8eb61cd291cc8030fe948ae0d18806a45303242f192258e1a20b290ac52b24e548461b28434a40f0cd421a5205816e032a8fbc0ef0c0209628f3c011003a04228f0c6950a4a1a5a127c2ed049d471e26191c6a3b70bec8ed46098a3e1822793c1db1e4d44b61ab912ca39700d48fb51a9806648aa8d1c52523c1462e29691d4a2ef14948f34f4385c648125e4d209240d217e1d9924c90bb0ee4925485b806e2f2242cc08523450c8e183832290af0ba47a1485585c648e2425c1d92485212617d9246908b0bec91248438b1648a241ec4c5242120e617e91a8905300fc8e547ff8a5a07aa0f6c1d903d91fce183921483cf07640f342f785c60bda11ac2e90469084e0ee82128423077410847e7839a462a26cc4c309b10cae17e832a86630bf4198427d85ce09f20fdc1db03f507e60ed81f883ef076c0fb423785d208da118c2e904610e1e17f838684670ba4119424183be090211ec1df04791e66171917685e70b8c17942f185c60bc2186c2fb06190c4617d831087ff0c041ff432d85fa0cb2197c2fd065d0cce17e833287fb0c041fe44038602100a23fc4c508fd0f8626483e08e5b1e6439647978f321e5a3c2c7990f091d9e3cc87668e431e64390470d8f321c320d1c7ff03451ca63ff87288f7b1ffc3de47c58ffe1f123d8c7ff0fcd1c2e3ff870a8f171ffc3d8471f8ffe1c7a007c78b001d1e263c587888e871e2c3a147018f161c0237bc78b0ded1dc63c587708dcb1fcc37247ef8fe61fba3efc7f30fbd1bfe3f986fe8f9f1fcc3e748279052209a3e1c8290f851d8e41487628fab20f43ea40dd90960372419c84b10911f8e42587e28eff212c3bf480390aa200a374c8550dd11f8642a87e08fa721543e947bf90aa1efa3bec8550ef9208641088328fdb20843f647dd90421f723c3c8210f0d1de641087788f6f20e43db46fd90721bf23edc8450fb51dde42287768e6f210c39b46d790861b5a3e4c8430f911a8642d86a090a7217c350480990ae1a82403c85d0d41201642c86a09007214c35044fd900a13f239bc80309f91cd640484fc8e67201c27e41a38e6a068a398c73303451cb639b81a28e1f1cc40d146e98e5a068a06ec70f01b9003e374800e8dcb1b9400746e18dc2003a36fc6df001d1b6e36d800e8daf1b5c00741ef83b214940f7527980921e9a159c2e505650ab617282ac855f0b9415742b185ca0ac223ec4c508f910862638420883f131c20f4423898e108a1f1c4c907c50e1617f838487130bfc1c4438385fe0e0a200c3010801135e26184d689ab130c26a526583a2499292dc4cb24b5473e18191cea49f133c927525f83c6497a92bc30924ad49de0e79236a4031b4490052498b164922209c60108254836183920ca3a70bec8e952758a52477a8ffc2e523fd47e617e91f8a3a3011c8e851fd860647f241fc303107d0c86299832087eb13441fa431f86060c7a247c4cd091d0c6e181831a874b0c1c1d2439f860e0e7a1cec30707390fbe26883ee87db)) (q (ReplayFast.packedGroup 6 0x4e826c6d2fd1af24f941ae83511bb1361e0a1936e9ae71a449ef41b99af208140dc4d6597f60a446354d1f8a1e086a68ec0d5276a3852408d227061d1cce3d687328f571b8c3d5475b8b161d6c92441b98372204468e85230a42359268ecdc70a5e35ca408c8111bfd346e3b9870e902335e40dc88111b0e347417d804303d61d043d1885b10224f9468f8d1b1b3134760dc8d8d1a3a07aa6c6c73b0dba35e49f281b91b6e14fc6cf8d8d0ad54f2613393e704c1361e6bc81b927ca361c9e44813a7a6204a9e4d3c90372372a9f4c0db0dad347601a8d1ca79335e40dc881100864f2268ac4ff1a294f9e17582ed1aeb038c12d4d67821605226b1d3810eba215a68ac5090b7920466b28d7310224f946b38d631aea19249c748119ae620443d182fb10b6345270cc6ab0d6a197a6ccc0431b3207aa6f3c05500ed346e69986491a35376e01f813b26d9367e3248d9e9b374bec2b34d998e761b749c74d9780aa04ec03b4d879b0e36dc6c6c3571a39361e9f28d85869e0d7468f4d7d80fe029a6bdd3d90e693586373830c9a874f946e84d19806a1ce40f64d1785d617d62ce8095043517ce29f805503be16140f587390e821cec36c87370dea1b7441c83310bee17d42f980770ad215ac2e2935b0d8e1f5c40341b99af24f9417582ed037213fc28d85010a0614cc29a8203009a006c00e821b04b6345c6f3834b1a32376c70c8d9b1aea386c6c382fd0a7e077c01a858503d61ce436c8737066217dc20a91b71c2934661a582eb05da096c10d8d191b1a35846cb8d7b1b320bf429f81d9006a16140f587390db21cdc19885ef1a8534666e88dff05fa17c40ef834b05d6086c29f93e70db21cdc68c88391b0a0f742c183a11af94f9e39c8d6b270b00d40f64d198a7e0bf468c4de79af206e417684ff0406004418e4d31a70a468a68cc6d90e6e20e42c5858507ba0e846f34d179a6634c468f8d2f1a2a345c68c858505fa14fc0ec85f10e6e1ce40f4532da65a15aa9bcc5850e6d4bf61028d78a387162c1c34aab955636566ca8c1c9b9f37e40c28d589b2b0a341488c7a837306e46bc4d8f8f9a1eaa6b4c52325fa07b26a8c20506e5351626480bb034534f63d486da934f269c14789a89a73034c8e1409f8e721d0436b8717013e03ea0dcd3e505d61ae40dc82ed0f4e0c6c0088013002a00bc02480470406142428585390ae6086c69c83f3074134ee3e787409a730bac176825b1a7234ec17f80811ab2348c6e8834b1ad6015417582ed04b6076469e86d90dae0cc406a80d31a8710548db8d949a7b1ce49bc4d3b9aae373c6be8d211ad2363c17e81dd00fe015406993e726f134e66a88d371a8634f46a28d131a7234ec17e81df01a6015404281ed27cf1b943a053e585da4f8e2ad806504054f8600d8202a41b164490653df8a5207ac8f591bea7bb006c05753db8dce0c429ecc74303d54f5e2d893d5903e4f4e3a181e8a63b4c740c753d1828601da9e7c53324f14f3604093cb8e821bfc05453c9a62e07aa9e3c48124194f16042858b07114f0e04080a898af0b3c16a8c56a783191c3074b5d8e7e20843054a4585da2d741488a44a77f0f343d353bd8e2a1cfc9bc53bb86d20c6a9dcc369276f14cc18d53b585d60bb49d9c0ef0c02096a9d8c5910b794ebe1128266907f14cc1b4883ea75b011c3d3432180920c829d5c8190b5d4ea60f3939ba736029a18fc3cd063d326624084be980b32641488c04a74f171c119876710a54e96170813702824e9c1488b75274a27ea9d3c2e105da2d744ee93a5816a48ec3b18730a74703e4937860e97730b3c5dc53a180fe02a29cfc2a1273b161478a539b8dfa1cf256fcae115be0b4457951c381f2470c0f653998a6a0f2418d539786ae14fc9cac05506614e4e01f80f92723470c0f5538f869e14fc792538d884a49429c5c42506ce4e262a78346974f17dc06d83fe94af2e9c52b828d17754e1e0f5860f270b208439f53838be2183a9c0c5c70bc54d6e222935aa6ff0b943378802976b2eec1688bb4a57f1b3c0e692bea6fb102421b53018bfe4c029bdc66f0d2d4de601f81e6a6ef171c2f253758dae4dce38880f8a60b02ec98241538246054a9b8c08f010e0f529a1c1cf016e4d0c26d536f806a14b49b6c07723e747cc0f5536b82ea19f424953698da6198294bd29705ed4d9e0b093658cde0aba9b1c6c3093a13629b0c6d126bd4c6e0e7931aa6bf073c26d535d895606429adc1130c36108295dc4ad25754d663a1873484cb08e413252bb85a64aea9aac125005a09141435149894a33ea681c29104fb044430e827c997332e485b864b22e932e6323864f21712ebe2228ce8957b2ebc5618a9d08822af25d7cbaf1972340a5a0d35515712afe5a08449157d43e60968436997719b43fb4b41968232ec2258a9a968310f421f8aa0957f111c21d8abe81db298c42f90f907724522074c0ed01d206ea24dc4a70952126c5a05357889232d29aac44715314d4e25384a916754c4e0389312a53f02f494f533982364ce29a8c049020d4d3e15893318efe1e3a992d32506194a560e89294856748ec99882b2a69b073491d86cf243e1e3417b534b83821b040529314a61b200c986521383821c2c3949212a3234644064530fa61e03229a4c05303f54d1e038814aa5db07149765333a666063a9a2c6ad0c62) (ReplayFast.packedGroup 6 0xc5c299809e9c3b02041d980a680fb0c0406c807d0dad0cae238862b08d1027e017801300220cac04f8e1d1d9e3dbc280851b09fe3d3c7b881eb0e7a206439c81d9060217bc7138f630b060ecc39b85b10ac23282713c5ef03d61ce43e486d907460e8423983dd08020ff40058415068e3aa47b043878102160c1c34e1d8a3639047198e431c3a17bc93a873f1042183c3248e34813f140428d802f002600447b2809f1c9a17bc06a8f3b2316100423983a31c4e11d425f8e2aa31729143e84f3b9d6617bc06a8ea124ea1ce439f87c9104210049e091a308e61c6625f8eb6813f146c04f8718906b14fc1ab8055065d027e27f851b013e17bc06a918b105e20d43e4871707fe473407c84151e7604ec1a383571f4d462e28d809f0bde183c8bbc6491f553cee65080a51401027e06a809e8e3317bc06a871903d61ce43a0873f0f921c5c41083ff080246a48e680f90c22183c20a84730262129431d84bf08da3cea38cc7190bde20dc30786491da91c6606a871901f204ec76a51758a824d22375c6eb0e693d967b28f329f9f14fc1ab856a9ecb3ad428d8fe101aa00bc04fc30103b2027c0f5438787660e1a754c3571071027e3a0871701f2027c034806b1401027e3a0871701f61ce404f86d701362822195c50109fe00bc00980111eda0cac8b280d50a3600bc2f78ea922d63fa40ec8f651052100439f84731042468c25f91689d53146c7544f65a7b21f42716c0f90c1e0ffc0988e2c9d533a847ee4d3b826234ea750c5ef01aa0764425882902621ce439f87c910420ffc3078e2d882a34ee31d846c880716140f5922d1e290cae1958347082a38b42018ec51a7645d2716cf471c5a34ee09e8d3a88070354750813d08053a8606a8d3b1fee395692092749a7703542f783ff0fa2252638c80f886570cac7e791391d4204f4425432b81aa105c195835508073b1c72a85ef03b20cb61ff8d3b10510cae20b843907ee25246508cad0862048c54c813d1d8a3b1c72a8e2d07660cac3a088288657105c21784310d6206cc091832b07422a647b2813d1d510cae3e787ad07ba0fd4196832b0746002c2798473080543e61dc830c9c4b18dc87c4e1b807600d47124e15842a05c41614e1381b609046e581ea9bff07ac0fd8de98e8e1cea6e8c48124ad373e29685f103d608fc6e5c7690e71370695686e90f1936ae0e1931e9b534e4407d4d798a5e352e02181ea9a8735144034d4184d60a6a69fc3c7278d2106365865510821e5c17b4d378d960bda699c4811a2e1042697c475080134761698c3886fb0df46b54d13a32a07e21bec37d0a5e14b46e5437da76a0df46bc8d41008634746a58d3701aa34fc0f587410e2e03e409d8d129a3b356468e93b51c2603540218da903d61d0438b80f9027634ba68ecdc10c7637246a18d1d008607ac3a0871701f234cc09d8daa9a870e9c02182eb05da07ac39f88210c1e17a46a14dc980864f6a6e0c04305d60bb40f587410f460c4418783a70696345c12d8dad8a16140c2bd4d5585220a4c5ff4d419af235046d68d5480e7014c09d80729b5b08a46e48dc1044a36b26e0c03f276a37040f5873f1042372c2f791d49af30bac17693e7268217a412e8d791a8207a439f88211b5a372c114918b1b9135e60218d791b1b4f6441b4a43851e0a4c5214d79a7ce17a46bc860f1c1936162d592288bcf179c0dc4d79808607ac3a087a327ce140c285830f069618ec0dc81f10af6081a1becdbb00860df49f385e903da1cfc4108e0d1b463446324860e86fb0df46ac45e783e2081a1becdbb00860bec0dc8541276a076c0f687390e821cfc38b87a3104234448e9885b061e0d646f587c901aa17bc8e680f90e6e0ffc200860f0c2206fc089837d0cda128c41e86490bce052a688cd471a22087c6bf4d11808607b49da8deb0e821e8c0dc854105d60bb406a8311074e34446a1c25b1a2f005401180ae9a2317a417d81b903b61ce43a087c90e6e1e8c20085850b160c442398e1b1bd20e9c9064a458e8607b22b4c58522ed06e60dc8d228557373c9d041b98556381c6b58dff0a4635e40f487390db24bf439d86dd0e821e8c37a91ad27ca374429f8a4503b206e41ab80551b1a15a42b5832f00ea36ec36385c50782358c4218dde948b0aac70382211afd0aae5228d171af24f946e88d7f0b0a0aaa522cd7927ca29146e84bf5a3d616c2522cddf0b060aae1558d911bfe14fc17e8d6b0a4607640f487390e821cdc37a85e927ce356401f8da31a4604ec1e6c3571bcd0aae6b58dff0a4606e470a8d8505560f0c1e581eb0e7a20641e68ddf1bf246fc3458e0c879b36140dc82ab079a381a2f9c5b105c34f6440f42aba7be38546b58dff0a460bac17082ed03d61ce43a0873b0db21bd436e8d4305fa14fc6888d231b460d5c02a80770be615ac2b4833102620a4c148863b0c36193452293a517ea0aac9d34d439a8635e29efce071b0a06e41108d7f079238546b58dff0a460e9c11381eb0e821bfc6a393a11bf206246d94d859b7638546b58dff0a4607ac6b58dff0a4606e41d38d7927ca1d043d18d8506194b5696a81eca5fb35ac0218dbb1ad600ec0dc83cd1a8d38566b580351a4536366b5803503720e9c6c64dffa5fa37fa6c6cd8d0619376629492329b8f14fc2b44db781524c2c8df4d9f8022469a6ccc7590dfe))) (q (q (ReplayFast.packedGroup 6 0x384a196c03b0659395601d8e548eb70bfc3ad424f8a2a093a8edc52723b5501631794129a23147c6884daf80fe36ba65dc49d197534e601f8d389ac7171c6b1535d838a4d72989c1c726254af636792bca583073496053f98a9650129fbd3f927ed4fb60e793eca51b00f4946522d807a48b26a2c2e91a89452624f9148a6af112c9ab437981760de2977c1cd25dd4a4e0e79292a83714bca0d54018252500270dc0431c354df6317937ca6cf0b4c9b352ad83864ab290ec1d32439217617d885c90b70bec42d484383ba210a414c1d910511e663688798a837010c1864def8a4237ba6e4c52f1b91506603f85850421505e295835b061d505624083a2a827145c28a918f005a0cf421a5411a3660422a07c38f017a0fba99fc637267d50362a5854d0d75502e0ec94098dae1ce40f3427b8c3a09ea3e1c4d90f860f8aa03c063068550162c685310a31500e02f81baa80307f414453ffa7fe50049fc8357220550069fb8e8ea7ff4ffc9fb8e8aa7ff4fe487653fd869e3f2a9fdd129069e45926d4c0d31b514fe61ae835122494fde758834f1d314fd69808258914b07240a448a39146229428c53f3838607340e489a0a1a74fcc1da83ab21a54fce86183af21792e7e5cf80b5143d4b0e2e280b70f2a1e4c38587c5104e4b0c06553f18ba614629f7c4b507164b8c27381a50352125435783f0a7db02d48c892769e871b447a153eb816e17141f153e7812612241d151a98b8a46a2561c28f051a2b0a9f2c5f1047d34be06a8d2ea7bf32b421f8cb0a78f03549c94da9807e36a274fce9f1669365e0198d969b3f367c1a153918696469a9bcc4cf09a20d8c1a05241807e03e22d6c8190b593aa602682029c1746543764e03806a014c9b6431f8a6a011c18f4de3808e469a6e2c1dd0a3a4de2683cd07169536be0c480a88b3b16746b74cf385f615a43cf885c8f4b00c4896471b8bde183a2cecdaf0b3a382a373c053239516762ce8cf30dce1c6a380c7a50e0235f238dce030e360eec1dc8dfd248236fa38dc03b099613346e287410dfe4e8425e8de28dcf0e9c2ce803b1c06148c373871b27411b9e679859d1c061b9c1d38de31c05341e683849f1a19378e01d85231bfa0b842c284cb099a16d46c1c4a5095633ba373c3a70076148c1df8dbf0dce378a2ceccf30b3a360a6e2c03b278d36be6798ea9074e00ec70185231b8a1e946f18dae9b8b00ec5228e029b5f133467984d10b220e9403d8ea907824e4401d8e030a46371438d83a7007602a40c482271b5d4f6e0718100a7b3036c120532986224ca405453c78a3a07aa6f7c35d108933ce67984cb099a12ea6f1c30d06ba349a6aec1d10da20bdc901926499e7357479d8def1bfa378c23a93c70d521acc266865f19e54f1e7018e110c92369299bd33707c14b4e96980caa783038c12c53bf9996333424e8cd2a74b33bc2558cf4a7230f14754531fa7424ca442452ff80b6152419752298bde48a48e64e37808e14d49df4baf9c6e195a3e6c44b175d1f2e1d585830f961f343db87a10712000c42452fd8a721cda8e0d1c107114b9626584cd079612da371c6e30f414b5e1e492a98a6a49e2946c3ad062125264a487a4a4df132c2668b3b19ea127c67d459d899a134404a859d074949061df84cd09a20e7c1ce80130a021e9a209c4cf099a104a916c3b7062148a69378610a41b0a1c144824723e707fc28c51f181764bfa8f7d18b09b1476637e86f0a3ab1b3c2e281cd238b3d8417b51a98d9a49dc8c5d2810bc93d9637e86de9ec34a343c94079a3e601e279dc4cf099a3afe072840c88270c242094ea9899a13442c8839c9d4312b405281c10d820b5496b931e9d3f2cec733c49d1665390e33e8175059129de16a82d314ed3906362866d25c938d603292a89c4f147c9e047cf8e2e1f3c07c844507fd388e02d81f880af015c75a4d2d8a9e0d1238dc6ff23b10cb68e2927480af0cb402b8315005e1c6c1e48e4d03b2389c29685ef01aa34a43e8883707fe183c425863b082a04c4222846d1d6d34a60ec8e408e370cb402b8315005e1c6c72b852d1a521cfc0f54d298bde035441087150f9a183c07c83ff0c761114098841508da3aea38dc32d0bde035402b8315005e14947268ea124ea395439c873f0f9220841ff860f088a3ab238cc68b23dd015e02480571c750cb60248e3a80af0cb475a80571c990f7e3478b3a80af00bc0ec871b07be14b40ec85ef0b42035418c831b008e01240178301030606040bc81851c4634b469482231cce01fc42588290e721cfc3e486d710420ffc20081190c22183c33686bf088a1a5c75b884f06c6068c02b8e9e87bf00bc3ff85ef01aa38d2196c319063600bc1ef836906ca3ad406a85ef1c9a076438c8ebb1d46105c1964e418e8620a238cc52d0bde035493a8e550e721cfc3e4882107fe10048d1860f08e6111438c4e2b954a112c66643df805e3ad472685ef01aa0f7c76292750e721cfc3e488210802468c23984bf1d7d0f7e2f780d507be38ac76081ed1c6b1ce43e491f1080138ae0ec8e27830a1c6e8e687150e7e20a223fc59d07450f7e29685ef01aa49d472a918b0e721d0439f83ff080246d438b8821098e044c23991cd2782468c308860f030205e434386810c9218f40a584bf0e3634a43f088030dd211fc1ef83868633011c02485350632) (ReplayFast.packedGroup 6 0xfc71c4fbd8a5207aa744ce8921ce3ef4863803725aa37ba561c05500a6404a51cd4351585072e51c81ca954f0a4c55354e98d9a462a7b0c6cf1ec24a6aa73c49f19952bee23392448cab0a4432a4a2994522beaa4ec1c9052653920e5c1cb2939529e074840c94530a4c5145357a8b215948c54c2b8aca1792561ca99294e32d2538cac318560a4c5384b4196824d5c55a54e58d9e0bdaa71c52f1ac129ae147829314d5538636785e289ab1354940d2810bc14be697c9200a9bf038c08152858d9a4a12a6ec1d129b71b4426d92032529536636785dea9af33b421f8ab8a9ab0e2c1f754d38d9e177ca68d28925315256a4a8ab4a41b51e490651f3a8f204b4a23946b23e5533e182830306e1316e182830306d928e60e581c9038628e2581cc5b05a20b545814c5b98b60b3c5a346258cde05843124c5f8cda058c252847c8c4b189434b4afb95f60a3451e4c2b958630aa583cc5f05a20b545834c5f969a0b3c62f49fb93f6099a87dcac9051a30c2840c3ad2139298e2a9908090bf26d44fe46b9835e06cc04b918c8d6f1ae435b8597043652cc04681ba81db298c076885f07760edc87d54cd80b607ea4dac9b5136e0b4c4f254cb8b564dea8c4d18925d141c6837907b075641c267ac4ad094633d24dac2d105aa26d20aac45702a953260e481bf136d531e85686472161531685494c3a2b619248ab54c18b1a16f2a5fc2dd059130ee3368c3aa97b074426d54bb81de104273dce7b06a2423aa49cbe913a20a4c4d2545fa20e44a41a88eb4a87b03c413149fb85ba517a4f1c6af0d620b744eec24329260b1a4d8d43d09d1269e4d889a705260a444ee49b193f626c414689e2975f1b245d749b393b60b544d954b9944a0b54527433f867e019a9abc13116824d5c2268cb0a7bb00449ee54b7834e0a22a4fcead293e42a29ecc5f127b128a6516828f145152d616e82431c2952ce04894a4a9632c4461e82d3192d324e072810295ff0b4457f4c2f8d921b2c6494a91806a373a539ca73051e2a42602cc2f180947d601a91f503cd405e02a8053202d52be756912106ae455a0e5c1d1038a072c51654ada8024d52a55d4ab06b20d7c73e54aba18a0d6c74354a9a1c643041ae8e82a94f11146565435a86a110c2268ceca86b50d455c54a58b2e086aa51cead21fe0d4489054a19d5a43fc1ae9156a93f04ec7b452bb803e006c00881fd024a019a61fc5ab25752afe64d8b1305a630fa55ecabf1579303e0898111181d093ea00824ea93b2a3c0df8b10a93714a403c549997e60b545784c5982c6058462c549795960b545ad4f0f8d721abc35b86a7292d0226044808703750c9e30d83271e1e108a99ec45b2679525e9298202a9034634a40802ca92b10f45595493835e0a1a9abd35719f152460118102a91f078c0f2893f2852247aa46d479121946268c4937aa91704341455489834e0a1aa43c7d70f2952162208a5ca9071f143ca548181fa0542a3fce4309713056285850f0bad0bce0df82f30f221e5438e872918291956088861d0ca951f60d3843282030114080547b84860b1aa3cc1e103ca0a1260acc15029151de9bf866f05a6211c34a5333a6ce0b4c0b09332a8eb152c2bd53f18baa4fc286ac24b058d3c2686a8f09218d042e08588a4a8e7011408154718d4e1ac432f546f86120c14217546d83ca0c243008518809f013c03a546b848e0a1aa34c247258951760e289b6a57310d4a2e842e87c702ec08d83e28c4b4ae40c743e3864e18941f14f65a15a42441a790829acf3d9405446559ace1952a33c6c909b55196011801d0181518e12191d6a8c304b4145480190021362a2fc25b04c51f0679786491e650f8e3e083e2985f0a4c1468c2ea7fb4ff47ee479989560b543cc545d824e10429fdd3fb220d4ff69fe8fc08ddf044413d46db8dde1b6aa2dc61b0845516636684da89ab1b3426a5457a4d20dba787c19f07c53a767878e9ca8ab39347e0835d1fb9514e29f8d68a8a3010c188543fa87e3acaa27c61d0522195a03cc03500f1420619a85d69de7420477e8ef107563bca85ac6910d1a42d2a26c6811005512e0ba816d0821512601a938506ae01548fa5447825a0a22689cd130e711e2e3c5882a9c5f00d401d8e2ea88b3acc8b18357224d40e61a89038a88711249af54419d8a44541a891369ac3010c6b053aba7561cf2a1fd10506a2449a711c5491c4550f60d38434a877069c2745035a10639cc1a890909ccb40bc81a83511cc950e61aa912490ab070c16a88548fc71f8c3c74ebba8723aec751834d1d2950e6a1c90f306aa443aa1cc35106b644ba3d9d00f06a240620cac7b30711064e0c98197032930560cd818e953f31a460a828d153d50de67e8c87051e308aa1ac441156550ce1e5831ca8633f647e0835b1c9950a60ba82ca9d733934a148fc09d3b3ae474e8e92a85f018c216834696834d5c5a051978c3a044491547598dea1d620fcd19703f150b63a687ad23f10f861d983e0a55f1114957542b80ca0d12a14c3511f95509e22291f8a84b00cc7244baf838a2ebaa11c0e304ad49961ab835d21e51e6693292030f315086324916e975f111c5d784daa83f00dc03a9227a44e21122eec7fb104e1772781cf0307563c02784c3ad1e1150762f880d3048103ee07d800d0151504e06993e4a7af14a49eb4e138bee)) (q (ReplayFast.packedGroup 6 0xb4c0c842e185c256429e9d3d3106d56561e59278aa9702040c483b101514e7eaca939e83eb1da40ed85f101a61cdc36b81f527c94b763ca87c50b8a02dc96e80b70f2a1e4c38588270192552cadfc0990b420f5a983c4cf260d56f6980825a9b0b1b046c253a38a0616f2156c16105592b1e2f780d5274503366028ac6818f031c0cc80cc8d3f1b1c3c887931076209c34f8656ab770b9c088872cab7306bc16355b78d8a058c2528daaab6b02dc95f534f859e4a6c0b0934ea1ab19dc86a54cb8d82532a940d28124ed56ce3168664a317171c366918b2a8956aead58f3292674b547124931926624c401655b1a3ae11b252ccbe905262962869d0d321bd56be1d383032b3a483aaafc0db2abd372e06d8dcb2abd56b629181e8a497492c7e955aba20e0ee48b355a9a2060ee48b155a78b220e8aad2c5710aea1462ad1c6ad058d420677a9081210554062909500ab430ee47ef559f954a33242228cd0ab3b144428285bcab371424280857aab3318b4143410b8d96044c0859548ab2f11840ab5595a35a1ce493a537583b6014c09d9374ab2700e40c180a897eb14a45fa927487c717441f155918b0a16d2ab7cb2919a612ac666532b83ba01fc36b52fba6562112333c52d0ccd36362968d8d29e5100606a85ef0801480e29a93b09ac30f0cab744ed8a5e0d6c6b041f980fe480c27684eb03f20842901c1eb18021ce427891ad0421344e291938525f63f3a600cd1303d52a36aa2920329c9214605a930e82e7153c1a0416f82e605ba349c8510d2529be5468293051e29ba546cc0115190f9e1f683e707e1560eac183f2ab1705d4963840f2b15563e16f92c726d60e2c260558d82ea562e33e82c690a321443cb82f4a40f18ac22c920698030a44600558986ca0c6aaa3c6a70d4a551a0b7c16f00594bae90f92ea87cf06c41f38496ab0f10c421781b30d620fcaa3ed5170c5651f2ac2c3ed07de1ac4ac1c1b3086d56060d88496a58f05d4963557f8b420f5233ac6750cf21462abec52d0d1e53caabdc049234d52460099490aaf3153431785188817109424094150a1e102aabbc68b0b6555d636984e0aae7191c672557180761ffaab1d5652ac6559aab7c047015d1976315865caadb007408147f18fe255ae3a19274aad3033c0814385899213141c243fd898a131c2f783fcaacf131426184aea4e7131426385ef24e62122257c68b095d49ce93983fcaacb1324262858307050e160408384aac746d43f5539180924e42ab0d1ad0106084c0b286d6aabf17dc11f555d8b060e223d7c7af0e864e12aa1c45d2a8516be34685250b5d546e05d951aaab717d41f8555985da18b435d447f812a11faaabc0652aad45f60e984e2a07345f4101503186ba40e2816d02d20620d5c7315229830a48a2aabc55b068955563198434a90b2fa42269484a70f14b49c3555387924eea2fcc5fd0bf21aea93ec0bb24f94be636892f8aaa314c42bd554f8d9e4be60e892f8aa9b18a43138518a6430bdc0cf87910e3a4d1a989c1cd051a4c84989554b8b8a178a94bc1cd252d49ee0e680b70d9e171493d55498c36111432b5547866a481c0d983f2a52f4a5c065545b82261114a2d5347838e4d1a38fc71f29c95516366935e8ca31b1c9af87f90ff620ec41386510d3f1a7c2f255438c5610d298fc3b9263d5506369845f09c154fe023953d8a66469aa9dc5570d7554e6a06857a96f317142e38b78aa6f14d48d34e7b9cf6426a193c441064d54d623084e289cb1b4c23184e4aa670734a82553189fe469aa97c5c7185554b60e682f4a587073436792c305e954ae2e382370eba30aaa94c5c70bc61d7411b4c2b8d8e30aaa8dc5d1260a546c11b43278b8a1b1c2b285e5104a20ac3ea8326aa4f4a5c064552586060c149ff43278f8a0c9aa91d51f07d954862a7857aaa3f0d1c02f83f09bff0a346ff551d80920c721cec59907394d5e3639356aa371f143b2551983a6118ca8bc6d309d152c629793c6a8132f9c5e089d523aa2f728b6c1d900a65022898d16d06ae44c261bcb0d186e0b4c6404b4b85a22d2a581cb03296154566608c6705aa2c7a039c03300e5541e10a9506a9f714bca7d54c9838e5322617c6c7185d51ae318946a8ddf0a4437752cb8ba24b2aa0bc037282d51a63189468a88f18dca23537d824e4df299bc4c9266d1f3e06a87cea74f0ba49d354e9a9d25162a6bd0af1dea0ee484147018e020c32873c03b21cd52561db8ef48f9b1f34a6b8cf88f9b1f34a4a4cad996232d421e8cacaa2716541ce5125a24a43b41a99102aa23024415e80eb02ed543e87f83b71e55543686094e31f7144961a683592249542e2a585d6aa130ea479044a3894612a4677550782e252faa81d14f223e0d5c75554d9888233aa944d28929c94a0e36692830bc552aea8194e48bbb1b342ee84d88aab15542eb54a9a95652a2944d28929b1541694c9503a51253828e1c08523854c5e6bc852f00864c5aa80c52b1fed53fe02980551f0153f613394df04c153ee29385211fe953e629185290a5e4452a7bcfdf07563f4aa7ac5f10c2153ce2f78610a9e311c42338123086d47be36691eea9df420c739835d215953b674090dd06ba42faa75c52923953d467a8813b1f5952ee1f29218a86b46340ac501980aa014c80c53a98bde182a96ac6012975439e03f93a89c73) (ReplayFast.packedGroup 6 0xdb44558439239657944a9889c81b717dc06d44bd887a26121b5c4bd06d60e9cace88e486d7259c4c1898b06d625ea4c9c43b12950dae25e843b08720c0c182836b1295263e36785e49317259c4bd855d12ae12641818307110a55fc94049678872316c4c948e586060c14184896711ca262c1d9898f1e25259e182830912ce43dc1d68f37082e3c7a4c9c4bd0bba252c22095191309263e20b8f0c93170c0c1828307061243aa472c3b9075623924b3c303060a0c24884841721e523a618395ae8bbb17744508443129517762ee89850872533a472c305060e0c2478d84171e45177622288a0897b25c44638305087251bc3588307061210c40d983f5035e1ab424b933105ce18548e595e5093250ec45584bd0bba57c44728995131e267c4cd88e9098619b440387fd20b123960df8305060e0fd4173844b1316259c4c98999098a058c2e2866d232e02ec4724953929e112c4a945dd86060c1418388a7113e22740e2836b07aa15742d088a90b8a1772455c4392bca22ac224844d132922ae21c91cb2bca229c22388aaa1ef0c141838309228e105c88e50eba1ee105c875531da63a54b2ae9c0a527d956e63ca92acab0f561c21c95e5060a0c24218946f239622ac0d386a52ba613a44ca55878872472cac3844b1141561e4bd943b887251bc3528305061250ec218496b8b8e25aa998c3050612389448952f38386058c0c752278cda1b1434a51cb860a0c24af4476da6624d9a3b5c62d05090906135955f0ed61d1ca6640db81b60a84120876d249143c60ec803b01024bca6bdc1d90a52160c6bd4e9384d2080a5dcd587177100660138019015d07e601d81f88be714a42f9402186060c14a518c5b060a3a4c01082691d5a3f64890852f006e07ac39c919529c60154a6691cb1276254446b86cf0b8e215c6b1876507721c2c9774edd84860a1414186ad2b7100867568c5b1d26243c0108edd202f538c7ec4edd860a081480b855d006e3b748fa81e71276254446b81cd0e821b3c2e385e50dea20b403b8797051a5392010c0210a1a3f0e10182069d270c0c843893b06063f0c1818e93060a43c402a8c5b006a47d40f3895111ae1d0437a8de7051a0a4c48789531a2618b48c59369129d23a62e388e89fd7489c03b4fd58d5a1a8c3304edd86060c1c7e18fd5075a0eac7f58edca99b1524a665191839e464426c432b88d20cac21b55f3839e4a0aa67c579299d258618283090986131c2648967113e258422b95e8910f21d47128886abe357c44ca86cd133557c636386c9132557be1d5913eabdb058cadd55eb918e12ac4bd55e9824610c2af3c0a52b815796315946eabc7090c1305357888e4d5aaf0c12308b610c2272c1d309c9577e315845528dd5776169937aabb7074c27355d984b60982aebd31b25a247c2ae9c44b087e574c4c2862b12e1575618283090222044cae755d3887210fca378970aba3090cacc55cf922638944b855a98b564a0aac3c2d515bd2ee65dc8adea9f70f141f847f7895607143fb54f98b1a163c35d4c5d8b7616e428c4b4ba1b62c1685f83b71e092afe55f8b4b160a0b5462e4b4b859e2d2a077c0ef2391519e1d5909c975b2eb4530828d178d3fb6046808f0b3d3f1ea7c94fb1f8e14747e24fe99fd219247f65421a84245aaa30d5a91e5d51263158432a7a3074c2744409860a0cec0938433081214629ddcfb10c8e3ed2835c3c5276141768fb91d686330c7418c831aa0b7048c315845d086541660e2849f09b141560e79466a0a30fdc9274f9d8c6e51827acc48125a936666cc939c9a33050c6f3483580a64f423d7c05506021b6436b83fb272d16962ad91d7040502761dc809d20990e762cc848707450cb62fc841081ef121c1ce409f891212e204ec09d013e3d641d3951c813f027c17e809d07660eec1d3834b20c63d6482c9279279e146c281906920ca37447cf853f20be07642f78e69270a346439d87370dba169204fc3a7013a03dc04f851d0696414c1b1906920c23e7c32392750e7e1cec41086dd0ade16ac30440f7aa3a3d6204fd06506ca414a04ec3a7013a00543d38533063a0d2c734809f1f3e4184832813d01ed027e1d3809d002a1e9c299831d019e39a41b18f9f20ca414ca2480a50659027641a8e69074e03c41d983bb0b4202647ce843927721ebc04e831b063a027c82f409d87760ecc73488351f3a10e43d783a7277200e41b18f9f20be02748324f9d9cd23e747cf906120be04f47d0c0d51ca93e767ce8835076641427cec3bb20c5027682981d9270a0c0406a805528921ce404e86d68f5f0e9c8db8f9d084a1ebc83195cd277241727ced05b2b9a41aa3d7d1b7082a1ebcae690551f411ebe3d78f9ca0a3573482c47af8f5e414282ad0550f5f1ebc9cb48359cd20e9c28785030f4e0c6c009958707660e9c9dd8f9f20b241849c283a106c61ce41ee90530db220d2ac4c3dd10694eee83293bb20c1561e1d385030f4e004c2878e6901e20ecc1dd8439027a573c831906520b25624a0a83a120a6417cac3841702ae2acaae7ce69027a0e9c281831b06963e7c07bc51d00724e143a080790e2e1bd40528077001603daae6c4810821572e2328156a147074c85155c98c5a4ad28d0d1a12ab9346e0888d1b0ddd571e0e080a525e144362e3910d24755716167929aab870a34a5555c182c2)))) (q (q (q (ReplayFast.packedGroup 6 0xac0fa80270bc900ae010836b12760744a2c87fb104e1c24a6d82cd0d9e00ac00c8511060a0c1c01385e50bc216fc2e389930b420fd405880c901320644469862d24ce08ac8c382bf13ba23420c8c93b004207441b594590ff6209c36780270bca264c3848305060e16fc1fa80b101920064184802b20b6171c47187f529b6130c171811b0dd205f44564027834206442b1855d004e006431d8303060a460c9fe8269065100861b58021003200ac231897a805724ec01388a90d9e0dac1fd855d112e21a48c593770056229c41582f9113d00ae01388971152262c49d86cf003214540158305060e1794411882d243e1e5c4348857247654b40f88209059a0fb41f786af036206cc16484d72bb222621fdd52503210be605b80192bbe0644013836b0a2a1414288850d0f8a4a2c17c88a2865307a4037829a8323009c116889d127600640c88463129e0dac43e81cf29b6255416a88be85f3118c0104027804e08b61828303003215e41b740dd8b8e2022035c0b725a5009e3c28305061220e43038e2500d6009c490887d11ae253411681c7016a131c08986e90e06032a013c06b060a0c243038269004e1e14288821b05f20c0c1839525040a037472d8e911d163a347318e491d2e076c02d854903f617bc2c5852d0dd5037618280dd1d4a396473083292999037600c863b060a0c2429580dd0c1e13cc2f78e5f1d36393c02d81fb065337a46bc40dd905e20dc8ca87431a963914a668e4a80df1ddc39d406b80d621b403888d680d70374303832900e2009c3c28511043622442e38269110e218443c806b00de050417c8303060a0c24333820b040a4ff449d86cf03ce1ce436b872f0bca53841ab835d0ac237141fd90ee8e5f20b43cb929905a22252333c20506060c14818902c865303740f8813702820c1418486071c4a1e1441c892110fa25342638951016a171c11b8765034608b60b088be81bb22843c280190c0e1dac11c8137028204ec13480270a22086c41c82f906060c2443c888710c221f4436806f00d6081c49d855d1122037443a820d045a0d44194900d1efe40440f385ef0a5a4d62116c0190c760c1418490151f0222d480d40dd898e0dac17c8667041608b445c80dd2692188c21187d90f2e1cb4151929881bb131c00c863b05f20c0c182874d0e96465437288210e7205940f3872f01ba3efc7e883fb0a56183a45cc5c7299a1d344c786e5105605940d14667860622e4a668351232a3e2c33390329173006431d8305061240dc7c6903b116b17bc9c3487586060c1443a46078c0e24ea43acffb06a23ff2303c78510720a3448588d510ea234c30387e7039200641b587030e121fec9b089192bbe245c26381130dd2058445c478592760a343c28912910b16aca944785910a1e1449d88fb0032090c3b581f106d622d4472897b26be1fd490f927d11c122d6470801904861dac0f895d1021a07241b5927d0ec21c74010898908be03c40a388a180e2252a404c1f1046d1e163c2893b1012234447a83050612389447f8113060e4b1c4b38019114206cc26b81f106120c1c963890303920b8c46287650346058c45a48c5846e171c48348a1860e0c141f7480980320c1418395d10366202400c95d1021a0c2418392c7060a38944b381c912c625bc462887185c6058c6e0478592760a34303878501620c1418380b5016e234440488d88f0b181c0588305060e21b443887851013278c1fa47858176257a303c8d3016a21d226bc62d051112f636184d683431574103419186d6008200cc019130a0c1c1848995124a261c96386bf12ea131433684bd034223844c1897b0b8e46e42b2894b0322231a25ec2e911c10646184830700322494963897502c6129433689850d7e2654303895703222284aea81bf0f0a257c47082e909791e160df95d5060a0c1c1f788e101620ba44cf4607930e0c241838019124a4b1c4ba8995130a1afc30389830cda131447082e90b8e4c32303c5ab1305006600c88c683eb239c4b588d883430dac4708885130655142e39238803300644c3419188c2316a00cc3070612006424c95eb094a25d499d848f034a1a8c27340198032070c49d4019933606844b0895f132a261435f801911c20b4c337816105ca0c0c18385d110a6202439588330322243caee41a19336265416989850d7e19bc00c816105ca0be447088851306070405a85c7133e068442994770e561d9c3c286070322254c91d823726ce01fc01c80d1041a07d49b9499b932a261435f866f0032058417281bf2baa23844cd895f133e02d4442499f86d60c141838309238e25ec9f7958507da259c2df922a9337132425e49998efa4d9c474c23904c500664ab801911d11b6e36d8076932b261418283090c361874ae749938b8e21b2473c5c50ba2239a487c5a101320f5246ac90f00e221d241cc2e505d223523d5c51f0f5620e24c5c5c7112d262616e89718486097a4b3c4c7098a26224a9c2d324c1221e1828309110d17de0b3924c897b17446a1436b887217dc25e836b087245f44bd8971087a26144b8843b0872533c4a545dd8b8a541225ec5dd12e10daeac384bd12e2264c1b5897a897b0dac4bd8439299e561c25e897091cb1b44362899886d70dac04c8019096a24ec463898712ea22ae16a95b68bef0c141848431034e51bc352830309d2) (ReplayFast.packedGroup 6 0xc49488081238112f646e85130b8e09dc0e788e7016a1b342618197059a0ba49649533257e4b7ca6e9295105e169c34287950f1a1e4c401870b243e209c2a387e72476226c018835f00fe190c37d427791ba144c2e38197059a0ba40eb8277061202d425e896510ce25044cb84c90d9e54cc95f81cd2a5a4b0c2d585a30f2a1e3438587c5243e1f9c94893eb247608dc475803100a6020440480a90a8a068a25ec8dd061202d428982770b8e065c16682e9118622f425e84c90d9e54cc95f81cd2a5a4b0c46087950f1a1c2c3e2921f0fce4a449f5923b046e4b744758031101212d46cc81a302d623222a2d5610df10c26435827791ba144c2e3854504ee220443b88930d82058446e80bb0992065c16681e503c20c2443d82f50f2a1e346a2921f26fe043411b861504f20a2c43942778a261514434891f128e24d43d684c90d8219bc0e088dd016a171c17488f30e9621b43c087310d4209dc9b348f38992237405a82e911e62434088874b0e6123ce26488dd016a0ba40f281e11f3a24f43a581130e6121a60cb8513059a23742e381e103423d82404c111022615b22a2c1970a8a0b744374545832e0b742a288f28eb7065c49a891f05ba151237bd305259647c493e8355278a1eec3da86f70f52379c21f91f88ba3237417481e503c23e74404893d128a10f430d923920a9144e4b4899d119a23742e884c9120a144c4c6823d125619bc0b08943111a23340e088dd0ba213240cb82cd05d207940f086c5055e1e543c68d451006043430a88690516246a289c88d119a070446e80b5032e0b3417485070a26058c33689430d8a0abc438878d021a200c30a886911a2246a2a2c8dd0ba2132445881c11212065c16682e905be23bc14f823d0d8a4ab448087950f1a1e3c33684a51c821ec43e2921f100620cc34a8525254e4b2c8f885450bd61d6a487c0632805242e0529212920f05d433e82dd28f5240e0ba867d26d6103c16348ff817e00b247ec1cf248523ee217933f0c5e095a47ac52d27a63442476c001001603e2399c733065d0f8e5a88bbb177e2e941f18bc291d7032c06480550062020403b91d90151239e25395a891cb071c038856fa4fe30aa2b6d42d299913ae2b784eb0ad9238e2a9953a8033006462e48e18032569233ac0190ce9236600c957882df00640b748d78032553246ac0192599234e00c94348d73006435c48d180324832463c01923e5231600c92ba917f0064a5648b98032520245ac01927e122b600c93f8915300649aa412580320492453c0192319229600c918e805b0064016451980321462451c1d32a6922862f8938690db07940f0886d1219227e0f281e11c7d2276360931486f71b141bd436b85aa0daa44dc5c7131d169603285a48a2f0744546424f8a2e093a44cc6d12979225e23090a2912b14bca80489181163582443c45528f921f61e0920290f314d4aa942e785ce465a312c2d30c4920060e28800849f18c4127475b83ba1d6a43ac62726d121b671f889a905f4a5491082368f5b247c0b088bc8eef171ca82475d8b8e1b3491d875d0bc519a645e84ab1281065e436819711dd078e334866d0cde523a0cbc875032e21b446e81e503c2078c362882f10de23f448281cd2a5a131c2e387950f1a487c3d6815d11220b0c142877711d91eb646e886f016a0ba40f281e110fa1eb40d1487590da24220cbc86d1212079443681e11f3a21d44438879032e1b1441782f50f1a224690f81e503c6057416188dd05d221bc475890511da48ec2e3866f054e200c42b82712091221e0f281e1121220bc6c48d771b3a09ac475487990da242443a81e503c23e74436882f10f2070c95687950f1a487c43ec8dd05d2079443788eb120a02d42e381a3046e09cc137904890f321b4458487591de21b60f2826090d31e3490f879505d202d40e68857056309e40d142af8d8a54b4956886a841b0abc10682b090c31b4c2734839806a45b2417c2d5116120260f281e10ed51f662d0822a841b083479347ad821a0a0a3c2c1232a851dde30a937e8e97209c0f085c50e5f06842f2471f855209cc13a922a8dd718541454697839a53922eec4b50749172600b8507234d12f625e88c3119e22f42d584fd839a177225ec0a5038212f42e280b72b6a36144a344bd92da3a8449a437b85a254b21b5c4a5244d099625492de847b05d41b541658d964a5a0a4c1bf26ce12ac3c193330ffa04fc25e414182221c743b981490dde03c413240758be20d442a4852b006e0bec02981db04d653343a6874b0e8e1eb437a87a30ede13f497f8de700ea0c349f2823d0b920dec05b8141026e059499b4667884a38d22b0c08b23d11456a5185610a2a0d3474c4153a3d2054a303c4ab1e85158e10e82ca8ac33a3c28ac35506b643b2288c03723b514361698bca8a0b3c1486d81851eb90fee0e281c3038227e21b5c1e503c619f416543098386070443d430789561a5a182c4c109210c0e5f5822d85aa2ba20c8c471267d00ae36791c4804f14c42de4021804239f41ab90c480430d441a78e86803308b4015894b0042006431d8303060a009c73d85ef032241fc7d38037270d0646010830303210be60e4871f114907d6295830e83230d44841402b804239ca013c02106060c141849093210a0d4473a4021930624ec1b586cf00420744a2c87fb104e)) (q (ReplayFast.packedGroup 6 0x75e57f8b0882d729dc51582d11459016e09d8ac680b314ac1da868b0dc62122014c8fb024e10c2007c5c729a5000600780011125007e39c8fbc8003003c0008197003e0b744a3892d119e26740b081cd11ba02d40cb82cd05d207940f085c70d9e4a6c1d787950f1a257490f877d10ae48ec0148991098a47fc33981a30e3e200c08686eb123900a636788dd0b8e065c166838b27de265c94992c12a661264adf401f9212003e0cb82cd03ca003c437888d0d8221ec16e886b055e21dc0e187950f1e05843948833005216ac43f801f287a063a00fc0010956129400f888a805319bc0008197059a0c1caee888b095a129443f801fa7de2222007c97f032e000400f802905ba0e9c1ee82cd11ba003c45d891f25364b243ca878d12521ec490f93ef2476249c42c92a6801f1b0446e85c7032e000400f802905ba0e9c05a83dd059a0ba40f281e10cde016c00781cd25321e543c68797243e215c02c88c9098a05ac0d188030562043430a828b116d016646e85c7032e0b340e692990f1a487c42b80b512e605840cb82cd25321e3c419878d0efa1e543d8866f0d8223742e382e9098a129443892a71006478402c82ff0419003e36088dd016a065c16682e903ca075c0f08863117a1eb449f81c1098a12940f187290f62068cae08953254e4934068809b014208f43dd87710e86003c0f38059022e557c7bc423da3860e1c8c441e38cde1b0446e85c705d21d943c1880710ae4d9c30a82752919016e36088dd0b8e065c000801f00520b349f7837900b61d943c187952476215c94c81e31281016e000801f27de1ff402d89410cd249da02dc01f0d82065c00093ef059a0de494c8793104e23742e381e10e5d00a61d388dd07ba065c166890511de073494c87950f1a1ec490f923b032e0b7c458829f047a21649538900803f237405a8197059a0794014801f004a078400b847911e221944ad82dd0b8e1b0446089311246070494d866f02c24d3c10587950f1a1e5c385921f0efa215c9b3805b098e35b44ac87e710723e7411d891080b719bc46e82e903ca07849bf81a30562016a23cc479032e0b3446e88cd1286029436292c088f323742e38197059a4d2c2d595331179078e26188dd016a0ba40cb82dd117a078c48f87ad0ba24d9c38f890c88ef0d1c9ff441b894e4b7a158c2b110a5106636085ab27010ebe3678197059a237405292c087031be49d0437f8c5619821bcc1cf0382232a184c38b07ad09e605a88fc84ef1b4c1f883ed035213a422f8455068d01ae0e084ad2bcd016e30a948b122100060cb82cd11ba0ba428985c704ee130c366805b061202d40e7806b000254cc95f92df29ba4a5441783bb0f2a1e343c9870b243e209c3f3923b113600c402985850a3a15041af85b5102a207440b91ad232a1bd437f86dd273a45d403b93a10ad6058438f8d1a80d7073c05a86cd0986171c3e387bf0ece1c343fa8823247608dc06580c92a8a13649c085e500a600c41dd85850a3a0d7c2da8815103a46b48ca86f50dfe4e748ba807727420584add40018a26016c184893504ee073c46e86cd0986171c94893eb075e0de40009283250a11dc23c84bc800323742a2837f07020bfc05a81d7000249dc47e93ed23521fd401880550a3a14fc3f085b523c6205433895610f5e11f2000c8dd0a8a073c24f847708f2000498d841b0e121feca2c400185fe073c46e80b50d9a130c2e38197059a0ba4000918b28b201ac28e87f50062015490f877d10063664106823680030c9436684c311ba171c17481e503c210e400085e5237220ac41186150832351490f810d04f208da000c51d0a7e0d4c8df8815103a205c36c86ff0dba4e842b58001087a0cc22a2c381039e02d436685c72476575c3b2921f0ffa1c2c41184d920b2032c9c085e5006214746db44bd88720c9446e85c705d207940f08d630bc64c34415861508323514086827984f20a2c21a89148837073c46e80b50d9a130c2e382e926364c3c38193110836487c401823704f215b21d7c3090a26016c49a929104ee237436685c70a8a1d94415923b2702179428e84bd075e0ecc9f645478952574a2a2c8dd126a073c05a870b0192032c36687fd09b2551426182e925224fac04083b106aa151420d81a302fe12cc3f591b52aba4f143ae4545816a171c2a28823243e48ec11b93c5235647e22a2c5c727021794aae91ab272d12f69e291b52349016e44182770a2612f40e786cd11ba016c97880b50b8e178c415870b019600c4411921f0f8a065c1668cbb250a239c37b893480b724d446e80b500b612ac47e85c725da1fd490f823700a61df40e786cd0ffa169c2618197059a0ba43e182fd03c6201c3ad81610419016e46e85c7039e239c05a86cd126a151494e88dd016a171c0e788e70a8a1d9411b923b0b46169c36684c300b61f1c38680cb0192014c431854680b7237405a85c7039e239c2a28765046e48ec2d185a70d9a130c17481d725224fac17f808500b6185c1ab854726364fb4381849d0d0a200c3dc86210c3e15b230bc8dd0eca48ec948808505fe4fac05a85c7046e15042d185a7039e239c36684c305d2075c03588fd06a6127434293c50f72201c3da86171019151e3c18197059a237417481d7006236649d0866f0df2201cab0820c8a8b168c0e787fd0e161f149b180cb0192) (ReplayFast.packedGroup 6 0x2bde1678c4686f30ecc1bc4ae38122086a563cc3516160b4c63e4aab89a64d4cab74275888e09d2550cae317760b545ea4a8d9d6e442c1ae916894ef2bdc16a8bfa94e7129c6454a6b9d5e44041ae915c8c6718cc25b4a5981260e7a526c68d1d69291e7dc8dc9218128ae90f927c93f3437c78283b9217d278e07f80fd00592786189836e933f4eac0f544cd837213324cec2ff1af5266e1ab8e4c932f05bc2484995835e025c09242c1858203ac12d4873859205b443982c49327121c33f499189562c724c7cd9b03d9263612192c49317010c76a4987a4963b624c2d4952155260e0318123069125fe7158cd083230644237497b812605bc1d2405b8066016a4bacfcb1fb20d54726497380aa014c802496f8be23f824b6c96d1e0510b60d6842d037525b61d9918492d741ec77783b920dd25a66538cab163212ac65392df18c1259e0b58a3e92cb25945508a69051e2a12315c5ff04c104be315812e92cb35941468293182d258eaaa820292c3339c9828ba092bf2a1c63d945b18e52126555884914d62a1a424c8491b292576480828692b724049624959809254da4abc161100125562258be488135014204937c92a347ec49d494f9cd6415c1a8904e929b03fc45c494b827652c24a4cd070956127459e49478c6e22fa4a2c6770cf62382077c0ef23ad24f6356893c9287423473c8351213125068418649220d24fe936865f0c5a080a49ec59f120124ee33e9428926b18a410149318bf246da496c38f07e124ae82e91c892533cf43248f3e924f06b41a3492580460302491c6ad05720a1a490ced9262e3c42014d1fb0051247e4fa89ad051a278248ec58f0cee1462319d3070c661462461c8c319391e664de89f5142a1e6450d491b93ea286414789e091e3300c4788c9484fb2fec635827d15092466509849d1435245e8b3864922c5245665c942081d303a48db49139dee191c77d484990920a445fe491189be0752487cc87156e0a34611490d99f234042558b389213192489483571d69241673990ad06ae4242480c6350c62146247ec16f092923ee2cc84b691e71b1c3648cbc869f3c74788834f1e5d1bae3758c6691e30a4454748ef9cda41bc1ad907491d7023406048cb919623ac874864b21c523ae324864f21c9239e5b0828d1499238e32490c8919f51049328e95069e3a8a466ce81119a437245bc14d029e06ea010c021116e42ea466c35721951f063e08ef4919741f483c864720e92326316865e918730241488a949127224c78348c183e206e426882810e96146245ec305097122ee35686a30cbd22de867835d1cfd094612885189163092c130442d885a0d0a449c6491e1522365b68a4705262dfa445c0e3005903ee07d87409113024c0dd488382de124a440c675091d03ee01c87170dfe03ea43fd3cb03cd03366028a73019921ee26b82890a9a15ea348c6910d1e459a218c8a50861198635a86ab0cc106562c1819490ef3da48a58f2b22b23e847ec487389a2095a246c48d10df16641d240dba296418482090d901b644f2436c675092921ae2c182ff0a4a17bc8f291dc90d317bc697437981020de2433c16f0726025a0b8c17102da00b2432ce8306a24332431c53120d521261468293183920e68928e9c905f112497c481d83524b3a40bc2ed024206ea406c463214519e672192d487eb0e5c33c958107e9202692f859307a91fae1b1866682ab074c09181548fc314bca2847c780c201740dd47c386ba4c5a3dcce3f0f6b511c20747ad812206ea3b8c25d02091d9e3b38771028604f47a547719c8e04fc71947679ea239423aec52903d106b60d6890e8eb706b4471474b835a53e2196c1ad065916de0d685b68e5f06b4ade470d835a529a35dc1ad27e91ace0d69538811306b404445f9835a17e2354c1ad207119760d695588c8706b4a08456d835a5032268c1ad260103a60d680e8899f06b498144cd835a494a265c1ad236512de0d686ba837706b40dd449f91ae198224dc1ad121e0d12002c00d000a029a157c49b055d11e636984550cb90de693a803b273509d621d8cec836f152439b41ad9a4e06dc1a581ad1ade00d435484cb099e1acc23384690c76197c92c856d1e760c84321852d03d61cfc410860f04ea17bc1a88dd6836f11e46fe84cb099a12dc6b783a729c636fc0d68da509a20de40db8e1086f311e46fe92e50996133c098813b08d20da41bc41b79ade00d429681eb0e821bd46f38dd4835b1acc3548661036e06b40ac84cb099e127a37dc73b0dba371a37ccbe5087a2f8237bc0351ad11bae632843f15091b6e2b985188d4315e423446858bde3712268c4cf09a24de41b184ff1b3d19c61ad93168cd31a348ed441786aa105a321cd351b9a0d446ee4621a35a4e7230fc26b2999185e01a8d8c8ba309acaaf45a78a9e0d2220bc4170b4e363c5d345638ac60b7a2d3c41723f1167601d93868adb133c268836702e5151629694f48a2707a439f873d1042206426cc61109ea48c20ebc1d7164912f68e980411291127e3e68df488fb2cd4598843d167111e693784cb099a11e47338b3488f3132c2668d828827014436d43af888233a21bcc6a90996133c359859d0cbe1f3492a8d4c860f081414442b194b22ef2157d4e7165109d62f785f11b86104c6c5423d863a0c6c00884ff0689078e35886a70cc1))) (q (q (ReplayFast.packedGroup 6 0x7344ea5037899a175a806c9f514360b544de4987a01a261a819c52d16ba07aa818ca9315920b5451e502d85f60c0487e501b93aa2f045ab8be7039a32b26bbcbe915d227545ab8be71aee2f5a7d3cfa71f6d0a2e092828aa02f22542968523222d405658090119f6e403698b90bea00b2c045988fea9ffb1b1c6b14ffba90e516a7f5cfbb262e430a57bcaf718d93f467dd94e321853efe5f5849d17c5128e5f28ae909562faa157c2af09464efa624ccd318e20b446244fbd824610cc319c6a50c6529566428b3505aa33ea529ca5314ca0b4452a4fb19c864b5416282c30bfa512a656c5c729552cc6598956e8c671ab4358863284eb09d46564a638b720cec53184d100313e9ea7190be90a30ba44284fa197822ba45f58be303860c0c72042d7853e0b5a7cece43097d3e3e8dd94cc9f1b01fca054f8b81023e3a1d7c6ad0d621ad4319427584ea0eba33cc67927653e065f58b5715d22f9c4ea934b17ad3dfe1d395a709720ec24b4cb1912d12636121898d0d5a0b12186c30d0b613de633a84969ea300dc0298fea9e8f192c3278f469e973214610828f19f13d0e5f48bc1051e2ea2267c4cf1ca239c279fc1d30e9d3cf645380669e77240495a47ad811a1eb2738c4cf1ce13cde2d98f27a3d61d722d6c5ad0e7939de2c192a28d77038c35d4c258c92147c02d42b7856e0a0a493c347124e006c0bb4af5984a0a346444a7594ea39dc57a90869e4742d485c868f216530666368aa3051a3062349c6c50d252b165628c96867f04ac19f462b8c5635d277cc5850be52bd61a89094867f02fc19f49b393662742514ca2915ea28b41488b1499af32d454c829318c51e7e04783a2861b1e7c18649958366265263bcc77076e0ee48594c779dfa0ed477c4aa798ee2a9c66b4f1b89822f22789cbe9178a0a4c52f4f0d81aa316a5d5c0370086391a545d0830dd7538c7d542c78dd60b1c224843b1515295e52b8a5d17550926a8382c504920b2401681af1e1706c40334f03811202ba77dc217297d394610b85189aeb09846ba826694eb394453a8e6e90cb21948604ef780220d1a38cc5290e313adea8f817295ff087457f4ea3a15e42ac1dd8ef484a309448414a83a0de538c7d149678182132a225cb0302d6112c62a416b82d6259c54a82cf1505398e00e8e629d3b428432390a49d370ecc84e4e979ce604f47ad406f853a01bc0f54557aaae155a74ad31720dd3a4602488d29d1b06ac0da81589d17153c4934e87896e15b42eb46f98df22fa2741cfb129c6422a73dcfad29c6421a73cc9010511155ea238341280e155c1444e758c921bda738d2f50a3139ae0d292f49ccf12dc3ad86389cc7006c0bb87c69cc30044ab64e5f92020a123dac7b52765396e5d0825a8c270124a9e460d8c2613bc306491392263bfa728c35b069a39c252ec43b08922972725c5c7250926164c290829c8b22d41f64e2b8e5e096c28194c09c23539417b8dfd985e342a68ec30317812fee040903c90df0f6c1ea848710dd2c666558c6105aa2c62580cbfb16023474645493b92760874ac64df5976a2f526e2cc63196e0b5458e4c5797ce00ac5e04bfb98ae2c021d8cbfb1b8a0ec26dbc4dd1b6e12fa6eec74b004d375e88094e31fb5128e2518b349bab044c3d7496f92de3e7a6e6c5c70b8a2b52572cbbd15ca0b545ed4dc7a62e3b641db8fda9b8b0edca844dc382de125a6e0c675092524f6358893c9743039c5d04dbfa18e432434590c29b6f19d425b4da58da656ca6cfd4150a1e57326cec8fb0745366e7e095a11db123ee2ca88fa9b334f7c54c4d5d97ca35745e0440d890210326cad145075a3cca1d8cf11076243d26c7d10729c63f826bdd1031af645026c5c29317d11ade1f783ed035206cc35b4d8985da18b43a54b0d961a4c145674b2589522c926c2c69d25cd360e86d8f2d03063daa6bdc3ad1e5d35de36395c6873b0e7425b42bd857a347e68f825a9adf18b445448098a12140428788089acb2a942248ccc9ac318d431b8901071a0d226a6c68d23d9352e1f98d458d621abc30188b48bbb17741ed4d4385aa30ca580cb0116760b445874d35a216538c7f34d2fa02e43fa693c8b507e5346e25a84dd247e1332596ccdd18f60b545964b2b9656336c16a8c789a33143c9d1494989a62522688c3551a31341e0d492468f5f070c3d74c478392311a676c5292b21042e149810a96c300f498f48c78c6e231a33bc67716c132ee023943287eb174c1fa4ca7878e1582160c5ff0581323624083bf0a020e8c011850308213196000802c899b07c42664c5d83824c7262dc03326e921c601b92fa85ff0bfc87847af898a21c227dc4fb0f5d311e2e395c2985b0774ab0410b888a042a454d479115130765c48ad305a62d92598caab16622cd260bd22322b10946a3390ae82db00b40b682508bbb17741ea4c139b9243fa602cbf1178a0b545774c03850e51e4092495d92ba07841414bfba27e3cb41d6910097873eac98b9082977f494424b48d5a8f2235253ac35520fd29c6149828f14e923c653888f09757297c1468baa958b2b141468c2c974f0a346104a9d98262a741468c6684a3065c12882c8974303ac0dd4b6184960b1259ec43d19990ebe1d78cf8966312b467d4a8faa1e4552163ca8f08863232128c21704a20b1a286c50d17652bfe2fa90d524bd) (ReplayFast.packedGroup 6 0x14347d349219f7e2f92127c5b91cf2093c0ff801891a30c1c4688d5d02790f7e1b2820500cd0a2e10393e306e504f61ef828b069608840828be91242138427186a3034a0b2428688cb040a04f2490c95515f12346183828b07be29041d3834b0b7216ec11482211486138427186a5034e23444904a4394860c1a496c5310db50ce619c892c94830c1c1d3834b1a3a2fa45e08a4114b52d9e4808b6687bf0c1c00082211b060f7a521c28b074e0d2c00083750ae634bc00c867708963e9a1efc307093216841ef84b51f410f7e2d0834b060e0e9c14583c912aa298c73d428b845208841458307074e0d2c0008d831aba375c6bb8d8f1f4e06241ef48e791ce290c5b848e791ce2dd219cc3391659360e13083a706960f247d38a8b1b0638ae7e282470031360e4e18573003219dc0b58d5518a935de78894e31db1357618a94fc97f724b41a44921924240445459041031228a2530c07f17f521fe01d887e94830a4c54145058a0a360a145c28b06d2168410381f1148234748394a4197d2524c5208ffd14c12be62d081cb14c62be2145c1050515298e5f48f132926290453081cf1c950a2e5318307074e0d2c1458a511a3a2a0a145c229009608140008573003216ec2dc834b12020a2c286901094c7298c2298307045216ec2dc85a10002270c1b780ad1f8a2404a00834900324fbc127838f07a612647d040ad815a012a531c3070daa0d2c000846b14c60814a238a511785298e4e1836f05da298c8eb4cf9932a0a1a471c8e3218932b609f81431c7531be7a18d5c92ab255452d4c1da99a43b25dcc20528ad2d9e4ca88d096574d141434a4194822fa257cccad16a22cac5e243af8d4a0eba570cc551672322467c826519a12b1ea6294c71427192c32791649417073ca2e491d923a0b224c3cbb929b90c1e18385a11aed257e4a09102860f0c1c130895f0486099c26092a9069640124afc30704ce088468c826101c6096c72184c125520d2c1579040929b2be459c828f161d1d2e090859392022342183c94d0b260c1c229894d1a320d2c13394fd04c24f249549491008a282c1218a13040e07c414089870e96257c556ce951f45257e1b78985064a257a3a5c4531a2a0d2c26e874b06de0c9457090811506257e42f8c5502d62afc60e80b50b8e08dc3b0921f0faa1e34a4e895e930f0a040f88d15069616845638501130e2ab48248fa6930f0d2c1b78aad1f4e261c570cc6f07392ab642f8c5502d62afc55682930d8e1f046b180a5159d2b1e1408d15000253049d88db707623e9c556cac718a9284e1a5857727622c044c38fa69417099c4a6830729fa01141108e6129224aa468c8d15069616846ba82031c86081cad384bf06ce282c1d88849155a2a0a183c30704ce25342c9c5a115c22d9a183c94d020a0c1c9548374899f3a7484f43e7934e0294514430787ce133c3528d19004e164c50984e3034e0c1a509ca131ae90f9e26786a70d461a9468c8d1525ae0dd41b6802710c6164c71594011f0249441a483e7097d3e0610294469c573e746ba44cf89c24b5c1ba92d704c2038c68c93c9129a345400085771bba22b443184e9034a06a4267836d07e238ac31b8e6106912b1e0b58293158d253668c80011f0211840e98159023e055c44b8d75129a45fc10a8f9d24b53f162b981ff040d2b86158949317d229843638ae12b8e29065a8829314812b865708293144d29865e3829314c127bea71908293870dbc4dad3e3040d217e42f89b513de0b3c4e14e6b85aa27c25b3c5a12035284e73584e2941b436c86890d708ea284a505c3ed07de1a9c5b3413d9eba4364740813d1f8926ee50689bb094a282a2eac35722450cde19b85d507d9036e37c80da9f8b3edc74090e11f8a401a7e4c3f107de17541a34f0f817a22d41f84c0987da0fbc02e8f0e8a0b30242824fc58a5a380a75ed1311d793aae7558fd7223e344c8a7491992322852670cce103ad10c6072843099032ddc9828c80912b405c44a8fc90a3e3f127ddd0c31b923eea4bdc1b107e625ea596c0bd07e52ab65568b2c9e7b05bc7bc4e33a17e37247db4c1398263f62496c02d017a24b26a1cd4315e138567db81891db12d765ae81e89b9b06a42744d4395962b845138c4715b933860b5844d18a9332695c8a3896cf06a427348d9859e2d9a204c8d908110a2e126828a8d6f17d435b49518a62218c25d817512a23de2637c3e50bad30260c381891d9d05b60cb85f5012a05b25fec6c722192fe679e802c838b071426d495592aa2fa25c4c5c716b124968f38643124a04221cec4dd07392cf601b80411c652bf65fc8c09059e2bf2595ce4b178d2c9e6688b3d19912c2e71a91c927c52bde212840e851738541454a1399c2284c64184fd19e10d66a508af706b20d7c7474af7a2060d6c75841d783ae2bdc6e68d42955b2cac3638aad164e13242e2903b0bc62dbc58589f3150e31d45fe882d016a0704af64b2798de0b545934aad98fa2e245568c47183d373614f82d303ad33166348cc505aa2c825c6c5c50b8e30dc6e682d517192b7e86e8e811f6e344c865450d9772143456f5057876225a2403c5c7100d40de6e692848d8730bc36186cd1a1d23fe81b84b6817b02f447f505580ba0fca824cb051fd5410688093171fb532b697c8bef195a2d6281dd3f32955315e5e08c572073)) (q (ReplayFast.packedGroup 6 0xf499448d38002234a859c613040d3a7674e8ffe8f8745747578fdb0f864402471c8e320dd429683990dd0c9243825d0c03b1af922260f08ba104fe22240164e9ba15e3a6c77a50a184ba0a1284fc0db256118ce93a8739236a160c040838908e612ea217c633085d425614f85f4a127053c0a68f02a10f169471a5085807640cc27a92a2a0ff14b491947d78a6610861b2957a80fb1f5c0d1807d08411bee291938506ae1bea82fc52306ae01547a0505d80fe1d5437e8819273a02a416995908fef19bc16987f6a0b71d5c3c382d8a0b30f6c23f505594b62fa41498bc08d3302f434c504987ae17d4115504180ba081a81dca550a52458a81bc3ed07e20d8c95b501b8b8e53a280bcd471ad616747064fa99f520eac7d9499f8a52267a77bc31b063a13fc77b4c7b93e62dbc63d8c79200a2a1a074c0e90375405601d93cd23bd40469d0930b2b213fd62e28ff49fef37248854dcda776193c3258ff68d0b0c0434249b193623732097c65d025d1a7e34f8696a00f044c221934690830724222861b05262102802c0b50b8e23927fec4992a81373622983352a8e37341f94ff9838e01c422686cb05264c8494b4ff5816e071c149949d07c352ac3ca870b0f8a0f8406449b1866a1a9c35884531361073e0e7837490df21bc1ea9219096d3a1e47d8e869f8b1614109476d8eda4ab27dfd4d111352d762968b5c9f7b14b40f4873f1042183c9c185ef20bd3e867d78dc92111007e8ca801e9f3b0ed4af74f7fa7122aaa748c15703a63a427a2c25d23313d0601a936c96374f8c82a820289fb2c844dc8b1b09fa2c221a2ce61068906360e080a503193b1e58d80bb15a13a96763835306be3a92763d13906aa3b1a607c68d1b192cce51782d515092a6e668844d154912862508cf516650d161a284530691154e2a994ba8f173ad48b28357225110a61ab8f1c86c31594615878b06c103a621480e894d3303c54d811b14d107ee2a081fa9e2708641154f0b836252ccaad475b8eb60d1a784d4f71f813bee2948a729d3b014c7364e9589723dfc5e4434389fe55ea1a0c34306820044a984e7b81025572499c93323ad39e61a58c08984f322c613828f1a01306e60d8cd1051e31c2715cc63181a0a3c65a4dd786d254fa65ec1e100ca00b248ec197123931a663494dd1979360e0f881b90e9e49743544d77a88e57242334d5d963e53745844437875e10da637c35927121452604c2071c6a4ffa408c03710212efe2448a5892db25b478446e38a561b8a582cb051e2e3d141da8f40960b2c1488a83b722e12c161dd83b922212be634688ce955b142c281857b1f852aae71a820694e729547fa85251fed2956291851f0a3a3fe234fc5650d3d290e0dd8ba1057929062ec944c8f531c2c06447138f521c4a014d33f005128b66428a7318e1284e5f6843f17e128369f98a2c932b14fc409498398061ab46e140db844e036a1efc3df1e7525962568624925b133410148d1a76607fca364409958e2fa21efc8c112b50c1e5f28bd7094e2faa127d49123d1073e2d3836c827b1b1c3608b4c81b723441838315078200042dc8535044208a406d8b67039e35741338d07248a03f435c828b012e0f7c01640db91a20c1c18a83c1079216e429a81cf045208840008967027a055c683924511461ae404b824f23ce042414581e501ca24b420480da860f0c1c0e789669027148c409856a92a3265426b48d1839e08a4110800112ce234418381571d1a16e42dd924512ca2544103826101fe15cc496946d06da260c8be83d30daa52ec2684983878a1ae47bc926b0975254611481cf12ce234418385bb0b7208840008965040e3cec2b9892d00020c1c746836d074e25448be83d30daa52ec2fc8fbd0df2304a4a8c36d248a0e9c683834b078a2544943926b0d4e0fc44c14951897625447bc850d080a1be4a8649678af2198a4b2c1cf0d8708141ba44a3a922259c08141cf8d8608a40e7863b0af2117c232896506c6255425189dd84ce0124a7e49658d8608a40e785791176117c1a58001138618b44b284a304c238ac5558a55160a3e9a4b2c9c3069600044b2826113ba38ac80249659a3a3faa4aad1231d5e3f6c689915c9117494412f46c39232117c2bc82210696000436183a7079212ec7218955138638ac13046c39232117c26045138d1a144a34dca1329850af604882bc89a7134c361467b8cf63bea246c093091907960f2888a841b1a6c106471f85ca1c7a0a0c2910281252633a8bbe84fb259413e473385fa1cca460c1e51181144e2928512923308a40e7c30714820f0418a800111a2088435c85b906d20d8c1e4853508b6118421c81310b42081c0f881b9155a290c1308b67081e246457c890d039e1f0248cc7210c56123a0e7ca0d123229540c48949039e40da57cd0ab1d5e45848ae91231e5a3f6c01886490a5a44b2521c4391486053c4924aada81e093c6044a4380021ae492e881d012e128c1278c6e8b8717042e187369483234422d8461060e0d2c00085b90b76088436a8a4107a6290c102892d1e762ab433b834b20292ab668e8f431559290e4e1820706de256c7e28bb907ca2302520c8d10696118411083070b7616e41d38001078a12ec7218a41029a290c13085931aea03fc33c89c30a163de479e8367040a3c2a521c34b12a929061d3826712ab) (q (ReplayFast.packedGroup 6 0x39045c84dbb8a524a840f54db78a5214947da45b3a34216ca0a9cee50772407a002c00502a515b6002856c9b67001472d4889800a22226d3c00521251eb600287ac90df0014437442f800a10ba6d1c0051d0d1d6e002875a9487001452144a3800a128a6d0c0051e0523fe00288fe873b00141ce4925800a249235dc0050d75249e00289269b3b00146ee4d91800a399a498c005126135fe0028e8a9ae300147314d6b800a36da6afc0051b3923ee00288fa885b001421648b7800a22da3e3c0050f8d126e002849a835b00140d6432d800a0cb2321c0050c8516de00285b68e5f0014397470d800a1c32359c0050d65022600280888bf300142fc46a9800a1aa2268c00509a1132e00284ca896f001425b41bb800a06ea6accd99156a110c6744ca986be50e2605ca6919523184605907d152d03a600280e89aaf0dcc6f14671a0de41d47d186711cd93556a8c84ba9a9f3a7c8a493a49a8f444ca718ff09a5718f45204d29800a1eb410d4d23838e4b82472c5c511c90f860e685c5016e0f8434b4d21800a196c7434af9a7f62be40104cad995a527a646d0ab22c22554324915c8ddf08e43774c578382070c4f94c37931252d44f14bf585ba578a56ad055258a3d0a46cd49716a1219605b80b515aa236461b4477869611da1d4cf9d22860ea48af434d90ca2fd41aa834d1cf92fd685d835b1cfd2bd696880c895731a2cac84a6d8a661e9a533d397079a11147e74a2794ca0b545134a0d95ba2e9416a8bb08c4b4dec312884701e226624cdc2e305d22dc2403c049008a0f6a3a2c5ef01aa38b215bc1af056d1ad66388c8b0b56321a2f3c2e9100d0de66e68fe91f590bb62a0874485d72b9486d42ab85563554536828f15110aae57a8ab88373382ca664005837207c40028206836b19247b841ab8e7e208438d4195aaf6140c9c640059ad6266c29485e705da06d40d5800514ce00ec93a87390e821cf48da87170dfe20645068151276e0e9c15582eb032a06141bc8da6832b357c0ca8d5686f3179c17693b7074e14a435a81b9030a060c6958de506f2014c09d8ddb070e47749618a8885d700ec0549015001a36846ab8d291a410aae1d382eb0bea0aac6bf4a678d6a351a002c6b51a8e28340028da2941b179c30982ec800b35ac4cd81b5035605442ae85e705da348c6ac80051bbe0efc9db40058a5206e40298ddb24ea1d0437f87390ed2465404083b305fe564c00280d51b224ed46f5499b9ad61ad42f382ed1a46351c7038035044e36cc43e81e71bbe1d0437f954b273237e235ac2ed0a66179c6f146ab8a52380a2f3c6ab05da06d435a85e706ca0da42bc84351be23a343e646ab8d560bb40d584e906d2179a42ec99b299228321bccde51ae20de46a74521877e32321bec52126490bb62f38d6b06fa351c6918dbb10ba35e43a087a314ce14bc1be855d262e19c4916834b05da4f242f48dad0c76405a176cdf105da2ea45f38bc116ae135462385c718ae2f9452d84631e85299e8778dba90bb36ec6b5852f008607ac3a087a321d20df442e8d46800b06e402982ed04d64d240fb84f109e6173c5fa823f001a001443f80711ec2299a877c52f008643ae0f587410f462172874c2271c0d0c362c2830c8adb15b43324f258c923f3a65fc4e7197d0fbe05e83ee8f3b1b64ac4440b884a102a399c0550a7e1cca206c48108fd0c3e187879d0dba1e84410860f09e63c92205c40d0046102a371c1c31a6d1366346852509b107d637181f4a1cb1494308927110b906de17e81b6806723cc7a780331c99367e2e38236991b32343d38013002a367a7c7c08f017a0e82199c7390e7e1b64410833309e6468a706c5290f9e20a20a9c1230112054a694c13b01e923aea4880ae90cf100469487d08f9f1cfc4108741007e17bc3e7871a804b0094433489f860238320cac5290329165e2cb950a8e97227c3a542bd80ba23aa075c0eb0579282e0e88a0a9b6f36dc2604249832e092238fc2a70e3d38469008e1099f351e467c430d8a4e0c32738c1971ce121ce175887290cf006c4334eb78a9e3ada778cf8f25fd19f60ba867d297d38ee76a94e31de1155e2ab933e926b1b4c3328da51269331e02491928db715dc36d49a98d8e1b04663499b837e07040e189a88baf3f744cd8fca801f0734007458d8b1a175a65fc49907ae0aba479c035007e38ea368c8f3197e1b4463550e38ab6081a867c22704cd41f614682f8995f32bc65b8c630f5e2c7263ecc7d0d9e1b1466d4c7d98f21b0463e4ea79f5634f66e4908290e30d742908870832b0ecc0409275032a160c1d99015094a4a8a522ca450f7533063278143225921c6a0f800910e12c9602a8d3d272d10a671484291e5d0d5e88d83571d4d129e59284ad094e2c7a592cb25198141ee2988d150af50f3e1e786618cc247a40229093292123067148e8f075a3a9a452d1d71182511a21bc8a5086d3b06a318e35050938668898ec106a244ca706c1df27d1258e9f1896294af04a414146618cc20df66dd80991ad608a41128d790e7e20846b5837d1c1a36447038db30d1a1512330ca570cc20c8470c4a57837207c410381b50d5606ac35a83211be213a40ac861324221f32163ca57058d3c8e791907d20ee1a2c83d50cd9ade56c23a2c74522e9431eac6850ca1872fa45d8828f179543060ff8f3aa16b) (ReplayFast.packedGroup 6 0x21a63e4886891b700fc46d48df9d6a1a2c75948dd88da576c23348db90521d0438b87390f92363420084a52399219e33a84b680c301740304853808a07f409691d701120792428c04529bd21066e5875c9063231c3a5846c862314ac188482f9c32351a407c8b7009520162158d90900700d46dd47f9a2a23f7c8578f6f220a252c75945e7803a1cba1c2c3850bcd01f61c2807c8fe30e1452047ed870a214238fc3850e3d1f761c2922a8fb70e1498647d1870a46e2173c38505cd1f2e1c2937e8f430e149d34731870a4c3a396c385265d1c3e1c288048dd30e143874699870a1cc20d1c385034518261c286e889930e1439644c7870a214a262c3851005130e0f28c0288f332c44c88cb6889f04ec9e344079076513a1fec45d02090eae6d388ea870b113c3f88d491c1e0e146de83ab1bda0ff43e88743239e14cc6b68e01270a34921d5c44f0fe235241c28dbd0796011c26484c5098e130c29087a7063a141c1d58ce319de33a4203869887570e146de844f0fe235241e580470f4e14cc700831d1c1e132426383ab19be114c23c95731be50eae8e883cb008e0c744d887f8870b113c70783851c1214943f88d49098a35b402186091bda0eac188879b236a20bc6f083c711b50eae3048ded0756378469f850f074e34ca304c043098a0ff493987cb074e219c6f085611ab5113e70783851c1237ec2278dbd076a559c3f687a10fc235b2227cdfb070a3824707868b0fe2352426484c7008e18243d3831d1ada14cc700844f1be60d8c6928dd3270a01541994609874e0f0cab18de0889f349432384c709860d7c22787dd0fb6203c41886088fe30e147078e0911ba37ec3f88d6c81f7061407d8828832b0d8c0ca47f18fe2210246ece0f070a38246b688dd1b7a00f429290ea91bb237c6f6852111ba378246fc3fd0fa21d0c93a8d6c91bb132440b8d6c91b7120466548878c924212420c3bb2acd121624280e8861f14ac1874385845235241138db51c1e08a41c2884101b64ac46b695710e821e8c39c87c90a5a089c1108dbd251a0ff42628d811bda37847d884811eb2313c1508d928f9f14b43e74841844e088406d82291c1e4ac46a48d811ada36d46fd8dbd00fe14b44204385874e08841138d491b0235b46da803b2ae21ce43a091b50dfe0e146d78de1078a37ea420c3b7031242d21bfc4550da60dfa293c03d0a4e43e2417c3ab2ac9205e1c3956b0f751fe668b91b68d9301c469192d9028d19463378c3a82a7054c805449d8b3616da21dc44908762aca030c06103fa290a223cfa507723eca21fce6f29c6391a20dc649131d0fe69ff8bce87ef3b0c7f9905f22690c9e34b948327d50bc60e6952682ff25b45eb414ba03201da059cb99029615745ca89cb16e2111c52480b3064e15e45bd807124f62e2c367828d16be18b4a008b5717ea2da41bd87950f261ff438587b1104e510c69185e10bca2e4c05885ab0b7e2e0c1fb938907e5052e2238a4901662dc45ab828d16be2e645fa8b6905a20c9c059844714922dc41468b5f0c5a197c33186d3087253745c940b381662dc2063c071038e1fe43fd871d0e12052c0cf8d228167272c2238a49038e1b2417887910f2a1c7438587b102fe02cc5bd8071200e2e3c90280c717160fdc5c180a515ad0fde19393ef15ae221c5cc8b9107ee317a059c9cb02fe02cc4d88b8b0d92111c52481c705e21e543288b9481670c9c0bf89cb088e29240e386c905e21e3c4198795171e3ff42238a4902262b5c193845f0f621ca431d88db11be272c20d890b013602845c18b992aea1b1425a8b9125e6317c336836b0f5e03cc1fc91e10166183a20dc9cb24262b5a0bfcb9302fe10fc5c7417f888e29244e58b93105e2dec0e386c905e21e5438587fd0f1a0c9c44c92df02fe2e2c903833503662e6420d849d170653545c8417f89860b8c4e584471492071c05b931b240a04e4374817f15ad10fe2238a490d9210fca6e46c995ae0b545cc4651864e117c3e289cb27d64754226c3250aba0dca223c44717265464193444796e22e649648ad6888311944b3432795ae11042238b99172a2dc44e586970f1e20cc3c681cd13362e5c363832725923a8416a8b931706113432892dd171626c49f78b8f1722131c30d8841094a2904720465193963a845c192c917260b540e686c7096a37345c884c51a560daa226cb9516e2272c34b879110762e5c363832723aa55245c589b1171d111e5248b9508820c9c5b889cb0d2e1e543948ad717324b2475082d517262e0cacb88a3096a03c424c92f31721110656b832716e22e5c149828f14922d7c44b8b9325922e62193cb9713962dec2208b8b016e0c9c52488e517290c9e1938b9716f62e4c2238650864f11045bd8327172d06b60d68d2c864f2e2c5ca8327243a2e3a220cb7b172e272c3648439089a111c2208a4917262e3c5ca8b7127a21a945cc924f07ee205c5c18ea115ad205e9f78ad717224ab43f18c5e8d932dec5cb8817172619465ca856513961b249af87fb104e2dc4a6e86510bc21a345cc4817972a2dc44e58b7b172e23747fc869f14920a3c0e98b5716be48743a78ad701fe03f405e88171bba07f452b823904862da43b68b989bbb03fc46e80fd017a278c0498fc89bb700b420388829753296c1468ba8981b0a346064ba7974e2ad26e6c499096a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28b44aa40bf894e027c260863b040e4f8c11e409f80ce196c32c8d9d0af202fc03386590cb615d42b8855d094e10e431d8049008a00bc00b8015002613f45e4920f1b3603dcad5809f11f6266c45a94150b7e154c1f485e9101e22dc81981cb0ee21b244fc8bad0fda23aa27ec579017e019c32c865b0aea15c431d8049005e005c00984c109fa25a447d899b11c2154c2f48eb9270e517a27ec439009213f47ed8dc9220113f663e80f1145a4efc32e8721189203d218dc4a5199502fe0338463020a15e4008806708aa4e2423186590cb615d42b884a7087218ec0248045005e005c00a80131b3a13f435989450f7624c405f86750e5e483c18d8eb91f7a517a27ec5bf0aba03c46ce86c9059a087412e85d301ee13f22e9c5bf1a8a174c2f98bc909f917cea0a920f09fb302c75c885d1cca2904a1f858509fa3efc2f946c984c208ac68f8597049622d2253c067008a005c31684a7040a15c42ba85790cb621eca2395c90ed6069c0d9942f08d2139c3b88105048e23846938d891ad6165c11544a78c5a129c32f44fd950e27cc6398c61038e02d408986c8894f081c0ff80670da613f42538104937f16ac6b147ed8d1a392c05944a78c760124008845d08ca130423b8969094e3dfc4aa465d83860744312c1cd137d13f60248067112a1b4c35e82690c7603c40178017002600444f18bf50396130427e8a2d052e1de439f81eb1fb513f621c8b0101eb537417a87950f26209c6668b3109fa03d45a344fd8e52242c93189ea81eb2d0c20c8ad880cf012400b80130022259c03380f513c613f41bf8c6f194113f64b48d65182503d6331855d16522b9462b80f480cf198c2ba857100ce012402280170026041492295191d2a130443693b11791019e024804509fa13045e48067076113f600880170026278c42e8fd503c6198c4b38049002a55d4369951706fe2e4c24c84bf0cba1d6c0d2893118de1fb454f8c1907ea19ec0eb892309fa1b043124bbdaa3204125cccbc927620ec25cbcbbb17a63efc5a94923986629e41468bf691931b4c46446bb8d5a248c143825d0d752e5601a8e1297271b4c2ba849e96b34b7c4eb8bef07562d625c8c03100763932559cab31c3639240188ed686fb14fc1be4093a6e2024c0dd4b8f957a11bc85440f7a41e2f2407b8da2971706245944b8388e64f124b2c6c10b5625925bac3ed07de038c6a2493d927a33e23bac2670ee92dce4098fb696d70e347224b638f5a08aa3bac8cb16c506ae0d5882883f71da48ca826b27ca002c0fd40078286192c135829b0eea1dec3b486f5000e20d25b1c66317d12d563249452967b14ec29e87da948b153c5224b118d321d8c11a4aefa93e32b474b4adb88f22804658929318c52b3e0528a04952f282c1fd8b1094bf40d45454a599e8214b46db90b8948b0d9ca1749ff99fa321ca1b8293156e2f9c1028e3f0486314c11c8b37139b1db467f49c9a43a33fc3038cf691fb15e46d247f380862cf2020c041007e50921cfc7f314b20e7ca898fed037523ae5e889d716b22fc45f78a5f016a46749128d22907f224441f89b311b230148c59498907f537441f8aef0382275a448c9d1178e2d448c58bc4907f53745ac8fbf17dd1ace2db86b28fdb2a7c2d58c188f77196c32c899a8d0b2e1c5d189cd15b601ac5b545d58d961b146874507814a4d2c3f6816118810f965ba89c916e62ddc5b78acf16c61b1c0528c3e875707347df40f597b22ef47df8b54807300e49de80f50136502a1cecd3110510c6e64f8a971652329463089ff194632ac05b8dd481d33abc2ea915c815f3dac855914d1d5e45746129160806720fc07d8d170452089496d93ad0a0602bc18d8411073a1184a398c8d006603a447581870d222cea1cec2af19190c6e05784be82df14fc34240e99ede3dc47a78f5d181e3d9a057c31b239e141c8e8804725b620fc10f83ab27ba02bc4488d17044a05bc0438e43073a03a4182845f275e2fa428690a4873b137c18291b708b6075218dc225032e4b6c02380fb11224f740578d1702de265c47e80870d5a17f48db80e9267a114c0ea423d860e255207dc363256208f407d915106c60c6211ec363084a3bda07dc36306320c6c27f831d00220d1c2128fd706c64b6c18c93b9047a0f7418d84ff063a00441a3842522a610ac009951d22f63ca43dd913b07ca03ec1ce84c081f73ca45c180fb22991eee1c387bb0e8629144148f72970b00fc6b940fb9ece3f5c07d9152970745341dd8f2896f71a9c1f840678b22009c331402d8a664eb40338225000254fc1b48365008e02ac102826701fa00b25b8d0d525ea1b6a033c225008e53f2016c02d0206229c683806696d324f414249938d16436a4a2c9450b6d0ae615c899296bf11748db4b578a52405256bc00109fe14248604ad3a8da2572559c03d006e010c70f48a5a88e07fc4524a57a2be1a348b0427783fa295a05fc3f1017e09da407c5751a95012e025880f02092a6e06d822a9493191c01f88291ad21cfc27988211c4d127624e88e094832e145698f6116dd16ce32e892d040d000e00185b293972a6c65045ad8a5220a434585ac933712dc33a8d5e93233d6c85890af1c1a429a4c7cfa91f49219e01a8e38884f437c7db8f050c664342196c32d1262109c43348eba1b6438486b88db1f6d23965fb91ff1821) (ReplayFast.packedGroup 6 0x481420e84a687ff17bc292886b23ba173440a84c50f92188c1ff478b915a16da0b8c2dd04862624a5a8277008a05c4ad188a88d932e049a68c6c87f30fe44ba94450a262332359c5790c251a1610e82668863008c2184673991a5114345878a8cbf459c8a28fe10bb63cca1fbc3f722e519768b391631e623acc893851f0f490e3e1c783d48c9b2f245eb46359972245485446338d1648a2318c6491fc1176e1d98b568bab047c0a8456d8a3e3c920edc6290ad906de0ed81b6804b004c01245d38d9e1752021c04310cd151e16690c68a0f0ecc31944fd874e3a52251ce6109451026331840884930b7412444a785fa2c92097c12f096d12862ed87f088ff090c76043f99d4a3af21f3c0451b4d0f964a2862b0b6d0db61218282863719247ee42f588322274411809926310ade6c295048567128459d42b196520c6c66942ad80aa4dba0d0c2d50151064e84b864721350636296852922cd042e60e900a81eb02d404fd18b2a8a157404f87f481bb02d40e686cf2a5a3efc3c6855d013f487c06e820680cf171c381870b243e20ac6cf85e503e20682025c5c7016a2274064870b1056226c2f286c71939005e03380170026004407a89e3055603d402582470215012e04f8205288e004400b801301ea278c02580670092011407882850c6a06340c9817f04420ac20c9c55d13fe0b3442e8193055a0a4c7df89a3144a3a8452742ad90ba0f942838b0e832721740c983e50a0e2c520c9c5f30f2a1ca47df8684831b0814142861510ba312463e8c710be61e342538cd9170e337462685c70f95042e00a809f040a511c8db8011002e004c07a89e3009615740338049008a03c411c825d031a0a240d782b3032631e466a8cd902162aa20c9c04500ce027c0088017002603d44f1804b05663124132822b04122ca442e819325321e343be82ad189a0a4c53d42b384ca012402282b283270124022819318920994159c22b056317d4907419380920114009819304cb036c83d4193845608242fa92f7092e25b463a8b2913e630d45b781630ce60aca0c6c85d0aba18d40bf8209044217d40c6819307ca09944b68c7084cb217c5fe8c54832721740c9816b05262c1a0c9c96d25322ca43c68a09243e1df491d82ad16c9063655f896d165231c466d876d189503d6025809f040a041407a92b51c7e18c49e040f580ce3d0a025c09f040a019c024804501ea089c16e81051e8604c40ad82cd005e00441349447056e012c1a5938928be3ae45eb81eb17d21cfc3228779052a40e417a8793104e02cc4ff841917d504f61a58c6e80971ee40909447002600440258159027a074c2d384c12b1e0abc74a8b271a69012e0098011009603040c68897179d06363dc958f1d2a2f5a09ec2cd02b2074c1b68ada81eb027c102855d00ce012402280f50326063409e822113f1064e082885d1dba269c47380cd07ce02d406487030e16487c415923b0bc208243ec418d81fe34720bfc22b1536554209ec22b153641ea07ac067013e08145eb8017002600444f18edd1091027e0248011040e027c0ff813d01ea05fc07f8897243a11dc5e6417f827a019c25440f5827a027c033804901ea0ac44bf8aa702fe241ca3184b9055e11ac5468d3482ff3124a6e8c7081eb13040bf80ff027a0fe410380670092063406d80f51206116c1ba40f581fe312407a418d979a4ffca7683590cce4dac624417f827a03fc1fc804909720abc0bf8a6b179905fe07f8049008a036c54d847f15ca05fa09ec067013e0fe409e818d01fe012402284c10daa064c1328b991792102446e85030442475c72193c084cb036c5e44193809201140098e94831b027c09e80ff04c904f61fc809f040e07c40338049008a0414af1885d01e204f462a885f02d62afc363829307ca064c2e38d6310ae16ac3b28c41162e1ca40b0818c827b04f40c984fd218a0edc7834193961e12b4645413d90ba03c40c983e50ba6151c58b89b7027a26fa2a3c547193a27f405288928ba7326c2a38b128b7b21742de43f9813e081c0f8806700920114078801700260044166822707f2278c16e825d10ba475c25492090b7b16f40c9c5d30be61e543c68729243e064c0c79263014a06744e38d9f13d917ce17a92990ba9174e2e98b3b0d8a0bd43c787931066209ca6584191599174e5a48293147516f642e83e50a0e2c5c4db8b15162602d435f88848a0f151c54a8c9b191e27f408985068a8f321c4b2934b13c913f627e8b390c9a0a4c51289a1147626fc51f44fd895a34041498aba895331c466884a785262a921fcc3f917ae089c02480451e350fe604f810504cb01240088897243a3dfc1fc40f58092011407880f517c903de17a92991bf903d65eb8ae1185e03d407b826512ae30e207bd2df161d03d624c84a9160a2c3c32794dc817f269c4738849019a28a42a388f0813f081c008820300ce011400b8013017e027c16f8017002600444f182aa817f080c04f82dd1e85027e285850909fe16f41158209013e508c4f189a711ce2124066885d247602d41f38af4813f09847a140678022129c04f8207040618a403386d30cbd019e02484a7013e019c2608011040e080c28484ff27c6011400b80130b7a02fc4f181cb01ea087407b89c327fe08f65cc8b1881ef18ec56f40f581e208ac16682dd127e1af421c863b01ea)) (q (ReplayFast.packedGroup 6 0x1e3490f87950f8a1ec438587291d420b5414f86cf039a0b8c4bb82dd023219f46778d4f0976058c2538c5f11560a8c1b5866d20564bcc04280d501420ffc42c4119841248ec05940d7990e2cdc06b8119023633fcadc8cff0ffa546459b92ed19ed046e06b8119142e0b3c48741158aea198a06bca1704da33ac0e18cfd047e1e543fe81150556035a08accf7087a07ca06bc1c319fa08fc3c887730f2a09b4675811505c6285c59b81c101ae536465988971846046c99c81a3047205840b18c53127633c206bcbe7038633f4365823f0f2220ec1368ceb0c36195c2ae8b3701ae33fa0e1c2ed022b2f9c08a8cfd156e09b46758b37142e33fc42a87910e3a401c0e18cb2822b2adc08a8b3684db2cdc1368ab704e633f408ac23f19fe04545f3427384e60dfc67b42ed84e6546467b427399fe181c59b426d93922cda11fc6e3166d082e23490a8838715e40e141f3913233da08cc11917cd055605c81a281af285c42a8115156e0aac06b41158f221dcc3ca82d5142e0734171811502aa308c15581a3022633aca31863704da314a0aac78d039a0b8c08881178556182208ac16102c6314c67882dd120e56343778c2281af21543c8877301ae04540cd816102c609ec6298cf104720b74ac6411581ae21543ca872905aa285c0e682e30346045c08a811b19d607cc0c5935d01e2055467b41f3826225f44c080a101361b84a05871501f2063c255837908ae33da08bc10f022e2adc06bc0d71845070e50b80b3016a0ba44c08c8719fe07340e181f30d8a314c17b841905da1e543c68c23156e1c2c3be8b370eda058497492ef047208ec0d1820b0142045c08d8273281633ac7bd85a50f0907ce0e18a17039a33fc36282f70f2a1c2c31d80b3016a2fd416e8c23166e0b5483c8fa3083e56b42918ab70e7608fc36e8fff03e6159a20fd0791f4656b439d86dd1a4613aa176c1cd19fe1b1417b878d05c61064611811105da182220cc66f05a2073436282f70f1a18b439682ed82c22cda0e1ca17016602d40e68119166e33fc16a81c3255a243c3c6862d17ea314c33781610e59070e50b80b3016a04641768c230386314c103823fa55a1e3490f80b3184607c49f182310f0a0824675867d02361ebc6784119966e33f4a1b8293051e2adc06bc121142e02cc67f80d71c7e0db411c841881af33fc956878d243e1e54385872905aa02d456b81cd05c625f44c081f103fa08c411b82090d3a172c20f82dd18a61db40b0806b04161cb40d1863701ae33ac08c92ef01424cac37088150ede08fc9f284ef0b621a4a20fccff255a1e54394946900022634629876d00d608e444e825f0032278c055822a88331db462942cf88320aac1674419966e0bb45f342cf921e2adc1498cfd17ce18b45fa8b3718a605841678cff04db0734337837b0e5a1e320e1d2ad0f1a070c171876d02c209b430442ed97ea499c629823913990a8e2538c5f08ea39020efcfdd22ca453c46d915c82f707640ef8f9e828f2db497c8b7c81b32a143b68a7881473edc85f8b4b29da538a041c53306ca5482015c6cf00560a3405187932a5a044c0e682e3016a1a641518082814702d436787090ec6209c69187e71b3e4e0444d85a905d9020e015862101461f4c3838082814700ac367871d0faa020c384870b0f2620ac0a3952c81070b8c0e680b5022618843048083243e367c3df81dd051a348c97787e70146050c034817b26921d343a487550426492427b92910dca3bc406c841e82f7188c2a48422828f0b8c0e680b5022600ac31086090106487c6cf828d0d9e4e0420c889b0b523f142a087570ea61e1c3a386dd05b245d42b5817b0886051a310c6cf0e061e3441192ef2a5a4e0420c80a520b64e72015c0b50d9e171c0e6869729564d34178929700561e443c685a900e21dcc90f8d9f0a820bb42b5933910161c7c310489d98e228246678b290166227466948dd8f2a1c2c3f380b290c3237c757435f9d0243741af90d8813b3bac04e90668513511c45892b5051211a423681a710c122c6352862d11b922a60e48ffb1a6d229e93a938522c519ae1498c7e8adf28644d6829313e90aae05a80b280970aac7a5804b01650aae1558c8912362534a1b8c2725da1fec41380b3016a171c04f864f23390aae4a692c9184d012ea1b891b016a25340e082ab01921c2c41587090f26171c4a68c2700964ab48ce8e2b0aca3222155c5c7123602d417481c10142026c613889d00961b0449c8c89126e2ffc71585650c3a30ac2b782ab0fa2208c0b0815f0cd6487c20e489d85aa0372155c5c7123602d41748c8917fe30aca95882b04de068a025c2ab00961a9c943404b85561184025855d0515012e15594370166171c48d8f432b2e03fc000926b114e047c07e921d08c2070444e804b18360ce494388a3039e1af41df85e50d724bac411404b83820294025489d8166246c04c80ab0096306a449c08916c5221616e88b08733006c1cc81ce90d731ac16a8b2290cf171436693429093141c8a0480f8a1e093410d47f1896a13823f6c09307a909566ba8254856733d415947e39cc2099a3ecc54f2aa115362a695508f77116c20747b99fbe3b647c88fdb1fc250648cf85688b9b17343248ec502763dd22e6cf7102763b22253d2ad0fc64a9a20ec857264e08d21ffc0b70c120ffc2e293eb0bca) (ReplayFast.packedGroup 6 0x420ca758d8726de41fc0e390ff026e1ce41b386d9232a43b40858549272a4bfc711827123e202ec3b2807d0f5102e60548221205d02a605c91050152089c85f40a98172441405482291e2102a67e091070a5a02e48418db9007601fcab887390e821cfc39d91ad0dfe20843bc86dd028a3c54924820f09e213d42c38589026a440c4af860b0ace1b0434787db0bc620ac41187bd243e0ef40548d7d05aa215c1388296826b3f0488395710e7246b40a2924921ea3c542be87410dfe00ec05c9105004e218c09a4145828a0a7c55f414585424134152829f1f82441cab8873f0ef2208439c91ad00fe14b405c910521060b346dc81451a32095413481810b22009c4af829702aa171c2e0821083033f048839571053e051416682a1209a02e48828d1904aa09a4152873f0ef2208439c91ad0a5a420c6dc90f51086171c0bc829702ab05e417782d10fb617ac3054145817244141528fc1220e55c439f88210e821bfc39c91ad00fe00ec8418db9074e02a46d782d322020f1487a88430b8e05e43064135874e36bc88040b99d1e055478881351f8202e401a852903d61ce48d6924921ea16140a281551e223f0401a852903d61cf440c910724620e9c2b041559f8200d405c85290805051605c85851f8214a47af803f210605140f58739235a084c006939281e709a44fd91fa81730a7c05c8f1102aa03cc0c090fd275e47da0c0cfc1220e3d7c221908281e7441c7e0908302aa0a7c2c2852903b236e4071818126824ecc12d825d205a17a485f82a50d1a1d745ae87390e7a206407985ae8303055405c8f11008a16148cc91071f821d7439e88190e7e1de441082690a52097485f868d24620e9c0229083220e08bc0c090fe845f192ca79829b21fa04c464941fb8c96050c14d4181808a0f9ca7e415581723c4482682a1026b089485f40f38b8605e205cd107026a413405c8f5f1f8200ec04c829f0b0a14a42d08db9210607ac91787390e7e1cf48da88210ef220642b4910102aa42fc152868d0b5e171c0bc93a901e643f20bcc6410c8a19243e8415581c6097412c93410bf6055495a810482ab09a4102908312be0a6c0988770826b01fc7e0803b0b0a14a40ec85f103d61ce43a18769210604d481690fd0e6a227c2e8955f0a720134749900a826b3f049cf80b9007614a40f5873d103215a488081350e821bfc15380990b42420c0aa818f038206045d04155807614a40f5873d103215a43a086ff0e7248bc2f8939f013216142d087230e4e1ca490f8827109e05540bc85b103030e9c20f41798b8e532c8ce8d7d03f6215a0aac52903d61cfc410899f0c16192408d41359f8200ec29481eb0e7a20642b4910108461d02079cf5925aa43d49078b8281733f042948585007601fc917843d02f206042008209083242fc414873d103215a4880829f017203cc09a904d01a6395209ac95f040a1ed2079cfc110521cfc41080990a52168407992a30c16483c2f88f59209903ce7e088290e7e1de4078829f05be23a414f904d0eda4ecc1348299210502e67e0922f041201fc20c843d030205e4414873f10421d0401d81d91b7203cc09a80b9270e228430684f926ca1b940aa878281733f042948585007648bc414873f104236e405c899f0c22171c36385ed0bd625043e840b99f8248bc09a843d01e606040bc88290e821bfc39c8769007636e43438681045e02d405c8ba1265616ac4474135826a420a117c6e903461dcc3c1936727ca0b9c1178d0288033f04414873f10421ce43e487430e8207646dc902d21fa17bc42580d508021c6c39a86e529e619b435f86190b9e043c05c87dc88870514425443d9f8220a439e88190ad2440401d87410e2e473487e84238dfe4e841d380990b42107e64c920e883302642d082cd04550ffe27084e30d4a52221c1c26304fe27ea1b5d4d7130a14c4835908086ab1fac10343098a6a036cabd42ed88e60e0a167cfdd1fc23f5c7d58c251e9d077e0ef8f6c8557148c37b84f30c1d09060e980e50df24484830914b04824072151c40f04c109ce5f78b8911d509b62238ed481b30364551425184a2022ca6b423f89c2138c35294b681db03b41ec889c84770d5484841839dea060c83941f383ae3e9a0e1d09d1dea42bc2838faa83173e8c6e4906e816f02dc2e2921b255501060208f4c82ef22dc07e8176828b3a3c09d8f5e8237171c36385e4803f3a3c7e0900b209a00d4135801f0215046602b91a68223006c02e8e6102ee22da002c1d308ae0012035cbe500d62cd408c8c51190a035cae2878d0efa33ec9b3823904c101ae59a811918a2321406b8a152b8a1e343be8cfb26ce08e43ca8729039a01ac24c943d12a501ae6428a150232314459a80d72b8a33ec3ca872900d62274088811b11763f54190928e8223044406b8c850232314459a8cfb023757144cc878c8223321450a811918a22cd406b95c519f6089c3ca8729039a03c44a98d4f094a2cd450a8c8501ae046462895c50f2a1ca40b08b03039a03c40c580a10f1a1df467d92e900fe0264035889d266a4d9c11c87c50f221c744bb89790002044455a926713c63084026823b0dbe1edc9e292910612338a088c0f1166a05840988e610222201c6b74111826207341718c21174e044430480c3028904665f28cfb142a321406b8b35255a1e4c413878f1066))) (q (q (ReplayFast.packedGroup 6 0x38d40e3865d0406013410e80f7191a11e47de85d681ef071c1df80e101ee027604e8f9081ef3d0475889951d3103862eb84290a0e0d5c8a040dfaaf613fc0248f451cc20414a4890cd0405008e00f8309004502760bd8fab12de3f2c7ee8fd30c920bf429f851f0b164cb2011c01f02aa08bc07b82050046089412e817b06c60d2c0fb81f1059a012410e82dd192639840819491019e037c07081c306ee02746468241074e0c4c0dc82a1054e0a9429c8202854f25bc7e58fdd1c9a1ee47ef80552a361a2c3d542a5831a07a439e8819054a3ac473988611d66221c71442a5831a0a9455c9163215e245c37b42a5a08639d481342a19d6a44a47f08f33208e0bf402a80351f1906e6134895d0afa0a847f09167037241a2150c2a11d663f7c548906685433bec34585b5102a207c3b4874327ca1d747cf424180921e9c27f850107462cac101409d809252441b1834b03e203c424c83bf0646130428d850108be114c1d083dd048202742de90af1ce642c48569091204e16142f8873284832a945948c7d18e212a417941c3809252447308c9306c607840e18241062624f415084bb1a36080a150c4b51e7a370c28488bb086e11aa120c1e10f4e12fc27f89830405070e1eb8c8d132e044615982b081ef089400f8155045e04442308465004608141b1824101ee070c1b1846104820c4c0a7846503c201241918c8d1a9e0e441c9838b0daa23fc4f1848d0f8d0a664248fdc838f3ad48948fe120be459207bc01f02aa08141178363004611841208313022203f42328131069607dc0f881e1059a012435286b10ab20cb459680f703870f5c02581c281ef09041bb8323191a24346a78c2f038e013414c80f715b2546c59740f787f60a8464b8ce71a1a288496e80f68543237c0258a591f550a6650594dd09b61fd43df8c8109562c32088c02301fa118412e820506c60784024821d05ba0904189895b127a0e541c8811113c50906260810996623232011c20506c601248cc82410212008c07082250532300c356856285330124082814f02620a6402491e72332080c2ac8ad4853339cc85690911dea00c41e686ed0f3a2492120c465020908be00f815503ee08148ab8ead0696456c5638fd920fe1cfc41082aa841f084c56341f783ee10e41028ac683ef083c0fb834b045e10e40f080491472040c0728b0b086108be0fb834b041e084c098843900924e4428d8f45210e24144ba81e90e7e1de414d82690095084e29985510af50846299857a841f10e4102866283ef089c21c81f7041e084451c8d5100920414a488e611472084c189821d2b3e10e43e6810301c20414a488c931e8a07c40f082cd01e24f8c45f83ff0d5a126416585bd21623ef47d5421380923d1493c821d03c208949f188bf1ac224f2108c1e10872012410984310205083e0fb843900923d141078533042216941b98cb48423089c0fb820f0a6613fc21c81e104220dcc13a8e9121464f82108c50324a213fc0248f4500ca0d1c189822527c609a444b8a1108fa2c9c052809d1db23cc44208f28841f2fa40248f452af6083c117925128d24f8c108422faaf610e46a8821380923d142d2420faaf610e410795e923920cec19e8202841f49e4abd80fd009208442ad820e842310e46a8420f83c201949348d4517f507de21c86b30cc5071e33a8882837321048a941818d021f420aac01f040e14cc190815504ba00b40c0901d21523ab48ad90611fb241fc1358739232a5334210912083030c840c087d7037239cc72e8e691d323934714826b007653346f487fe837306e48cd81c71f563e0c7cf8975000d071e29681eb0e821bd40e390011a22404a0e3c52d03d61cfc3bc88210e821bd40e381431a22350482941c78a5a4e0c82541b98c964004739823b21223eac8cd87ff0a5a1ce470186d9284d060629990b11d6a4084834919b04d6060431d8083225206e46884181828635043bd86f52af60d2c41a4155820a331c19080490d6654f47a281090106341caf084cb0482400485490a71ce6412c20b9090828b284c53241378546331a09aceb3149a3a0208dd2f7096d042e38686028153203c7288258803f046c1d380a9205e087c05c920f1792103487e91051f823c4493a873f1042042c00f8895220e257c9d4411b8216420c054902f043e3c4405c9105003e440c7e08887220d02ee88280bb217d042e054902f043a42fc05c910501771a34883407d857e0aec130401fa20e3f0400f863b015240bc10e8221043e42fc8828f1115661a3481984f50bde4a8c87e83a7241e10345e4401f80fa15448058e8f0a9e43b42858fc1006a02e48829107015240bc10e821f1bb242fc39c873f0d1a46544108787299a09a4841811b003e0a3c16b825480fb3f048838e8f01724414054902f043a42fc91a873f0f0e208439c91950d1a087c01a855d1b7201f410285772106402c08d80bb133e3cdc278920f269217d414782d68177192c8ca852d0216171c05d817906c217b42c081b68237441c88290bf0d1a3f042968be920664ea413084f521fa36ec96a920f09022f2205dc053006a14b405d936f206631ac2798dfe8217014c01a852d1802388c0fb84f30a86182c325829106c21aaa05dc5c70236208c90f823324761b9a03ecfc11d1e00d405c9105220e02a40ec8db90af608141a5900b00a6) (ReplayFast.packedGroup 6 0x47a412793dd010e4f440028b7b069103de96b813481234b5c048815501ee0d94865868d225103de07b90dc82ab458c1b2912681234b5c024809122b2458c29993cf2b2a0c8c75983a72286459c798803121be42bc0a18d110c961bcc37887790dfa0a7416a93c281234b5c048813481ef1a348b24091864a01241b985332b2a0c8c07b809121a21a348a240f79e0a1a3479940918092015404840dfa1b21a348ad40918696037c346852501223eda06fcfe10a5202460488f40813b007c005808101be03dc346836306d24b5c024813522ca44a428e81552b2a0c8c7999145013a3f820c7c5830a7e0bf428e873700aa0bf48da86d709f617dcaae4155803e002c04080df01ee1a341b4916506c644a496b813506263f8437d85ab113903de1b1836906964374865853f21ba42945b940dfa5ae437c1b192d7224e0bf4759836922c638141a580df074e00cc7ef916714aa07640f48e2f28a61bec34186890c0a18f439c85c30fb5037e96b80df22860efc44e40dfa5ae0da48b180df0a463f7a06fc36325ae449c759836922c6012407b803301bd03de1b192d7224e3acc1b4916300920f2c06fcf311fbe027602a905f01230bfc09895688103002c00f804900460c84abd951d2a6e13fc28d85010a060e9c0aa808100ba0f2c1df809122ce3cc47ef914303d2405439c82d3235a1da49249045031e0274833958d27b206e204ec32100924664857891701ed024602e83a70d1a3f8479991450cbe1d7401d850705a61ce439e905d09be12d48da904724ae0e1c8a983dd1c2641a4a6f95110262126c0e34081803e002c0aa8023009254741d3957b0a06146ca9b832101220f2c1df809d01be065c76c8fdd1fa6160c0409231102a206c8da8821071211cc92b8fd722ee4ea20cbc01f0016008c02480912a6e54741e580df074e0efc04e957b0a360c843ae873d103216d427a858316ba4504324909c81bf0124a9b951d07960e9c1df809d2af6140c28d83211fbe458c0f487390db23acc06f819524a2449c20a939681bf0c84857891701bd063e8c3821b15c6057645b94908123055401180492a3a0e9cabd851b2a6e05741eb818f0122459c8af8fdf2ae2062439f887f0f0e01fc16c909520890246011815d02aa54741d3957b0a360c840cb80911fc23f6c7ee8e1503820a7c16c87870f12206c41b85b509ea45dc30541c1809254dc0ae90492a390246a8e80492a6e55ec28d818f07ae0e9c93a92a30e7e16143c3809122c2411c0c4909505b1024693a873f0f0e20843a087ef0e721b64a8e83a71e6e4a8c2c0857f0b0a13d4278957b0a060c845ae81c10122221c2b286c9140d07061d38321087201240ca925124ae1054239848b266a376c02681c122ba448c2b283308383062416c82db09620b940bc92f8831f0e9c1908f331db23cc43ae873d103216d427a87c116b905760ae818e8373495c8a8418f80460c84024953722c6457ca8e91b122ce0554abd85030a3607a439c873f0db22084abe9151032a49448938415272e3aca0aec0232a3a0f0c1d3957b0a06146c0ae8fe107863f4c7ed91bf102a206c36c8821031e53cc7eb418f86423f740ca92511f9610549cb8e4c82bb1d7439e881919da16d42c1821f2079055601180492a3a0e9cabd851b2a6e0c8474090e121ba3edc86f93850e7a20640aa815d21b6063c78283c3237e43420c7d0dd21be221c839415d874e0f2c1df8f051cee43420aac0231f6e0124740832121ba4e1439e88190e821bfc39c91b5006a54dc86f90e11b6254741d3957b0a06146c078868b21b60f2c1df84271e0a434425a85db1c3a0204aae91dd24ae070486b847b0bde063c4ce87230a7a128207bd0af1e62450c7ef901500760b54a7e813100dd008e01190b281bf2d742f78f2916ba00ec27a85ef1b76454204ed1671e66451473b8fe0812345948ae957d229d01763488a568047184c02e866300460d7c65a402380ba184c331840900920c741d3953700464f8caf18c5480470fe465a400b803e0554011800a80bb18ec107400b83ee002c8ad90a9009254dc30991a7063a45648ab8ac70cc63f6427f83a717d2097483085f100ba3cac93a88870e761a2c36e9155077e3ab489e856d102e44841ee942a80bb3f648ac83cb22aa1a2c5ae400b844a55ec281851b09fe0124a9b951d0642037c098814d1e8a024402e9087040609a48eb82872b32494435888b1077e0fb415e800a8123012406f8f45029a053c098957b0a06140428d95370642078445b864301ee09a48eb82872b3207f471a92510d6222e44bd80910017002c65a89050652175a005c1c70f82070c018800b120a175c48494452a062104832400b813a3d0400580551b9e414a07bd3e300920c84a8e957b09fe146c28180df1e8a053c26580f70262071c0ae8203009a06e40e18f4106363eaa0e1ceb10c9239ca0dcc04b1209057602483212a3a55ec27f851b0a06037c7a2814f099603dc166815d140a330c63580dd16fd0576190804901be3d1409881c72a3a55ec27f851b0a0622dc0a784cb01ee057432181f7059a03c448285d7085207a401d873f00de2084a6e81b908ae287c5a285d3121a31720dcd57b0a06140428d84ff009254dca8e832103c2119c92886391d564ea433983bf09ba12d41f782dd247a23fa07bc1312a6e18ec22e8b5f2a32)) (q (ReplayFast.packedGroup 6 0x20843a240859e5e3ccc1438f1103da0214767853f054e0202006cf331e220034797828703da3b3c0ca8f1d0a7e02167998f2f050e1f04409400d9e223ccc19083692a7a3b3c008882927161ce439f8f1d0db22084042840f082a03cc1098ee5001a47e2079cf1106420da47998ecf10521ce4a9e80150e7e208404286011c521de431d8ef5027603cc14d40859c520da4a9e801127163c7402a82fd0ed2004c2e4832122f63b3c29681d91dd6042c06985f1283a3cc436b91a3053e3cb42908f210b0602140db8ee91dca084ca52865b0bf21272006c34b01023b3c7998f11050e3cbca9e801510521ce43e491790e821c5c296873f10421d14794800d081e46dc775850b270618ec108400d869602047678f331e220a1c797953d002a20a439c87c922f21d0438b852d0e7e20843a28f29236a1da421c841504463cc40068eeb01a636a42f8941d282615149c19393037e468cae08687080e1c92006c34b01023b3c41487390f923c448bc87410e2e14b439f88210e8a3ca41438f2f27720e9c79885131e0a38a4a9e801127163c7402a8015002614cc3f786f5236a10e496a8473001a3c841df83911e5a51b4345839d066612bc25985510c1a13d42f58baf1dca16b44338072801b11cc3008f31074e0ddc9e2955d07ae3ba400684b509060ad49c9825b294a04c42db819084474ee41d3810b10f20f0496a86011e421c842398259278a099c1118ee8850f0d2c0408ecf10521ce43e491790e821c5c296873f10421d14794855d050e1094214428790521cfc410852d081e3bac69c8d3b270507b68bc855d050e3ccc5248f2b1e220d8c8bc81ed0e7e20843a087170e721f24291855d0e8a0d54794413f827e3bd2153c3631e390a961748b1085430db4493429d800230da14ccd7700950a1e77a8f1d1e5e3b645aa8f3284bf32a474c83531d6100ee6bc81e72b5a00ec78b424f95ae0f7a0e3c04b049d06ae3ec820682f72564085c0db044e097c9cc831f0a0a2ba2017c02f029e042c3098662821700bc0a78966805f00bc2bc802f08ca06ac933828a805f06ac0bd8011002a00bc024804702ae207492e845d0216098c7bf8bcf0262071c45d845d01c218ec07485d70a5a07ac39f88210e36540c5af870d0bd21254819887d0d161972085c17b009203840ab845d103a00440d580010a664e249dc8263050e042ca6a870d1a950a1e21c84e5000201ac5e08945130d042e070817b009206ac0ab93b908ba497440e80470002152c085921907ad042e2a586af2772196429983c10f1621b4085417baa7a06ac070830b0c760a1c8d3953709fe146c281866308ba0a6400e834702f6457485591611fb6448c04090631ed6457c41482fd0a7e17c401f873908361cdc2d190328533198c070830b0c762d7c04080fa850f06ac331828708720384272892100d62f042a394dc850f0c2c040826283571104143881d0e9e03840ab845d081e49740d582990c7603ea14cc0e109ca353a0d5c49326d617fc6d940fb9ed645847ed914d0a5a06aa070c0fb0af2038207dc0e108ca198a070c0e10cc60384299957b02ad038665d849908721174231939901c254f419093b70022005440e83bf1f920a6410295c90b2e15741158c15059a27ec07d429981c214cc2db8463000215c433a84ba81f72d641f140e188ba038414c881d28e20a741f983bf01f50a66abd951d09fe0efca38952281c34e64231845d197618ec1a080e1054a0a62070ccbb06164e64040917b08ba0d04098863b01c23f7c7e5851d225a3932070ccbb061602048bd852308ba0d04098863b01c23c748968e2881c3118c65d830b010245ec291845d06824e64098863b054a038415042a5877e148418c8eaa8543449c8968eb281c345ec070850728a6446a14ccf2f0532458a14ec3f12a460d0c40e428786160202127c27508ce42a2120cf6f22a2236c8af420f86164ffc6c794e31fba3eac7e5864906f907de00f8fdf1f6e3f8478491af0cd1078600f94d70dd5060e0c18f5a838700f438041c185be14347ae41b98a4e211471041a1a9a217820cbc5710cc505562428410826b2a646068c6281ef18b49b440df947242a204ec93f040d02460a6814f0f5a018445c4087a9fa041202ec0db1d023edc01a805d21ba437c1a593850e761b740438091214a35a2048ce81006a13cc2af903321c1021e28e91bd133d01768398e8106ca432c02a832121b20d2c8708d871f6d001600280810016036c004c00900ba264c870400980ba437a002c0810016007c04e800925ae3f7c8ac90df012215740438f31000a0dca043d2d722ce148c8ef873b0dba00ec702834b0d121a0c3238d69167a13aa004c01f0016020404e80df0122157407b8373000a4b5c24c834b010e04c40048db111963c147db90e1006249d4a4d86810d0e35a43a0873b018a14ec29e87df0dba131427587f5246e1142004c55d0a3a1a347f08f33006a229c7a087410e76002437f86dd0d1a14742ae8ac7216213ac03785ab0341021e96b80910aba03dc1b9800501be14741a58135010e0efc29081550d1a3f8479988a70e761b743318ac7216213ac2d5918082ab232c7828fb721c2435c2f7859c826b012464994df026a1a341698fe122a62e54834413591963edc7de90e0810f197c3468f0521a2176c7db40058796565427f84c1194e) (q (ReplayFast.packedGroup 6 0x42a007c40901b615742d080d717762d4c4e98aa1001d039e204802901b608142a68285044e2fa43ec9551045208840d281a703a60b0caaa8a510a1a42a47ff8e9d1f463bbc812948504462eec0fc80dd01ad037e15d8158805300a41028408805300a406f82570bf6140c285825323f6039c0a280ef0cc615741138221123a036c0d7843304160b1c41f420b8052037c12b850b0a0605141108253044e039c06d91fb0bf624740d78433041503be01480df04ae142c06d80ee828b00a406f82570bf6142c06d936901df554410340e78052037c12b82530a06142c9228221044e247206fc0e301ce00a407780db02ae007410189630aa2198c06f40ef81b60054a9b80e701b6007401491fb040e03bc0a28a75179d051601480e302ae07b2077c7d928924e22014c0db04b2051416c81f101de00a46d282270452097c3ba83c915422b944d988d9014a02d4a958af084b3051416c80ef005234641138221064a038c12c8e43179e20e492b8b0a864b14d48fe42d9828a00a410340ef81de0512139c1ff003103be0148da501de12d496a91c92146037a077c273005236948be80df0aae03bc49591c925c6093420842738052369427093d1096a4b548e480de805303dcaa88ad70fb200a406fd05501bd051611480b90442089c2dc85bb05b210242ae820510f6511c95a81af034e35fc1928fd50592072c042827317220ec40a28a5d176a2e5a1d8d0a91fb2456c756901d22424364448852d158615246ff8a52864b16845c78abd14c50c1e6a782eb96023eea0c4c5a1016601ac72580d681730bac06d82290442089c84f80b90562021426080a303120edc3e14189965225a40c48a6a8563346468a802702fe0ac42c785b685d7427c1148227077a198c29893b1064a0c1c26083b105d50c961de86630a624ec406d8205044e427c1108d191a2a08a4867826107ba0c9412a837328fe0f3492283af076235921eec0171662130485543cda8fe415a1dec229213e036c11382211a2a05fc56385a1040e0d640f883bd01ad0f264898f4712510ef650286d11ac62dfa1d7c085151e43645c59154874738547ed43a185ca12ea000c001114a11ba1c9c3210102372475c4387a9ba27d2063c1cb2a9e51643cc80c715110df64ea8be5178202cc44c87fb29ba4be438487e70276289a056c31501590dce86a867b05590db65c2822521c106d60da8f6c86670ccc7ee41b5836a3d6a199c6311f5505de17480b50991024e45b814f029a0f541ed8093091205da0aed3e7066622da021c4811ba2143c9f394150f3e0572020c7f3008601021b0c42b06b1093e01f82e08003000412740a9800202a21afc0011b810d5e0008b6681230004048435580020f921a9c00117f105c60008170869300045ba434380022daa1a0c001093d0cf60008b68867700045b843398002352a199c0011f1d0cc600086da865b00044f14329800210ba192c00112a10c7e0008946863b000419c431b8002397a18cc0010b250c26000899685ff000459642fd80023c3a179c0011e7902f600080bc85df00041d742e780023cea172c0011ef10b7e0008d2685b700044a442d98002240216bc0011101006600080188597000447042bf800219d215ec00111ad0aee00086b8856b000445f42b3800222d2158c001115904960008124855b000428c42aba4424ab2153c045010d0a465188ab10eda29f2105c19104150a1e672866b155d097e8678be884b734a4115405d86160172111c9ab088a280a0ccc22301b616846b1952913e226ac0cc8777188e277caf189e705a2281a111c0db0d9e1b0463640e9a7fe2334006909e813f168404f83fb01d2331463440e996f24a145be9515257a319a04fc9b915a22c84763809f163d00361d393ff27ee175c43e83c9001a03a40c48a6110fd084ea48821a83db2ea45e040d981b228ba0dfd3d5246106de3458b3a832b0ee444e41919ab210ec6cc413f84be52ba069c86910290176002805c810b3bd4069800d1db214bc1858ab303d61cec36e873f0ef2021479787c1271e0a6c78e82691369034e714800d1db214bc1858ab31e6607ac39f877910421d043d180850322505c78e8f2b06ce034c14d813f0cce3b941358af71dd5034e0068ed90a5e0c2c5598f3303d61d043d194171e5602140c88f1d06ce065439c91950c760a3c3ec80d3001a505c79580851db2064478e830b1296474c79483a7242e102c5e441959db20034297830b156607ac39f8779010a0a54134806f0c76012a0c8c351055903ce29583511022365a042c0851dea3ccc3258f2b0f82003476c852f06162acc0f58739232a0a4431d8e290276034e76780d31e6600349a494cd0a723c741b395511b5a3cc49c68f290c2e37242d580d6810b02147148ed9001a14bc7958f3320fe1cfc41080f31dd604fc57b8f1d06a24c5a09fcf330e363ca2079cf3320fe1cfc410800d0a5e4e0a069c2051dc9021677a81431c5100360068f2b010a3b3c09f80851d9e00347958f331db220a43e78f290e821c5c92080d31dd61804067873f0ef23bd4325829b04d227ec12b40859e66002c7828ef5001a3cac32580051e22020406d8f310a4a0d2c0248ed903d22d7439e84f509e620649188813074e29b4797400d9db23ccc788852d001a3ca4042832106d23b3c8bd88290e721d0439f87c90e2e) (ReplayFast.packedGroup 6 0xb344b88c4883430f1c1d040c1a11a3ecc4a19316811f023c060415d862a0c4c1df8356807b00f44c54159876639ea08fc3b90109042e013921d03a6546408581592146001c08f951d027a38ac5508bcd29ae0894839410b804e54741f3815d021619320aec4dd004e479c1f3951d243a0204042815d097e121c085875b179e0654a1f415d87ce0204013810b242e2f5a013d21d03a603fc07e825908c6053401384dd04b6097c0ae85090a02143c47d8639050a2efc0d088b70736410406042858a12165417f83971c6a0a8212fc25b04b20f9c231951d113a42046bd8081010a23046ca835d0c922b3c591425b81fa0964231802707ce547413280ff2b360574907889c804f096423182852b36009c12c828504be0f9c23181d304b6118c025425b829a0a24acd95e304b50a2612e82051c7d0a16142825908c6097c144951d1c56578c0eb889d196e2c742568fea85130964231825f050a487412e8e2b11624b12142d51d27fe4874555425f84b20f9ca8e8985113909660e980ff11a654640fc90a32a3a487409e8e2b113a09441328d151f85095e008801b11a5094e35f866d094a1a544268847107613142ec8652849b15c43148664844700c40348d6682bf30b41c080b502c2057c20e420f87960212004c2250011082e2df823683f3004400d8e6103a6234a0f9c35b182d00a632d802883db0b741b941d1852622a20bdc6a302f5051e2ff81468247140409141ad8b6e16ca0d5c499197d06862c8839e8323201425b418990ca217a0bdc6af0d75051e2cc82b8825b214ca2341238a1e0d0a05cca011962145c631409fa8c2007c1ae920a8003048c21c809f01b600040c487d88003000404f853101b60814a238123025a1174113810b04ce55ec2ae843901720e9c2d08a5f0726035c23c84d5153904b6000809f0a6202e409180db0b720bbc102944704420644a78409f81b6027c095c5352af6433c085409f813e08a4085820703e202e42dd85b9024610e400083a70b42231c09586d101ae38ac8418e3b1d0610fc4388d63028d027e103812d02f6048c21c809e82f7000405c85bb0b72042c46393e305de0884a3881912b0504b60858001017204ae1148227040e16ec2dc8221118e4f8c00680208247042c00080b9074e06840d781a70366048c09680db0442089c2dc85bb025627740c88329035a1f642a781e329f64acc1b98306825702e42dd85b9044e088406d8001034204b409583a7040e080c2ad8329027e3ec433c817b03e5068606d800101720684aaa84350c5e00620d0c1a1021602e40d5855b00ca0064a358aac835706ac0d0c0012892198c298820510f608840c8c2270cf205120b9c50b0d51000608580b90b76089c0d0826701b655ec00085b904420e9c25d8d4f02e60b2c33b82ea82e700046a784bb01720e9c0b982750321068606d8227034207064ac82668343036c1038e3504522acc05c83a70307083c00f41739232119a011c3fb038100060c180b9044208a406d82270b7216ec0738e430002081c71a802302e606bc18c81a1091e23440a241a181720b040bd83d282e7125424885fd11a2222a011ce4301720e9c1e093ff03e5000605c85b90b76000415e80db0442089c7218183074e15c40a2946d057e0b5c1e0838b02e6348428a81f2800302e406d80e70442089c72185bb0b7208a41d386d5034205fc6d6947504ce35d456b8001157a008c60941a18172036c07385bb044e060c1d382071c6a119c13a82672af620e423c8d3483233fdc7f34183830602e41e282272b15060e05c83c50306036c11385bb01ce16e43a58191028a18ac2078497248a10e40c4c1a1031207065058625152d06861fd818883232bec151862b092d060e06d822708d206440c190d902d6217c03881d68307036c23481911d59051611382610217036c073c0e7044e042c68e90e08217003c5f486490b422f0406b8d1d20720682073c00f000e10e48588be901ce2f545f989db0d3e2f2a073c00f044e41cc34790ab2732039c5e1400f8216089c11082290c76003c56f80e91541003e007810b0172081c00384390ab638d49f19087003211741fe837d049a0702085c00f0aba001c21c883e801f003c003845508c6042c0a285b90b762ef415e8229044e060c14484d728020f140d98fc8830716846a181ed0305051608580070da600a4103410b8da649b4007820528e2232458d400f81b6347400740e7a9de1f6481a40298cb23672007cbcf01ae27545ee92c31781001e06d840901ce1f64014800f017205ec10283a70a2a007c54594e31f3e3f647f08e4d000e3e0a077ceb70a29039e0cb80e702161024298800f1faa088410280290ed616842878341044e1af416280ef028a275c4e789d9138a27444ed81d105a21dda0a2c00f0b4205145f98bb717de1fdc5784145881215742d085e1105a1e5c0a28b5b169e0dec5a841458a1a16846b185c7081215742f0882311de03745d28bcb176609c43e5410b81ae2a844e98bbb01ba2d4a073c00f003202e2007c4090aba036c1138221001e3f540f180f70da621cc07380d717762d4c4e98df50755039e204853101b6003c9b482bd0b220dfc0f18eb70052102429880db001e4da43148627003214548fe810a801f003c014840901b61f64110822701ce13a435182c501de14341a640ef8046))))) (q (q (q (ReplayFast.packedGroup 6 0xae5e089d505c6073403680d70d9e01543ca878d00561c2c90f83a7014a362c0388beb15d20c0c47c88f70166171c05a92bd25824d343f381a30b46057a038c06d0262041403680a517d227546c5819f02ca04e4099811300e2060c7b4845317c10296038818300aa1e5438589d500da073422f8bbd014a067c065813302723da2052c0a50306015401580710da6117c3f889d501ae0e9c3ca870b0f1a1b3c03681cd05c6045c45788b315da059c30480b51595059e0e6819d02ce05a417882230195045e0c18055005601c4369845f0fe22f8c02a878d13aa07341718163022d02960c1807108be01b409880f71751015606b86cf13aa01b403881830d2e54b46c5828d08be23f4506402b81ae01b44ea802b17d202945948ff500a902963ca870b030227545798bdb014a4bbc5ad405580da362c5f480d70d9e2754038834b030601540db402b8306035c036813100e2061c572802b11b1061e3ca89d500e2060c0c38af317b63ff4485418780e2060c22f86d313aa035c0e68181165216ac15b849909c1060606b89d51d422272036c06d17d2296ca8c818280db035c036863b00e227540c1818714ca2fb40c0846113622f7c8ea844d064d061e0368a5b15d2061c44e92ad0f2a1ec40c1807108c24a1c45186a5096a2f8c62f905117c1061e03889d503063a840c381b795d626c4573418780e227540c183e1051e225c56e406d81ae186c03889d5039a0b8c0c1806d0d2e1e543c6872917d62ba41818a5b1d42118444e8007250e228c3538499096a0adc9098be304a6026425392f309420ddc0789409206e0f52036c63b00e2060c82a8897009501560e682f70f2220ec3ea871d088a044c957954903a24d6c17c805500da157c1978713239901c60c38be90306546452d89d5179e01c406b86cf06062374a9641878606061c06b89d5196e15940e68fbf16b5061e06b86cf13aa08b4a968793104e2f3ca9780b283072f045f28beb25922ba20afc85700a601fc018815e8303225c861402b830226cc0c082cd1782036c0e682f51782117c31d8a6511fa2ec41468c47269a0f8401589b117bd06065e085c7030202d4a9992bf0b5602945794181934a276c0e485ab0eed00ae2d5802b17d905de0bb87e8826f012c77940fb9402037463140e993ee26bc1498a1c81cf26447d540e58e56131a066ca51134e033406980e510ba171c36080e701322a6c104923b243e208c2f2855d13860c2c002826681cf02d403380c881cb230c53890fa81a738ac52880cd11ce171c4d380b510ba28a40738235041219f4072809901a6058c5378c911a120b5495f40e78b8e02d43b2921f0e16208c6918c2b2062037454940e594a20b7406fc00f0455034e2e380b505d21cc406487030e16487c4158d9f185609bc6148c07115630c2051ca1901ae34046448ea116710196185826d131e0ed46538fae809f02ac3f64029a9c6007a007c0db00520884114812b001e034c02780a31faa0192069c00f000e089c13380010216074c07f83c501bd028e0078007044e098413380e302560004027853100ca078ca8b86d301ee076c0d28e710e5d019600087d91b5a15341328515074e12d46648d2e809f003c56386630256003c0038227040e0d640f880d703322dfa014c12b001e001c000822722fa55d427184e1034a069c35286a304c208a411082c9005208fc123827303fe0ebcaa88ce1014500a613382611aea4ecc6d68433158e398409e8cb4801f000411380e704520884014800f01d207045598183074e433c085804f29fa12fc33e801703ae41ca027cdc7003d00a6073800f044e099c190804f00520e9c1c98dc51f4d013e11380e704ce0884114800f009e566c13383210a620ac41d38a8b106238aa027c2b1074e0e4a007c0e7044e003c02780d70002099c040830b1786081c0f88e3508ae11540cc888c801f00043ec854f06fe546400787e3068d013e113804f0616020413380e6809f089c07390e329da081c0328289040611fc58040479a9a07ba019cd9f10ae013a001c30b00660f0c1d38e37000645148b38583008e00147f088031d69011e0018f711c6e459c01983cb22c20f0c8a2836d1fc100267b7915122c63acc61290ae8007000c004804700660f0c185808106260d8c00583210796021c64684611a9e081c184820105ad0026185808100160394a39845b026d000e01983cb000646c47a78fdb044a3edc0c381b6800700cc1e183a7079638dc0c680031bae002407d913f0b0606fc06940fb8d1600fc7b18f27237d00fe345803f073a13d46dd4009831a3dbc8a1916310521ce439f91b51042002406b8e050c1a18442a286c70c7a13d42f690670fb64b542e282ec800700cc1e58e37048200cc1e58e37031a0f0c1d38513000603ec34581810b0623cc6dd41819ec6236c89d40fb83b203ec8a68df7227e3dac0f486c7060217bc2c1803f0e72170c39b8dbb0abe18640c040038796000c069c22521b5000e1e183a71c6e034c7b18f4f1ede3d9c345871908ea000a069c3c3074e38dc15e91b11fa63f5c0699576857b00fc46d871922a103ce00f94e31e9e39347e580f31fc10aee23084630af50ae69b38953047250f2150c0ff11a506461f5819085130d8423b40c5818a4cca142d317003d0496092828284bf04ec75a425b85ca0b6c2878ad284b3) (ReplayFast.packedGroup 6 0x30c40040318b8e02d4af9827927da49dc2d180310fea487c6cf823500a63c543ac8076811b491408a819703d9020e0d2951680e7003c8a8405da56a081434d405786360e4419e4039865a00aa002c30b00720da400280570016055a02bc0390af20814002822506d2036c1a5802b05ba060c131823915de00b43da887700ae192c0734057a0423f8475a86ab22cd00b65498a3d15921db45404005807215e401c836901b614cc2ae802d040a15cc115806d022e01240718005036206a40d98d07011a02f49a881ed00ba01b408b80e30092036c68f85f5288e096c46a86a509d2008c0d58abf16062e348f74005822e08e4036803901b600b411582090ae614cc10283650616157402b8219042a0cc435b950b09a21af402d82e700e649ac086800500ba2bf455f8c5503122e342f2882510461dcc90f827b046a0a3c5bb40738a6600e41b2802d040a15cc06d822b00da045c02b82190662085435b950b0daa134202dc06d022e038c024810280af038c024835318ca23140758d1f03da041a016c02d030201b201cc6130072055c42e806d059a157406b80b315de3efc544403f8056029411c806d05ba036201cc61300560294001820500da0b7411387b5007e3dc48b380391dc63bfc7188f390a52113a01cc2050056184c342806d014a0b743da803f1ee200e472c8fb51f0e3e640418fe480730814001802b0c261a1403680a505ba1ed401f8f7122f614cc8a981e70e821bd439c8119204203541808053265640a409d803900e500fe0158613000645ec10280a500da0b743da805b0a5a07ac39f88210e821c5c39c87c90d0a08e4299855d234e4edc1d380f9007e015c3a2903f0a5a07ac3a086ff0e7246b41278ef9245e4e749d0868726ce1e04413937680af0e9c001917b00ae38f40628f5680af0e9c02b8f55018b14b40f5873d10321d0437f8739235a0b84873939d274215a4062403f81f24edc1d3802b0c26000c8bd8205014a01b416e87b500b614b4342803f1d9a0b84345820f1da100fe1d3852d03d61cfc41087410e2e1ce43e480030e8a00fc1078f3481f3184c03682271ede184c0368227040a00ac001917b014a0b743da805b0a5a07ac39f88210e821c5c39c87c90e8a454202dc61300da089c01586850006081402d8fb31cae3b847c28f531f2e3f8c041c07f06023c3202dc0030a66016c70f81191c9d016e2928613000645ec015868501063b547658ed31db6016c09d81dd0b0a0c042f780d50c7603e410892fd0e21020e309800322f600ac34282051e9e149409e8fd7060203540b181dd00fe3eac06a830100b604ec31d80f901061c44a7f86d682c73e247bb8f9518b64ee41df8f8a827b149434583bb030a18cc8088f9282530cb40ab411b8c7615e410282691f02135c07b80630252000409e89750616063404081e915de1cfc3bc829b215208ec73940638af208147c084d700c63dfa089c02b08e2044c4ee89c2822702a4a48802b0daa03a6a318637023502a6103949100560a8c23680a913ba270c5dc89071e164bdc2fa849681530884104802b0546081c009843901e205dc098846d069612fc0cf80e901ae02a41498e731f560be402891f5269a02ca054c13108d6035c23694c9022602cc59c81630151044e6828b4d1746288c08981c081d3035c0e4829301d234220e4ce731f560be402891f502264d345cd40e982620a4c0748b9d167e0aac91d419f82ee0884104802b0546081c0098c8301ae322c098846b016612fc23680a902c62c3a054c4df03e212642e382330eca1ec405492a482ef00ac15182070026067c54489ad041207c40bb8a4b146e2b0405a82ab0461067e015820701fe066e048826082ef088410481f109322174236846b09be12fc0bb80a986ee02a20bbc177033e066c0e492a5157507263f287e90ec61e5c11894b90be505de2e981c902ee28d45128a3d0c361e8451d41c9935a1a743368a3f149e02d40e44177935a129c41e816302ee293a0e4c163054907060b180b50b8e0a920dbcc2f0ba6134c64a40138cc20e9c65383cf043e011400180870026017c6aa8e43160238ca08dd4a5023502a61ea804906c60c4c1a484a28027007ca718e4d006e07da008c22b0022004c0548202830f035c059951b141e03d467141838616002a0c0c225008a466408b4175809639ca0b4c21b25ee52942db959a813f118c22a845f0da639849c488bb0eb5017e1a5808102ca027c1d38dc928aa3ae402f93891f02060a04fc89d001e05940b4835907ce027a0b4c34b0216003c0b2802b02d208141a5832d04a2012c56b8d771f020d1c28a41698696566c01581670002059400d805f23d222741b584fd2612241c025405f80360d2cacd8dad040a00ac040816502ce00041d38169067e3e046ba81810726053c02f842d02ea0e9425d83d08307012c75341819b9250c20b4c27508ce304a0b3c165069605a490e810b1cf20e9c1028d1d16023a9c76e804a801b0d2c085800d02cd05a603681650696042c1d38e3282cf0d2c01094a908ae2aaa0b2c06d02bf0c2c1a5808082730d2c091c00f03c1034616e802a8187030c304813301a2104a079c0f31515045e130802a820b167c29b82ac814b098c01540718b2a155202ac05508d50026004916680db099c015405587160cd4091958507da1014159833113c1)) (q (ReplayFast.packedGroup 6 0x4542b881e3011a1cbc12a93b30d4a1b4c287924f0002008402285610102130407783a929c501161d381a106be0c1a010c001261208ac00d809505e612ec0764011823e010415380110026003408f80070082011412580df0442085c19880d3215200841b589ca80430e9c010404580820954285850f042605fa010ce7302b607a439e88190e7e2084276908d20de13648474013823e001c02080450026000406d802708c60e9c0b38e2b13dd004e08f8045029a03fc0038041029e04c4006820501c6056c0f487410dea018410f801301120cb4026802102ea00d402f8076804301041aa86af004209241a98255017a3052030c14d01fe01040a780e304561eb45218d1f017a092c03e82170b2e16dc023c33100be040a022c00d000e02cc0208011008a036c11482211b5a0ac46ba83a7019a34f2022c11f00820a9c006811f000e010411580eb008e15cc2bb81ed0089011e0238041001a08ac08f8007002236b46ba807d01a60184a6b8a5e80c3034c6d6843915ee29142a7834500c24dac791905907b226147d08c1f196e31ec55289bb18fa4c4a030c4df09ba06445214047800e0104006822b01d60044238834b0ae615dc57f920f03da0f54a718c49017e41ba008c00f0082047c1538010804329142a983d11b41004600685750ae2047c00380e3008208ac07581ed00c100360158207000e22540f487410dea4f8c0f880b3001a198c41c837101ae38ac2e38e73215200d40198761243e1dcc3c68011026201e46f38697032631aa008ce2b10ba539413e400d800e081c9f1811f0082004400080db04520884010800d004e118c71583a713dd0086000820727c607c405980470232066406b40118872001c10393e3023e225405980410022008410f8013054e04c40a7814d07ce02241d3832d009a0804073846302ea059c7a040e78a6e225408786771c860ab46a7857d07ee06fc4174021840e047c020822b004203fc0484021800e010411580eb023e081c9f180110a6e0084023811901ce07b403e8215040213340f284dd1386201c11e40e781c60186a488d1e808f22eca3886d31cc206b2010c007008208ac075811f040e4f8c00880b303aa1aa4030850b0a7235d403e8215099a079436a885d087200841d38b31002e130463b9088804318ec70d80e729c635a488b908b222a011c346802081cf386c9fd88cf069e3d9457c8047110e008680d8ac48023081c0208021027a538c1d3801107ce2142008c3a7008208ac4b580170122537a003c02b000e047c0208239048e0044af1855d0166040485180f701f2036caa887d901ce34541a68e81074e543406c8143150503e685180f918aa0a9c55f885f016608ac1048bfc81f30a9c11585f501f1040600895e30aba09a405980010046056c0f4873f0ef204040988b010ce20a547df80d68203004415380012bc602cc11585f501f2043c0b58b03089611242bc81d681f3056c0f4873f0ef209a44b68e811b92062c52381fb21910046af18205002203e40988121101a1184013816710f60e9c0eb94e30a363a04701900281f3578c07c80db045214c411082b1003216e42b8883081f30a9c022c22b0bea483c02283d51891011611585f5241e53f4a48816906960f5400b8a82802310e4af18f81040a02cc000815b002204c4ae48467021e0d2c1b38e8112e63d02008cf810d4211aa003c123040e07fc08f80e30166010402290a301f2001c08093db0a6e004207cd0a3040e09fc020824710a2578c851885d0cc6081c0f881330b42036c07394a901f104ce0ff853704560c6492f86c310120d6490780e713965432022c123016600040118045005604c429b8663040e09fc0fe82690082578c18c8129043208ac04c808b00ce22540f4873f0ef252a4465829b20e22a0a022c0010a6e081c0ff811f01c60104022810100224f6a022c1d5000214dc0918663040e0a0413f81fd023e0104af1831902660794022822b294a166c36a84b68247047c0158247040e09fc0fe80b30082048c0b0832d029e118401380890f5a09cc115413da1ba04f474041618082081c01595e3112a07a43a087a301c6032ca4894fd054e091c0b0801702c603545e141639d02437442d906e82c309cc1158809261104f64718d132175048e015820703fa07fc0008537055a15f4091832d029e04ce0448f12824700acaf184390166043c740803521ba000444a81e90e821e8c153822b0bea25b47448def1b763c0485e85071b7d047e020806c82330d2c05980211eca034c06a4067957e3154033885e821f2afc42f80f5160504368698fd080830104064c25d00550106112804080cf02d406486c700cd01061138041003e04346e481f3262d04369058dc88083089c1428041018a2f2444e4041803e0314020815b03d61d043d1810d023e1f82086cdc9241e50fc20587f880534ffc014410788c624d2081ce2b024503e606b89a90eee358c4f840e783ae035662a885f157e40140b540cba8e21b4c464872e818b0e9c061cdc9003d028690f8d9e80d302d42e382e90d820b4c03480cb0e061c1490f877d0f9618244198237021e030a034c2d3016a171c17486c100d202843b28783109e0e1411b80c3a3c20832050c729034604cc4a9409b8956026c169803081371b3405a82e909564bb4018827923221fd40b080a10136) (ReplayFast.packedGroup 6 0x4c10a8c65009a2774098815f1e81009e00e8007000a006c0248015040e002412181fd0502130c01380ab2922428c5808b31098241da013c07b000a198c81d8e73006a079c3a086f5040e07c405982e9045600cc10485f500462774098815f00f201dc05a805104621d9490f81a30f1a384464488cb0c6a0f24267817d076621fa00ac0070012005400e8267004e00140af828b1c55009e0038005001200741338207050209fc0138033a1462772013c049000a081c0fe84c304d240ec0f4873f0ef200cc013808880670124002820703fa130c11587ad000a09a481d81e90e7e1de4013c1d50262017414d401d800e00141038009000608ac00d80490122021a00dc00904cd0056004800704ce01240178086802735d468f850b27c100261138009000e001412e81570cc60b74008c23915de2b1c016400984ba089416e8007000a081c81d81e90e821c5c00893e3001204c400d81d3002a39cc7ad801311da3d0200dc81d1b06142c6d9401584ba0054ae5804a802b09749d98007000a081c9f182cd002a1b54a7886ad0d62179c4964015a4ba04c421c917b000a40ec31d80e1117601bc2498d4f1d0a01aa004c2dd00224ecc0038005040e4f8c10e903b03d21ce40049027215e429c85890ad02de4242009c0051209002600882dd044a001c00282070026006c21c804b04720b3416e801d03aa4ecc0038005207607a439c91b504ba18eca38800909fe142c29c89fb1b66204c00a94650f4e0cdc1df81de8013075410381f104062c6c6b88473010a00240ac8186803b036465b8923153a05246ae401380220b740038005040e004c00dc04b01961b4c00e893e80270d2c16e80112766001c002820727c609740ea8469065606bc09381730705004621c80b305ba08940038005040e0974166823903b207fc008801b0262360c79f81bd004e035c65b8d5d002624bc633809b13e1009e12e8f3f000e001410381ff04fe07f412287bb004e0154022401b8022001c002820704fe0914059825d044a45ec16e821d207607a43a086f503e20b3411c885d008e010400d8e7300c2114c2078033113a3a6c751827f0502244426e84bf028e122447d84b703760fa447f403386c639cc002820703fa0e9c056831300aa3194191849900f6035c8bd8207207607a43a086f50e7207c40ec80330eca1ec48139091213a0024856818f05c100ce2e3803280c3035c65b85c7135200cc3af921f0efe1e3417b8c3326ce2c2200dc2cd04ba0b74122804710ba001c002820703fe09fc0fe824704d240ec0f4873f0ef207c411c8cd706c6114c207801b00aa01f4038829500c204440574071852601c203ec0a319a10156056831307ae31941ca83188037103c42e8007000a081c0ff8247048a09a405982dd207607a439f877903e2097416682390932015425f801b00c20a54038c6b50b99018605985f3052601843c689ad07ea487c05a82ad04160c5c17f401b90ba0b34051801b19b1015624c885d048e091413482e904ba45ec16e8007000a081c81d81e90e7e1de40f882cd04720e9c0568313096a05741df82fd0afa015403082950b9a4f5c6dd85c70ca206d40bc825e80c317cc149878d14560a4202ac85d0036035a020c2cd04ba089416e82450022011c235800708e20d8c49981d5000a081c10e8061021207f41eb805500e20102030c471000e0d8c235893308e638940db86d503aa0014103828103fa091c1228439016609748bd82dd207607a43a086ff0e7246d40f882cd04721304241815502ba0e9c0568055096e02c42be8c65041601ec04287650ebe487c053887f07121ff43e2877f0f1a54b40e2896126ce30f2023c007000a081c0ff81fd087251c446481d5008e018422c840f004e010459890aa80c302e406b4047800e001446494710c7609a421c80b3207607a439f877904720a5c0098459081e001c002820703fe07f40138041008b2cc40574041815a0c741eb808f1111009e26084bb015a0c4c1df82f2802732dc009876d1ab9008606b8a0501ba31aa009c0d7188a03d44f34011800e001410381ff04d210e4059903b03d21cfc3bc81f104ba0b340088d831e7e06f401080d70026171c50c935714290086098863b0536035c03580f50f31004621c80b305ba001c002903b03d21cfc3bc82cd000e001410381f10472004400989f5137a27a43b68a1a802309a4008401b8b8e0a5c36785f30f1a487c6cf8857046606744e090e71b55004e06b80b52a5603746444011919218ec035801129ba0a5a008c0d7018e01aa006c0eb03da347a003c02b0026003408f80070082004492280210036074c90e816703f20a842078045043e08a4055808b004e15cc2bb833b05ca044425f8046808b074c15080ff008a45fc9e840458c56095428585031b5a05fc0b680db07aa0b9425f80ec8037047c003800d002600440108041248a006c10f8679008a0b2419d86ad249e071a022c00102b60084020924504aa36b41a580450ac20c1445e82af008f2c040864045826202ac094804d1e8205d200dc001023e001c0068013002200840209245040a038c115801b04964c8c023401b9c3600040ad81e90e821bd49228131008209549d98d1f0bea142c28185fb1b5a493c00d82e5026e03b41a584b929c60e3c2d381751bce380c804402181fe010492280e30af2))) (q (q (ReplayFast.packedGroup 6 0x541538003002a036c002811700520184198822b011617d490788091139015e087801e8053000c2bc801501b60014025802880a7005403640418006005402085730aee02cc029843908c2015c045810f0011015e00185790095014e00a9245012601aa020c003000a036c014c34b00b2001e5d5804f008e0094036868d000e476c27a81f4802b089410e8003000a036c03d80f1059a15e42ae80d10192026c2bb8205002a0d9c00e81390096475c18d809505060cf428786a5034e06cc1bb82df08d6227427380570932035c2b7828700521b1c05b401581b6000c002857900f60874112809b016608142bb885d01920054025827723ae0c6c19e8041024a005c1c681ce8083475c1cc40159566056c1a58e73008e016401294d700a2011402180990372010417d830d002a17c48728b610ea2070c2c282a90f36014c6168068813701ec09880c9044a000c00280db02b615e41028e3f009602661a580979ce60164a6b8f51008101ee04c800301a2001406d834b00f6026c1b380968137029411c8aef151229fc55d876d14650266001800501b6055c1b382250696025e00e80f280d72c040044003800601ac331800280d7117c015c4390166004e00980d700d603d4806400381b6000c015400f801e00aa006c00d0055019615c802a800f001c0324095a14200aa049c1ed0055024614e802a811f0244015408d910a00aa045d5e3005502263a5802a810b001c2eb4081863e00aa03ecd75005501ee9d7802a80f327ec0154077828200aa03acedd005501cea34802a80e3001ca2a406f800e50c2033c0071d710186123802a80bb090c0154059800e3e9202ac0ff005501460038ed4809f001c7d1404d800e3d3a023c0071f6501160038f888087001c7cd4041800e3dea01dc0071ef900960038fb4803f001c7dc400b800e3932001c003003e009400389dd0076087c0208d9b1386002ca488113015213740744041800e00ec10f89dd1b36270c4c485f507aa0964004403b953602644ee885d0166270c0b8800700ce3eda01bc0071d02050c7dc4003805600dc103801f007605340a780ff01fa000c02180890081010e07e80ff029e05341038a9b0f5a010665e836e800703fc001819b153500ee00f8266806f00ac012c01f000e3edc08b83790516090c62a401f859a007c012843908be02cc009c06b0026035a012c967003f001c1a58225004a060c5598d9b003d00a606b856f19122ce468086c118b2317200fc00706663f7400f830f1b1d009610e822500560b740148025006e001c42e8439040e07c41668333191202cc2f994dd0f1a2e7c0508d0a806f00a40528453081e00d600382cf1c9900b60038faa804b029410381312b2e207492e86d5006651a4140802d015a0ad404b929f004a0e5433f88fe805b001c53984c1166200b41b187c28067001c0258faa805b001c2608b311fe63fbc7d78649005900a6003802b06f20b740148375061608ba016c0071ca63b7c7f787a51f9900a60ab80070ece029411c802c804f001c7ec401d800e366a00ac037076a016434584f50a21002e1ed83a3165100267db800780ba002400381448013002c00280092416002c00280c2801f00141ed84df01fe053407e82bb0126013c28080bd0bb9002e007800b0696005401d87410f460024905941b003d002e103802700150056103801d000e045c0058015061608bc8434015840e001c00a400b8016002490580288013003c0044027800e421a004c007022e089401a800b02b607ac3a087a30086013400480430016009c019803502b607ac39f8779000e081402a40338016010c0038033040e1b0c84340338066009c021800b1d7600d4003815b03d61d0437a87a300820114102814b028641b470b916f225e01d48114045a1e634448874041a11a42a4a0b90b88067009c021800b006a3f1c01981eb0e821bd402091591982449a021c00b009a0e9c0138035000e010c0228047040a045c0ad822503d61ce49078bc929ae1da4205931700a1011e0058043004e4c5c003908d209e445488c85f111e90116005804d004e00d40038045040a045c0ad822503d61ce48ca804729ae56ac0a991271c0a01d48334045803a01341d38661006a002c7e381eb0e761b740268027008a5184ad5856d224d011600580270181010e005804d074e009c01a800700c2081408b815b044a07ac1b587390ed2010c90781531792102c83385d100e5010e01a800b003a009c026806102b607ac39c8769232a001c08b822506d608141d38047008a253c3d983ad076e0d442e8911d1c32010c89540618696001c1039087119d01760038225022d0156846904f201e443c88c826b03f50136005802702b600d40f587410f460132028d04f201e1744884404d803e0c448b34047a11a413c879861f201d01167a48ee71e323bb46a98efd00ea3c7a020d16b1a2244da019c03503ce1cec36e87410dea1ce436c8027216e148c85b909914ce42a2013c007022e08940058027003e06540424027818a002e185801d000e002c08b401d800e029200dd087027d00561b19086802703d41c34009ab56505c60b40078056001c00480db025500260038005040e0054739801d003640ec01393e3001221446ab813102be13fc7548f408013001c0028207004e006c81d80e30092005473980090456) (ReplayFast.packedGroup 5 0x32400d4011802a0014008801a802b001407b802e800f001c0058005040e00040018015009255ec730949108da13fc0408202802b002c00280850016001410387eb0069001e0058005040e003c001837f000d002e037800b0002000c038820508da511c019400b801e002c00a806c801700b4007800b002b027c033400b859a000c007837f181202cc00080d7002a247c06e8a89001604ec02640138c5a022c26b9401294a4bdc097400f80060004009800f1682009a009c001001e004a00fc0050cc5003e0598003003e0004007802b1b8a013c01b8028803f00ac0358662801f0b340158001039602cc001801f0cc6157423c800e803f007c015806b005f081c9f1813e8053035c011c9ab01ba2a1200fc62d00560004001801f0046081404a8aef007d008e0158662803f046c331401580c6019a009c00308e1001e71a8084800300040098007002a02cc025802f00dd0056a8c8000800f00040599519009600040039519000611e401185750ae202cc2ae92450126075c007c0d70b8e3efc8f78c66800f000c0008cb701ae04c40598207000e11e4007800903ae545414f80311cd626e2007c0b300060b34068866308720052003c1d308c6095c08340018026003c02f80030026003c00f82050052000400280b3196e02ec0038e2b288e01d46bb827500ad00a6acd80050262042c65b83a7004238ac56b8075011255440eb851b01763a047a8803a80433714027401f801e004c02a8003040e008400f814f00520004233804123ae04b4047822a8053004c0078021003e05340a782070006042c014807303fa09cc449803880430594038401f801e02cc001801f040e000c02081d703fa024200fd0dd009e007c3278020801f004c0988003044e089406880c900a60014102815b1c7e0194035800f053200b2007c00500ce000c085854f001d01ae002806e80cb38ac04b40538026032406882cd0166000c0328439040e421c0298003002603241039087010a0194001801302160324103814d043a089c02081ff00e64b140fe817b0d6200e40c18537020a0e544ae406981f6035a032c013059a02cc0018ac70042060c1ac401b8036081a009c01300d900a60018040802702cc009802880a7021400a401382ae10e42318012809710e4009402982ae00a40018053040a35dc1138053000a000c112801d1b5a04c403c80cf00963d6c01284bd00b1014e0ab802901a20b340598003040e10e400a80850cce00d200ac0d7002a319c07a89f0808338ac016402983a617540018f3f02a22ab408e8078802b008c06b8cb708f2357494c8e850f2a1e3462287290efa0192001c0530082)) (q (ReplayFast.packedGroup 4 0x5c07b813480230034001800701ae003c65b86c10166171c1748001044a087411380d110ba004407880c902b6005402c90a9007a014402294d7008e0094021807f19e61a042f890b50ea248544a9863f01c9005606b85c719ae03c442e82cd01ae32dc36080f726d2248c30a87cb0e461e34aba92990932254c5844011859a0034001800701ae02cc0008aef004500360598003000e035c2e382e90002003400880150032013c078843901ae32dc360885d03ae21ac599808b14ee195403b861d0d061c3a00cc00d000e000400bc00319ad00560038225044e00745458001002203240068003000e56c47154013800e000c16680690165003600380030022005400d855d0ae208142ba8021022e038c11c800f0da6000c00380d7196e1b0405985c70002021c1539491002e003411585a10032177c03084d1011a208c0eb89230b1a1df43e5803b27de09c4472400d8026003200dc0110002003c3698e61013900560078011013e03c41bf86d30872001c0008003044a089c064801d1cc2524404e8571040a15d432c876b14d2302c1ed84b510de3afc19c80b1195d0046036800b81a2000c0038cb7014a08e46318c430eda2c72003c00b000a003c0598001000e00540088117001200bc02e80d48023000c007800b000e001400080d10022) (q (ReplayFast.packedGroup 2 0x400f801300122b1c4354001801a000402d800d000a003c0008003001655ec0648e6109fe081c10188c92b6100360598003000e035c2e38cb7000200340088017002a013c854802501ae1a3465a8c630c8e4fcc9444017801a003c07b86d3049a045443a801100fa020c0494015801a001c00780010006) (ReplayFast.packedGroup 0 0x6001c65b800d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30303 : (runProg 6 (evenMask 217) (s30303,get4 s30303 0) p30303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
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
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h42 h68 h78 h82 h84 h86 h88 h92 h104 h106 h122 h126
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30303 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R (R (R Z7336 u40 40) u92 92) u104 104),(R u1 Z3 1)⟩,⟨(R u84 Z953 84),(R (R (R Z4861 u42 42) u72 72) u106 106),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z2108 u42 42),(R Z5603 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2958 113),(R (R Z6643 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4018 u72 72),(R Z7644 u92 92),(R u1 Z201 1)⟩,⟨Z1382,Z5000,Z1382,Z1382⟩,⟨Z2326,(R (R Z5731 u96 96) u126 126),Z2326,Z2326⟩,⟨Z3182,(R (R (R Z6832 u40 40) u68 68) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R Z506 u78 78),(R Z4402 u26 26),(R (R Z7750 u40 40) u104 104),(R Z506 u78 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5131 u42 42) u78 78) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2526 113),(R (R (R Z5852 u42 42) u106 106) u126 126),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3380,Z6982,Z3380,Z3380⟩⟩,⟨⟨Z682,(R (R (R Z4663 u42 42) u106 106) u120 120),Z682,Z682⟩,⟨Z1886,(R (R Z5472 u87 87) u126 126),Z1886,Z1886⟩,⟨(R u49 Z2705 49),(R (R Z6323 u40 40) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3594,(R Z7179 u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,(R (R (R Z7382 u40 40) u104 104) u122 122),(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4900 u72 72) u126 126),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2212,(R (R Z5634 u42 42) u106 106),Z2212,Z2212⟩,⟨(R u63 Z3031 63),(R (R Z6719 u68 68) u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z258,(R (R Z4096 u42 42) u106 106),(R Z7664 u92 92),Z258⟩,⟨Z1452,Z5019,Z1452,Z1452⟩,⟨Z2356,(R (R Z5754 u42 42) u106 106),Z2356,Z2356⟩,⟨(R u63 Z3247 63),(R Z6853 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4476,(R (R Z7777 u40 40) u104 104),(R u79 Z544 79)⟩,⟨(R Z1762 u106 106),(R (R Z5154 u78 78) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2544 49),(R Z5998 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3439,(R (R Z7009 u40 40) u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4733 u72 72) u78 78),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1920,(R (R Z5505 u87 87) u126 126),Z1920,Z1920⟩,⟨Z2753,(R Z6462 u92 92),Z2753,Z2753⟩,⟨Z3637,(R Z7223 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R (R Z7469 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R Z1260 u26 26),(R (R Z4952 u26 26) u87 87),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2250,(R (R Z5662 u96 96) u126 126),Z2250,Z2250⟩,⟨Z3075,(R Z6746 u68 68),Z3075,Z3075⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4154 u78 78),Z7692,(R (R Z349 u72 72) u87 87)⟩,⟨Z1492,(R Z5050 u126 126),Z1492,Z1492⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z5785 u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R u63 Z3266 63),(R Z6879 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z582,(R Z4538 u96 96),(R (R Z7800 u40 40) u104 104),Z582⟩,⟨Z1812,(R (R Z5186 u78 78) u126 126),Z1812,Z1812⟩,⟨(R u49 Z2598 49),Z6062,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3495,Z7031,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4766 u72 72) u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1956,(R (R (R (R Z5535 u26 26) u42 42) u96 96) u106 106),Z1956,Z1956⟩,⟨(R u63 Z2808 63),Z6546,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3683,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3894 u72 72),(R (R Z7613 u40 40) u104 104),(R u65 Z128 65)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u122 122),(R (R Z4976 u26 26) u120 120),(R (R (R Z1336 u82 82) u92 92) u122 122),(R (R (R Z1336 u82 82) u92 92) u122 122)⟩,⟨Z2286,(R Z5708 u96 96),Z2286,Z2286⟩,⟨(R (R Z3120 u92 92) u122 122),(R (R Z6778 u68 68) u122 122),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4344 u42 42) u87 87) u106 106),(R (R (R Z7717 u40 40) u104 104) u122 122),(R u65 Z437 65)⟩,⟨Z1553,(R (R (R Z5104 u26 26) u78 78) u96 96),Z1553,Z1553⟩,⟨(R Z2501 u104 104),(R (R Z5818 u42 42) u106 106),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3323,(R Z6915 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z621 15),Z4628,(R (R (R Z7829 u40 40) u104 104) u122 122),(R u15 Z621 15)⟩,⟨(R Z1839 u40 40),(R Z5441 u87 87),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2653,(R Z6182 u82 82),Z2653,Z2653⟩,⟨Z3539,(R (R Z7138 u40 40) u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4831 u42 42) u72 72) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2001 u40 40),(R (R (R Z5566 u26 26) u42 42) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6603 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3733,(R (R (R (R Z7277 u40 40) u82 82) u104 104) u122 122),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3774,Z7353,(R u1 Z8 1)⟩,⟨Z1023,(R (R (R Z4869 u42 42) u72 72) u106 106),Z1023,Z1023⟩,⟨Z2125,(R (R Z5607 u96 96) u126 126),Z2125,Z2125⟩,⟨(R Z2986 u42 42),(R (R Z6647 u40 40) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4030 u72 72),(R Z7648 u92 92),(R u65 Z225 65)⟩,⟨(R Z1392 u92 92),(R (R (R Z5005 u42 42) u96 96) u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2330,(R (R (R Z5736 u42 42) u96 96) u106 106),Z2330,Z2330⟩,⟨Z3190,(R Z6837 u68 68),Z3190,Z3190⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z4418 u26 26) u126 126),Z7757,(R (R Z510 u78 78) u106 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5138 u78 78) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2530 113),(R Z5868 u126 126),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,Z6990,Z3395,Z3395⟩⟩,⟨⟨Z691,Z4676,Z691,Z691⟩,⟨Z1896,(R (R Z5480 u87 87) u126 126),Z1896,Z1896⟩,⟨(R u49 Z2718 49),Z6407,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3604,(R (R Z7190 u82 82) u92 92),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R (R Z7433 u92 92) u122 122),(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4908 u78 78),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2219,Z5645,Z2219,Z2219⟩,⟨(R u127 Z3049 127),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4112 u120 120),(R (R (R Z7668 u40 40) u92 92) u104 104),(R Z272 u22 22)⟩,⟨Z1465,(R Z5026 u120 120),Z1465,Z1465⟩,⟨Z2363,(R Z5758 u120 120),Z2363,Z2363⟩,⟨(R u127 Z3251 127),(R Z6860 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4498,(R (R (R Z7781 u40 40) u104 104) u122 122),(R u79 Z555 79)⟩,⟨Z1773,(R (R (R Z5158 u42 42) u78 78) u106 106),Z1773,Z1773⟩,⟨(R u49 Z2548 49),(R Z6013 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3456,(R (R Z7016 u40 40) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4740 u72 72) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1929,(R (R (R Z5514 u26 26) u42 42) u106 106),Z1929,Z1929⟩,⟨Z2765,(R Z6482 u92 92),Z2765,Z2765⟩,⟨Z3644,(R (R Z7230 u82 82) u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R Z7567 u92 92),(R u65 Z70 65)⟩,⟨Z1267,(R (R (R Z4959 u42 42) u87 87) u106 106),Z1267,Z1267⟩,⟨Z2260,(R (R Z5673 u42 42) u106 106),Z2260,Z2260⟩,⟨Z3086,(R (R Z6754 u68 68) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4170 u78 78),(R Z7696 u122 122),(R (R Z377 u24 24) u40 40)⟩,⟨Z1497,(R Z5056 u126 126),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5796 u42 42) u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3270 63),(R (R Z6883 u68 68) u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z588,(R (R Z4561 u42 42) u106 106),Z7813,Z588⟩,⟨Z1817,(R (R Z5190 u78 78) u120 120),Z1817,Z1817⟩,⟨(R u49 Z2610 49),(R (R Z6075 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3501,(R Z7036 u122 122),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1967,(R (R Z5540 u26 26) u96 96),Z1967,Z1967⟩,⟨(R u63 Z2820 63),Z6562,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3697,(R (R Z7256 u82 82) u122 122),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z146,(R Z3976 u72 72),(R (R (R Z7617 u40 40) u104 104) u122 122),Z146⟩,⟨Z1341,Z4981,Z1341,Z1341⟩,⟨(R Z2290 u106 106),(R (R Z5714 u96 96) u120 120),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3124,(R (R (R Z6811 u40 40) u68 68) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),(R Z4364 u87 87),(R Z7731 u122 122),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R (R Z5108 u26 26) u42 42) u78 78) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2505 u104 104),(R (R Z5839 u42 42) u106 106),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3327,(R (R Z6939 u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z633 15),(R Z4638 u120 120),Z7843,(R u15 Z633 15)⟩,⟨Z1858,(R (R (R Z5447 u42 42) u87 87) u106 106),Z1858,Z1858⟩,⟨(R Z2670 u20 20),(R Z6202 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3553,(R (R Z7153 u40 40) u104 104),Z3553,Z3553⟩⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z4842 u42 42) u72 72) u106 106),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2019,(R (R (R Z5570 u26 26) u42 42) u106 106),Z2019,Z2019⟩,⟨Z2912,(R Z6626 u122 122),Z2912,Z2912⟩,⟨Z3741,(R Z7284 u82 82),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R Z7361 u122 122),(R u65 Z19 65)⟩,⟨(R Z1046 u22 22),(R (R (R Z4883 u42 42) u72 72) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2134 u106 106),Z5612,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R (R Z6652 u40 40) u104 104) u122 122),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4040 u72 72) u120 120),(R (R (R Z7653 u40 40) u92 92) u104 104),(R u65 Z237 65)⟩,⟨Z1404,(R (R Z5009 u96 96) u120 120),Z1404,Z1404⟩,⟨Z2343,(R Z5745 u96 96),Z2343,Z2343⟩,⟨Z3197,(R Z6842 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z518 15),Z4434,Z7763,(R u15 Z518 15)⟩,⟨(R Z1737 u42 42),(R (R Z5144 u78 78) u96 96),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2535 113),(R (R Z5927 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,(R (R Z6994 u40 40) u104 104),Z3412,Z3412⟩⟩,⟨⟨Z695,(R Z4706 u126 126),Z695,Z695⟩,⟨Z1905,(R (R (R Z5489 u42 42) u87 87) u106 106),Z1905,Z1905⟩,⟨(R u113 Z2732 113),(R (R Z6422 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3616,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3843,Z7450,(R u1 Z36 1)⟩,⟨(R Z1150 u24 24),(R Z4913 u78 78),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2237,(R Z5652 u126 126),Z2237,Z2237⟩,⟨(R u127 Z3057 127),(R (R Z6730 u68 68) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z300,(R (R Z4134 u26 26) u78 78),(R (R (R (R Z7672 u40 40) u92 92) u104 104) u122 122),Z300⟩,⟨Z1471,(R Z5035 u126 126),Z1471,Z1471⟩,⟨Z2372,(R (R Z5770 u42 42) u106 106),Z2372,Z2372⟩,⟨(R u127 Z3257 127),(R (R (R Z6866 u40 40) u68 68) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z565,(R Z4518 u96 96),(R Z7790 u122 122),Z565⟩,⟨Z1789,(R (R (R Z5172 u42 42) u78 78) u106 106),Z1789,Z1789⟩,⟨(R u113 Z2568 113),(R Z6022 u68 68),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3463,(R (R Z7020 u40 40) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z748 79),(R Z4749 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1933,(R (R Z5520 u26 26) u126 126),Z1933,Z1933⟩,⟨(R Z2776 u22 22),(R (R Z6505 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3658,(R (R Z7235 u82 82) u92 92),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3879,Z7597,(R u1 Z90 1)⟩,⟨Z1280,(R Z4966 u26 26),Z1280,Z1280⟩,⟨(R Z2268 u42 42),(R (R Z5689 u42 42) u106 106),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3092,(R (R Z6759 u68 68) u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4316 u26 26) u87 87),(R (R Z7705 u40 40) u104 104),(R u1 Z408 1)⟩,⟨Z1504,(R (R Z5092 u78 78) u87 87),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5800 u42 42) u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3274 63),Z6897,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z4580 u120 120),(R (R Z7821 u40 40) u104 104),(R (R Z612 u68 68) u92 92)⟩,⟨Z1822,(R (R (R Z5420 u26 26) u87 87) u96 96),Z1822,Z1822⟩,⟨(R u113 Z2624 113),Z6090,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3517,(R Z7048 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4815 u26 26) u72 72) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1971 u104 104),(R Z5547 u26 26),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2826 63),(R (R Z6574 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3706,(R (R Z7264 u82 82) u122 122),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z159,(R (R Z3996 u26 26) u72 72),(R Z7635 u92 92),Z159⟩,⟨Z1350,Z4987,Z1350,Z1350⟩,⟨(R Z2294 u106 106),(R (R (R Z5718 u42 42) u96 96) u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u63 Z3136 63),(R (R Z6820 u68 68) u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z459,(R Z4386 u26 26),Z7736,Z459⟩,⟨(R Z1627 u24 24),(R (R (R Z5112 u26 26) u78 78) u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2514 49),(R (R (R Z5844 u42 42) u106 106) u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3353,(R Z6972 u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4652 u42 42) u106 106),Z7849,(R u79 Z658 79)⟩,⟨(R Z1868 u68 68),(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u84 Z2682 84),(R Z6218 u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3561,(R (R (R Z7157 u40 40) u104 104) u122 122),Z3561,Z3561⟩⟩,⟨⟨Z917,(R (R Z4849 u72 72) u96 96),Z917,Z917⟩,⟨(R Z2027 u104 104),(R (R Z5583 u26 26) u126 126),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2921 49),(R (R Z6634 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3749,(R Z7288 u82 82),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,Z7368,(R u65 Z23 65)⟩,⟨(R u86 Z1059 86),(R (R (R Z4887 u42 42) u72 72) u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2197,(R Z5616 u126 126),Z2197,Z2197⟩,⟨(R u63 Z3023 63),(R Z6706 u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z247,(R Z4068 u26 26),(R Z7658 u92 92),Z247⟩,⟨(R Z1417 u26 26),(R (R Z5014 u42 42) u106 106),(R Z1417 u26 26),(R Z1417 u26 26)⟩,⟨Z2348,(R (R Z5750 u96 96) u120 120),Z2348,Z2348⟩,⟨(R u63 Z3234 63),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4456,(R Z7768 u122 122),(R u15 Z530 15)⟩,⟨Z1757,(R Z5148 u78 78),Z1757,Z1757⟩,⟨(R u113 Z2540 113),(R Z5978 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,Z6999,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z728 15),(R Z4720 u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1913,(R (R (R (R Z5493 u42 42) u87 87) u106 106) u126 126),Z1913,Z1913⟩,⟨(R u113 Z2743 113),Z6442,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3620,(R (R Z7201 u82 82) u122 122),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,Z7458,(R u1 Z40 1)⟩,⟨Z1235,(R Z4917 u78 78),Z1235,Z1235⟩,⟨Z2242,(R (R (R Z5656 u42 42) u96 96) u106 106),Z2242,Z2242⟩,⟨Z3068,(R Z6738 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z317 15),(R Z4140 u78 78),(R (R Z7687 u92 92) u122 122),(R u15 Z317 15)⟩,⟨Z1480,(R (R Z5040 u42 42) u106 106),Z1480,Z1480⟩,⟨(R (R Z2396 u78 78) u106 106),Z5775,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u127 Z3261 127),(R Z6875 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z574,(R (R (R Z4527 u42 42) u96 96) u106 106),(R Z7795 u122 122),Z574⟩,⟨Z1798,(R (R (R Z5176 u42 42) u78 78) u106 106),Z1798,Z1798⟩,⟨Z2594,(R Z6034 u82 82),Z2594,Z2594⟩,⟨Z3488,(R Z7026 u122 122),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4758 u72 72) u78 78),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1943,(R (R Z5531 u26 26) u126 126),Z1943,Z1943⟩,⟨(R u86 Z2789 86),(R (R Z6541 u40 40) u104 104),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3668,(R Z7243 u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3883,(R (R Z7605 u40 40) u104 104),(R u1 Z102 1)⟩,⟨Z1286,(R Z4970 u26 26),Z1286,Z1286⟩,⟨Z2276,Z5700,Z2276,Z2276⟩,⟨Z3105,(R (R (R Z6763 u68 68) u82 82) u122 122),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z424 1),(R Z4340 u87 87),(R (R Z7713 u40 40) u104 104),(R u1 Z424 1)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5098 u78 78) u87 87),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2478 u40 40),(R Z5814 u120 120),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3318,(R (R (R Z6910 u40 40) u82 82) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),Z4598,(R (R Z7825 u40 40) u104 104),(R (R Z616 u68 68) u92 92)⟩,⟨Z1832,(R (R Z5427 u26 26) u87 87),Z1832,Z1832⟩,⟨(R u113 Z2635 113),(R (R Z6142 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3524,(R (R Z7100 u40 40) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4823 u26 26) u72 72) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1975,(R (R Z5556 u26 26) u120 120),Z1975,Z1975⟩,⟨Z2860,Z6590,Z2860,Z2860⟩,⟨Z3724,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4004 u72 72),(R Z7640 u92 92),(R Z167 u20 20)⟩,⟨Z1361,Z4992,Z1361,Z1361⟩,⟨Z2304,(R (R Z5722 u96 96) u120 120),Z2304,Z2304⟩,⟨(R u127 Z3164 127),(R (R Z6827 u68 68) u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R (R Z4395 u26 26) u42 42) u106 106),Z7744,(R (R Z483 u26 26) u42 42)⟩,⟨Z1659,(R (R (R Z5120 u42 42) u78 78) u106 106),Z1659,Z1659⟩,⟨(R u49 Z2521 49),(R (R Z5848 u42 42) u106 106),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3372,(R Z6978 u92 92),Z3372,Z3372⟩⟩,⟨⟨Z676,(R (R Z4659 u42 42) u106 106),Z676,Z676⟩,⟨Z1873,(R Z5465 u87 87),Z1873,Z1873⟩,⟨(R u84 Z2693 84),(R (R Z6266 u40 40) u104 104),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3585,(R Z7175 u82 82),Z3585,Z3585⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z4855 u72 72) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2095,(R Z5597 u126 126),Z2095,Z2095⟩,⟨(R u113 Z2952 113),(R (R Z6638 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3760,(R (R Z7292 u82 82) u122 122),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,Z7343,(R u1 Z4 1)⟩,⟨(R Z969 u87 87),(R Z4862 u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2109,(R Z5604 u96 96),Z2109,Z2109⟩,⟨(R Z2961 u122 122),(R (R Z6644 u40 40) u104 104),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z4022 u42 42) u72 72) u106 106),(R (R (R Z7645 u40 40) u92 92) u104 104),(R u1 Z211 1)⟩,⟨(R Z1388 u92 92),(R Z5001 u126 126),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2327,(R (R (R Z5733 u42 42) u96 96) u106 106),Z2327,Z2327⟩,⟨Z3184,(R Z6834 u68 68),Z3184,Z3184⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4404 u26 26),(R (R Z7751 u40 40) u104 104),(R (R Z507 u78 78) u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5134 u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2527 113),Z5858,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3392,Z6984,Z3392,Z3392⟩⟩,⟨⟨Z688,(R (R (R Z4664 u42 42) u106 106) u120 120),Z688,Z688⟩,⟨Z1892,(R (R (R Z5474 u42 42) u87 87) u106 106),Z1892,Z1892⟩,⟨(R u49 Z2706 49),(R (R Z6324 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3595,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3826,Z7390,(R u65 Z28 65)⟩,⟨(R u86 Z1111 86),(R (R Z4903 u72 72) u126 126),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2214,(R (R (R Z5635 u42 42) u106 106) u120 120),Z2214,Z2214⟩,⟨(R u63 Z3035 63),(R Z6720 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z260,Z4098,(R Z7665 u92 92),Z260⟩,⟨Z1455,(R Z5020 u126 126),Z1455,Z1455⟩,⟨Z2357,Z5755,Z2357,Z2357⟩,⟨(R u127 Z3248 127),(R Z6854 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4478,(R (R Z7778 u40 40) u104 104),(R u79 Z545 79)⟩,⟨(R Z1763 u106 106),(R Z5155 u78 78),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2545 49),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3451,Z7010,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4736 u72 72) u87 87),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1922,(R (R Z5508 u87 87) u126 126),Z1922,Z1922⟩,⟨Z2755,(R (R (R Z6466 u40 40) u92 92) u104 104),Z2755,Z2755⟩,⟨Z3639,(R (R Z7227 u82 82) u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R (R Z7471 u40 40) u104 104),(R u1 Z45 1)⟩,⟨Z1262,(R Z4953 u87 87),Z1262,Z1262⟩,⟨Z2251,(R (R Z5665 u42 42) u106 106),Z2251,Z2251⟩,⟨Z3079,(R (R Z6747 u68 68) u122 122),Z3079,Z3079⟩⟩,⟨⟨Z354,(R Z4158 u78 78),Z7693,Z354⟩,⟨Z1494,Z5052,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5786 u120 120),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),(R (R Z6880 u68 68) u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z585,(R (R Z4542 u96 96) u120 120),(R (R Z7801 u40 40) u104 104),Z585⟩,⟨Z1813,(R (R Z5187 u78 78) u120 120),Z1813,Z1813⟩,⟨(R u49 Z2607 49),Z6066,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3496,Z7032,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4767 u72 72) u78 78) u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1957,(R (R Z5536 u26 26) u96 96),Z1957,Z1957⟩,⟨(R u63 Z2811 63),Z6548,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3684,(R Z7252 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3931 u96 96),(R (R Z7614 u40 40) u104 104),(R u65 Z129 65)⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),(R Z4977 u26 26),(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,⟨Z2287,(R (R (R Z5710 u42 42) u96 96) u106 106),Z2287,Z2287⟩,⟨(R (R Z3121 u92 92) u122 122),(R Z6783 u68 68),(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4348 u87 87),Z7724,(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5105 u26 26) u78 78),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2502 u104 104),(R (R Z5819 u42 42) u106 106),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3324,(R (R Z6916 u82 82) u122 122),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z622 15),Z4632,(R (R Z7830 u40 40) u104 104),(R u15 Z622 15)⟩,⟨Z1846,(R (R Z5443 u87 87) u96 96),Z1846,Z1846⟩,⟨Z2659,(R (R Z6186 u82 82) u92 92),Z2659,Z2659⟩,⟨Z3540,(R (R Z7145 u40 40) u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4836 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2002 u40 40),(R (R (R Z5567 u26 26) u42 42) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6604 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3735,(R Z7281 u82 82),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3793,(R (R Z7355 u40 40) u104 104),(R u1 Z9 1)⟩,⟨Z1037,(R Z4871 u72 72),Z1037,Z1037⟩,⟨(R Z2130 u106 106),Z5608,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2987 u26 26),(R (R Z6648 u40 40) u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4034 u72 72),(R Z7649 u92 92),(R u65 Z227 65)⟩,⟨Z1393,(R Z5006 u96 96),Z1393,Z1393⟩,⟨Z2338,(R (R (R (R Z5737 u42 42) u96 96) u106 106) u126 126),Z2338,Z2338⟩,⟨Z3194,(R Z6839 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4424,Z7759,(R (R Z511 u78 78) u106 106)⟩,⟨Z1712,(R (R Z5139 u78 78) u96 96),Z1712,Z1712⟩,⟨(R u113 Z2531 113),(R Z5869 u120 120),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,(R Z6991 u122 122),Z3397,Z3397⟩⟩,⟨⟨Z692,Z4696,Z692,Z692⟩,⟨Z1899,(R (R (R Z5481 u42 42) u87 87) u106 106),Z1899,Z1899⟩,⟨(R u49 Z2719 49),Z6412,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,(R Z7192 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3831,Z7440,(R u65 Z32 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4909 u78 78),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2223,Z5648,Z2223,Z2223⟩,⟨(R u127 Z3050 127),(R Z6727 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u86 Z283 86),Z4116,(R (R (R Z7669 u40 40) u92 92) u104 104),(R u86 Z283 86)⟩,⟨Z1466,Z5027,Z1466,Z1466⟩,⟨Z2364,(R Z5760 u126 126),Z2364,Z2364⟩,⟨(R u127 Z3252 127),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4502 u120 120),Z7785,(R u79 Z556 79)⟩,⟨Z1786,(R (R Z5162 u78 78) u120 120),Z1786,Z1786⟩,⟨(R u49 Z2549 49),(R Z6014 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3458,(R (R Z7017 u40 40) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z745 79),(R Z4741 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1930,(R Z5517 u26 26),Z1930,Z1930⟩,⟨Z2767,(R (R Z6490 u92 92) u122 122),Z2767,Z2767⟩,⟨Z3647,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3875,(R (R (R Z7571 u40 40) u92 92) u104 104),(R (R Z87 u68 68) u82 82)⟩,⟨Z1268,(R Z4961 u87 87),Z1268,Z1268⟩,⟨Z2261,(R Z5677 u120 120),Z2261,Z2261⟩,⟨Z3087,(R (R Z6755 u68 68) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4174 u78 78),(R (R Z7698 u40 40) u104 104),(R (R Z378 u24 24) u40 40)⟩,⟨Z1499,(R (R (R Z5088 u26 26) u78 78) u87 87),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5797 u42 42) u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3271 63),(R Z6884 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z590,(R (R Z4564 u42 42) u106 106),(R (R Z7818 u40 40) u104 104),Z590⟩,⟨Z1818,(R (R (R Z5191 u78 78) u120 120) u126 126),Z1818,Z1818⟩,⟨(R u113 Z2621 113),Z6078,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3503,(R (R Z7041 u82 82) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1968,(R (R (R Z5541 u26 26) u96 96) u126 126),Z1968,Z1968⟩,⟨(R u63 Z2821 63),(R Z6566 u122 122),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3701,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z150,(R (R Z3978 u72 72) u78 78),Z7623,Z150⟩,⟨Z1343,Z4982,Z1343,Z1343⟩,⟨(R Z2291 u106 106),(R Z5715 u96 96),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u63 Z3126 63),(R Z6816 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4370 u26 26),Z7733,(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5109 u26 26) u78 78),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2509 49),(R (R (R Z5840 u42 42) u106 106) u120 120),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3328,(R (R Z6964 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z634 15),(R Z4640 u120 120),Z7846,(R u15 Z634 15)⟩,⟨(R Z1865 u104 104),(R Z5452 u87 87),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2671 u20 20),(R (R (R Z6206 u40 40) u82 82) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3555,(R (R Z7154 u40 40) u104 104),Z3555,Z3555⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z4845 u72 72),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2022,(R (R (R (R Z5571 u26 26) u42 42) u106 106) u126 126),Z2022,Z2022⟩,⟨(R u49 Z2914 49),(R (R Z6630 u40 40) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3742,(R Z7285 u82 82),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R (R Z7363 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R Z1048 u22 22),(R (R (R Z4884 u42 42) u72 72) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2135,Z5613,Z2135,Z2135⟩,⟨(R (R Z2991 u26 26) u42 42),Z6662,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4046 u72 72) u126 126),(R Z7654 u92 92),(R u65 Z238 65)⟩,⟨Z1413,(R Z5010 u96 96),Z1413,Z1413⟩,⟨Z2344,(R (R Z5747 u96 96) u120 120),Z2344,Z2344⟩,⟨Z3199,(R Z6843 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4444 u42 42) u106 106),Z7764,(R u15 Z519 15)⟩,⟨Z1750,(R (R (R Z5145 u78 78) u96 96) u120 120),Z1750,Z1750⟩,⟨(R u113 Z2536 113),(R Z5954 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3413,Z6995,Z3413,Z3413⟩⟩,⟨⟨Z696,(R Z4712 u120 120),Z696,Z696⟩,⟨Z1906,(R (R (R Z5490 u42 42) u87 87) u106 106),Z1906,Z1906⟩,⟨(R u113 Z2733 113),(R (R Z6423 u40 40) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3617,(R Z7196 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3847,(R Z7452 u122 122),(R u1 Z37 1)⟩,⟨(R Z1151 u24 24),(R (R (R Z4914 u42 42) u78 78) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2238,(R Z5653 u96 96),Z2238,Z2238⟩,⟨(R u127 Z3061 127),(R (R Z6731 u68 68) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4135 u26 26) u78 78),(R Z7683 u92 92),(R u15 Z305 15)⟩,⟨Z1473,(R (R Z5036 u42 42) u106 106),Z1473,Z1473⟩,⟨(R Z2373 u42 42),(R (R (R Z5771 u42 42) u106 106) u120 120),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3258 127),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z567,(R Z4520 u96 96),Z7792,Z567⟩,⟨Z1791,(R (R (R Z5173 u42 42) u78 78) u106 106),Z1791,Z1791⟩,⟨(R u113 Z2570 113),(R (R Z6026 u68 68) u122 122),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3464,(R (R (R Z7021 u40 40) u104 104) u122 122),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4754 u26 26) u72 72) u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1934,(R (R Z5521 u26 26) u96 96),Z1934,Z1934⟩,⟨(R Z2777 u22 22),(R (R Z6506 u40 40) u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3661,(R (R Z7236 u82 82) u92 92),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R (R Z7598 u40 40) u104 104),(R u1 Z91 1)⟩,⟨Z1282,(R Z4967 u26 26),Z1282,Z1282⟩,⟨Z2273,(R (R (R Z5690 u42 42) u106 106) u120 120),Z2273,Z2273⟩,⟨Z3093,(R (R Z6760 u68 68) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z414 1),(R Z4320 u87 87),Z7708,(R u1 Z414 1)⟩,⟨Z1510,(R (R Z5093 u78 78) u87 87),Z1510,Z1510⟩,⟨Z2454,(R (R (R Z5801 u42 42) u106 106) u126 126),Z2454,Z2454⟩,⟨(R u127 Z3296 127),(R Z6902 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z613 u68 68),Z4584,(R (R (R Z7822 u40 40) u104 104) u122 122),(R Z613 u68 68)⟩,⟨Z1826,(R (R Z5421 u26 26) u87 87),Z1826,Z1826⟩,⟨(R u113 Z2632 113),Z6093,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3519,(R Z7051 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4816 u26 26) u72 72),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1972 u104 104),(R (R Z5548 u26 26) u120 120),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z6575 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3716,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3998 u72 72),(R (R (R Z7636 u40 40) u92 92) u104 104),(R Z162 u20 20)⟩,⟨Z1355,(R Z4988 u120 120),Z1355,Z1355⟩,⟨Z2295,(R Z5719 u96 96),Z2295,Z2295⟩,⟨(R u63 Z3140 63),(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z460,(R Z4390 u26 26),Z7739,Z460⟩,⟨Z1629,(R (R (R Z5114 u26 26) u78 78) u126 126),Z1629,Z1629⟩,⟨(R u49 Z2515 49),(R (R Z5845 u42 42) u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3355,(R Z6974 u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4654 u42 42) u106 106),(R Z7850 u122 122),(R u79 Z659 79)⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R (R Z5461 u87 87) u96 96) u120 120),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u84 Z2683 84),(R Z6222 u82 82),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3575,Z7160,Z3575,Z3575⟩⟩,⟨⟨Z935,(R (R Z4850 u72 72) u96 96),Z935,Z935⟩,⟨(R Z2028 u104 104),(R (R (R Z5585 u26 26) u120 120) u126 126),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2927 49),(R (R Z6635 u40 40) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3756,(R (R Z7289 u82 82) u122 122),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3814,(R Z7369 u122 122),(R u65 Z24 65)⟩,⟨(R Z1075 u87 87),(R (R (R (R Z4888 u42 42) u72 72) u106 106) u126 126),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2198,(R (R Z5618 u42 42) u106 106),Z2198,Z2198⟩,⟨(R u63 Z3024 63),(R Z6710 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z249,(R Z4078 u96 96),(R (R Z7659 u92 92) u122 122),Z249⟩,⟨(R (R Z1418 u20 20) u26 26),Z5015,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2350,(R (R (R Z5751 u96 96) u120 120) u126 126),Z2350,Z2350⟩,⟨(R u63 Z3237 63),(R Z6850 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4458 u120 120),(R (R Z7769 u40 40) u104 104),(R u15 Z531 15)⟩,⟨(R Z1759 u106 106),(R Z5149 u78 78),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2541,(R (R Z5982 u68 68) u92 92),Z2541,Z2541⟩,⟨Z3432,Z7001,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z731 15),(R Z4724 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1917,(R Z5494 u87 87),Z1917,Z1917⟩,⟨(R u113 Z2744 113),(R Z6446 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3632,(R (R Z7215 u82 82) u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R Z7460 u122 122),(R u1 Z41 1)⟩,⟨Z1247,(R (R Z4918 u78 78) u120 120),Z1247,Z1247⟩,⟨Z2247,(R Z5658 u96 96),Z2247,Z2247⟩,⟨Z3071,(R (R (R Z6741 u40 40) u68 68) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z320 15),(R Z4142 u78 78),Z7688,(R u15 Z320 15)⟩,⟨Z1482,(R (R (R Z5041 u42 42) u106 106) u126 126),Z1482,Z1482⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),Z5777,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨(R u127 Z3263 127),(R Z6876 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z579,(R (R (R Z4528 u42 42) u96 96) u106 106),(R (R Z7797 u40 40) u104 104),Z579⟩,⟨Z1799,(R (R (R (R Z5177 u42 42) u78 78) u106 106) u126 126),Z1799,Z1799⟩,⟨(R u49 Z2595 49),Z6042,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3489,Z7027,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4759 u72 72) u78 78),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1944,(R (R Z5532 u26 26) u96 96),Z1944,Z1944⟩,⟨(R u86 Z2798 86),(R (R Z6542 u40 40) u104 104),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3670,(R Z7244 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3884,Z7607,(R u1 Z104 1)⟩,⟨Z1287,(R (R (R Z4972 u26 26) u42 42) u106 106),Z1287,Z1287⟩,⟨Z2277,(R Z5704 u126 126),Z2277,Z2277⟩,⟨Z3114,(R Z6769 u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4341 u42 42) u87 87) u106 106),(R (R Z7714 u40 40) u104 104),(R u1 Z426 1)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5100 u78 78) u87 87),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2479 u40 40),(R (R Z5815 u120 120) u126 126),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3319,(R Z6911 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R Z4610 u120 120),(R (R (R Z7826 u40 40) u104 104) u122 122),(R (R Z617 u68 68) u92 92)⟩,⟨Z1833,(R (R (R Z5430 u26 26) u87 87) u126 126),Z1833,Z1833⟩,⟨(R u113 Z2636 113),(R (R Z6143 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3525,(R (R (R Z7111 u40 40) u92 92) u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4825 u26 26) u72 72) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1976 u104 104),(R (R Z5558 u26 26) u126 126),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2870,(R Z6598 u122 122),Z2870,Z2870⟩,⟨Z3726,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4006 u72 72) u96 96),(R Z7641 u92 92),Z194⟩,⟨Z1364,Z4993,Z1364,Z1364⟩,⟨Z2313,(R Z5723 u96 96),Z2313,Z2313⟩,⟨(R u127 Z3165 127),(R (R (R Z6828 u68 68) u92 92) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R (R Z4396 u26 26) u42 42) u106 106),Z7746,(R (R Z484 u26 26) u42 42)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5125 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2522 49),(R (R (R Z5849 u42 42) u106 106) u126 126),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3373,(R Z6979 u92 92),Z3373,Z3373⟩⟩,⟨⟨Z677,(R (R Z4660 u42 42) u106 106),Z677,Z677⟩,⟨Z1874,(R (R (R Z5466 u42 42) u87 87) u106 106),Z1874,Z1874⟩,⟨(R Z2694 u120 120),Z6298,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3586,(R (R Z7176 u82 82) u92 92),Z3586,Z3586⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z4857 u72 72) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2099,(R Z5598 u96 96),Z2099,Z2099⟩,⟨(R u113 Z2953 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3761,Z7297,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,Z7344,(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4866 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2121,(R (R Z5605 u96 96) u120 120),Z2121,Z2121⟩,⟨Z2966,(R (R Z6645 u40 40) u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4024 u42 42) u72 72) u106 106),(R Z7646 u92 92),(R u1 Z213 1)⟩,⟨(R Z1389 u92 92),(R Z5002 u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2328,(R (R (R Z5734 u42 42) u96 96) u106 106),Z2328,Z2328⟩,⟨Z3185,(R Z6835 u68 68),Z3185,Z3185⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R (R Z4410 u26 26) u120 120),(R (R Z7752 u40 40) u104 104),(R (R Z508 u78 78) u106 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5135 u78 78) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2528 113),(R Z5862 u126 126),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3393,(R (R Z6985 u40 40) u104 104),Z3393,Z3393⟩⟩,⟨⟨Z689,(R (R Z4668 u42 42) u106 106),Z689,Z689⟩,⟨Z1893,(R (R Z5478 u87 87) u120 120),Z1893,Z1893⟩,⟨(R u49 Z2707 49),Z6342,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3596,(R Z7186 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3828,(R Z7423 u92 92),(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4906 u78 78) u87 87),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2217,(R (R Z5636 u42 42) u106 106),Z2217,Z2217⟩,⟨(R u63 Z3037 63),(R Z6721 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z262,Z4100,(R (R Z7666 u92 92) u122 122),Z262⟩,⟨Z1456,(R (R Z5022 u42 42) u106 106),Z1456,Z1456⟩,⟨Z2358,Z5756,Z2358,Z2358⟩,⟨(R u127 Z3249 127),(R (R Z6855 u68 68) u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4488 u42 42) u106 106),(R (R Z7779 u40 40) u104 104),(R u79 Z550 79)⟩,⟨Z1765,(R (R Z5156 u78 78) u126 126),Z1765,Z1765⟩,⟨(R u49 Z2546 49),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3454,Z7012,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4737 u26 26) u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1923,(R (R Z5510 u26 26) u96 96),Z1923,Z1923⟩,⟨Z2756,(R (R (R Z6468 u40 40) u92 92) u104 104),Z2756,Z2756⟩,⟨Z3641,(R (R Z7228 u82 82) u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R (R Z7472 u40 40) u104 104),(R u65 Z66 65)⟩,⟨Z1264,(R (R Z4955 u87 87) u96 96),Z1264,Z1264⟩,⟨Z2252,Z5668,Z2252,Z2252⟩,⟨Z3084,(R (R Z6748 u68 68) u82 82),Z3084,Z3084⟩⟩,⟨⟨Z364,(R Z4160 u78 78),Z7694,Z364⟩,⟨Z1495,(R Z5053 u126 126),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5787 u120 120) u126 126),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3268 63),(R Z6881 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z586,(R Z4546 u96 96),(R (R (R Z7802 u40 40) u104 104) u122 122),Z586⟩,⟨Z1814,(R Z5188 u78 78),Z1814,Z1814⟩,⟨(R u49 Z2608 49),Z6070,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3498,Z7034,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4799 u26 26) u72 72) u87 87),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1958,(R (R Z5538 u26 26) u96 96),Z1958,Z1958⟩,⟨(R u63 Z2814 63),Z6556,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3686,(R Z7254 u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3939,(R (R Z7615 u40 40) u104 104),(R u65 Z130 65)⟩,⟨(R (R Z1339 u82 82) u122 122),(R (R Z4978 u26 26) u126 126),(R (R Z1339 u82 82) u122 122),(R (R Z1339 u82 82) u122 122)⟩,⟨Z2288,(R Z5711 u96 96),Z2288,Z2288⟩,⟨(R Z3122 u92 92),(R (R (R Z6786 u40 40) u68 68) u104 104),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4356 u87 87),(R Z7726 u122 122),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5106 u26 26) u78 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2503,(R (R Z5821 u42 42) u106 106),Z2503,Z2503⟩,⟨Z3325,(R (R Z6925 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z630 15),Z4634,(R (R (R Z7831 u40 40) u104 104) u122 122),(R u15 Z630 15)⟩,⟨Z1847,(R Z5445 u87 87),Z1847,Z1847⟩,⟨Z2664,(R Z6194 u82 82),Z2664,Z2664⟩,⟨Z3542,Z7149,Z3542,Z3542⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4838 u72 72) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2015,(R (R (R Z5568 u26 26) u42 42) u106 106),Z2015,Z2015⟩,⟨(R (R Z2884 u24 24) u40 40),Z6614,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3738,(R (R Z7282 u82 82) u122 122),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3794,Z7356,(R u1 Z12 1)⟩,⟨Z1038,(R (R Z4875 u72 72) u126 126),Z1038,Z1038⟩,⟨(R Z2131 u106 106),(R (R Z5610 u42 42) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R (R Z6650 u40 40) u104 104) u122 122),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4038 u72 72) u120 120),(R Z7650 u92 92),(R u65 Z232 65)⟩,⟨Z1400,(R Z5007 u96 96),Z1400,Z1400⟩,⟨Z2341,(R Z5739 u96 96),Z2341,Z2341⟩,⟨Z3195,(R Z6840 u68 68),Z3195,Z3195⟩⟩,⟨⟨Z512,(R Z4426 u96 96),Z7760,Z512⟩,⟨Z1735,(R (R Z5140 u78 78) u96 96),Z1735,Z1735⟩,⟨(R u113 Z2532 113),(R (R Z5870 u120 120) u126 126),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3399,Z6992,Z3399,Z3399⟩⟩,⟨⟨Z693,(R Z4698 u120 120),Z693,Z693⟩,⟨Z1900,(R (R Z5487 u87 87) u126 126),Z1900,Z1900⟩,⟨(R u113 Z2727 113),Z6414,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3614,(R Z7193 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3832,Z7444,(R u65 Z34 65)⟩,⟨Z1141,(R (R Z4910 u78 78) u96 96),Z1141,Z1141⟩,⟨Z2224,(R Z5649 u126 126),Z2224,Z2224⟩,⟨(R u127 Z3051 127),(R Z6728 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z4132 u78 78) u87 87),(R (R (R Z7670 u40 40) u92 92) u104 104),(R u86 Z292 86)⟩,⟨Z1468,(R Z5028 u126 126),Z1468,Z1468⟩,⟨Z2368,(R (R Z5768 u42 42) u106 106),Z2368,Z2368⟩,⟨(R u127 Z3253 127),(R (R (R Z6864 u40 40) u68 68) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4510 u126 126),Z7788,(R u79 Z557 79)⟩,⟨Z1787,(R Z5163 u78 78),Z1787,Z1787⟩,⟨(R u49 Z2550 49),(R Z6015 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3460,(R (R Z7018 u40 40) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4744 u42 42) u72 72) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1931,(R (R Z5518 u26 26) u120 120),Z1931,Z1931⟩,⟨Z2774,Z6494,Z2774,Z2774⟩,⟨Z3649,(R (R Z7233 u82 82) u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z3876,(R (R Z7590 u40 40) u104 104),Z88⟩,⟨Z1274,(R Z4964 u87 87),Z1274,Z1274⟩,⟨Z2262,Z5678,Z2262,Z2262⟩,⟨Z3089,(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),Z3089,Z3089⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4178 u78 78) u120 120),Z7700,(R (R Z379 u24 24) u40 40)⟩,⟨Z1500,(R (R Z5090 u78 78) u87 87),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5798 u42 42) u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3272 63),Z6886,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z595,Z4568,(R (R Z7819 u40 40) u104 104),Z595⟩,⟨Z1820,(R (R Z5192 u78 78) u126 126),Z1820,Z1820⟩,⟨(R u113 Z2622 113),Z6084,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3505,(R Z7043 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4811 u72 72) u87 87),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1969,(R Z5542 u26 26),Z1969,Z1969⟩,⟨(R u63 Z2823 63),(R Z6568 u122 122),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3703,(R Z7261 u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z152,(R (R Z3992 u72 72) u87 87),Z7625,Z152⟩,⟨Z1344,(R (R Z4984 u42 42) u106 106),Z1344,Z1344⟩,⟨(R Z2292 u106 106),(R (R Z5716 u96 96) u126 126),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u63 Z3127 63),(R (R Z6818 u68 68) u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4374 u26 26),(R (R Z7734 u40 40) u104 104),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5110 u26 26) u78 78),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2510 49),(R (R Z5841 u42 42) u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3351,Z6969,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z656 79),(R Z4646 u126 126),(R Z7847 u122 122),(R u79 Z656 79)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5454 u87 87) u96 96),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R Z2672 u20 20),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3557,(R (R Z7155 u40 40) u104 104),Z3557,Z3557⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z4846 u72 72) u120 120),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2024 u104 104),(R (R Z5576 u26 26) u126 126),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2917 49),(R (R Z6631 u40 40) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3746,(R (R Z7286 u82 82) u122 122),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,Z7364,(R u65 Z21 65)⟩,⟨(R u86 Z1057 86),(R (R (R Z4885 u42 42) u72 72) u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2189,(R Z5614 u120 120),Z2189,Z2189⟩,⟨Z3018,(R Z6670 u122 122),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4048 u72 72) u126 126),(R Z7655 u92 92),(R u65 Z239 65)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5011 u96 96) u126 126),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2345,(R Z5748 u96 96),Z2345,Z2345⟩,⟨Z3200,(R Z6846 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z524 15),Z4446,Z7766,(R u15 Z524 15)⟩,⟨Z1751,(R (R Z5146 u78 78) u96 96),Z1751,Z1751⟩,⟨(R u113 Z2537 113),(R (R Z5962 u68 68) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,Z6997,Z3417,Z3417⟩⟩,⟨⟨Z697,Z4716,Z697,Z697⟩,⟨Z1907,(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),Z1907,Z1907⟩,⟨(R u113 Z2738 113),Z6426,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3618,(R Z7198 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3848,(R (R Z7454 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R Z1153 u24 24),(R Z4915 u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2240,(R Z5654 u96 96),Z2240,Z2240⟩,⟨(R u127 Z3062 127),(R (R Z6736 u68 68) u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4136 u26 26) u78 78),(R (R Z7684 u92 92) u122 122),(R u15 Z308 15)⟩,⟨Z1478,(R (R Z5038 u42 42) u106 106),Z1478,Z1478⟩,⟨Z2376,(R (R Z5772 u42 42) u106 106),Z2376,Z2376⟩,⟨(R u127 Z3259 127),(R (R (R (R Z6868 u40 40) u68 68) u104 104) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z568,(R Z4522 u96 96),(R Z7793 u122 122),Z568⟩,⟨Z1796,(R (R (R Z5174 u42 42) u78 78) u106 106),Z1796,Z1796⟩,⟨(R u113 Z2573 113),(R (R Z6028 u68 68) u122 122),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3465,Z7023,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4756 u72 72) u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1941,(R Z5522 u26 26),Z1941,Z1941⟩,⟨(R Z2778 u22 22),(R (R Z6507 u40 40) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3663,(R (R (R Z7237 u82 82) u92 92) u122 122),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,Z7601,(R u1 Z92 1)⟩,⟨Z1283,(R (R Z4968 u26 26) u96 96),Z1283,Z1283⟩,⟨Z2274,(R (R Z5691 u42 42) u106 106),Z2274,Z2274⟩,⟨Z3094,(R (R Z6761 u68 68) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z415 1),(R Z4324 u87 87),Z7710,(R u1 Z415 1)⟩,⟨Z1516,(R (R Z5094 u78 78) u87 87),Z1516,Z1516⟩,⟨(R Z2475 u40 40),(R Z5804 u120 120),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R Z6905 u82 82) u92 92),(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R (R Z3316 u96 96) u120 120) u126 126)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4588 u126 126),(R (R Z7823 u40 40) u104 104),(R Z614 u92 92)⟩,⟨Z1827,(R (R Z5422 u26 26) u87 87),Z1827,Z1827⟩,⟨(R u113 Z2633 113),Z6130,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3521,(R (R Z7075 u40 40) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z810 u72 72) u78 78) u96 96),(R (R (R (R Z4819 u26 26) u42 42) u72 72) u106 106),(R (R (R Z810 u72 72) u78 78) u96 96),(R (R (R Z810 u72 72) u78 78) u96 96)⟩,⟨(R Z1973 u104 104),(R (R Z5550 u26 26) u126 126),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z6576 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3719,(R Z7267 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4000 u72 72),(R Z7638 u92 92),(R Z164 u20 20)⟩,⟨Z1356,(R Z4990 u126 126),Z1356,Z1356⟩,⟨Z2300,(R Z5720 u96 96),Z2300,Z2300⟩,⟨(R u127 Z3162 127),(R (R Z6823 u68 68) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4392 u26 26),(R (R Z7741 u40 40) u104 104),(R Z480 u26 26)⟩,⟨(R Z1630 u24 24),(R (R Z5116 u78 78) u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2518 49),(R (R (R Z5846 u42 42) u106 106) u126 126),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,(R (R (R Z6975 u40 40) u92 92) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4656 u42 42) u106 106),(R Z7852 u122 122),(R u79 Z660 79)⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z5462 u87 87) u96 96),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u84 Z2688 84),(R (R Z6230 u82 82) u122 122),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3581,Z7170,Z3581,Z3581⟩⟩,⟨⟨Z937,(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),Z937,Z937⟩,⟨Z2029,(R Z5587 u96 96),Z2029,Z2029⟩,⟨(R u49 Z2930 49),(R (R Z6636 u40 40) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3758,(R Z7290 u82 82),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R (R Z7378 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4896 u72 72),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2204,Z5623,Z2204,Z2204⟩,⟨(R u63 Z3025 63),(R Z6713 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z251,Z4084,(R (R (R Z7660 u40 40) u92 92) u104 104),Z251⟩,⟨(R (R Z1420 u20 20) u26 26),Z5017,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2351,(R (R Z5752 u96 96) u126 126),Z2351,Z2351⟩,⟨(R u63 Z3238 63),(R Z6851 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4466 u126 126),Z7774,(R u79 Z539 79)⟩,⟨(R Z1760 u106 106),(R (R (R Z5150 u42 42) u78 78) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2542 49),(R Z5990 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3434,(R (R Z7002 u40 40) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4726 u120 120) u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1918,(R Z5501 u87 87),Z1918,Z1918⟩,⟨(R u113 Z2745 113),(R Z6451 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3633,(R Z7219 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R (R Z7461 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R Z1257 u26 26),(R Z4919 u78 78),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2248,(R Z5659 u96 96),Z2248,Z2248⟩,⟨Z3073,(R Z6742 u68 68),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4146 u78 78) u96 96),Z7689,(R u79 Z341 79)⟩,⟨Z1490,Z5043,Z1490,Z1490⟩,⟨(R (R Z2398 u78 78) u126 126),(R Z5783 u120 120),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨Z3264,(R (R Z6877 u68 68) u122 122),Z3264,Z3264⟩⟩,⟨⟨Z580,(R Z4530 u96 96),(R (R Z7798 u40 40) u104 104),Z580⟩,⟨Z1800,(R (R Z5184 u78 78) u120 120),Z1800,Z1800⟩,⟨(R u49 Z2596 49),Z6050,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3491,Z7028,Z3491,Z3491⟩⟩,⟨⟨Z758,(R (R (R (R Z4761 u42 42) u72 72) u78 78) u106 106),Z758,Z758⟩,⟨(R Z1945 u40 40),(R (R Z5533 u26 26) u96 96),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2800 u120 120) u126 126),(R (R Z6543 u40 40) u104 104),(R (R Z2800 u120 120) u126 126),(R (R Z2800 u120 120) u126 126)⟩,⟨Z3677,(R Z7246 u82 82),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,Z7609,(R u65 Z126 65)⟩,⟨Z1320,(R Z4973 u26 26),Z1320,Z1320⟩,⟨Z2278,(R (R Z5706 u120 120) u126 126),Z2278,Z2278⟩,⟨(R Z3118 u122 122),(R (R (R Z6772 u40 40) u68 68) u104 104),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z429,(R (R (R Z4342 u42 42) u87 87) u106 106),(R (R Z7715 u40 40) u104 104),Z429⟩,⟨(R u86 Z1531 86),(R (R Z5102 u26 26) u78 78),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2492,(R Z5816 u126 126),Z2492,Z2492⟩,⟨Z3320,(R Z6912 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z618,(R Z4618 u126 126),(R (R Z7827 u40 40) u104 104),Z618⟩,⟨Z1834,(R (R Z5432 u87 87) u96 96),Z1834,Z1834⟩,⟨Z2647,(R (R Z6144 u40 40) u104 104),Z2647,Z2647⟩,⟨Z3536,(R (R Z7121 u40 40) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4827 u72 72) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,(R (R (R Z5559 u26 26) u42 42) u106 106),Z1977,Z1977⟩,⟨(R Z2880 u40 40),(R Z6600 u122 122),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3729,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4012 u72 72),(R (R Z7642 u92 92) u122 122),(R u1 Z199 1)⟩,⟨Z1366,Z4994,Z1366,Z1366⟩,⟨Z2318,(R (R Z5724 u96 96) u126 126),Z2318,Z2318⟩,⟨(R u127 Z3166 127),(R Z6829 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z488,(R Z4398 u26 26),(R (R Z7748 u40 40) u104 104),Z488⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5126 u78 78) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),(R (R (R Z5850 u42 42) u106 106) u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,(R Z6980 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z679,(R (R (R Z4661 u42 42) u106 106) u120 120),Z679,Z679⟩,⟨Z1879,(R Z5469 u87 87),Z1879,Z1879⟩,⟨Z2700,Z6318,Z2700,Z2700⟩,⟨Z3589,(R Z7177 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u84 Z951 84),(R (R (R Z4858 u72 72) u96 96) u126 126),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2104 u42 42),(R Z5599 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2955 113),(R (R Z6640 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3762,Z7298,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3773,(R (R Z7346 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92),(R (R Z4867 u72 72) u126 126),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92)⟩,⟨Z2122,(R Z5606 u96 96),Z2122,Z2122⟩,⟨Z2976,(R (R Z6646 u40 40) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z221 65),(R Z4028 u72 72),(R Z7647 u92 92),(R u65 Z221 65)⟩,⟨(R Z1390 u92 92),(R Z5003 u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2329,(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),Z2329,Z2329⟩,⟨Z3188,(R Z6836 u68 68),Z3188,Z3188⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4412 u26 26) u120 120),(R (R (R Z7753 u40 40) u104 104) u122 122),(R Z509 u106 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5136 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2529 113),(R (R Z5867 u120 120) u126 126),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3394,Z6989,Z3394,Z3394⟩⟩,⟨⟨Z690,(R (R (R Z4672 u42 42) u106 106) u126 126),Z690,Z690⟩,⟨Z1894,(R Z5479 u87 87),Z1894,Z1894⟩,⟨(R u49 Z2713 49),(R Z6346 u122 122),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3602,(R (R Z7187 u82 82) u122 122),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R (R (R Z7427 u40 40) u92 92) u104 104),(R u65 Z30 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z4907 u26 26) u78 78),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2218,(R (R (R Z5637 u42 42) u106 106) u126 126),Z2218,Z2218⟩,⟨(R u127 Z3045 127),(R Z6723 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z270 u22 22),Z4108,(R (R (R Z7667 u40 40) u92 92) u104 104),(R Z270 u22 22)⟩,⟨Z1464,Z5025,Z1464,Z1464⟩,⟨Z2362,Z5757,Z2362,Z2362⟩,⟨(R u127 Z3250 127),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4494,(R (R Z7780 u40 40) u104 104),(R u79 Z551 79)⟩,⟨Z1770,(R Z5157 u78 78),Z1770,Z1770⟩,⟨(R u49 Z2547 49),(R (R (R Z6004 u40 40) u68 68) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3455,Z7014,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z743 79),(R Z4738 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1924,(R Z5511 u26 26),Z1924,Z1924⟩,⟨Z2764,(R Z6478 u92 92),Z2764,Z2764⟩,⟨Z3642,(R (R Z7229 u82 82) u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R (R (R Z7473 u40 40) u104 104) u122 122),(R u65 Z68 65)⟩,⟨Z1265,(R Z4956 u87 87),Z1265,Z1265⟩,⟨Z2259,(R Z5671 u126 126),Z2259,Z2259⟩,⟨Z3085,(R (R (R Z6752 u68 68) u82 82) u92 92),Z3085,Z3085⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R Z4164 u42 42) u78 78) u106 106),Z7695,(R (R Z376 u24 24) u40 40)⟩,⟨Z1496,(R Z5054 u120 120),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5788 u126 126),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3269 63),(R (R Z6882 u68 68) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z587,(R (R Z4550 u96 96) u126 126),Z7806,Z587⟩,⟨Z1815,(R (R Z5189 u78 78) u126 126),Z1815,Z1815⟩,⟨(R u49 Z2609 49),(R (R Z6074 u40 40) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3500,(R Z7035 u122 122),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4801 u72 72) u87 87),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1959,(R (R (R Z5539 u26 26) u96 96) u120 120),Z1959,Z1959⟩,⟨(R u63 Z2815 63),Z6558,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3688,(R Z7255 u82 82),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3959,(R (R Z7616 u40 40) u104 104),(R Z139 u68 68)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),(R Z4980 u96 96),(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨(R Z2289 u106 106),(R Z5713 u96 96),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3123 u92 92) u122 122),(R Z6789 u68 68),(R (R Z3123 u92 92) u122 122),(R (R Z3123 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4360 u87 87) u120 120),Z7730,(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5107 u26 26) u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2504 u104 104),(R Z5834 u126 126),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3326,Z6930,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z631 15),Z4636,(R (R (R Z7832 u40 40) u104 104) u122 122),(R u15 Z631 15)⟩,⟨Z1852,(R Z5446 u87 87),Z1852,Z1852⟩,⟨(R Z2669 u20 20),(R Z6198 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3543,(R (R Z7152 u40 40) u104 104),Z3543,Z3543⟩⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4839 u72 72),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2016,(R (R (R (R Z5569 u26 26) u42 42) u106 106) u120 120),Z2016,Z2016⟩,⟨(R (R Z2885 u24 24) u40 40),Z6622,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3739,(R Z7283 u82 82),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3797,Z7360,(R u1 Z18 1)⟩,⟨(R Z1044 u22 22),(R (R (R Z4876 u42 42) u72 72) u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2133 u106 106),Z5611,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R (R Z6651 u40 40) u104 104) u122 122),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4039 u72 72) u120 120),(R (R Z7651 u92 92) u122 122),(R u65 Z233 65)⟩,⟨Z1401,(R Z5008 u96 96),Z1401,Z1401⟩,⟨Z2342,(R (R Z5742 u96 96) u126 126),Z2342,Z2342⟩,⟨Z3196,(R (R (R Z6841 u40 40) u68 68) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z517 15),Z4432,Z7761,(R u15 Z517 15)⟩,⟨(R Z1736 u42 42),(R (R (R (R Z5141 u42 42) u78 78) u96 96) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2534 113),(R (R Z5872 u120 120) u126 126),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3403,Z6993,Z3403,Z3403⟩⟩,⟨⟨Z694,Z4704,Z694,Z694⟩,⟨Z1901,(R (R (R Z5488 u42 42) u87 87) u106 106),Z1901,Z1901⟩,⟨(R u113 Z2731 113),Z6418,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3615,(R Z7194 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z35,Z3842,(R (R Z7446 u40 40) u104 104),Z35⟩,⟨Z1142,(R Z4911 u78 78),Z1142,Z1142⟩,⟨Z2236,(R Z5650 u120 120),Z2236,Z2236⟩,⟨(R u127 Z3056 127),(R Z6729 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4133 u26 26) u78 78),(R (R (R Z7671 u40 40) u92 92) u104 104),(R (R Z295 u72 72) u78 78)⟩,⟨Z1470,(R (R Z5029 u42 42) u106 106),Z1470,Z1470⟩,⟨(R Z2369 u42 42),(R (R Z5769 u42 42) u106 106),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3254 127),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z562,(R Z4515 u96 96),Z7789,Z562⟩,⟨Z1788,(R Z5168 u78 78),Z1788,Z1788⟩,⟨(R u49 Z2551 49),(R Z6018 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3462,(R (R Z7019 u40 40) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z747 79),(R Z4746 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1932,(R Z5519 u26 26),Z1932,Z1932⟩,⟨(R Z2775 u22 22),Z6496,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3651,(R (R Z7234 u82 82) u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3878,Z7595,(R u1 Z89 1)⟩,⟨Z1277,(R (R Z4965 u87 87) u126 126),Z1277,Z1277⟩,⟨(R Z2263 u42 42),(R (R Z5688 u42 42) u106 106),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3091,(R (R Z6758 u68 68) u82 82),Z3091,Z3091⟩⟩,⟨⟨Z406,(R (R Z4186 u78 78) u126 126),Z7702,Z406⟩,⟨Z1503,(R (R (R Z5091 u78 78) u87 87) u96 96),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z5799 u42 42) u106 106) u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3273 63),(R (R Z6894 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z604,Z4576,(R (R Z7820 u40 40) u104 104),Z604⟩,⟨Z1821,(R (R Z5419 u26 26) u87 87),Z1821,Z1821⟩,⟨(R u113 Z2623 113),Z6086,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3506,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4814 u26 26) u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1970,(R (R (R Z5544 u26 26) u42 42) u106 106),Z1970,Z1970⟩,⟨(R u63 Z2824 63),Z6570,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3704,(R Z7262 u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z156,(R (R Z3994 u26 26) u72 72),(R Z7633 u92 92),Z156⟩,⟨Z1349,Z4986,Z1349,Z1349⟩,⟨Z2293,(R Z5717 u96 96),Z2293,Z2293⟩,⟨(R u63 Z3128 63),(R (R Z6819 u68 68) u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4378 u26 26) u96 96),Z7735,(R u65 Z452 65)⟩,⟨Z1619,(R (R Z5111 u26 26) u78 78),Z1619,Z1619⟩,⟨(R u49 Z2511 49),(R (R Z5843 u42 42) u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3352,(R Z6971 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z657 79),(R Z4648 u126 126),(R Z7848 u122 122),(R u79 Z657 79)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z5455 u87 87) u96 96),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R Z2673 u20 20),(R (R (R Z6208 u40 40) u82 82) u104 104),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3559,(R (R Z7156 u40 40) u104 104),Z3559,Z3559⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z4848 u72 72) u126 126),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2025 u104 104),(R (R Z5581 u26 26) u120 120),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2920 49),(R (R Z6632 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3747,(R Z7287 u82 82),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,Z7365,(R u65 Z22 65)⟩,⟨(R u86 Z1058 86),(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2191,Z5615,Z2191,Z2191⟩,⟨(R u63 Z3019 63),Z6681,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z244,(R Z4064 u87 87),(R Z7657 u92 92),Z244⟩,⟨(R (R Z1416 u20 20) u26 26),Z5012,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2347,(R (R Z5749 u96 96) u126 126),Z2347,Z2347⟩,⟨Z3201,(R (R Z6847 u68 68) u122 122),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z529 15),Z4448,(R Z7767 u122 122),(R u15 Z529 15)⟩,⟨Z1754,(R (R (R Z5147 u78 78) u96 96) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2538 113),(R Z5970 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3418,Z6998,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z726 15),(R Z4718 u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1911,(R (R (R Z5492 u42 42) u87 87) u106 106),Z1911,Z1911⟩,⟨(R u113 Z2739 113),Z6438,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3619,(R Z7200 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3849,Z7455,(R u1 Z39 1)⟩,⟨(R Z1154 u24 24),(R Z4916 u78 78),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2241,(R Z5655 u96 96),Z2241,Z2241⟩,⟨(R u127 Z3063 127),(R Z6737 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4138 u78 78),(R Z7685 u92 92),(R u15 Z309 15)⟩,⟨Z1479,(R (R (R Z5039 u42 42) u106 106) u120 120),Z1479,Z1479⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R (R Z5773 u42 42) u106 106) u126 126),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u127 Z3260 127),(R Z6874 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z573,(R (R (R Z4525 u42 42) u96 96) u106 106),Z7794,Z573⟩,⟨Z1797,(R (R (R (R Z5175 u42 42) u78 78) u106 106) u120 120),Z1797,Z1797⟩,⟨(R (R Z2593 u82 82) u122 122),Z6030,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3467,Z7025,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4757 u72 72) u78 78) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1942,(R (R Z5529 u26 26) u120 120),Z1942,Z1942⟩,⟨(R Z2779 u22 22),Z6534,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3665,(R (R (R Z7241 u40 40) u82 82) u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3882,Z7603,(R u1 Z101 1)⟩,⟨Z1285,(R Z4969 u26 26),Z1285,Z1285⟩,⟨Z2275,(R (R (R Z5692 u42 42) u106 106) u126 126),Z2275,Z2275⟩,⟨Z3096,(R (R Z6762 u68 68) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z420 1),(R Z4332 u87 87),(R (R Z7712 u40 40) u104 104),(R u1 Z420 1)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R (R (R Z5095 u42 42) u78 78) u87 87) u106 106),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2477,Z5812,Z2477,Z2477⟩,⟨Z3317,(R Z6907 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),(R (R Z4596 u42 42) u106 106),(R (R Z7824 u40 40) u104 104),(R (R Z615 u68 68) u92 92)⟩,⟨Z1828,(R (R (R (R Z5424 u26 26) u42 42) u87 87) u106 106),Z1828,Z1828⟩,⟨(R u113 Z2634 113),Z6138,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3522,Z7076,Z3522,Z3522⟩⟩,⟨⟨Z811,(R (R Z4822 u26 26) u72 72),Z811,Z811⟩,⟨(R Z1974 u104 104),(R (R (R Z5552 u26 26) u42 42) u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6580,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3722,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4002 u72 72),(R Z7639 u92 92),(R Z165 u20 20)⟩,⟨Z1357,(R Z4991 u96 96),Z1357,Z1357⟩,⟨Z2303,(R Z5721 u96 96),Z2303,Z2303⟩,⟨(R u127 Z3163 127),(R (R Z6824 u68 68) u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z481 u42 42),(R (R (R Z4393 u26 26) u42 42) u106 106),Z7742,(R Z481 u42 42)⟩,⟨(R Z1631 u24 24),(R Z5117 u78 78),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2519 49),(R (R (R Z5847 u42 42) u106 106) u120 120),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3359,(R Z6977 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z4657 u42 42) u106 106),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1871,(R (R (R Z5463 u87 87) u96 96) u126 126),Z1871,Z1871⟩,⟨(R u84 Z2689 84),Z6251,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3582,(R Z7173 u82 82),Z3582,Z3582⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z4854 u72 72) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2083,Z5588,Z2083,Z2083⟩,⟨(R u49 Z2932 49),(R (R Z6637 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3759,(R (R Z7291 u82 82) u122 122),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R (R Z7381 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4899 u72 72),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2211,(R Z5624 u126 126),Z2211,Z2211⟩,⟨(R u63 Z3030 63),(R (R Z6714 u68 68) u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z256,Z4092,(R Z7662 u92 92),Z256⟩,⟨Z1447,(R Z5018 u120 120),Z1447,Z1447⟩,⟨Z2352,Z5753,Z2352,Z2352⟩,⟨(R u63 Z3241 63),(R Z6852 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4470 u96 96),(R (R Z7776 u40 40) u104 104),(R u79 Z543 79)⟩,⟨Z1761,(R Z5153 u78 78),Z1761,Z1761⟩,⟨(R u49 Z2543 49),(R Z5994 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,Z7007,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z735 15),(R Z4732 u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1919,(R Z5504 u87 87),Z1919,Z1919⟩,⟨Z2750,(R Z6454 u92 92),Z2750,Z2750⟩,⟨Z3635,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R (R Z7468 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R Z1259 u26 26),(R (R Z4920 u78 78) u126 126),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2249,(R (R Z5660 u96 96) u120 120),Z2249,Z2249⟩,⟨Z3074,(R Z6744 u68 68),Z3074,Z3074⟩⟩,⟨⟨(R u79 Z344 79),(R Z4152 u78 78),(R (R Z7690 u40 40) u104 104),(R u79 Z344 79)⟩,⟨Z1491,Z5045,Z1491,Z1491⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z5784,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨(R u63 Z3265 63),(R Z6878 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z581,(R Z4534 u96 96),(R (R Z7799 u40 40) u104 104),Z581⟩,⟨Z1809,(R Z5185 u78 78),Z1809,Z1809⟩,⟨(R u49 Z2597 49),(R Z6054 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3493,(R Z7030 u122 122),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4764 u72 72) u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1955,(R (R Z5534 u26 26) u96 96),Z1955,Z1955⟩,⟨Z2806,(R (R Z6544 u40 40) u104 104),Z2806,Z2806⟩,⟨Z3680,(R Z7248 u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R (R Z7612 u40 40) u104 104),(R u65 Z127 65)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z4975 u26 26),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2285,(R Z5707 u126 126),Z2285,Z2285⟩,⟨(R (R Z3119 u92 92) u122 122),(R Z6773 u68 68),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4343 u42 42) u87 87) u106 106),(R (R Z7716 u40 40) u104 104),(R u65 Z434 65)⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R Z5103 u26 26) u78 78),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨Z2493,(R (R Z5817 u42 42) u106 106),Z2493,Z2493⟩,⟨Z3321,(R Z6913 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4624 u42 42) u106 106),(R (R Z7828 u40 40) u104 104),(R u15 Z619 15)⟩,⟨Z1838,(R (R (R Z5436 u42 42) u87 87) u106 106),Z1838,Z1838⟩,⟨Z2652,Z6154,Z2652,Z2652⟩,⟨Z3538,(R (R Z7130 u40 40) u104 104),Z3538,Z3538⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4828 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1993,(R (R Z5565 u26 26) u126 126),Z1993,Z1993⟩,⟨(R Z2881 u24 24),(R (R Z6602 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3730,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4014 u72 72),(R Z7643 u92 92),(R u1 Z200 1)⟩,⟨Z1381,(R (R Z4995 u42 42) u106 106),Z1381,Z1381⟩,⟨Z2319,(R (R (R Z5725 u42 42) u96 96) u106 106),Z2319,Z2319⟩,⟨(R Z3175 u126 126),(R Z6830 u68 68),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z499,(R Z4400 u26 26),(R (R Z7749 u40 40) u104 104),Z499⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5128 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2525 113),(R (R (R (R Z5851 u42 42) u106 106) u120 120) u126 126),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3378,(R (R Z6981 u92 92) u122 122),Z3378,Z3378⟩⟩,⟨⟨Z680,(R (R (R Z4662 u42 42) u106 106) u120 120),Z680,Z680⟩,⟨Z1885,(R Z5471 u87 87),Z1885,Z1885⟩,⟨(R u49 Z2701 49),(R (R Z6322 u40 40) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3591,(R Z7178 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u84 Z952 84),(R Z4859 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2107 u42 42),(R (R (R Z5601 u42 42) u96 96) u106 106),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2956 113),(R (R Z6642 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3763,(R Z7332 u92 92),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30303 ok30303)
