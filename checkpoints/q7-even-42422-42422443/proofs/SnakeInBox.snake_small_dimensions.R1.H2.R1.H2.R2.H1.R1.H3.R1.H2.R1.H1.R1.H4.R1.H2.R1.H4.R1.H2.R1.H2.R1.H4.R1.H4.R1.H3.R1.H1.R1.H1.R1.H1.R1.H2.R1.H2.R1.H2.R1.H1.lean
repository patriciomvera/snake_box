import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s13585 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 33538661785629) (lf 132507057823917) (lf 3359103)) (node (lf 5838725143) (lf 1794253) (lf 16980549813) (lf 1026916381881040942)) (node (lf 29140078370853) (lf 16846135515) (lf 139654890193136) (lf 90169885884436)) (node (lf 1974445) (lf 130307766132933) (lf 3547567) (lf 120959433146436))) (node (node (lf 7158066364012550996100) (lf 4362592303) (lf 61030076833839) (lf 756690508633669660)) (node (lf 10404368998033204142098) (lf 14966972615) (lf 17114833147) (lf 125357748478052)) (node (lf 8412526037914533249156) (lf 139103322218709) (lf 3227913) (lf 103364428267546)) (node (lf 319511) (lf 131407277777095) (lf 3473749) (lf 319511))) (node (node (lf 2211870) (lf 175926223011896) (lf 16175194349) (lf 86870747250718)) (node (lf 14832345243) (lf 51132995625029) (lf 16980549869) (lf 1035953267949748324)) (node (lf 7046897705) (lf 9371954918371161194702) (lf 3424537) (lf 127554355527716)) (node (lf 12416622761) (lf 66527500738601) (lf 3457381) (lf 12416622761))) (node (node (lf 46731190542357) (lf 8412670170696942895236) (lf 137455329886418) (lf 1116999921246863400)) (node (lf 14966579351) (lf 122609976631495) (lf 17114718399) (lf 774704902110019612)) (node (lf 15906218149) (lf 1876069) (lf 3391797) (lf 1605700)) (node (lf 137451571470490) (lf 8255299691) (lf 3473779) (lf 137451571470490)))) (node (node (node (lf 1335429) (lf 103916399665309) (lf 9298240007368016167116) (lf 3473791)) (node (lf 14429642887) (lf 1794255) (lf 2039929) (lf 109964250529850)) (node (lf 10773348927599370608674) (lf 14967070875) (lf 138555110064352) (lf 1212436)) (node (lf 11363716799950966136868) (lf 134706081079493) (lf 3342661) (lf 8781713136357328388164))) (node (node (lf 13355901063) (lf 4228243487) (lf 9372026984762366017742) (lf 85771235622940)) (node (lf 8043618171440365453450) (lf 2752624) (lf 2072701) (lf 131954818244720)) (node (lf 3154452519) (lf 8265136760400524181660) (lf 3244301) (lf 129752707727386)) (node (lf 1515671) (lf 1071984270166999238) (lf 3424599) (lf 1515671))) (node (node (lf 5570256915) (lf 811075) (lf 1974511) (lf 1080950781316562974)) (node (lf 12684861589) (lf 121510330785989) (lf 16980353213) (lf 1117018061242564708)) (node (lf 15637749927) (lf 6510338141) (lf 3375389) (lf 8191237164420267802660)) (node (lf 16711622809) (lf 136904835915977) (lf 3424615) (lf 16711622809))) (node (node (lf 99516339658901) (lf 179227241013314) (lf 8121131061) (lf 810742500255236140)) (node (lf 1302681) (lf 122060220809366) (lf 140203773386943) (lf 900822190524940316)) (node (lf 1433647) (lf 64328745951333) (lf 3424567) (lf 1900648)) (node (lf 35738222026797) (lf 16040943843) (lf 3375481) (lf 35738222026797)))) (node (node (node (lf 1335431) (lf 139100906021021) (lf 9298226494919463764140) (lf 756688309610414104)) (node (lf 1261038683667218452) (lf 1925315) (lf 206716307046456) (lf 125353654517824)) (node (lf 125905692598437) (lf 68725987057755) (lf 3252619) (lf 7231970434992514236436)) (node (lf 103915996881045) (lf 9003074085041039229124) (lf 3162443) (lf 127558247841886))) (node (node (lf 2162728) (lf 12819325087) (lf 9372026984762097385646) (lf 1035913685531148316)) (node (lf 4093878299) (lf 6107603027) (lf 14020088513050675216444) (lf 138551888470140)) (node (lf 15503515811) (lf 9298167940976408625308) (lf 3162383) (lf 129752707727386)) (node (lf 4362543157) (lf 62129454243941) (lf 3318163) (lf 4362543157))) (node (node (lf 10403111059) (lf 1859779) (lf 1974505) (lf 954855489308098600)) (node (lf 2080595991) (lf 134704470204565) (lf 139104127525053) (lf 1080990367493259366)) (node (lf 15637881001) (lf 1843423) (lf 3375401) (lf 130852890460196)) (node (lf 1414197357364871227) (lf 136905372803241) (lf 3309933) (lf 1414197357364871227))) (node (node (lf 6641530511650192507012) (lf 8486466157489704943750) (lf 7852564565) (lf 1026915282369413164)) (node (lf 1843353) (lf 6241869907) (lf 17114800369) (lf 1117002669220626460)) (node (lf 16040452263) (lf 59930162274341) (lf 3391803) (lf 129757271130206)) (node (lf 33539064504349) (lf 68727060930661) (lf 3473785) (lf 33539064504349)))) (node (node (node (lf 1597579) (lf 139100905906333) (lf 62129856929839) (lf 109964250251288)) (node (lf 17044376608787) (lf 8634058124478226382986) (lf 2056315) (lf 139646432993344)) (node (lf 125906229436549) (lf 53332555767837) (lf 3547567) (lf 8781713109969049321492)) (node (lf 1098979476296204436) (lf 61029942616135) (lf 3211601) (lf 130857722298476))) (node (node (lf 2195500) (lf 1441187619047702584) (lf 7584211049) (lf 1134992877333479452)) (node (lf 6241624093) (lf 14295916691) (lf 16980599005) (lf 1117009265149542484)) (node (lf 2751782949) (lf 69825498701855) (lf 3358995) (lf 108862657576996)) (node (lf 8120705081) (lf 62129454243881) (lf 3490145) (lf 8120705081))) (node (node (lf 15944596496403) (lf 125908377215173) (lf 811091) (lf 1035935127954047016)) (node (lf 10551960982613777399830) (lf 9003002017000365523092) (lf 1720444884832075838) (lf 1117024662070427760)) (node (lf 7315234853) (lf 7181492323) (lf 3440941) (lf 120958896275516)) (node (lf 138001528610971) (lf 9150666052578913616040) (lf 3457393) (lf 138001528610971))) (node (node (lf 1677910035) (lf 15570903236) (lf 16712114389) (lf 837765197531136046)) (node (lf 1351717) (lf 6376087579) (lf 16980582625) (lf 837764092986343468)) (node (lf 1433769) (lf 128108474425509) (lf 3375425) (lf 122058407919676)) (node (lf 68723839311925) (lf 13429788193594314408036) (lf 3219847) (lf 68723839311925))))) (node (node (node (node (lf 1106053) (lf 95509714816837451367415836) (lf 139104396091565) (lf 3383707)) (node (lf 14429659287) (lf 1925325) (lf 16443547861) (lf 1135002772938129454)) (node (lf 55528357437477) (lf 14832853147) (lf 139654890193120) (lf 8707601874500905631764)) (node (lf 1974441) (lf 130307766132901) (lf 3178821) (lf 122058944790596))) (node (node (lf 11074183301) (lf 4362592287) (lf 69826438291503) (lf 774704907143184412)) (node (lf 102815008792731) (lf 16040714439) (lf 16980599019) (lf 125357748936804)) (node (lf 8412526040113556504708) (lf 139103322218653) (lf 3326217) (lf 1261594)) (node (lf 1396149973103722518) (lf 128108608413863) (lf 3490133) (lf 1396149973103722518))) (node (node (lf 2211886) (lf 565315) (lf 16175194349) (lf 109961767116830)) (node (lf 103914386186389) (lf 64327672045637) (lf 16980549821) (lf 1035953271707844708)) (node (lf 10920940896786378440740) (lf 8265145767599913156766) (lf 3490073) (lf 129753378816036)) (node (lf 12416622745) (lf 66528037642281) (lf 3539301) (lf 12416622745))) (node (node (lf 46732801187861) (lf 8412670172895966150788) (lf 8389599349) (lf 1134999474403246120)) (node (lf 14966841503) (lf 118211661586583) (lf 17114587327) (lf 6862999529118679597084)) (node (lf 15906349229) (lf 57731139264581) (lf 3424565) (lf 1622086)) (node (lf 137451705688218) (lf 16040960235) (lf 3506547) (lf 137451705688218)))) (node (node (node (lf 1597573) (lf 139100906021045) (lf 9298240007368016167084) (lf 3539327)) (node (lf 7895918115861830975622) (lf 1925327) (lf 1693419988130267192) (lf 1026922978950807610)) (node (lf 125905424130211) (lf 14698569883) (lf 3162371) (lf 120956211920916)) (node (lf 11363716799950966136852) (lf 134706081079461) (lf 3162439) (lf 127556637229126))) (node (node (lf 13356032135) (lf 8523341871) (lf 9372026984762366017710) (lf 109961632899100)) (node (lf 8043618172539877081226) (lf 22549495904) (lf 68727329366109) (lf 131954818703472)) (node (lf 6912548903) (lf 9298167940976811344028) (lf 3260685) (lf 7231970438291049119770)) (node (lf 1564823) (lf 1044962122311188646) (lf 3473751) (lf 1564823))) (node (node (lf 10109185061857406386195) (lf 1614019) (lf 16175177961) (lf 1116979578335592478)) (node (lf 14832607389) (lf 117112149942421) (lf 139104664527069) (lf 1117018065000661092)) (node (lf 12416524453) (lf 193520556818524) (lf 3440927) (lf 108862657576996)) (node (lf 1116994424494424216) (lf 136904835915945) (lf 3457383) (lf 1116994424494424216))) (node (node (lf 117108525703317) (lf 127008023060679) (lf 8389566565) (lf 837764098019508268)) (node (lf 1843359) (lf 118211594469526) (lf 17114833145) (lf 109961632284700)) (node (lf 7449468967) (lf 59930430971973) (lf 3473719) (lf 1933420)) (node (lf 35738222026781) (lf 16846282987) (lf 3408249) (lf 35738222026781)))) (node (node (node (lf 1597575) (lf 103915996946589) (lf 9298240007367613317292) (lf 774702708119928856)) (node (lf 10268893333) (lf 1925339) (lf 16712114409) (lf 131950724382784)) (node (lf 125906229469349) (lf 53332555816989) (lf 3326211) (lf 8117414150532183326740)) (node (lf 134702322458773) (lf 9003056068993060733092) (lf 3195211) (lf 129757271130206))) (node (node (lf 17717067800) (lf 17114325179) (lf 1974385) (lf 1080949681804935196)) (node (lf 6241361947) (lf 5704933395) (lf 14020088513050138345532) (lf 139651400097918)) (node (lf 15503581351) (lf 1826911) (lf 3211535) (lf 130852219371546)) (node (lf 8120639541) (lf 66527500755045) (lf 3375457) (lf 8120639541))) (node (node (lf 14161207443) (lf 1613893) (lf 1007733) (lf 1008898684836642856)) (node (lf 6375596059) (lf 1098999269653364932) (lf 9335178535360133824700) (lf 1117019160754192486)) (node (lf 1044936279962468516) (lf 1843421) (lf 3408169) (lf 107764756545596)) (node (lf 11585104751533025091610) (lf 9150666052579048063144) (lf 3285391) (lf 11585104751533025091610))) (node (node (lf 7822122132367603810436) (lf 128106595147973) (lf 7852433461) (lf 1080958477897957420)) (node (lf 123155906789528) (lf 8255152219) (lf 17114800353) (lf 1144024266984898588)) (node (lf 16040583343) (lf 64328208785445) (lf 3440955) (lf 129757942218856)) (node (lf 33539064438813) (lf 62129722662957) (lf 3506553) (lf 33539064438813)))) (node (node (node (lf 1335443) (lf 1135011022429913260) (lf 69826572574823) (lf 1026904287253135384)) (node (lf 32437673631771) (lf 14832738501) (lf 8523849851) (lf 116561655914580)) (node (lf 6641602578041397330052) (lf 68725987057693) (lf 3383707) (lf 90170288537626)) (node (lf 1098981675319459988) (lf 13208364209916567371814) (lf 3244369) (lf 8781713150650979549278))) (node (node (lf 17985536028) (lf 1441187619047702584) (lf 7584194665) (lf 1144000076588236828)) (node (lf 10478164998020038606868) (lf 14430134419) (lf 16980598973) (lf 1026938372113596502)) (node (lf 7046766631) (lf 69825364418591) (lf 3277077) (lf 1343524)) (node (lf 3825541145) (lf 66527500754985) (lf 3514795) (lf 3825541145))) (node (node (lf 46730922074131) (lf 8412670172896167502018) (lf 1666398940121808978) (lf 1080956278874701864)) (node (lf 10671579287) (lf 1761367) (lf 1720444884831944766) (lf 1135039056821846128)) (node (lf 7315365933) (lf 15504023779) (lf 3440943) (lf 127555966140476)) (node (lf 104466222637210) (lf 1925227) (lf 3482023) (lf 104466222637210))) (node (node (lf 2080579607) (lf 181426532859970) (lf 16712114357) (lf 95666840272942)) (node (lf 24741763391523) (lf 6107586587) (lf 16980517089) (lf 837768491032854580)) (node (lf 1974447) (lf 130307497681093) (lf 3408193) (lf 129754989428796)) (node (lf 35738221912093) (lf 13429788193594314407980) (lf 3391869) (lf 35738221912093))))) (node (node (node (node (lf 1138821) (lf 95509714830349899516968988) (lf 139104127590605) (lf 3408255)) (node (lf 14429642899) (lf 1679499) (lf 16443547829) (lf 109964250480692)) (node (lf 55528894308389) (lf 14967070931) (lf 139654890127584) (lf 103364025614356)) (node (lf 131953073684648) (lf 134705812644037) (lf 3195205) (lf 127556503011396))) (node (node (lf 13221666949) (lf 8523358271) (lf 140203907735727) (lf 783712106397941788)) (node (lf 8043492070650799079562) (lf 16040845519) (lf 16980598971) (lf 126457260105830)) (node (lf 8412526040113757855876) (lf 139103053717661) (lf 3178765) (lf 120956614574106)) (node (lf 1564857) (lf 131407143526599) (lf 3359063) (lf 1564857))) (node (node (lf 18119770142) (lf 581699) (lf 16175194345) (lf 109964250300446)) (node (lf 121506572230805) (lf 51132995510293) (lf 16980484317) (lf 1080989264223535204)) (node (lf 11342766245) (lf 9371954918371161129118) (lf 3522841) (lf 8117414159328276348964)) (node (lf 16711622837) (lf 136904835916005) (lf 3359079) (lf 16711622837))) (node (node (lf 10182836931263069331474) (lf 1630279) (lf 8121131109) (lf 1144006673658003496)) (node (lf 999903581552459926) (lf 122609976533143) (lf 140204578824415) (lf 810733699129049116)) (node (lf 130304812884133) (lf 59930162520101) (lf 3359031) (lf 1802332)) (node (lf 1548349) (lf 15906726115) (lf 3539315) (lf 1548349)))) (node (node (node (lf 1138823) (lf 103916399599773) (lf 8855504637150434525356) (lf 94567328669740)) (node (lf 1253401) (lf 1695883) (lf 206716307144760) (lf 13422911552)) (node (lf 125906229436579) (lf 16846119067) (lf 3195139) (lf 127553281785876)) (node (lf 103916265447589) (lf 130307497435301) (lf 3211591) (lf 129755660517446))) (node (node (lf 17717067800) (lf 8523341855) (lf 8855513644349823500462) (lf 109964250284060)) (node (lf 1286173) (lf 22549495904) (lf 68726792364093) (lf 136352864755832)) (node (lf 6912598055) (lf 9298167940976811278492) (lf 3293453) (lf 8117414153830718210074)) (node (lf 104465954029718) (lf 1071983720075411622) (lf 3277149) (lf 104465954029718))) (node (node (lf 10134659219) (lf 1630403) (lf 16175177961) (lf 1144001176099864606)) (node (lf 990895282651873428) (lf 134705007206597) (lf 139104664527037) (lf 1135032459752079460)) (node (lf 15637749925) (lf 15101321437) (lf 3490079) (lf 127554355527716)) (node (lf 34638710399003) (lf 136904835899593) (lf 3539303) (lf 34638710399003))) (node (node (lf 117110136316053) (lf 7896134315035445444742) (lf 8389566549) (lf 94567328645164)) (node (lf 1286297) (lf 999917328870719638) (lf 17114833137) (lf 1026930676673052700)) (node (lf 7449600047) (lf 64328477483077) (lf 3522871) (lf 1949806)) (node (lf 68723839311931) (lf 1941613) (lf 3424633) (lf 68723839311931)))) (node (node (node (lf 1204363) (lf 139100905971885) (lf 1957999) (lf 83572212367384)) (node (lf 12416393365) (lf 1794187) (lf 16712016057) (lf 136348770959424)) (node (lf 125905424130181) (lf 51133398294557) (lf 3416479) (lf 8781496937186935144468)) (node (lf 1098981675520925860) (lf 9003074083391570215076) (lf 3342667) (lf 129757942218856))) (node (node (lf 1269899) (lf 17114325167) (lf 62129856946281) (lf 1080949679992627228)) (node (lf 4093878293) (lf 14430150867) (lf 14020088509751603462204) (lf 1026937272601968724)) (node (lf 8486285992611741450374) (lf 69825498701911) (lf 3244303) (lf 8781713113267584204826)) (node (lf 4362543145) (lf 57731273498665) (lf 3440993) (lf 4362543145))) (node (node (lf 14161240211) (lf 178126521409602) (lf 958547) (lf 1026913083346157608)) (node (lf 6375596055) (lf 1098999269653364884) (lf 2089087) (lf 1117019164512288870)) (node (lf 1417261) (lf 6913040483) (lf 3424553) (lf 108864268189756)) (node (lf 105016045559963) (lf 8855486620552901755048) (lf 3375473) (lf 105016045559963))) (node (node (lf 7822230218758660702340) (lf 13490503876) (lf 16980582645) (lf 1116987274916986924)) (node (lf 11208532131) (lf 6241869851) (lf 17114734817) (lf 6862999537914772619308)) (node (lf 130854635823270) (lf 107598678076773038304280612) (lf 3309885) (lf 130857722298476)) (node (lf 35738221977645) (lf 68727060930605) (lf 3539321) (lf 35738221977645)))) (node (node (node (lf 1597587) (lf 1135011022027194524) (lf 62129856897071) (lf 1080947482781679640)) (node (lf 32437673615379) (lf 15906480325) (lf 8389615675) (lf 117661167542358)) (node (lf 8412526040113757855906) (lf 68725718556701) (lf 3178761) (lf 6936714446720102334490)) (node (lf 516153) (lf 131407277777123) (lf 3260753) (lf 8781713156148537688168))) (node (node (lf 17985536028) (lf 175926223028284) (lf 1657386792662171752) (lf 774706006654812190)) (node (lf 10537361557) (lf 8043744303020015894674) (lf 139105067180253) (lf 1117010364661170262)) (node (lf 3825541157) (lf 12913288357932669026334) (lf 3375385) (lf 120957285662756)) (node (lf 8120639529) (lf 66528037642341) (lf 3375461) (lf 8120639529))) (node (node (lf 46731190509587) (lf 7822338331541218279556) (lf 2056437) (lf 1080971124227833896)) (node (lf 12819095707) (lf 1540282755446358038) (lf 17114816751) (lf 6641602571436743295004)) (node (lf 1351139265865949220) (lf 15504007331) (lf 3457327) (lf 129754989428796)) (node (lf 137451705696443) (lf 7449976939) (lf 3391859) (lf 137451705696443))) (node (node (lf 5838675991) (lf 1695949) (lf 16980549861) (lf 109962840858670)) (node (lf 55528088969251) (lf 14967087323) (lf 16712081633) (lf 6936669407425293664276)) (node (lf 1417385) (lf 130307497681061) (lf 3440961) (lf 8707863105269526151228)) (node (lf 68723839311917) (lf 139104396091627) (lf 3416479) (lf 68723839311917))))) (node (node (node (node (lf 1204357) (lf 103916399665325) (lf 139104127590573) (lf 3441023)) (node (lf 14429708439) (lf 1695939) (lf 16443416757) (lf 1026919680415924276)) (node (lf 10773132750418941878306) (lf 16846151899) (lf 139654621692128) (lf 107762072190996)) (node (lf 1482805) (lf 128108474179749) (lf 3227973) (lf 8707863109667572662340))) (node (node (lf 13221798021) (lf 8523341883) (lf 140203773452463) (lf 837755301926486044)) (node (lf 8043618172539944263818) (lf 2752608) (lf 17114816699) (lf 126457260564582)) (node (lf 2751782947) (lf 9298167940976811344076) (lf 3195149) (lf 127553684439066)) (node (lf 1515687) (lf 131407143297191) (lf 3408215) (lf 1515687))) (node (node (lf 1812111379) (lf 680003) (lf 16175194345) (lf 1026907585788018718)) (node (lf 121508719730843) (lf 12544308438262509879316) (lf 16980484285) (lf 1080989267981631588)) (node (lf 128104447402149) (lf 1843297) (lf 3195163) (lf 8707709969688055742500)) (node (lf 12416524441) (lf 132506789404841) (lf 3408231) (lf 12416524441))) (node (node (lf 99516339626131) (lf 179226167271490) (lf 8121131093) (lf 783720902490964012)) (node (lf 1302685) (lf 122060220809414) (lf 140204578824383) (lf 837755296893321244)) (node (lf 129754989961380) (lf 55531981545509) (lf 3408183) (lf 1818718)) (node (lf 35738222026805) (lf 16846266603) (lf 3252619) (lf 35738222026805)))) (node (node (node (lf 1204359) (lf 139100906021037) (lf 9298240007368015970476) (lf 702645114081869848)) (node (lf 3825410069) (lf 1794243) (lf 1693419988130267192) (lf 13423370304)) (node (lf 99517413531813) (lf 1810525) (lf 3227907) (lf 130851816718356)) (node (lf 101716973625493) (lf 134705543946405) (lf 3227975) (lf 129757136912476))) (node (node (lf 2162712) (lf 12819325103) (lf 9372026984762365821102) (lf 1026906486276390940)) (node (lf 1946378261) (lf 5839167571) (lf 14020088513050675347516) (lf 136352865214584)) (node (lf 15503532199) (lf 9298154428528259072156) (lf 3326221) (lf 8707709964190497603610)) (node (lf 1515577) (lf 1908841) (lf 3162463) (lf 1515577))) (node (node (lf 10403094675) (lf 1728707) (lf 1974509) (lf 109964250382376)) (node (lf 1302559) (lf 121510330671253) (lf 139104664395965) (lf 1144039659006836836)) (node (lf 128105521160357) (lf 15101321437) (lf 3309861) (lf 129753378816036)) (node (lf 67624059232283) (lf 136904835899561) (lf 3195245) (lf 67624059232283))) (node (node (lf 117110136348821) (lf 8486430125394151096454) (lf 8389566517) (lf 109964250415148)) (node (lf 1843357) (lf 6376104027) (lf 17114833121) (lf 1080973872201596956)) (node (lf 1360147564766552102) (lf 57731139018789) (lf 3359035) (lf 129757136912476)) (node (lf 33539064504365) (lf 62129722712109) (lf 3449251) (lf 33539064504365)))) (node (node (node (lf 1335435) (lf 139100905971869) (lf 62129856929895) (lf 109961364463640)) (node (lf 101165338640532) (lf 1925259) (lf 136905574121656) (lf 138547794247744)) (node (lf 125906229502117) (lf 68725987057749) (lf 3514795) (lf 129752305074196)) (node (lf 1098981675520925844) (lf 1892455) (lf 3178833) (lf 130857453863016))) (node (node (lf 2195484) (lf 1144019321196232862) (lf 7584211053) (lf 1116978478823964700)) (node (lf 6241361941) (lf 14698586323) (lf 16980599021) (lf 1080980466318344259)) (node (lf 1384489) (lf 53332690001951) (lf 3326223) (lf 107763145932836)) (node (lf 4362543129) (lf 66528037642343) (lf 3473761) (lf 4362543129))) (node (node (lf 1220629) (lf 178127595151426) (lf 1007715) (lf 1026927928699289640)) (node (lf 6375858207) (lf 1098995421161226388) (lf 69827243663455) (lf 1117024658312331376)) (node (lf 4094009381) (lf 6778806307) (lf 3457321) (lf 1540156)) (node (lf 138001394393243) (lf 9150666052579047833768) (lf 3441009) (lf 138001394393243))) (node (node (lf 7822230220957683957892) (lf 15570903238) (lf 16712114405) (lf 1135001673426501676)) (node (lf 15235063971) (lf 8255168603) (lf 16980582641) (lf 810742495222071340)) (node (lf 1433773) (lf 128108474425541) (lf 3350935) (lf 120958896275516)) (node (lf 35738221977629) (lf 68726792429613) (lf 3187075) (lf 35738221977629)))) (node (node (node (lf 1597603) (lf 4362592315) (lf 69826572574767) (lf 711654512359882780)) (node (lf 50031738740763) (lf 15906611405) (lf 8523833403) (lf 123158725681248)) (node (lf 8412490009117514285188) (lf 12839366271999406669852) (lf 3211529) (lf 7231862351899992031258)) (node (lf 516119) (lf 128108608643271) (lf 3342673) (lf 516119))) (node (node (lf 18119770142) (lf 175926223028280) (lf 132507192107241) (lf 837756401438113822)) (node (lf 12684861595) (lf 1744981) (lf 139105067049149) (lf 1026943869671735392)) (node (lf 7046766629) (lf 140202833862871) (lf 3408153) (lf 122056797306916)) (node (lf 8120639513) (lf 62129454227497) (lf 3391845) (lf 8120639513))) (node (node (lf 29139004497941) (lf 8412634141899923931268) (lf 2056403) (lf 1116985075893731368)) (node (lf 14966579355) (lf 1540278906820018198) (lf 17114718431) (lf 6862963500321660567580)) (node (lf 12684992677) (lf 8634112179769926238370) (lf 3506479) (lf 130854501072956)) (node (lf 1126004373065261210) (lf 7449960547) (lf 3424627) (lf 1126004373065261210))) (node (node (lf 2080563219) (lf 1679555) (lf 16980549845) (lf 109964250431534)) (node (lf 55528357404707) (lf 14832853203) (lf 1144052860462170336) (lf 8117261028144852451348)) (node (lf 16174653609) (lf 125909316706469) (lf 3522881) (lf 108864805060676)) (node (lf 68723839311901) (lf 139104127639781) (lf 3539325) (lf 68723839311901))))))
set_option maxRecDepth 524288 in
private def p13585 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14a42c5852110cf09a41dc803090cb0aa4326803890c70ed4018486187c610ba3f2c7e504ad077e25281de90bf0084033812290bb161412b45a786b61182179c56d0be90b0e17982f104ce00bc03e825504ae099c13482c306aa169a403c0a9100e02920d9c1b30915216e11880a890b30dec1c4846090af031402780a88bbb177428f484d821a00822d1c29d109916462d185908b4316fc2d0453b849a14ea42ac02b0359214e11881dc8f6701043d98036909b0e344134817909a00da2edc2a30bb514ee1f188168a5700dc29d852a90a301c42438072909f0d4c196484d8bfe095a425c3e508c1028602380af014121261348169072e10b2421c29d108502561f182a3087e0252423c0f7073e0d7a422c01b023d210e1c68810908300e44098030907f0c2c230483d86aa04ac1cd84710b8f171c2d783749077008c08f801b00e520e61178804904f0f8c0b08826906f02dc16287e0906b161429087fb8ff600e2419c4c108c120c614f882f898a1022416c027071a098a29cc3750b7e14e2415c27d05161032414c3e3104f110c206482587c610fc206481d85ca022a3fdc0310206095a3ebc4df06811e863d8804089870a4c26146039042095a1cec0f7073917f607a80208bf70b2c23045f98612130a2fbc4df0a090e661cc82688bdf013c05242cf8536009416782628bcf09cc3fb4095874210b2049c093012a06b22f2c2a304d90e761bc839d06bd178e253823303b9178606980408bbf006c03845db874209ba2e0c4690fad16ee121881c89870a9426142558486095212bc24304ad09a6122826884cf09141334581843e1e822bbc2a30ff515162c085448ad717bc2b545698bde15a2289c5770a2514de2bb853684f717e413d40018bf200022d1c5bb0b4516fe2ed85c08b6317f42fd45af8bfa16fa2b8c5fd0ae1012e301804a8aeb16c42ba450f8bce143a2c7c5e70b1d14362fb850c8a1717dc28545938bee16ba22dc5e508b516462f1845a8ad7177c22d45398bc2116a13dc59304f514362c8827a834715ac0d1404b8a72012a000c50d0001144e28980008a1f143c000450b8a1600023f9c22b0fe509861258260814f00d405340a9806a02a2055c035015509c61268270814b00d405242bd849e0af212ec24b04b909b6126826c86bf09441af425b8496096a131c24b04c5097e125825e871f092c1c747f784961fda300c2230c01208e15f8328826b0e9c09a48218b0a147a1c7c02705360b341c78262902f0a8c14c43858602205a1bbc377070a118240fc2450a3e14cc2c6802f00620104021826700fa08a43dac1290f6920760ac83710a211ed6018802f03761ed2291c5770a45206e15485990bbb149c01b45678346116c2ee8566824b053c0d6411d824a002408e481988fa134a40bc2ff08c115b60d185810ad920561e1848a9027147c293c5f90a4d2046125802704bd203e11881de8b9317bc2e4480d856a1182405c011023d15362dd854c8b6b12342f685b48b5317bc2d443eb87d60fa423044c386a2130a404c4df085d201e1188805894a0772401c25108c114be2bb852e900315042ad45698ad2068a3ffc2fd069a0d123e5c035009e1f2a261c4df068912ee25d84c308c11ff601c87af8f5e0fea3fdc3a104e609ba3fcc509084a140a3fbc02505360b3c12e47f582561e7a2e8c5b10ba1098601382608fe7126c20f84d88fe301a40e1c1c3032d1fbe01a863e8a63032c06482d4835300bc29885f70a3903960d481a501c916562ca827a8fdb16142cc47eb80721fa6153864d8a5e15dc2cf463f8462076a290c5e70a41173e2fc85ce8c03087c112863f0fb6193217cc6030c01028617c80d301411f9e2ff80388fcb14cc2c2c5f90b091f863f080368fc70ad417547e184aa17fe29785770b1114d62c785e70a6915fe2bf85810bfd158e2f785628adf180c2b74679843e088433c43c7878e15823efc03504161f1a2b0c12f0755145628a856103150b7e04082af05bd1efe03d87be8faf06cc3eb4235846a10b23dac14303461ed42a847bf81b2068c3df854a8fb708cc3ed47dd8902065a3e8c7d10121155e2ed85568fb700d425381e28fb315f42f6c5ef0bd9145e28b85f2820306f423481010faf123c0c485650bd5172e37e80b30e25146628c857e8a8317bc2a045ab8b56176c2e545658bfa158228dc51b0aca068a3eac57d0aab17bc2aa45c58c0617123e9c09103461ed429e47d18a8217bc2be45d98bb617622a1c4a108c1145e28b85428f9f129c23046698cd2040c08086868cd319c408286688f9b12740e847a9894e1ea22e9c1030285169630185a48a77174c29d47cb860602923e4c0dd01b606b23e3c4a503c10ba604182b505d11f1623f84d28f87088411f81a30f6a15e23e0c45d08be0b522c3c5e70b0d1efe2f7856884df093413747bd88ba117c169455d8bb615720e4c1c9092d144601c85290a22161c12b47bb8a5616b62e985ac8f73090c1b882568f6f04fc018454f8b62153a2d3c2dd08b6169c2eec5fd0bb9162e2fb858a8f6b180c2b247b38a4a1ec62fb85308a8f151c2fc85328f5f17442d8852c8f5b0c5c23684b08b7316ec2dc47ab855e0b723d4c23303c5054623883f302a11e9e21387a582660eb23d1c41d025a05ba0a8c3b106aa0dd20a4c151029206b23d0c1b103ce08e23cfc3550735) (ReplayFast.packedGroup 6 0xd8440b409d81ce18a2024c47b034d011e01e8529009203c404e852b0c1a143c023873b03221c2204ec0f10c46183401e85290a4a00d439188ab0ece041c33580e7013a18f2083c295051a1f6c3f781ce81e303c402481610e7503c6024803d020e059c034811702ee060404f80f0821306d43ea8142813f14943d880350e461d5c3b588ab0ece027c0cd8765095a039c33186cd0d2e1a0c36d8601077e04220cdc295050a066c243834f064d066e14a8285069a0c9c284806f030f07140cb409f8a4a00d439188ab0ece1dac3ab87b10a5a15d42e8802d030e0a1400284a909021f7c10282030cf206bc13187610486085c26f876d07ba0fec2868435013e066a10bc4810ece085c19187df0cf200d4391802d051a1ffc28380cf034e0ebc0cdc0450212066a10bc295051a134c25080e7039f03bc1a241af80de0c943e087c4834f071424b419b852e0a34308865b0caa066c332842f083e1db20cdc1b70942134c1878323064a13ac32986510cbe0d2c23885b4821306d409481430aa2146c068c0d1008103c601e85250f6200b430786290c4218bc3128633036e04a411083bf0286155c07881a2820f01240af873a809300f4296854f030e04240248217020e084c31c819b02c61daa0cdc3f1030218ca083c049042e079401e852d0a9e061c08483610a4a0a5c14280350c1a188c33b84110c3e11ac336849d043e041c39181d10ed615cc1ee83650ad60bec2864107830e00f4296854f0212012431182170cee041c336861f043e0d8414b8285082207940cd8675038a125c3b6876b088a0fc4339419b88d6222a083c66d0c3e087c23581e508f6222c33a4049807a14b42a781870212041c07c81af0c46073433a83c100920d8407c8285000a1da41b9876d104a066c3b5806f06e2098c3b04049807a061c296854f020e04240d7802d0c2606ec07c81cd0a5619d423286230c1a0d8429287b10a520a1401a8005082a1d5c1b981950336069c0d2806f03b605d433682630cd6199c33c8761039e04a41b3804886e70d8414b8285000a121c240826308221d841b8876a839b071423d8194835f00d439180f9052e059c142803d0a5a153c0c3810906c206042048481033606540e281af095205dc08385250f6215d4294802d000a1d5c10181cf039a123c03782630ec2090c1b98367009204a401f809d813a143a024c521005e143c07880490acd123e3d8860f0c4a18cc31b8129077e119424785e901e2146a10bc217042a188a30fc213041219aa2adc297050a0584207417f8ad2156c0b740f180f60102034c297050a07040878167032a05fc2428481081101960578722805b01940368069006a1c8c0468295050a03a407883290eca02cc01b861f0c52149429480d10f621484021802d119304a40da87c2918f113c263840e918b15540a148c3845e076a032c03500ca1c8a460c4d1081d14ae01a872280cb061c0468709008e02bc2958064839311e40e444cf899e11823f8c47b0fe122fe15485990b2e166c29387b10a4200dc020802f015a2146067808d01e501ce42882d300e5202e001880a917b0aa443680309177014406d80a49173064408d48b78192087245ac38b06fa1182453c64d113522761a482aa8b5f0a042d747af895a0f743d748638b32165c2cd85850b16148443182568a730f741f0853886d7229c1b548498f62162c424804285b7162c3d8826700820b6c44e43fd853e0a4c1fe832e91670e141934823815a208a458c383081522be23f82d490ef131c2054331866200ea408c2731021215604087aa90a700a442a47e98a4a14a43d8852100860104018802f0fa701ec114812903761f4a3d0c877005d1bee00d800900e91be615782c68b3b167415346f78fd200da370c29b04c51b7e054885301490806233848c83e707ec10081f30df51b7636f81f10dba079c37041f18dbe07ac0f886f68deb1e8401846df8dbe1bd40fb86f8915b180c01741a98352010a455c7b10bc10dae1b58256910f110444348a9810a00822d9c2f90b65229e3f682a8836711a40d947e78fce0952452c0b10075228e014826e9143008c038489f8792125a44ec0cf06851eee05b889b06631eec18f432b85de09ea0e3c5290a4e161c2cc8255054e0afc1a3832b05020cc20a9c1c702a51ebe3d7803c8c9b193415547b580860104018802f045201ec3da489b816e00da44cc7ed04a9104e05980368817102c14184128fab1f5411f422b8456136244bc0030022048a288c24b05360a62258c2430a2111b624f81d2863b11b418e84b0912b126c26c451788ce024428b848c9127124409d851a9123089411d488f844608ea446c2170fe121e62338878901f028c407488b837221e643c848c91130aa429bc5370085221e1f1840e910b0bf41528298910710e41544399873210e4440c58f055121fe2c58521058521f621e85d70b9317242d4839b08b20b72161c2ef0585216e42d85ee8aa7050c2a983748b5f0a4c20645538b5e154a43dc48b10f31f6411c45fb85a217ea43bc86d054d21d618180a88faf0a943eb47a18f421472425c0bd01be17ba251c413081a128c4254873898a0d4c1968293081121c6193886f87ce0f9416682c908c1167e3d085968a6f14dc2cf486d8a46167a431c86304d121a6434881a90d72014055458f8b1e166a434c0370a4a)) (q (ReplayFast.packedGroup 6 0xf42ff825488d302d43ac444582c610d6268840a87d30a7c26883e90863058c16f442b853e10241498326883f113445840338046047409181370036228403b808d057e00cc410825487f7013c0618023032201da1fac30d107d0fa6149832c855b09543f682ac87cf166444e43cd8c9a00da0cac4850329078e10d80bf03c50f262cd8212876b0dbc14a439d8a161472042c191023901ce042807286e7056c3d741f3837221e20bec46b02f907c60f981f086e30a7c439436b837e145a1b3c15b11490d96014881c869b090c41b41898762062218fc225035d037e06f85f8863b0ed43fa430989022232041c0830fc50bee1f4839c85e70d1c1964297852e0aa216fc29f11810a5e3f68256852b095c3f6888280e7020c1718072846b08d4214428d804622e2145c43b06d509861c3826084d7095441180368477090c3f040c5818a1f2a117c2ef0f7508660b48042842f160c2c487b10a461ed2109c349054d077640281dd07ce103a107c24f1005082621b82a884070c2442541e1863e16b42ce41d3853a20b20e8c13f1179073e177850c839b083c41c41b188620a2c21541ab849a00ac2fe41a788d612741f884ae83370cdc42a406d890e01b40e14189825a10743cf417d83fa0fdc257417588ca0f040de848a82cf06fc100409b80fa024204bc5ed091901a60da83c308d221ea02fc06901361a2c3ed86cf00be066c366817d02ee060432a86910d021b1428081b5025208943f986070c16155428c81cf03ca059c10b80f9075e050a02fc09b0d16017c3488671039a1a0401a87c70d9a07f43f786010fb61b3c04b8687031206c40c182390d8a15e417c87f2812f026c345803500be078422e81db034a19c400b8005012e047c0ca405f8ce2026c34587db0d9e0794348822500be1f7c36680970caa06d411c857905f2225420a81a702f608bc3628175083604cc36041a780be026c34582090c5e07943ed86cf0fbe1b3424d8691044a19c404b8655036a08e42bd85b1063a1ad4243857905f206bc44a8681030a108c22886c1034e140c35080eb0c8e09dc19d826b0d75025e04d868b0fbe1b343ed86cf00d20a5c146818302f21b14217868107ea107c3ba405f81361a2c3ed86cf0d2208940f280350d0e06c411c857d0af2158c17c8189030605e436286810fe6107c366822b094a084422981e30c5e062c0d581a500be015c04b861a83131a443ed86cf044a1a1c0d882390afa158c01a86550cd2084c0c486c908de1b3425284f703c608bc0c2409b8d2201a404d867103d200b410f8687036208ec2bc856f0afa158c0cc818908a6074204dc09b03021b1204dc0690136080c0e985790ade087c2be85ed0aaa08643e686cc84c7118c40a421989d61b240dc8219042a1a1c0d983c302fa195210cc16701f205f40bb86550d020f0c094814283a7087c0e7c17d047206d432a409b8d9e073c30585190c0a15c4219809b0c5e03bc35f85050432074a04dc21f03d6026a034c297050a00d422786c50812103426387c70d1601a436484eb09f21a4436786bf043e074c31781eb039e181430585710a32026e236823b013606dc32380e90c35073e0e781770d01074e01a87c70d16127c10f80ed01ce186c32381b70672136c3058519040608ea034c035052e0a142278409098e1f1c34584c5081a1b1434881b900d218bc07680e7019a186c323805700f600b404886870a7e079c234851480d3087c0dc803503d608ec2be85790ac617b42b782630e5a074c05b84530316122c34383c300d21952131c0b30eed085e01a81db03c2069422e8496842706f4343866908d20622102c4810329080e0f3802d0d0d073e20f849f0455073601a88c2835f126c26d419b806a083c3e3409f85f21362016c02d015a0a54142809f06a60cb426480350eae02c4391419982b21daa068c4631115027e01a8723005a02cc3b2409d89920cb2016c02d008f1774018402d813a00b4073862a805b03440da802d013a04dc002809f008e005c0cd823f0afa15042f686a90c2e190c102807b092202443568057038a11ec24b819901f2047c08483c502561a920cdc0d1036a00b404e817b0c2e19f4321812900f61f0a068c09d0d19027e3468601043e0894073863b0fb6189a04ec047033606ba023c04702ee0274300822101ce189204ec09d0c8208a433d4047805a060406880470c66187410180ef01ce027c35440d1837606d430a404782aa08140e680d1024e011a068c23f0af200d401e87230a4a146c3d880d0839b05dc016809d0c2a19040e6807b039d07360aa8047024e071423d8497042e03f4084809d0d1a18a40778213013e073210bc2170256098c0e682130c560f34317426381f2045c0848690842f085c08b86a107921b0210bc47b038a0734109862b113e18c2102c3af077e0f0c1dc80490c6e1b2434a86ad0da6039c11f827904ee09ac325857d04b2099435e85a905be1ae2101c1bb0c661a4c0738213047e19240e6857d0af201ec36b85ed1125073e0dd867b0d2a04a41798490813f00b4079819b035e045c0b080f9042606040bb8137013e00f20d7c137005a005c00286130c4606ec073866d0c0218f403d823f0afa15e42f685411126024433a8057038a11ec0d38199079a047a0cdc13702aa00dc29285270f62166402182a902d2041e219818481e3) (q (ReplayFast.packedGroup 6 0x1b9a1f2c3e506bd133e14f84c5110d13364408268897f0a9440444ad87c60a7c44244a3853a0e04139825e893f0efc432422f869208ba0e3c817007202b40e3434d853a09cc1a64495853e14ea0ebc29f0946132c2054147809e075c0a344698a12141424a84e3035910ae139842a888b1214230442b870e10aa168c2cb05a2128a21ac3570ead0a360c88023006200bc09b808d0bbe0a32042c14d070e0212167c7f7059e0e1c13b43e786560f9a215c0270536097a212c5990b2e166c286858510fd0ff62cc859b0a4e1614290803704aa018401743e98b360aa21efc26504ee210a1a6c38104b50bce0b1838108690ace14d832c83ab1d4c0ab8736815f02bc396405d80ba1d02058c5cb016202e437f40ff820a1d32078c4bf099d031632680388133047424b8572811f052c0a281ac80ff03740ea84ac80bb055c3ad403380661da202cc70502ae1c02019c033036200e4294858704ae1f9c12180590189016e26283530855016623880390a52148402d8524806700cc02e8059069a06c42348243011d01660d88243011e02b403f836100b2095a03fc099020d01760198107089a055403f834d02aa113412182b3015a0bcc12b825500c2017401781a90a3e05a4000818501fe053439e403380661c2203fc44501e201fa159c047006e04dc15942c38f62086207ec29f0816123c078832c81eb0a9c2cc85970b36149c2c285210ff6109412b8255058611c416083de80b714e401881bb00b603f407a408f902e1f8401b85290a4214942388047005e016c081808e80b3090c2c485850a46153c017803101f60164289408f811e03d21b8c3e3105d00ce01980570189002600d80090df603b403b435782c6102c26684a2865f151404842ad855209a428584170585085e0b1887683bb0a4c1974127807214a42c382570a4e1664292858b0f621f9c432803f054d03d609383570aa503163f4803880671da40aa8033020e031407a803700ae1fa207ac14d0706124422680ad016202e40118383023e03d42d781dd0e4a1f242f741dd87060dc2062c03302ae041c0628557006d0316226815703ca055405880b90e361cf424f80c5053e08c40ee40f1815a03c203fc07f06c2095c2c3859b054e0aa41a3843307d1041e0d8876a807f16442d5403380661d6c019803f029a0554083844d055a085c0568037056714943d885710085085e0aa80f9042e16a2156c08d0ae206a2083c1b10eb9012e25b8460807f00cc01f80570096095c45685830b121ec429180c9808601043e980308097012c0568037008e149c081854e809711340aa83610b5e015c064810701fe040c02386f5009602cc06785ef0e41041e3a2854f0a4e161401b841304aa1c7418c82b30bdd03261b08099889a0dc201fc15503621d1c01f82570b0616242c387b10a46166c0218031055205a409b8106807f015c12180ff0206011c018809900961484397859b0406084c3be4033807e064406480f902aa00cc1b0885d0a9d00fe01f80c9055a095c179c5830b12161c3d885230b3600bc1538041011a0d1c28b42ad8b5a0d840aa82ad006e149c2cc82a9086621da156c0570e9a03fc081854880ff134414f844500fe0ff42198293057e0bcc15645ad83621dca03fc4d1053e104201fc07f007e095a2cfc7b1008500fe0aa80c90b0e166c2c485230b061ec415382a9068e10cc0178851007d0ace15380cf0b3d012e121804b0062147c2c280010566095205dc44d105501fe02b807f0fd200da03fc36102aa06c403f852d0175152612180310a3e14842c280010b360954159804b07930c64153403f807e0e760188169026e061205dc74302061dbc05987290062080c29083c90ee101fe1b081550362090c21a807f01fe040c1ce407f83621d3a025c0310a3e000437a809900fe02ec02585488a5b113443b439d81321bd4296872881331bd40188099073910d6226843487fb13441fe45ab84d2099c0208043025a1e7c2d5819a8b53095c12a8361057e20ea2cec1710b39030e06185ee8b3b05cc0d6459180861074134457588760aa22b9c20b0151153e28f85330f6914e601c8813005d02160af8084836306c40ac8538836316ec0d84539851614e421982a907af165c2a7859a836300e429485210a4a1ec414587b48293114415183a107ae228c0d881488ae305a40c243d788a20f5a2b7c3f50155159e44c82a88ac720142f1850486e702e41b945578a4a14a42a7c7b10a421ed229cc1550a7205a40c28137117a00c41f986028a73222402183f30fc90f5e15183a10bb60f5c451802b092a06b40d8c17309c206c228bc0cf01e509ae293858504d500f6193832d057e02b401e40c78606031c19644ad818212b202dc05b005d136e12880f700410bde1f082f70a19109e26d85b3069510962cc859b106a145a1efc3df0a710f4e212842707a5142e28580308a7f01f43d5450b84ce09a4017807d0a1514b606780c48587090c2c582c30a1914ae1d382708a2f16642cb859b10c616142c5852104aa095c134883d0061142e3d585ab06390abe15785910df1016e02d850a8a2b0d542e3839a8a1f07e42e04147818602a2092c1470249132602880aa895b0c0c053449f8606215a24ec1191099125e00388448923052c0c7811c891f0a04149840e87fb0a7c20583fd082111b615a82d2807b) (ReplayFast.packedGroup 6 0x10241f887988033025c35583470c9e006435780630d6213cc34786b3036a089408283950d4e106c1dc812b112a0a9c30386090b3215542ec858502861ee421e410580321abc03186b10d1e13cc35982250936193c04b86ab036a041411c857905f21fcc26c867f083611cc353410580c61ac4347834703fa1faa031c01909f21aba00cc64f012e122403183d90d46006408286b081ff1a1409080fe820b1aac27781750d660e542f4831d0d4d006635180970d560f0c148827f0952098c1f884090bea146400c868f020a05f425a86850cde1a2410385e280331aac359839500321a9c20d879c80c71a3c32781bd012e1aac1e18251049e018c358847d09de1acc11280690bea146411c85a908c212e4080c1e508fa04043428117075619bc0f486888203079423e81e703ea1a243378407075501a6245846705a61a6a031c1bd09121aac128801f0016093c009801d0952098c28085eb0bea159428c84b50d12129c3e783b309061a1434d81f900d2040403182230cde14ac322820d101d025e0c0864f078e13f435784fb09ea1a3c35886b30372126c04b822b02f219fa04bc463012e181a0c0c4fd0d5e06f40c084fb0d62118c27a868f0d66089424685f50a3208e40fe81f90cde1a142008116830313f435786a309f61ac4347817d030219ba098c3af04a2093423e82eb026106762408460813f027c0ce42d983ce160404fc77b0af210dc04f42d38496093c169406b80d611fc125824f064a0b621d4c5a50f5504c6128824f02620ef41ca847d0a850e56128824d00320ea218ec5c508360c7208bc117072904ce2c5826882630eb432c86d107861b5200cc291001600640098287003a0934099813108510bae2b082ea872b0944125839487670944127844485d70bac36883b30d8d0bae1dd83b1076e1b2a088c3cf022104be128824d025d021e147824f050e093417382eb010e0d12176c24f049a021c17641bf837e1232115c42304550446148827f04a2092c22f84770222103c1c844d3883a1e7225ac1b5043d11ce1d78251049a1e941e284150d4612d426c421f843e07b411c445f84a2092c22f409d81960272031c47300c50c1e224830689a3058c463419f83fe067a1bcc379108d0c161c3881080570a8c015428185020c12264c29f0a150f2e128824d079511e6125824f08f20b621e3c251049a1a9c1e3864e890b15342af4395890a0e52232c251049611dc1ca440584961d821dec54708090b4e23f82d287771b541de86c2875b0eb41dd86d8841f1284107445f88ee0e4a1ddc3bb0cb9117601c8527103d115e43182a888ab1ec42c58590875b0edc1dc8660825f04bc1d644058d8e195c1e186ca807f00fc01b43f7806a0c0c24a43c187821b7a1f5c4e710c10f0602a88b481b7036c264430b815a02bc185880682fb040c1fb846b078205d42f885eb0b7e16c41ba845702f90eae25284d28463118c2464215862e08f20efc4071031028e051823103bd043e10a810e842308341084101878604021cfc1b9047e1f64232409b80fa026c29e85450b4a17d416e8455091909c642982708567117c22e87c105660b5a099c429026610ba1bbc29d071a10321afc15700710c0614e825c826304c41d5825100410bfe1f1843f08510b36263819102ca22da04ec3530139096e14d82ff06020ddc12d82cd05120a4c1c2839f06be0044137438f90a201020c5c027071e0e1c17d86e1070a0b241f5851080c7018c0c543ff87fe101414c41dd89a207722d4c4b70982083a2d3c12d08461e7a068c22101a107861a482ef03c10cf619e816909aa10ba2cac86f10610ab6109858b055915fe3018030805700ac1d3826e8aef0d84418454987c6110c218451b82b200e21b5c3b905510c861528441101108b618b822c833f0184068819f06d5061e23d81868423028c31f4089811222a20efc21103bd0b4e19082d2884f0f742ca4339829a0472120c3f30552222428988bd0b2e04a40dd87b1048201042a882df845201ec28d41dd83ba0b7a116c49b067208b421341af867208b40d7452b8c5618b401044b587e212d421e40b180560a8c29540af8aee02c405b80ae83bb0a0c0ee433b867621522a3c3610a92151a2bbc0b5016115261e083bd0cb9151e33086d9077e1b2a0cac49d032912ce05984b28a1f105c13441c18b06161c3d8858b0b3601041338337054d03263d885210191043e08781c088cb11941de848a87970f2c2b044b58bb21822259c413007f08ec40b881b0a4e00fc2cc82a6804b009425140a18142151c2f04453816e1bda16dc2db0526212201fc5250b161ec42a4803e834f07b411c857f034d04161e081050a1d090609485d283830704102423d8966114c25a419d8482067411e453b887622221bec37d0a7515ce027885a842f113c10b457188f211b220fc161083d098e0de826289d3008c42f423789d208da2abc2030e55153e0aa81c68a931494294858b0b0e09a41d882568a7703dc1f2c3a507c9142e262848f0a15145e2a580d88a270aa4436802e829309cc0a4430d8aee000c25141f3844a07ca0a3c30d028d142e262884e89c70ad4136435d8a6616342cc859105510c1e1a885f6860b0c141838293054a137c2208887081a10a426085a683e3131c443413182620d741d541ef8dba07c40f786e303d21b920f7c1f503de)))) (q (q (ReplayFast.packedGroup 6 0x10c1a582290f4615742db419582de036624280d883130a742628353091e21c420740fd8592216426e850481f70a9416d40e98a3a148422a83e880f31ec42c580fd00810006019873b0ed206543b08245033606240aa815901d20aa410982a7086603dc21e81990bae04dc09e80fb0a8206140b48043035214cc2938001113601e4048419b8312055c0cd8381042e1d620cdc1590edd06660238031016604bc28e40f7848a0d742938037062609ec20c8417008614d413440e981d203da0cac769032a0664179818902ae1d5a0ccc195089a06240aa81d5019613220cac199031300e443285391082149422a813d02721ec4021801d803a010207fc381089a03fa0c0c245030103fe07f805a830314342c5850e82fb1e440bdc3e3064105de26184be82eb037c3c941678aba05ba098c5330b1a04b2097c7b10b1604b6020804304d2099c114812d010203642e4854a8187013c2b785e30f9e0fec15b80c2813722f4095809a82430a6c0b081d3071a0b244378411097a01aa005c00b07fd02260058088822f002c0ca4111801612b2087c00b0939042600584e8820b002c14c402180160082081c85d0b1904062d7880681ff21bc225883081fb0cdc13340e9848a16642cb87b10b161154021804104d2099c45e816b084205b4040813d04f6073c07440f7848a16642cb859b0f62162c2908043008209a41338031025a08a4040813d0ad215b42a585cd07360d6413d832b05ea0362074c56905ea145a069c34908a5034614b85670552115c26688bd06aa11c42cd812b0a42154c0dd802e81470554267409f85ee0aba04dc2970ace11c428a4097848a08241ee8424810f0aa443182a9117a0a5c2b384cd0b2e166c23882c506aa162c290837504ce00bc2e1807d03760cba041c2a9052e159c26685970b3611c41aa858b0a420dd4133802f0b7a01f41d4406f90da084a00ec07b003901b621c81d080d7047c08e80f7090e118201dc347053e13141bd844f07120e1419680ad064e21bc207815500760e0416488590a4e166428284dd0ed2220c3b6403d898a0a7c07e8155007a071c149857680d3034c05987b280c7120c406405790ea082c063401f86d609a200ec22902fd002e005840480330a9c2c782688027158c055400b8016092c12682748017018c00c805709e2006403180570d1e1abc0dc84ed0d62002c00982310bea146400e8645111e07940fc806d0d09007600c806300ae03a400540138d5e1ac434781b90d3e1a6c18b82010bd217cc2d285b90d361a7c127824d06960ccc173869d033603a4322400b8d5e1a3c34f84ed0d62118c00f800b049e004c00e824d0c3206fc2f985b900d21a6c18b819f069614ac19980e705ce191419b869c80d31a3c27686b104a2093c03481f903da1a1434484870f9d01a6357868f09da1ac4068817b0cfd015e347869f0d6601a43578503037201ac02b869f0d660a3c128824f050e09340f9869b01060d0434e833509761de2035c69f0d6601a435781b9051e093c143824d00de01ac34d82010bd2169404383090d0a079c34480a3068a1914173833b0d39021e0f2828f04fe007c0058013003a14ac19481f703f607ac342866f0d12120420183aa80d7079400f800b00260074035806d0a5607dc342406f8d5e06e402bc61900de11fc359869f0496093c04382d70d3a015c19a809a80df186435786b30d3e1a6c0b380870bd21a742d283350a7d01a600f800b0026007427b86b100d207940fe81ff03f207b4337852b0d0a1a240c3806f0d3608b4108864480d313dc35880690c16146430285b109361eb434d8891036a06dc327861907a20722034c31f035e0ccc19a864505da1a72031c0190d1e1aac03185050a0e11d4359822504a2007c005824f002600742d484bb08c2126425284b90d120b6434281c5040a061c07c805700d21a8c04f810f03d6193c29581b5077e04243f8823f03421f4430c406982021d5a031c0190d3e1a3c148827f04a2007c005824f0026007403186b10a1201a41f68409022211dc32787cf08c206d4344849903da087c2bd85b1095e085411e846f0d360c3c18d868508f201bc295406980321a3c03185090d620944125824f00d2044423b839108ca193c3e783af078a03e40da86890d4e087c09588c50af901a603180190d1e1aac28486b104a2007c005824f049a1a8c1f8846b00d2193c0da83bf012e1a9c3d3867f0442069c34487cf08f6124c07f40978d461aac32783bf05220a1c1cb835502560f542a981030cde05dc33f842d09a501a603186b10d560fc400c850907961a9c1d881790cfe062420e85c50baa10f2031c68f09d61abc128824f041e12ec24081310d0a018c0d985f50a321602031c5e30d11006604b801900c61abc08b806903721a3a034c68f0d5e1aac359810504a2093c28080690bd217d42e285191122043c34484a5024206743424121821e1a2425281e50d660a4400f800b00260a1c00e81f703ea14ac3378323039a077c217867f0d4604bc2d386a6821f079c0f48685021e19ba08bc0970d56006403186af020a13bc358868f08c606e424585f50a32007c0058013003a03bc075852b0c8a07fc447410584a209341d783b70ac21a9a031c06309e61aca031c06309f21ac2031c097050e0a4400c83cb09aa10a435586a7083609fc25481110d46) (ReplayFast.packedGroup 6 0x6400682a3008e0df4221838b07ea0114018801381ce03bc0094047808a110c0b0840b0b5e0474023801982e6037400c4047811e201406d404588860584003801b00a2015408d8123116a052c047859d07d500c6006844302c20df4014838b07ea0f0405480a503b203ac2b140158546110c00681610b460df402780bd002a00a40b980dd0716030c43040298202102a00bc44302e6061200ac04f0046058400a807700e209e4174826d002200a4047811a802b013c01a8193031e0fd42b9880710a6043c205400d800200543a5800d002a0c341d780330e6d003600a8045014600e429287b1002e00c422183f70e3e010c2f08169001a1d22018c44305460a7c1f1825300620554443882909960d841c9825706b6160c161842c8063011c3a6401781020e241bd8385092a001402f4015808a005400b8001075e00cc07f877e802f005402280010a92015c01c85290a421edc03f4015808a152403e8015012a0c340b481d50072167c29240158a92105400a83ed00ba00e443285250a521ec4290843d0baa010c018802f008204f409c82de802b04fc0518840801b005c088800d002a0bf415183e3053e218421684e5074a021c2658389090609e4193833f0bc9005e0888017001a00541f1829f0812132c25e83e5010f0bf423082e10bca0af4164827880fb01f40194045808a1cea023c4b1093e2102022c765008a01bc2218045027e0ebc03282a307c6105402386f50062210405680cf0a3a021c0aa87b1068e010c0b4842d074e03cc0a98184808b025c03282a307c6110c1778349082a034c10987a10b2e166c3d880450a42010c06a80d7006204f409c8091100205ba04bc065054600cc04b830d07420bfc26f8782812f00cc1f18785053a05f40b480430a66149c01c84d100b9021e3d082a70b32165c2cd85270f6214842098041008600c403d822902720652022c7b10b260cf4022406f80de1eda03fc0010f1501f61b784cf098a153a02bc0570e7101e6070836480d702c40d6406580021d8a02fc081088201e41a984c501fa0c0202bc1570ea900fe0f1821c803f102c2d7886a803302ac2f1886080030994000801900fe007c01f82cf007201f404b808502b61d6200fc01900fe000401380f9010e0a6c04b83af070e1b84164803f08ba00dc00f815502b602b415482a704120fcc1a3805f029a0ce43ab849700d6015c04c80650e1d02661c380270dc20b2417d818b051203c4159409780fe007c2ba8768810f01f43b2407f80fa09940008019007e007c03f82cf00720aa40aa84330f1e0e340e9829d05a101fe01f8037003e0a9c1a3803902aa02b400c8001010e025c14d809f070e026c05a80650ef601fc18180c71176049404c409f8032025c14d8087007e007c1538347006e0004013826504ee097c12e837f0592026c05a80650ef603c4063409b810e1c5a04bc07d0ede021e01f801f00720aa42198155003200040e9837710de000400c81d3007e00e40aa838d003e0aa4219840b08fe00dc04382d5057214b4185408780320f7c000407d803200041228087007e01f401c801f1136104c05c82a9054e084c21980f70626026c2ba83ef012d026e04d809f071a074c14e82cb0869027e3cd82030e69026e38c8715071a085a043c245082a021c03e80b3007e00e400f82a90aea0a9c10983ef0626025e13d8130810f0064000803f003e104c10985a302ea1cc2041c035009e009c0af8191028e136c1bf8896807f000407c85250a52149c2c585210b3209a401882a90772207a00fc00101f2165c2cd87b10a42010c0208031005e04a403d82290f6a06ec0d1839902cd00663b0800101f200641458096803300fc041810700660064431801f0a3e00c2041c00101f2034200cc58504ae0d8412a84710a4e00e40aa843301060c3c00080f9048a0a7c2d7840d04d60f6c1a3827b0f420064158806102a216841634083810e1e040418106812f049c40f824110b9020e1f680830066218c00f80310afe14741d88132803f007c1df8102810f0004043807d015a02cc04d809702be032404f828d0a3a148407487b10b16166c3c482130aea04b2064c0010136057c04b807d016602b40438415013e0a3428e85210f62162c2cd82a9054e084c2198347025a03ec2ba8786813f01f405b80870e0d026e03e80b7010e066c1a482130f42165c064859a812f01f405b808701361c1a043c03f0966067c04f80870516025c1208199025d021e04380f4813f160c2cb83c904a901f600080f910d200dc40d85250a52149c2c585210b32099c1348031005e084c09581bb00fa050c2a885c50b4a0b7422c82f103020e6a043c19d000203e4043831306320d2412a85830b12162c0c0852304ce09a4018802f10ce01f4095887c81370b340004083800203e412282a90ace0a5c26684570b2e0ff4238809b06aa162c041809f04cd03d6153886301e9067e3f383190fd5067601b85250a4e166429485870a42205c156823a828f051c2fd83fa833702e405b80b30ef2155c38841998382095a06cc4ab06d20fe2040c29f08820dc203cc441053e13141b8835307120dec12c88b280031cec00088690f6e04fc28e8521117a1ec42c5859b04d2099c03c80b304261bd40218081045203643d14079800204fc3db851d0a42166c153858b04d222f43d880790dea)) (q (ReplayFast.packedGroup 6 0xc00c800b0866006c14d80090055006e0b1843110de032c0ee400b8f1e007c0b1843300160094153400b82c60d1c26385090a0a0124005401980061d9414d801b0ef600ac1d783050bce00b401783470042030400c402f806e0d7c05a8702805b1fac153815707ad00ae3ca84390f3100962cd85210b2e1ec41ce8042803710cc00d818902aa1faa010c5290a4214943d8838f005d000e3b587650006006e227803b0b2a016a001c2ab0b32149c01c815500050066398871701421e4a001c44f031100063b080030001003e3b4806d0e75000e00d8019003601940018757017200dc293859911061da2001c00f04e60c3c01080030e7e210c3b8402184e60084421876a801f03e418780210ece000e22883510ed60a8413984a3000609b413782e505c20e8c007846880430d24177876b069a009415f8021045e01641984021816e02e4382401b8042006c21b802b0ed215d429d88bd0a2616642cb816b02da050429387b108261efc020402b886e0f741a4806907ce227445380c5079a16642cb815502b202b42e787b1008601040b4816b02da033c06a802b01b222f42898137028202340c280f309ea091c12488c90ada1a6426b845a80571d3438680830e4d006e0108065061e006c39d843707ba056428d80c50ffa14bc1a3834906360c5c18884a90f66109c06787670542114428486350d6e124c29882b7056a0d0a010c021005607943b482a910ca01b445e85130b32165c0ae81410a4e1ec42ac889b0082150403d8090805710e43b4402180ca1dac00fc44d04e60a741a684a30702058c00180bb09c60d5a000c76100021db200dc30505060de41c3814d04e6098413e815f010a0ce440587c104da121c406401382b61d7a000c0070036000400981490042007c3a7806f0f2500860038794800300040108763005305243b4401b8036008e003876a803f001c06f87310166104c3d98525019e1ec410c801e803700843b4801b00c900862ba843b0a7600842cb88bd0f6204ec0a0804101ae03540bf40218aea10ec29d85990b2e144c45e85270f6204ec2098041045201ec0ca401f889205da00dc44704e60e841c3814d07a9006621b83730ead005e1a9803c802b22ac2928366802700043c6401185360026004809c801f0094457834c801b05841c681d30592075a004c27304b5001e032800d000e003c21f82a307c60e8411a82ff070602541be84ef09d60f4c004814f024a0b8c138400f800e107c0064007801a0584267800d000e05940f88007098e1104006800702ca102c0078119021a0634142801109ba138445a88530042014c15d806a80230124280400f800e00340b2821d017e086c3d480ef0a09002e10d8233094e00fa004c50909ba20ca003c00d02c2001c00a8013019a00240338113031e005c429802d022d00261518443003600340b082a30886001c00980cd001e008c2d1801507160df4004814b028a214c04980750f7a018c005400980460a8c0c2811b01ce03b400880090032072c2ce846d011500662b8800a8027004c00a8035001a110c0b0818502d200c41a3830705021f5c25b82e11169004e0038013001a00541c581610886007c08981c3032e0614072816901e60d1c0184013888600340118015003205841518113002e063c2d1818502e2004a00fc00d000e05842d1844305460064057801f02e621842f181ef0ef200a403481e10e560b1437e401f800e00340ed80190546110c0b085a306fa07bc3bc802b003e052c04788530089007e0b0801e8057005400680070546110c0b085a30ab6007c0a5810b022a023c42980890015007e0c2816900620d240144019801a0a8c22181610b46006c011800f00e209e40158092802b001c221800d02c2209c20582850f8e006400a80cd00461244023800f0356007c0d6404782e6038c11b401f812601e200ac019001a110c0b08827050a0a8c2d18047003e00540c384df06a2141a00ac2a309220052023c019001a058408e803582f205ea00cc007001a110c0b0840b0b460a8c00c8047003600d2023c0af019a1f1c0c3848103861f7407280f309de09e437486ef0dd61bb437986f1044e0e7a01ac00700320034221816108161f1c2d7837d023a00d40474045898212dc23082e3001500d605780cd0546110c0bc886103de12843bc84c108c2014c17182bd057e0784014c71301421cb200cc4430546006c00c800d02c212440118827050a110c20585a306fa003c42981ab021206b404980e701160b8c01486fb0326012a014c47f08d900661518019003f110c00dc17309c2218200cc00d0546168c0b08491104e0a1400ac015001f008c007801b009a023c08d818f035a167409a4015804606ac009c1ad10a601cc005c27904d9001e06f80350546110c006816106fa005400c8187003e004c003801b00a2023c08f838b07ea0614005802901de1fe2018c537054d00a600682a3002a006400f8443002601440478161000e006c0c2803506fa047c1c583f50016061c3fc800d02c2005400c82a3003e004c003801b08860144047811f006a0df41c583f50016061c07580a70bc6140200fc1610886069400b87dd0226102a009c18708860df400f838b07ea004c01a82a30016110c05480a50bc603ac27f401f82c200a4073801e80330a8c221800d06fa0114023838b07ea) (q (ReplayFast.packedGroup 3 0xd8c1b6859910ca159c2938037000a02e4160831504f60f840ae856b0ab1001601988830b32149c01b84390ace0a541b083b5015a0afc21c886502aa22f42898137011a018439e883b0e15000e0d880018ec200040328023005210ec20a853b0aea144c45e8597037604ec3d8801c80031d8403280010006002c3b2876d05fa0a84002800f00121daa002c0050ed5002e3b2876d069e10dc45f40058536128c1a6800510de0412004c0270242060c006400380ca000400187650ece002c0098009087600443cb4013802610ec3cb842b06a61d5c3a880150a361ccc06080208027004c432400b886e00261a988be8007) (ReplayFast.packedGroup 1 0xc0008107089e005a001c0010006001c08340038eda000c00082430066220c1da8439052a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13585 : (runProg 6 (evenMask 217) (s13585,get4 s13585 0) p13585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h44 h72 h80 h85 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u88 := (R (R (R (R (R Z7571 u21 21) u24 24) u44 44) u85 85) u108 108)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u4 := (R (R (R (R (R Z6811 u21 21) u44 44) u68 68) u85 85) u108 108)
  have u6 := (R (R (R (R (R Z6964 u21 21) u44 44) u70 70) u85 85) u108 108)
  have u7 := (R (R (R (R (R Z7100 u21 21) u44 44) u71 71) u85 85) u108 108)
  have u40 := (R (R (R (R (R Z7605 u21 21) u44 44) u85 85) u104 104) u108 108)
  have u2 := (R u6 (R u4 (R u1 Z36 1) 4) 6)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u39 := (R u40 (R u37 (R u7 Z1962 7) 37) 40)
  have good : Claims4 f s13585 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1517,Z2792,Z3880⟩,⟨(R u27 Z531 27),(R u101 Z1891 101),(R u121 Z2979 121),Z4398⟩,⟨Z894,(R u101 Z2310 101),(R u128 (R Z3312 u96 96) 128),(R (R Z7202 u21 21) u85 85)⟩,⟨(R u88 (R u72 Z1243 72) 88),Z2579,Z3620,(R (R Z7748 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z34 65),(R u27 Z1558 27),Z2819,Z4126⟩,⟨(R Z640 u5 5),(R u101 Z1995 101),(R u121 Z3132 121),(R Z4566 u36 36)⟩,⟨Z933,Z2367,Z3353,(R (R Z7321 u21 21) u85 85)⟩,⟨(R u27 Z1374 27),Z2626,Z3712,(R u27 Z1374 27)⟩⟩,⟨⟨(R (R (R u7 (R (R Z322 u3 3) u5 5) 7) u8 8) u39 39),(R (R (R Z1632 u16 16) u24 24) u64 64),(R u128 Z2887 128),(R Z4210 u96 96)⟩,⟨(R u80 Z701 80),Z2122,(R u128 Z3195 128),Z4674⟩,⟨(R u4 Z1009 4),Z2429,Z3434,(R (R Z7497 u21 21) u85 85)⟩,⟨(R u91 Z1422 91),Z2662,Z3780,(R u91 Z1422 91)⟩⟩,⟨⟨Z472,Z1762,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4304⟩,⟨(R u80 Z757 80),Z2207,(R u128 Z3246 128),(R Z5091 u96 96)⟩,⟨(R u88 Z1134 88),Z2541,Z3564,(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108)⟩,⟨(R (R Z1498 u85 85) u89 89),(R u37 Z2714 37),Z3839,(R (R Z1498 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1532,Z2800,Z3884⟩,⟨(R u91 Z558 91),(R u101 Z1895 101),Z3052,(R Z4476 u36 36)⟩,⟨(R Z908 u2 2),(R u101 Z2317 101),(R u128 (R Z3316 u96 96) 128),(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108)⟩,⟨(R Z1329 u25 25),Z2584,Z3641,Z7766⟩⟩,⟨⟨(R u65 Z129 65),(R u27 Z1570 27),Z2853,(R Z4146 u96 96)⟩,⟨Z669,(R u40 (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) 40),Z3158,(R Z4574 u36 36)⟩,⟨(R u27 Z941 27),Z2377,Z3375,(R (R Z7329 u21 21) u85 85)⟩,⟨(R u91 Z1381 91),(R Z2641 u123 123),Z3719,(R u91 Z1381 91)⟩⟩,⟨⟨(R u1 Z424 1),(R u37 (R u1 Z1678 1) 37),(R u128 (R u88 Z2894 88) 128),Z4238⟩,⟨(R u80 Z709 80),Z2148,(R u128 Z3200 128),Z4682⟩,⟨(R u88 Z1022 88),(R u40 Z2437 40),Z3451,Z7526⟩,⟨(R u91 Z1430 91),Z2681,Z3787,(R u91 Z1430 91)⟩⟩,⟨⟨Z497,(R (R (R Z1788 u3 3) u36 36) u39 39),(R u57 Z2950 57),Z4318⟩,⟨(R u80 (R u72 Z808 72) 80),(R (R Z2219 u108 108) u123 123),Z3257,(R Z5128 u36 36)⟩,⟨Z1148,Z2552,Z3575,(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108)⟩,⟨Z1502,(R u101 Z2738 101),Z3858,Z1502⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1536,Z2804,Z4058⟩,⟨(R (R Z588 u16 16) u44 44),(R u101 Z1899 101),(R (R (R Z3077 u44 44) u59 59) u64 64),(R Z4530 u96 96)⟩,⟨Z922,Z2332,Z3322,Z7238⟩,⟨Z1350,Z2588,Z3661,(R (R Z7823 u44 44) u108 108)⟩⟩,⟨⟨(R (R (R u4 (R (R Z164 u2 2) u3 3) 4) u8 8) u36 36),(R u91 Z1591 91),Z2857,Z4170⟩,⟨(R u6 Z679 6),(R u57 Z2070 57),(R Z3181 u64 64),(R Z4584 u36 36)⟩,⟨(R u91 Z977 91),Z2381,Z3382,(R (R Z7380 u44 44) u108 108)⟩,⟨(R u27 Z1395 27),Z2648,Z3756,(R u27 Z1395 27)⟩⟩,⟨⟨(R u65 Z443 65),(R u101 (R u65 Z1704 65) 101),(R u128 (R u88 Z2903 88) 128),Z4278⟩,⟨(R u7 Z735 7),Z2163,Z3204,Z4696⟩,⟨(R u88 Z1033 88),(R u128 (R u80 Z2471 80) 128),Z3508,(R (R Z7550 u44 44) u108 108)⟩,⟨(R (R Z1469 u21 21) u25 25),Z2691,Z3816,(R (R Z1469 u21 21) u25 25)⟩⟩,⟨⟨Z506,Z1817,(R u57 Z2954 57),Z4346⟩,⟨(R u80 (R u72 Z821 72) 80),(R u37 Z2281 37),(R u128 Z3295 128),(R Z5154 u36 36)⟩,⟨(R u88 Z1181 88),Z2560,Z3591,(R (R Z7624 u21 21) u85 85)⟩,⟨Z1506,Z2764,Z3862,Z1506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1546,Z2810,(R Z4084 u36 36)⟩,⟨Z619,(R u101 Z1904 101),Z3105,(R Z4551 u96 96)⟩,⟨Z929,Z2342,Z3339,Z7290⟩,⟨(R Z1357 u89 89),Z2600,Z3690,(R (R Z7830 u44 44) u108 108)⟩⟩,⟨⟨(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),(R (R Z1628 u24 24) u64 64),(R u40 Z2865 40),Z4182⟩,⟨(R u6 Z691 6),(R u121 Z2100 121),(R u128 Z3187 128),Z4610⟩,⟨(R u4 Z992 4),Z2392,Z3401,(R (R Z7492 u21 21) u85 85)⟩,⟨(R u27 Z1401 27),Z2654,Z3762,(R u27 Z1401 27)⟩⟩,⟨⟨Z460,Z1752,(R u57 Z2926 57),Z4296⟩,⟨(R Z747 u16 16),Z2168,(R (R Z3233 u59 59) u64 64),Z4712⟩,⟨(R u6 Z1114 6),(R u57 Z2499 57),Z3530,(R (R Z7582 u21 21) u85 85)⟩,⟨Z1489,Z2699,Z3829,Z1489⟩⟩,⟨⟨(R u27 Z515 27),(R (R (R Z1870 u68 68) u104 104) u108 108),(R u121 Z2975 121),Z4374⟩,⟨Z883,(R u37 Z2291 37),(R u128 Z3302 128),(R Z5443 u96 96)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z2571,Z3614,(R (R Z7713 u44 44) u108 108)⟩,⟨Z1513,(R Z2774 u38 38),Z3868,Z1513⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1525,Z2794,Z3881⟩,⟨(R u91 Z548 91),(R u101 Z1892 101),(R u121 Z2980 121),Z4414⟩,⟨Z896,(R u101 Z2311 101),(R u128 (R Z3313 u96 96) 128),Z7212⟩,⟨(R u88 (R u72 Z1246 72) 88),Z2580,Z3632,(R (R Z7749 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z69 65),(R u27 Z1559 27),Z2824,Z4130⟩,⟨Z647,(R u101 Z1996 101),(R u121 Z3136 121),(R Z4568 u36 36)⟩,⟨Z934,Z2371,Z3359,(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z2630,Z3713,(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩⟩,⟨⟨(R (R (R u7 (R (R Z323 u3 3) u5 5) 7) u8 8) u39 39),(R u37 (R u1 Z1666 1) 37),(R u88 Z2889 88),(R Z4214 u36 36)⟩,⟨Z703,Z2134,(R u128 Z3197 128),Z4676⟩,⟨(R Z1011 u24 24),Z2430,Z3437,(R (R Z7498 u21 21) u85 85)⟩,⟨(R u91 Z1423 91),Z2665,Z3783,(R u91 Z1423 91)⟩⟩,⟨⟨Z478,Z1763,(R u57 Z2947 57),Z4306⟩,⟨(R u80 Z760 80),Z2211,(R u128 Z3247 128),Z5115⟩,⟨(R u88 Z1136 88),Z2544,Z3566,(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108)⟩,⟨(R (R Z1499 u85 85) u89 89),(R u101 Z2729 101),Z3840,(R (R Z1499 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1533,Z2801,Z3886⟩,⟨Z560,(R u101 Z1896 101),(R (R Z3074 u59 59) u64 64),Z4490⟩,⟨Z913,(R u101 Z2320 101),Z3317,(R (R Z7221 u21 21) u85 85)⟩,⟨(R Z1330 u25 25),Z2585,Z3642,(R (R Z7778 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z130 65),(R u27 Z1571 27),Z2854,(R Z4150 u36 36)⟩,⟨Z670,(R u40 (R (R (R Z2035 u8 8) u38 38) u39 39) 40),Z3175,(R Z4576 u36 36)⟩,⟨(R u27 Z945 27),Z2378,Z3376,Z7343⟩,⟨(R u91 Z1388 91),(R Z2644 u123 123),Z3721,(R u91 Z1388 91)⟩⟩,⟨⟨(R Z429 u25 25),(R u101 (R u65 Z1692 65) 101),(R u128 Z2896 128),Z4242⟩,⟨(R u80 Z713 80),Z2152,Z3201,Z4684⟩,⟨(R u88 Z1026 88),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3463,(R (R Z7532 u44 44) u108 108)⟩,⟨(R Z1446 u96 96),Z2682,Z3789,(R Z1446 u96 96)⟩⟩,⟨⟨Z498,Z1799,(R u57 Z2951 57),Z4322⟩,⟨(R u80 (R u72 Z812 72) 80),(R (R Z2220 u108 108) u123 123),(R u128 Z3291 128),(R (R Z5138 u36 36) u96 96)⟩,⟨(R u7 Z1167 7),Z2553,Z3577,(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108)⟩,⟨Z1503,(R u101 Z2740 101),Z3859,Z1503⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1543,Z2805,Z4062⟩,⟨(R u80 Z592 80),(R u101 Z1901 101),(R u128 Z3089 128),(R Z4538 u96 96)⟩,⟨Z924,Z2333,Z3327,Z7242⟩,⟨Z1353,Z2591,Z3663,(R (R Z7824 u44 44) u108 108)⟩⟩,⟨⟨(R (R (R u4 (R Z167 u2 2) 4) u8 8) u36 36),(R u91 Z1592 91),Z2859,Z4174⟩,⟨(R u6 Z680 6),(R u57 Z2074 57),(R Z3182 u64 64),(R Z4588 u36 36)⟩,⟨(R u91 Z980 91),Z2382,Z3384,(R (R Z7381 u44 44) u108 108)⟩,⟨(R u27 Z1398 27),Z2649,Z3758,(R u27 Z1398 27)⟩⟩,⟨⟨(R u65 Z447 65),Z1712,(R u57 Z2915 57),Z4286⟩,⟨(R u7 Z739 7),(R Z2164 u108 108),Z3209,Z4698⟩,⟨(R Z1039 u68 68),(R u128 (R u80 Z2477 80) 128),Z3509,(R (R Z7578 u21 21) u85 85)⟩,⟨(R Z1470 u25 25),Z2695,Z3823,(R Z1470 u25 25)⟩⟩,⟨⟨Z507,Z1847,(R u57 Z2956 57),Z4354⟩,⟨(R (R u80 Z826 80) u96 96),(R u37 Z2284 37),(R u128 Z3296 128),(R Z5156 u36 36)⟩,⟨(R u88 Z1183 88),Z2561,Z3593,(R (R Z7627 u21 21) u85 85)⟩,⟨Z1508,Z2766,Z3863,Z1508⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1548 u96 96),Z2811,Z4098⟩,⟨Z621,(R u101 Z1936 101),(R u57 Z3106 57),(R Z4556 u36 36)⟩,⟨Z930,Z2345,Z3341,(R (R Z7307 u21 21) u85 85)⟩,⟨(R Z1358 u89 89),(R Z2616 u59 59),Z3691,Z7846⟩⟩,⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R Z1629 u16 16) u64 64),(R u40 Z2871 40),Z4186⟩,⟨(R Z694 u16 16),(R u121 Z2106 121),(R u128 Z3188 128),Z4626⟩,⟨(R u4 Z999 4),Z2401,Z3417,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108)⟩,⟨(R u27 Z1402 27),Z2656,Z3763,(R u27 Z1402 27)⟩⟩,⟨⟨Z463,Z1759,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4298⟩,⟨(R u80 Z751 80),Z2170,(R (R Z3234 u59 59) u64 64),Z4714⟩,⟨(R u6 Z1115 6),(R u121 Z2516 121),Z3539,(R (R Z7584 u21 21) u85 85)⟩,⟨(R (R Z1494 u85 85) u89 89),Z2700,Z3830,(R (R Z1494 u85 85) u89 89)⟩⟩,⟨⟨(R u27 Z518 27),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R u121 Z2976 121),(R Z4378 u96 96)⟩,⟨Z884,(R u37 Z2294 37),(R u128 Z3304 128),(R Z5587 u96 96)⟩,⟨(R u88 (R u72 Z1237 72) 88),Z2573,Z3615,(R (R Z7715 u44 44) u108 108)⟩,⟨Z1514,(R Z2777 u38 38),Z3874,Z1514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1526,Z2796,Z3882⟩,⟨(R u91 Z554 91),(R u101 Z1893 101),(R u121 Z2981 121),(R Z4432 u36 36)⟩,⟨Z898,(R u101 Z2313 101),(R u128 (R Z3314 u96 96) 128),(R (R Z7216 u21 21) u85 85)⟩,⟨(R (R u88 Z1249 88) u96 96),Z2581,Z3633,(R (R Z7750 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z70 65),(R u27 Z1560 27),Z2841,Z4134⟩,⟨Z666,(R u101 Z1998 101),(R u121 Z3138 121),(R Z4570 u36 36)⟩,⟨Z935,Z2374,Z3372,(R (R Z7326 u21 21) u85 85)⟩,⟨(R u91 Z1379 91),Z2632,Z3716,(R u91 Z1379 91)⟩⟩,⟨⟨(R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39),(R u37 (R u1 Z1672 1) 37),(R u128 Z2890 128),(R Z4216 u36 36)⟩,⟨Z704,Z2135,(R u128 Z3198 128),Z4678⟩,⟨(R u88 Z1016 88),Z2432,Z3439,Z7516⟩,⟨(R u91 Z1424 91),Z2675,Z3784,(R u91 Z1424 91)⟩⟩,⟨⟨(R Z480 u2 2),Z1765,(R u57 Z2948 57),Z4310⟩,⟨(R Z776 u71 71),Z2214,Z3251,(R Z5116 u96 96)⟩,⟨Z1139,Z2548,Z3572,(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108)⟩,⟨Z1500,(R u101 Z2732 101),Z3841,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1534,Z2802,Z3915⟩,⟨Z565,(R u101 Z1897 101),(R (R (R Z3075 u44 44) u59 59) u64 64),(R (R Z4514 u36 36) u96 96)⟩,⟨Z918,(R u101 Z2322 101),Z3319,(R (R Z7223 u21 21) u85 85)⟩,⟨Z1344,Z2586,Z3644,(R (R Z7779 u44 44) u108 108)⟩⟩,⟨⟨(R (R u4 (R (R Z162 u2 2) u3 3) 4) u8 8),(R u27 Z1572 27),Z2855,(R Z4152 u36 36)⟩,⟨Z671,(R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40),Z3178,(R Z4578 u36 36)⟩,⟨(R u27 Z954 27),Z2379,Z3378,Z7347⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z2646 u123 123),Z3746,(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩⟩,⟨⟨(R u65 Z434 65),(R u101 (R u65 Z1698 65) 101),(R u88 Z2898 88),Z4250⟩,⟨(R Z722 u70 70),Z2160,Z3202,Z4686⟩,⟨(R u88 Z1028 88),(R u128 Z2464 128),Z3465,(R (R Z7548 u44 44) u108 108)⟩,⟨Z1450,Z2687,Z3792,Z1450⟩⟩,⟨⟨Z501,Z1813,(R u57 Z2952 57),(R Z4326 u96 96)⟩,⟨(R u80 (R u72 Z814 72) 80),(R Z2222 u123 123),(R u128 Z3292 128),(R Z5151 u36 36)⟩,⟨(R u7 Z1168 7),Z2555,Z3579,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108)⟩,⟨Z1504,Z2753,Z3860,Z1504⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1544,Z2806,(R Z4078 u96 96)⟩,⟨(R u80 Z603 80),(R u101 Z1902 101),(R u128 Z3096 128),(R Z4542 u96 96)⟩,⟨Z925,Z2336,Z3331,Z7246⟩,⟨(R Z1355 u89 89),Z2592,Z3670,(R (R Z7827 u44 44) u108 108)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R u91 Z1597 91),Z2860,Z4175⟩,⟨(R u6 Z688 6),(R u121 Z2093 121),(R Z3184 u64 64),Z4598⟩,⟨Z985,Z2388,Z3385,Z7395⟩,⟨(R u27 Z1399 27),Z2651,Z3760,(R u27 Z1399 27)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z1734 u2 2) u36 36) u38 38),(R u57 Z2917 57),Z4290⟩,⟨(R u7 Z742 7),(R Z2166 u108 108),Z3211,Z4700⟩,⟨Z1095,(R u57 Z2490 57),Z3510,(R (R Z7579 u21 21) u85 85)⟩,⟨Z1476,Z2696,Z3826,Z1476⟩⟩,⟨⟨Z509,(R (R (R Z1866 u68 68) u104 104) u108 108),(R u121 Z2973 121),Z4358⟩,⟨(R u65 Z859 65),(R u37 Z2285 37),(R u128 Z3298 128),Z5431⟩,⟨(R (R Z1200 u71 71) u85 85),Z2563,Z3603,(R (R Z7630 u21 21) u85 85)⟩,⟨Z1511,Z2768,Z3864,Z1511⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1552 u96 96),Z2813,Z4106⟩,⟨Z630,(R u101 Z1937 101),(R u57 Z3112 57),(R Z4560 u36 36)⟩,⟨Z931,Z2348,Z3351,Z7309⟩,⟨(R u27 Z1363 27),Z2621,Z3692,Z7849⟩⟩,⟨⟨(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z2881 u24 24) u64 64),Z4194⟩,⟨(R u80 Z698 80),Z2112,Z3192,Z4638⟩,⟨(R u4 Z1003 4),(R Z2406 u39 39),Z3432,(R (R Z7495 u21 21) u85 85)⟩,⟨(R u27 Z1403 27),Z2658,Z3775,(R u27 Z1403 27)⟩⟩,⟨⟨Z466,Z1760,(R u121 Z2931 121),Z4300⟩,⟨(R u80 Z753 80),(R (R Z2193 u44 44) u59 59),(R u128 Z3239 128),Z5089⟩,⟨(R (R Z1117 u21 21) u24 24),(R u121 Z2529 121),Z3540,(R (R Z7585 u21 21) u85 85)⟩,⟨(R (R Z1495 u85 85) u89 89),(R u37 Z2703 37),Z3835,(R (R Z1495 u85 85) u89 89)⟩⟩,⟨⟨(R u27 Z522 27),(R u101 Z1889 101),(R u121 Z2977 121),(R Z4382 u36 36)⟩,⟨Z887,(R u101 Z2304 101),(R u128 Z3307 128),Z7177⟩,⟨(R u88 (R u72 Z1239 72) 88),Z2574,Z3616,Z7724⟩,⟨Z1515,Z2781,Z3875,Z1515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1531,Z2797,Z3883⟩,⟨(R u91 Z557 91),(R u101 Z1894 101),(R u121 Z2982 121),Z4446⟩,⟨(R Z904 u2 2),(R u101 Z2316 101),(R u128 (R Z3315 u96 96) 128),(R (R Z7217 u21 21) u85 85)⟩,⟨Z1307,Z2583,Z3635,Z7760⟩⟩,⟨⟨(R u65 Z71 65),(R u27 Z1566 27),Z2850,Z4142⟩,⟨Z668,(R u40 (R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39) 40),(R u121 Z3144 121),(R Z4572 u36 36)⟩,⟨(R u27 Z938 27),Z2376,Z3373,(R (R Z7328 u21 21) u85 85)⟩,⟨(R u91 Z1380 91),Z2639,Z3718,(R u91 Z1380 91)⟩⟩,⟨⟨(R u1 Z411 1),(R u37 (R u1 Z1677 1) 37),(R u88 Z2892 88),Z4230⟩,⟨Z707,(R Z2140 u44 44),(R u128 Z3199 128),Z4680⟩,⟨Z1019,Z2435,Z3443,Z7519⟩,⟨(R u91 Z1428 91),Z2680,Z3786,(R u91 Z1428 91)⟩⟩,⟨⟨Z491,(R (R (R Z1787 u3 3) u36 36) u39 39),(R u57 Z2949 57),Z4314⟩,⟨(R u80 (R u72 Z805 72) 80),(R (R Z2217 u108 108) u123 123),Z3252,(R Z5127 u96 96)⟩,⟨(R (R Z1146 u70 70) u85 85),Z2551,Z3574,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108)⟩,⟨Z1501,(R u101 Z2734 101),Z3854,Z1501⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1535,Z2803,Z4050⟩,⟨(R u4 Z579 4),(R u101 Z1898 101),(R (R Z3076 u44 44) u59 59),(R (R Z4516 u36 36) u96 96)⟩,⟨Z920,Z2329,Z3321,(R (R Z7225 u21 21) u85 85)⟩,⟨Z1347,Z2587,Z3645,(R (R Z7820 u44 44) u108 108)⟩⟩,⟨⟨(R (R (R u4 (R (R Z163 u2 2) u3 3) 4) u8 8) u36 36),(R u91 Z1590 91),Z2856,Z4166⟩,⟨(R u6 Z676 6),(R u57 Z2067 57),(R Z3180 u64 64),(R Z4580 u36 36)⟩,⟨(R u91 Z971 91),Z2380,Z3380,Z7350⟩,⟨Z1394,Z2647,Z3750,Z1394⟩⟩,⟨⟨(R u65 Z437 65),(R u101 (R u65 Z1703 65) 101),(R u128 (R u88 Z2900 88) 128),(R Z4276 u36 36)⟩,⟨Z724,Z2161,Z3203,Z4690⟩,⟨Z1030,(R u80 Z2465 80),Z3495,(R (R Z7549 u44 44) u108 108)⟩,⟨Z1457,Z2688,Z3811,Z1457⟩⟩,⟨⟨Z504,Z1814,(R u57 Z2953 57),(R Z4332 u36 36)⟩,⟨(R u80 (R u72 Z818 72) 80),(R u37 Z2278 37),(R u128 Z3293 128),(R Z5153 u36 36)⟩,⟨(R (R Z1170 u21 21) u24 24),Z2557,Z3589,(R (R Z7620 u21 21) u85 85)⟩,⟨Z1505,Z2757,Z3861,Z1505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1545,Z2807,(R Z4082 u36 36)⟩,⟨(R (R Z615 u68 68) u108 108),(R u101 Z1903 101),(R (R Z3102 u108 108) u123 123),(R Z4546 u96 96)⟩,⟨Z927,Z2341,Z3337,(R (R Z7275 u44 44) u108 108)⟩,⟨(R Z1356 u89 89),Z2594,Z3689,(R (R Z7828 u44 44) u108 108)⟩⟩,⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R Z1603 u96 96),(R u40 Z2862 40),Z4178⟩,⟨(R u6 Z689 6),(R u121 Z2096 121),(R u128 Z3186 128),Z4607⟩,⟨Z989,Z2389,Z3390,(R (R Z7491 u21 21) u85 85)⟩,⟨(R u27 Z1400 27),Z2652,Z3761,(R u27 Z1400 27)⟩⟩,⟨⟨Z459,(R (R (R Z1735 u2 2) u36 36) u38 38),(R u57 Z2923 57),Z4292⟩,⟨(R u7 Z744 7),(R Z2167 u108 108),Z3225,Z4710⟩,⟨(R u6 Z1112 6),(R u57 Z2497 57),Z3512,(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108)⟩,⟨Z1483,Z2698,Z3828,Z1483⟩⟩,⟨⟨Z510,(R (R (R Z1869 u68 68) u104 104) u108 108),(R u121 Z2974 121),Z4362⟩,⟨(R u65 Z866 65),(R u37 Z2290 37),(R u128 Z3301 128),(R Z5432 u96 96)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z2570,Z3613,(R (R Z7712 u44 44) u108 108)⟩,⟨Z1512,Z2771,Z3866,Z1512⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u27 Z1554 27),Z2815,Z4122⟩,⟨Z634,(R u101 Z1939 101),(R u57 Z3118 57),(R Z4564 u36 36)⟩,⟨Z932,(R Z2351 u38 38),Z3352,Z7310⟩,⟨(R u27 Z1372 27),Z2623,Z3696,(R u27 Z1372 27)⟩⟩,⟨⟨(R (R u7 (R (R Z321 u3 3) u5 5) 7) u8 8),(R (R (R Z1631 u16 16) u24 24) u64 64),Z2886,Z4206⟩,⟨(R u80 Z700 80),Z2117,Z3194,Z4650⟩,⟨(R u4 Z1005 4),Z2414,Z3433,(R (R Z7496 u21 21) u85 85)⟩,⟨(R u27 Z1404 27),Z2660,Z3776,(R u27 Z1404 27)⟩⟩,⟨⟨Z471,Z1761,(R u121 Z2940 121),Z4302⟩,⟨(R u80 Z754 80),(R (R Z2194 u44 44) u59 59),(R u128 Z3245 128),Z5090⟩,⟨(R u88 Z1132 88),Z2537,Z3542,(R (R Z7586 u21 21) u85 85)⟩,⟨(R Z1496 u89 89),(R u37 Z2712 37),Z3837,(R Z1496 u89 89)⟩⟩,⟨⟨(R u27 Z524 27),(R u101 Z1890 101),(R u121 Z2978 121),(R Z4384 u36 36)⟩,⟨Z890,(R u101 Z2307 101),(R u128 Z3311 128),Z7182⟩,⟨(R u88 Z1240 88),Z2577,Z3619,(R (R Z7734 u44 44) u108 108)⟩,⟨Z1516,Z2784,Z3879,Z1516⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13585 ok13585)
