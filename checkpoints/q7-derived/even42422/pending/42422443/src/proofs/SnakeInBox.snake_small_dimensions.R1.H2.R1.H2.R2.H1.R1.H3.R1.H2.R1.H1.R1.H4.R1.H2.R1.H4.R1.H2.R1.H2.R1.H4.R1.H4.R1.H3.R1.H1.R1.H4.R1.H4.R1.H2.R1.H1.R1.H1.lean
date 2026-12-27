import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s38949 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249067233) (lf 8117360107336654782484) (lf 57349)) (node (lf 99517413531813) (lf 878304193596047406) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592287) (lf 9372080988917983051816) (lf 4362592287) (lf 4362592287)) (node (lf 105785658228184424664186958) (lf 1112511167039520838) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 92919001325703) (lf 3424567) (lf 130855037943876) (lf 92919001325703)) (node (lf 33538393350157) (lf 1144031966183538774) (lf 33538393350157) (lf 33538393350157)) (node (lf 98531217821735768159698950) (lf 8486529190285791756334) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 7305649318299359805448) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 99516071190661) (lf 3424613) (lf 8191345268403510935620) (lf 99516071190661)) (node (lf 1482805) (lf 9150359765465805717532) (lf 1482805) (lf 1482805)) (node (lf 14966972615) (lf 9298276029010826690656) (lf 14966972615) (lf 14966972615)) (node (lf 2023669) (lf 8117306059743079727116) (lf 2023669) (lf 2023669))) (node (node (lf 33537050976269) (lf 1116999920173121560) (lf 33537050976269) (lf 33537050976269)) (node (lf 1531963) (lf 8264916051025648255006) (lf 1531963) (lf 1531963)) (node (lf 16711852233) (lf 98416223649812) (lf 16711852233) (lf 16711852233)) (node (lf 16980599003) (lf 140747018862606) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1597575) (lf 3383707) (lf 1153002877058088980) (lf 1597575)) (node (lf 11342766243) (lf 1008913530995081268) (lf 11342766243) (lf 11342766243)) (node (lf 17114325167) (lf 9150422824656682041388) (lf 17114325167) (lf 17114325167)) (node (lf 70925010329693) (lf 130853897093228) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 5167751181) (lf 3473729) (lf 140752387571806) (lf 5167751181)) (node (lf 103915460010125) (lf 1144052856904466556) (lf 103915460010125) (lf 103915460010125)) (node (lf 110514274869385) (lf 9371846808334429126708) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196222757368004680) (lf 8117450172732132589576) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10268893319) (lf 3244399) (lf 1153030364848816198) (lf 10268893319)) (node (lf 9002857885867424759972) (lf 7084387479601361141788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698602707) (lf 12013600776) (lf 14698602707) (lf 14698602707)) (node (lf 2007157) (lf 8781496932788888633356) (lf 2007157) (lf 2007157))) (node (node (lf 846763051944411276) (lf 1135014318951071772) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738222026781) (lf 6862963506918730334248) (lf 35738222026781) (lf 35738222026781)) (node (lf 6376087579) (lf 16577511494) (lf 6376087579) (lf 6376087579)) (node (lf 114852675792889672658419772) (lf 7305757407988951777294) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 10000343173) (lf 3408153) (lf 96768029491236) (lf 10000343173)) (node (lf 89462576903014139050622984) (lf 900827140743299136) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 141300197695665) (lf 8265096202707324796972) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181475939) (lf 9445363544462503018504) (lf 7181475939) (lf 7181475939))) (node (node (lf 927837191354310790) (lf 3195211) (lf 9445615761434799013924) (lf 927837191354310790)) (node (lf 16040452239) (lf 6420178592157042720796) (lf 16040452239) (lf 16040452239)) (node (lf 1794253) (lf 9150485886046581620800) (lf 1794253) (lf 1794253)) (node (lf 13429720636300764741676) (lf 5682263784414951669772) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10268893333) (lf 3506553) (lf 10268893333) (lf 10268893333)) (node (lf 1564851) (lf 8486403079600620503068) (lf 1564851) (lf 1564851)) (node (lf 16443482325) (lf 806234502648332300) (lf 16443482325) (lf 16443482325)) (node (lf 16980549845) (lf 8781641047976964751372) (lf 16980549845) (lf 16980549845))) (node (node (lf 122606218076303) (lf 1135014319085289502) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570810909) (lf 8412526037910170271784) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057749) (lf 846775147242684452) (lf 68725987057749) (lf 68725987057749)) (node (lf 1139548161054572732) (lf 990869990595592206) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 10134560903) (lf 3375401) (lf 11812044848) (lf 10134560903)) (node (lf 828759099802157192) (lf 1135017070347386952) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1613893) (lf 9371972904725949218860) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 666607518621007880) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1220629) (lf 3195229) (lf 8191345257408394657840) (lf 1220629)) (node (lf 106114751783085) (lf 7822176177757792567324) (lf 106114751783085) (lf 106114751783085)) (node (lf 1810637) (lf 8486529204579442917448) (lf 1810637) (lf 1810637)) (node (lf 17114718383) (lf 8781343810401557757964) (lf 17114718383) (lf 17114718383))) (node (node (lf 120409073885339) (lf 3277185) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362543129) (lf 8486529180390187106332) (lf 4362543129) (lf 4362543129)) (node (lf 14430036119) (lf 806234502782550030) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259515496) (lf 666610817155891214) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1859747) (lf 1135014319756378152) (lf 1859747) (lf 1859747)) (node (lf 139101174472885) (lf 9298059825442386935848) (lf 139101174472885) (lf 139101174472885)) (node (lf 123709890928797) (lf 98418102730800) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105473) (lf 90169885884436) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 155655) (lf 17249050849) (lf 8117414150532183326740) (lf 155655)) (node (lf 125906229502117) (lf 963877534318641198) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341883) (lf 9371729710346070769708) (lf 8523341883) (lf 8523341883)) (node (lf 140202833862871) (lf 1071965574978715718) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 110512261243017) (lf 3359035) (lf 13288407110) (lf 110512261243017)) (node (lf 59927477723173) (lf 1135030264486920288) (lf 59927477723173) (lf 59927477723173)) (node (lf 8486466157489772093634) (lf 9150620984139798331438) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1108016365720617126) (lf 8781388844198808289288) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 6641530511650192507012) (lf 3457383) (lf 9445723865418042146884) (lf 6641530511650192507012)) (node (lf 93091568025198314593337380) (lf 7379481341585722294300) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14966972559) (lf 9298194966416557129828) (lf 14966972559) (lf 14966972559)) (node (lf 2007219) (lf 8781388846397831544844) (lf 2007219) (lf 2007219))) (node (node (lf 10478164998020038606868) (lf 878294296783290396) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11585104751532957909018) (lf 9297942726354516951070) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101141145) (lf 16577151002) (lf 15101141145) (lf 15101141145)) (node (lf 17114816699) (lf 8117306060842591354894) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 873787397950718084) (lf 3260685) (lf 107762474844186) (lf 873787397950718084)) (node (lf 11745419427) (lf 1135014320561684532) (lf 11745419427) (lf 11745419427)) (node (lf 11806208975238779568176) (lf 9150449846254446313516) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 193522637217884) (lf 5460866824533992112136) (lf 193522637217884) (lf 193522637217884))) (node (node (lf 112160656171140) (lf 3178821) (lf 15972810860) (lf 112160656171140)) (node (lf 11142112670088899641358) (lf 8412417942723020161048) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1646789) (lf 9298185932829023305780) (lf 1646789) (lf 1646789)) (node (lf 1925227) (lf 891787499989942280) (lf 1925227) (lf 1925227))) (node (node (lf 10671546503) (lf 3342703) (lf 1071977664976060508) (lf 10671546503)) (node (lf 516153) (lf 8412553052910864777244) (lf 516153) (lf 516153)) (node (lf 1744981) (lf 846775145363636232) (lf 1744981) (lf 1744981)) (node (lf 8121131061) (lf 882782499758440460) (lf 8121131061) (lf 8121131061))) (node (node (lf 990895282651824268) (lf 878297595452440606) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 68723570860085) (lf 8264916056523206393896) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832853147) (lf 16577708126) (lf 14832853147) (lf 14832853147)) (node (lf 114852675792886373586534460) (lf 7305793436785970806798) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11074117765) (lf 3162395) (lf 120957285662756) (lf 11074117765)) (node (lf 97318121824421) (lf 1026927930309902400) (lf 97318121824421) (lf 97318121824421)) (node (lf 1153027620231151792) (lf 9371900847131911159852) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15772475619) (lf 6051171642093026263048) (lf 15772475619) (lf 15772475619))) (node (node (lf 3288440841) (lf 3342667) (lf 8781650068370359042084) (lf 3288440841)) (node (lf 1450033) (lf 8264852999531353325596) (lf 1450033) (lf 1450033)) (node (lf 1925327) (lf 9150593972437638709312) (lf 1925327) (lf 1925327)) (node (lf 1957999) (lf 7231790286609372577804) (lf 1957999) (lf 1957999))) (node (node (lf 12416393365) (lf 3375485) (lf 12416393365) (lf 12416393365)) (node (lf 1564823) (lf 8265096193911231774748) (lf 1564823) (lf 1564823)) (node (lf 16443416725) (lf 846775145632071692) (lf 16443416725) (lf 16443416725)) (node (lf 16443416757) (lf 8781650055176219508748) (lf 16443416757) (lf 16443416757))) (node (node (lf 855771350710796430) (lf 878297596123529256) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115557187765) (lf 8412553059507934543912) (lf 106115557187765) (lf 106115557187765)) (node (lf 68725718556701) (lf 990890335318802468) (lf 68725718556701) (lf 68725718556701)) (node (lf 70927023726655) (lf 8781650056275731136526) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 11208351879) (lf 3408175) (lf 108864268189756) (lf 11208351879)) (node (lf 12550774947) (lf 963886881576763476) (lf 12550774947) (lf 12550774947)) (node (lf 97926681079912863791333380) (lf 9372062976718496792620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134155788370116) (lf 90169080578056) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 46732801187861) (lf 3342685) (lf 8781650074967428808752) (lf 46732801187861)) (node (lf 12953460911) (lf 9150341751067296202780) (lf 12953460911) (lf 12953460911)) (node (lf 14832738445) (lf 9150620998433449492552) (lf 14832738445) (lf 14832738445)) (node (lf 17248936113) (lf 103363488743436) (lf 17248936113) (lf 17248936113))) (node (node (lf 837756402579759250) (lf 878294296514854936) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120639513) (lf 9150620974244193681436) (lf 8120639513) (lf 8120639513)) (node (lf 14430150857) (lf 990869989521514510) (lf 14430150857) (lf 14430150857)) (node (lf 13872528070710259417144) (lf 6493947546356924235790) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 55528357437477) (lf 878304193461829676) (lf 55528357437477) (lf 55528357437477)) (node (lf 103915996946589) (lf 9298113868637915480104) (lf 103915996946589) (lf 103915996946589)) (node (lf 8265136760400524181660) (lf 891816092325429308) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70927023808609) (lf 108861583835156) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 286739) (lf 141303956119745) (lf 882786898073387028) (lf 286739)) (node (lf 8412490009117514285188) (lf 1116999921649516590) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575611) (lf 8412526040109193527340) (lf 12953575611) (lf 12953575611)) (node (lf 140202699579551) (lf 1153057309057876060) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 7379454317793297612932) (lf 3506491) (lf 122060555403356) (lf 7379454317793297612932)) (node (lf 12685025453) (lf 1135032463510175844) (lf 12685025453) (lf 12685025453)) (node (lf 1646665) (lf 9297996781644673400884) (lf 1646665) (lf 1646665)) (node (lf 57731273498665) (lf 8117360100739585015816) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7822230220957683957892) (lf 3178861) (lf 1153029265337155652) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 8412499009715336232988) (lf 103916265447573) (lf 103916265447573)) (node (lf 1679561) (lf 9372081021903331885156) (lf 1679561) (lf 1679561)) (node (lf 2023603) (lf 7305703363693911605260) (lf 2023603) (lf 2023603))) (node (node (lf 121506572230805) (lf 878304192388087836) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001394393243) (lf 9297996769550045495326) (lf 138001394393243) (lf 138001394393243)) (node (lf 1008923978503880856) (lf 16577232932) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2072701) (lf 7231916388498450808846) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630585349) (lf 3211535) (lf 10335617050) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 954870335869190202) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11806492703664705568816) (lf 7896107278036934131756) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 17248821471) (lf 6936606350433440595976) (lf 17248821471) (lf 17248821471))) (node (node (lf 1171471) (lf 3293509) (lf 7231916400593078714404) (lf 1171471)) (node (lf 11879702671) (lf 7084360455804573614104) (lf 11879702671) (lf 11879702671)) (node (lf 745549) (lf 8412616119798322495546) (lf 745549) (lf 745549)) (node (lf 1958123) (lf 990866692060708872) (lf 1958123) (lf 1958123))) (node (node (lf 1253401) (lf 3424627) (lf 1153043558988316766) (lf 1253401)) (node (lf 516119) (lf 9371783744745506291740) (lf 516119) (lf 516119)) (node (lf 12544308434414017740820) (lf 135798813687816) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852564565) (lf 8117459182130410602508) (lf 7852564565) (lf 7852564565))) (node (node (lf 34636696870927) (lf 900827138461597726) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738221977645) (lf 9297933724652820332584) (lf 35738221977645) (lf 35738221977645)) (node (lf 14698569883) (lf 2023532) (lf 14698569883) (lf 14698569883)) (node (lf 141304224719069) (lf 8781532962685419290638) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13221798021) (lf 3293467) (lf 130852890460196) (lf 13221798021)) (node (lf 97318121808009) (lf 1144021520621748288) (lf 97318121808009) (lf 97318121808009)) (node (lf 565315) (lf 9371909854331165917228) (lf 565315) (lf 565315)) (node (lf 57731139264581) (lf 7305550239107557474312) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1204243) (lf 3490133) (lf 846773494217146416) (lf 1204243)) (node (lf 35737416622121) (lf 9297870667660967264284) (lf 35737416622121) (lf 35737416622121)) (node (lf 1053962173398220994) (lf 9298276011418640646208) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 13503516619794991923246) (lf 84671790792716) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 32437673631771) (lf 3506557) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023575) (lf 9371900838335818137628) (lf 2023575) (lf 2023575)) (node (lf 52232641470535) (lf 135799082123276) (lf 52232641470535) (lf 52232641470535)) (node (lf 974951) (lf 1152998479011610636) (lf 974951) (lf 974951))) (node (node (lf 999903581552427150) (lf 900827139132686376) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 103916399665325) (lf 8412580081105698816040) (lf 103916399665325) (lf 103916399665325)) (node (lf 105181121531399715726917660) (lf 846775148047990832) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 115457138711701987074490430) (lf 9445804900524521013262) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 7305658333200028598407) (lf 3375413) (lf 12617351228) (lf 7305658333200028598407)) (node (lf 128654538801314) (lf 1117009268907638868) (lf 128654538801314) (lf 128654538801314)) (node (lf 8412634141899923931268) (lf 9150422825756193669166) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099004218327990436) (lf 108860778528776) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 83418980840616371656237060) (lf 3318163) (lf 882808888037507132) (lf 83418980840616371656237060)) (node (lf 12953460905) (lf 6641602571436743295004) (lf 12953460905) (lf 12953460905)) (node (lf 5302181903) (lf 9372062992111659581512) (lf 5302181903) (lf 5302181903)) (node (lf 1007733) (lf 122055186694156) (lf 1007733) (lf 1007733))) (node (node (lf 981886983952621714) (lf 878304192119652376) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622837) (lf 9372080982320913285148) (lf 16711622837) (lf 16711622837)) (node (lf 16711950551) (lf 98415821029390) (lf 16711950551) (lf 16711950551)) (node (lf 1153058410315284664) (lf 103363622961166) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88255274414894044227608610) (lf 963877534184423468) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9298023808194401697964) (lf 8486529186987256873000) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9298167940976408625308) (lf 1112497972765573188) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70926889590849) (lf 9932996628) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 990873288862040084) (lf 1335429)) (node (lf 1368103) (lf 878307492533633076) (lf 1368103) (lf 1368103)) (node (lf 12819325103) (lf 7084387488397454164012) (lf 12819325103) (lf 12819325103)) (node (lf 9371954918371161129118) (lf 1112519964743286878) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 122891) (lf 3350935) (lf 140752253354076) (lf 122891)) (node (lf 12684992653) (lf 1135033563021803622) (lf 12684992653) (lf 12684992653)) (node (lf 57729259970569) (lf 8412580087702768582708) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738633) (lf 8781442887394336833544) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5838675991) (lf 3309933) (lf 8781650087062056714310) (lf 5838675991)) (node (lf 134702859460773) (lf 9371729701549977747484) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839167571) (lf 806222407751811080) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 7231970430594467725324) (lf 1859795) (lf 1859795))) (node (node (lf 103914386137229) (lf 963877533110681628) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150620029082) (lf 9298185920734395400222) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1117015867118911640) (lf 16577429564) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70926889492541) (lf 792711606722494478) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 2483200005) (lf 3178773) (lf 7231970438291049119770) (lf 2483200005)) (node (lf 57727649128485) (lf 1035935129162006586) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197744817) (lf 9150485875051465343020) (lf 141300197744817) (lf 141300197744817)) (node (lf 17248821469) (lf 8190984947447971807240) (lf 17248821469) (lf 17248821469))) (node (node (lf 95668115988614) (lf 3227975) (lf 8117414159328276348964) (lf 95668115988614)) (node (lf 11745419407) (lf 9371846792941266337816) (lf 11745419407) (lf 11745419407)) (node (lf 876635) (lf 9150611983537613340730) (lf 876635) (lf 876635)) (node (lf 68726792478765) (lf 1071931485487693832) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10330428896601853558792) (lf 3408249) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564857) (lf 7822320292945868685340) (lf 1564857) (lf 1564857)) (node (lf 14295916693) (lf 806222408020246540) (lf 14295916693) (lf 14295916693)) (node (lf 16712114405) (lf 9445624755439914237964) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551960982613777367054) (lf 1026927928028200990) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 68723839311917) (lf 8412499016312405999656) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725987057755) (lf 16577839214) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975708) (lf 891790798793261070) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 4764852231) (lf 3195173) (lf 108863462883376) (lf 4764852231)) (node (lf 828759099802173604) (lf 1008916280780783688) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1614019) (lf 9371954890327439704108) (lf 1614019) (lf 1614019)) (node (lf 59930430971973) (lf 6051198663690790535176) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 14161191059) (lf 3424599) (lf 882802291236175920) (lf 14161191059)) (node (lf 3288703017) (lf 6641584557038233780252) (lf 3288703017) (lf 3288703017)) (node (lf 7315628109) (lf 9371909869724328706120) (lf 7315628109) (lf 7315628109)) (node (lf 16040943791) (lf 7305604284502109274124) (lf 16040943791) (lf 16040943791))) (node (node (lf 85232590957989897410068490) (lf 3408255) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3825639465) (lf 8486511165991677591580) (lf 3825639465) (lf 3825639465)) (node (lf 14967038163) (lf 1153019920293822476) (lf 14967038163) (lf 14967038163)) (node (lf 2023655) (lf 6051198666989325418510) (lf 2023655) (lf 2023655))) (node (node (lf 11208532131) (lf 1026913080728420363) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021037) (lf 9371810772940340330536) (lf 139100906021037) (lf 139100906021037)) (node (lf 121510733455517) (lf 990890336124108848) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445881521099734106302) (lf 7231817312605183361044) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4899151881) (lf 3506485) (lf 120959433146436) (lf 4899151881)) (node (lf 1417261) (lf 1026938375871692886) (lf 1417261) (lf 1417261)) (node (lf 56630687899719) (lf 9371846805035894243374) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616135) (lf 9127690248) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 117108525670547) (lf 3473761) (lf 8781641074365243818044) (lf 117108525670547)) (node (lf 1482931) (lf 7822194192156302082076) (lf 1482931) (lf 1482931)) (node (lf 1695943) (lf 9150621006130030886998) (lf 1695943) (lf 1695943)) (node (lf 1007699) (lf 140746884644876) (lf 1007699) (lf 1007699))) (node (node (lf 51129237069845) (lf 963877532842246168) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416524441) (lf 9297915704756752678942) (lf 12416524441) (lf 12416524441)) (node (lf 16711868569) (lf 16577101844) (lf 16711868569) (lf 16711868569)) (node (lf 8389615675) (lf 122055320911886) (lf 8389615675) (lf 8389615675))) (node (node (lf 125905424130211) (lf 1116999921515298860) (lf 125905424130211) (lf 125905424130211)) (node (lf 9298023808193998979228) (lf 9150620980841263448104) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332690001951) (lf 107764152893508) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304359002361) (lf 7231862348601457147924) (lf 141304359002361) (lf 141304359002361)))))) (node (node (node (node (node (lf 90117) (lf 17249067201) (lf 792714905525813268) (lf 90117)) (node (lf 125905692598437) (lf 878307492130979886) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523358271) (lf 8412499018511429255212) (lf 8523358271) (lf 8523358271)) (node (lf 105784551419033653416149022) (lf 108863664488518) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 110511187370119) (lf 3473719) (lf 140750642741316) (lf 110511187370119)) (node (lf 59927477755949) (lf 1026943873429831776) (lf 59927477755949) (lf 59927477755949)) (node (lf 118210990497927) (lf 9150611976940543574062) (lf 118210990497927) (lf 118210990497927)) (node (lf 1108016365720846534) (lf 8117306057544056471560) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 117110136316053) (lf 3457381) (lf 990899677141106756) (lf 117110136316053)) (node (lf 33538930286613) (lf 9297933718055750565916) (lf 33538930286613) (lf 33538930286613)) (node (lf 16040714439) (lf 9372063005305799114848) (lf 16040714439) (lf 16040714439)) (node (lf 2056437) (lf 8191093036038052151308) (lf 2056437) (lf 2056437))) (node (node (lf 51129237020685) (lf 1135014318682636312) (lf 51129237020685) (lf 51129237020685)) (node (lf 11584834534455804051482) (lf 9150359766565317345310) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14295834777) (lf 98416223682580) (lf 14295834777) (lf 14295834777)) (node (lf 16980598971) (lf 6493992582353198022670) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1335443) (lf 3178761) (lf 90170288537626) (lf 1335443)) (node (lf 11745435815) (lf 1026927929504596020) (lf 11745435815) (lf 11745435815)) (node (lf 17114325151) (lf 9297996777246626889772) (lf 17114325151) (lf 17114325151)) (node (lf 193520556818524) (lf 135805658841196) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 81000834017453136196747268) (lf 3506497) (lf 884840) (lf 81000834017453136196747268)) (node (lf 846773498580074636) (lf 6198808653873847435288) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1646791) (lf 8412724202890844700724) (lf 1646791) (lf 1646791)) (node (lf 13282128667113555558440) (lf 8191237149027105013768) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14429659287) (lf 3260783) (lf 8781650099156684619868) (lf 14429659287)) (node (lf 9002857885867424759956) (lf 7379535384781250838556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 9127780360) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 7305793435686459179020) (lf 8389599349) (lf 8389599349))) (node (node (lf 990878240020267148) (lf 1144021518205829148) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68723839311931) (lf 7379472340983537303592) (lf 68723839311931) (lf 68723839311931)) (node (lf 14967087323) (lf 14765416540) (lf 14967087323) (lf 14967087323)) (node (lf 114852675792889672658288700) (lf 8117414147233648443406) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11074084997) (lf 3424537) (lf 103365099356196) (lf 11074084997)) (node (lf 89464347826477860678582308) (lf 954870336271843392) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 869299194305118384) (lf 8412670155297269645356) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504023779) (lf 5460875831733246869512) (lf 15504023779) (lf 15504023779))) (node (node (lf 1006739465) (lf 3244363) (lf 8117459195324550135844) (lf 1006739465)) (node (lf 131403384938639) (lf 7379409283991684235292) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925325) (lf 9298059838636526469184) (lf 1925325) (lf 1925325)) (node (lf 13429788191944845393964) (lf 81373255860236) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 10268893321) (lf 3539321) (lf 10268893321) (lf 10268893321)) (node (lf 1466535) (lf 9150485866255372320796) (lf 1466535) (lf 1466535)) (node (lf 14832803989) (lf 1112479277309526028) (lf 14832803989) (lf 14832803989)) (node (lf 16980549813) (lf 9445723834631716569100) (lf 16980549813) (lf 16980549813))) (node (node (lf 122608365592731) (lf 1144021518340046878) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570745373) (lf 8486313014205142695976) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555767837) (lf 882803944261713956) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609204125884) (lf 8781641049076476379150) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 11208302727) (lf 3424553) (lf 130853695766576) (lf 11208302727)) (node (lf 11745468579) (lf 1144024264971190283) (lf 11745468579) (lf 11745468579)) (node (lf 55531042054213) (lf 9150620983040286703660) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678058756990325784612) (lf 8781316786604770230280) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 29139004497941) (lf 3244381) (lf 990888682024828976) (lf 29139004497941)) (node (lf 11879702701) (lf 8264898035527627112476) (lf 11879702701) (lf 11879702701)) (node (lf 1679501) (lf 9150611991234194735176) (lf 1679501) (lf 1679501)) (node (lf 131407411994799) (lf 9445426597056309575692) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 102815008776339) (lf 107213658325003) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120705081) (lf 9150611967044938924060) (lf 8120705081) (lf 8120705081)) (node (lf 122609976533143) (lf 846775145766289422) (lf 122609976533143) (lf 122609976533143)) (node (lf 113643749955258445950943288) (lf 666610817424326670) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1351717) (lf 1144021519011135528) (lf 1351717) (lf 1351717)) (node (lf 106115557073053) (lf 9371846801737359360040) (lf 106115557073053) (lf 106115557073053)) (node (lf 139103322218653) (lf 1071955129416925232) (lf 139103322218653) (lf 139103322218653)) (node (lf 70927023841401) (lf 96766955749396) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 286727) (lf 17249050817) (lf 7305793440084505690132) (lf 286727)) (node (lf 125906229436549) (lf 1008913530592428078) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228243487) (lf 6862999537914772619308) (lf 4228243487) (lf 4228243487)) (node (lf 123710025162911) (lf 1153030368271532102) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 756688309476966532) (lf 3391803) (lf 13288439878) (lf 756688309476966532)) (node (lf 59926403915789) (lf 1144037463741677664) (lf 59926403915789) (lf 59926403915789)) (node (lf 7896134315035445444742) (lf 9298194936729743179822) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870067985174806694) (lf 9445471630853560107016) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7822122132367603810436) (lf 3178857) (lf 999906876395864132) (lf 7822122132367603810436)) (node (lf 93091568025198314593337364) (lf 7822203199355556839452) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040714383) (lf 9371981942711529554020) (lf 16040714383) (lf 16040714383)) (node (lf 2056439) (lf 9445471633052583362572) (lf 2056439) (lf 2056439))) (node (node (lf 10478164998020038606860) (lf 878296495806578716) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819341499) (lf 7084360459103108497438) (lf 12819341499) (lf 12819341499)) (node (lf 16711950489) (lf 1112485875318915098) (lf 16711950489) (lf 16711950489)) (node (lf 16846250171) (lf 738668411193950222) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 872488965) (lf 3293453) (lf 108861986488346) (lf 872488965)) (node (lf 15503515811) (lf 1144021519816441908) (lf 15503515811) (lf 15503515811)) (node (lf 96718788228421268288241712) (lf 9298023798844391161900) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15101321437) (lf 5682227753418909384712) (lf 15101321437) (lf 15101321437))) (node (node (lf 112161729912964) (lf 3195205) (lf 17180917868) (lf 112161729912964)) (node (lf 11142328850567662002214) (lf 8486204919017992585240) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 13490495625) (lf 9371972909123995729972) (lf 13490495625) (lf 13490495625)) (node (lf 7449976939) (lf 9445624753240890982408) (lf 7449976939) (lf 7449976939))) (node (node (lf 14429708439) (lf 3482023) (lf 1153042459476688988) (lf 14429708439)) (node (lf 466983) (lf 8486340029205837201436) (lf 466983) (lf 466983)) (node (lf 51132995510293) (lf 882803942382665736) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566565) (lf 882782500026875916) (lf 8389566565) (lf 8389566565))) (node (node (lf 1302559) (lf 878300893987373086) (lf 1302559) (lf 1302559)) (node (lf 33539064438813) (lf 8412490009113151242280) (lf 33539064438813) (lf 33539064438813)) (node (lf 14967070931) (lf 1466472) (lf 14967070931) (lf 14967070931)) (node (lf 141304224768221) (lf 8117450176030667472910) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 13221601413) (lf 3195163) (lf 122056797306916) (lf 13221601413)) (node (lf 92919941079177) (lf 1035935129564659776) (lf 92919941079177) (lf 92919941079177)) (node (lf 1153027620231119024) (lf 8265105209906579554348) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504007331) (lf 6493893499862860808200) (lf 15504007331) (lf 15504007331))) (node (node (lf 149534520999944) (lf 3375445) (lf 1153011673151111204) (lf 149534520999944)) (node (lf 26941189365801) (lf 8412426952121298173980) (lf 26941189365801) (lf 26941189365801)) (node (lf 1794243) (lf 9298167925027583557696) (lf 1794243) (lf 1794243)) (node (lf 69826438291535) (lf 7305577262904345001996) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12416393353) (lf 3391869) (lf 12416393353) (lf 12416393353)) (node (lf 2023615) (lf 8412670146501176623132) (lf 2023615) (lf 2023615)) (node (lf 134705007206597) (lf 882803942651101196) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040562678857908) (lf 76973062553612) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 999886538786652302) (lf 878300894658461736) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115557187757) (lf 9150422822457658785832) (lf 106115557187757) (lf 106115557187757)) (node (lf 105181121531399715726983244) (lf 98417297424420) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 115457138711704186634747998) (lf 9445732842930482954254) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13355835527) (lf 3440943) (lf 120958896275516) (lf 13355835527)) (node (lf 15772115117) (lf 1008922877850550356) (lf 15772115117) (lf 15772115117)) (node (lf 97926681115943859833552900) (lf 9372080991117006307372) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 134155788370084) (lf 96766150443016) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 83418980732527781374738436) (lf 3162463) (lf 96764271853616) (lf 83418980732527781374738436)) (node (lf 106114751766697) (lf 9297915703657241051164) (lf 106114751766697) (lf 106114751766697)) (node (lf 1695823) (lf 9298194951023394340936) (lf 1695823) (lf 1695823)) (node (lf 1958065) (lf 107761535320076) (lf 1958065) (lf 1958065))) (node (node (lf 981871590655615122) (lf 878296495538143256) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526453) (lf 9298194926834138529820) (lf 12953526453) (lf 12953526453)) (node (lf 16711868629) (lf 990869991333789710) (lf 16711868629) (lf 16711868629)) (node (lf 17249018101) (lf 693632414920163342) (lf 17249018101) (lf 17249018101))) (node (node (lf 55528894308389) (lf 878307491996762156) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100905971885) (lf 8412679160297501147176) (lf 139100905971885) (lf 139100905971885)) (node (lf 9298167940976811344028) (lf 1112510066856788028) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023808577) (lf 120956211920916) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248821441) (lf 8781532965983954173972) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 1135014320159031342) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575599) (lf 9150395803058917769260) (lf 12953575599) (lf 12953575599)) (node (lf 9371954918371161194702) (lf 122057804021854) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 900812294652502150) (lf 3522875) (lf 14764802140) (lf 900812294652502150)) (node (lf 11879686285) (lf 1144039658134208579) (lf 11879686285) (lf 11879686285)) (node (lf 57729259987013) (lf 7822284277342989189172) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755017) (lf 8191147077034557440008) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7822230220957885309060) (lf 3195245) (lf 1153029265337188420) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 8486285986010308657180) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843405) (lf 9372081023002843512934) (lf 1843405) (lf 1843405)) (node (lf 2056419) (lf 8117360102938608271372) (lf 2056419) (lf 2056419))) (node (node (lf 103914386186381) (lf 878307490923020316) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325083) (lf 9298023791147809767454) (lf 12819325083) (lf 12819325083)) (node (lf 1117015867253227672) (lf 12013928496) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70926889607277) (lf 7305703364793423233038) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 1409392645) (lf 3293455) (lf 10335649818) (lf 1409392645)) (node (lf 1384489) (lf 963877535123947578) (lf 1384489) (lf 1384489)) (node (lf 11806492703664571351088) (lf 8265042159511796252716) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 17248821471) (lf 7231754255613330292744) (lf 17248821471) (lf 17248821471))) (node (node (lf 3154370575) (lf 3342661) (lf 8117360116132747804708) (lf 3154370575)) (node (lf 16040468655) (lf 9150395792063801491480) (lf 16040468655) (lf 16040468655)) (node (lf 876621) (lf 9371846811632964010042) (lf 876621) (lf 876621)) (node (lf 1925347) (lf 8781641045777941495816) (lf 1925347) (lf 1925347))) (node (node (lf 10330428896601853558792) (lf 3539315) (lf 140746079174760) (lf 10330428896601853558792)) (node (lf 319511) (lf 7822284264148849655836) (lf 319511) (lf 319511)) (node (lf 12544308438262509764628) (lf 98415418376200) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7852564533) (lf 8191246158425383026700) (lf 7852564533) (lf 7852564533))) (node (node (lf 52228882915343) (lf 954870333990141982) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221977629) (lf 9371720700947792756776) (lf 35738221977629) (lf 35738221977629)) (node (lf 16846119067) (lf 15972810803) (lf 16846119067) (lf 16846119067)) (node (lf 141304224719037) (lf 8117459183229922230286) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1105927) (lf 3326235) (lf 140748495257636) (lf 1105927)) (node (lf 101716168319113) (lf 954873085252239432) (lf 101716168319113) (lf 101716168319113)) (node (lf 581699) (lf 8412724198492798189612) (lf 581699) (lf 581699)) (node (lf 57731139264549) (lf 8190993954647226564616) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1812111379) (lf 3539285) (lf 7305793455477668479024) (lf 1812111379)) (node (lf 3288719401) (lf 9371657643955939688476) (lf 3288719401) (lf 3288719401)) (node (lf 6241755205) (lf 8412670170690432434248) (lf 6241755205) (lf 6241755205)) (node (lf 13503584176538449985582) (lf 6051225687487578062860) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 85232590831888008332066826) (lf 3539325) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361316282518) (lf 8265105201110486532124) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12618104422856248672278) (lf 98415686811660) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974935) (lf 9445804899425009385484) (lf 974935) (lf 974935))) (node (node (lf 8191210140077751713934) (lf 954870334661230632) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103916399665309) (lf 8486367057400671240232) (lf 103916399665309) (lf 103916399665309)) (node (lf 105181121517887267174711324) (lf 882803945067020336) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 141304358985951) (lf 84672327663636) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1122313) (lf 3391797) (lf 130854501072956) (lf 1122313)) (node (lf 128655344124076) (lf 1135023667417153620) (lf 128655344124076) (lf 128655344124076)) (node (lf 8412670170696942895236) (lf 8412580084404233699374) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 134155788124324) (lf 120955406614536) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 86321931657363) (lf 3375457) (lf 9445615774628938547260) (lf 86321931657363)) (node (lf 864788446912544936) (lf 6862963500321660567580) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 7449862223) (lf 9372081006510169096264) (lf 7449862223) (lf 7449862223)) (node (lf 958563) (lf 9396092940) (lf 958563) (lf 958563))) (node (node (lf 1286173) (lf 878307490654584856) (lf 1286173) (lf 1286173)) (node (lf 12953526441) (lf 6346436652957855711262) (lf 12953526441) (lf 12953526441)) (node (lf 15101255833) (lf 1071955127135223822) (lf 15101255833) (lf 15101255833)) (node (lf 2056315) (lf 107761669537806) (lf 2056315) (lf 2056315))) (node (node (lf 88255274378863047984037892) (lf 1008913530458210348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808194401697948) (lf 9150611973642008690728) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1826911) (lf 1112511166905303108) (lf 1826911) (lf 1826911)) (node (lf 70926889394241) (lf 130851816718356) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 990873289130475540) (lf 1597573)) (node (lf 3154452519) (lf 900827139937992756) (lf 3154452519) (lf 3154452519)) (node (lf 12819325087) (lf 7379535393577343860780) (lf 12819325087) (lf 12819325087)) (node (lf 9371954918370892693662) (lf 12013371496) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 221195) (lf 3375425) (lf 14899019870) (lf 221195)) (node (lf 103915728511141) (lf 1144040762276560998) (lf 103915728511141) (lf 103915728511141)) (node (lf 1477220814650114056) (lf 9298023803242437673012) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 66527500738601) (lf 7231970428395444469768) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5838725143) (lf 3342701) (lf 108858899759174) (lf 5838725143)) (node (lf 134702859460757) (lf 6862999529118679597084) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150867) (lf 806225706286743560) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 7305757406889440149516) (lf 1859763) (lf 1859763))) (node (node (lf 121506572181645) (lf 1008913529384468508) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548349) (lf 9371972897029367824414) (lf 1548349) (lf 1548349)) (node (lf 1794139) (lf 13154803780) (lf 1794139) (lf 1794139)) (node (lf 70926889361469) (lf 792711606990929934) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 4630683653) (lf 3227925) (lf 8117414153830718210074) (lf 4630683653)) (node (lf 57728185999397) (lf 1116999922454822970) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115557171377) (lf 9298059827641410191404) (lf 106115557171377) (lf 106115557171377)) (node (lf 2105569) (lf 630578721601978376) (lf 2105569) (lf 2105569))) (node (node (lf 113260302033030) (lf 3293511) (lf 846766897147379748) (lf 113260302033030)) (node (lf 16040452263) (lf 9298185917435860516888) (lf 16040452263) (lf 16040452263)) (node (lf 99740291233317385855844362) (lf 9298185936127558189114) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 68726792429613) (lf 1152996279988322312) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1261038683667218440) (lf 3424633) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1515687) (lf 7896107269240841109532) (lf 1515687) (lf 1515687)) (node (lf 121510330785989) (lf 1112473779751305228) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114389) (lf 8191345237617185357836) (lf 16712114389) (lf 16712114389))) (node (node (lf 87421577519247) (lf 1035935127282958366) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311901) (lf 8486285992607378423848) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718605909) (lf 17181335680) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609606975676) (lf 9445624756539425865742) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 4764917767) (lf 3227941) (lf 120958090969136) (lf 4764917767)) (node (lf 792726454291169416) (lf 1026930679290298440) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1630403) (lf 8486529189186280128556) (lf 1630403) (lf 1630403)) (node (lf 59930430971941) (lf 6493920521460625080328) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 10403111059) (lf 3490135) (lf 8781532981377116962864) (lf 10403111059)) (node (lf 4362477613) (lf 6862945485923151052828) (lf 4362477613) (lf 4362477613)) (node (lf 6241755149) (lf 9150593976835685220424) (lf 6241755149) (lf 6241755149)) (node (lf 17114718439) (lf 8117261023746805940236) (lf 17114718439) (lf 17114718439))) (node (node (lf 87421711769747) (lf 3441023) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825639449) (lf 9150593952646429409308) (lf 3825639449) (lf 3825639449)) (node (lf 14430134471) (lf 1153057303689166860) (lf 14430134471) (lf 14430134471)) (node (lf 2023639) (lf 6493920524759159963662) (lf 2023639) (lf 2023639))) (node (node (lf 1351843) (lf 1026927928699289640) (lf 1351843) (lf 1351843)) (node (lf 139100906021021) (lf 8412616109902717845544) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053766813) (lf 1112510066051481648) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445881521099733975230) (lf 7305604288900155785236) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4899282953) (lf 3522869) (lf 122058944790596) (lf 4899282953)) (node (lf 33538393350181) (lf 1035945575126450262) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217821735768226848834) (lf 8265096203806836424750) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108203214782563847118798886) (lf 130851011411976) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 117110136283283) (lf 3490145) (lf 8117459212916736180292) (lf 117110136283283)) (node (lf 1532083) (lf 8264916049926136627228) (lf 1532083) (lf 1532083)) (node (lf 1827023) (lf 9150612004428334268512) (lf 1827023) (lf 1827023)) (node (lf 1007667) (lf 6493992581253686394892) (lf 1007667) (lf 1007667))) (node (node (lf 33537051025421) (lf 1008913529116033048) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622825) (lf 7379472335485979164702) (lf 16711622825) (lf 16711622825)) (node (lf 15101239497) (lf 806234503185203220) (lf 15101239497) (lf 15101239497)) (node (lf 8523833403) (lf 9530310670) (lf 8523833403) (lf 8523833403))) (node (node (lf 99517413499043) (lf 1135014320024813612) (lf 99517413499043) (lf 99517413499043)) (node (lf 1564735) (lf 9298194933431208296488) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 1071964475467087940) (lf 69825498701855) (lf 69825498701855)) (node (lf 17249067261) (lf 8117306064141126238228) (lf 17249067261) (lf 17249067261)))))) (node (node (node (node (node (lf 155653) (lf 141304358772929) (lf 8781442893991406600212) (lf 155653)) (node (lf 125906229469349) (lf 900827139535339566) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228341807) (lf 9150368781461153497132) (lf 4228341807) (lf 4228341807)) (node (lf 105785658228184424664121374) (lf 135802974437446) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 92919001325701) (lf 3506487) (lf 120959567364166) (lf 92919001325701)) (node (lf 59926672416781) (lf 1035951072684589152) (lf 59926672416781) (lf 59926672416781)) (node (lf 127007083520135) (lf 9298185929530488422446) (lf 127007083520135) (lf 127007083520135)) (node (lf 1108016365720846502) (lf 8191093033839028895752) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 117110136348821) (lf 3359079) (lf 990899677409542212) (lf 117110136348821)) (node (lf 31339638464533) (lf 9371720694350722990108) (lf 31339638464533) (lf 31339638464533)) (node (lf 13893165199) (lf 9372081019704308629600) (lf 13893165199) (lf 13893165199)) (node (lf 2007267) (lf 738667311682322444) (lf 2007267) (lf 2007267))) (node (node (lf 51131384569877) (lf 1144021517937393688) (lf 51131384569877) (lf 51131384569877)) (node (lf 11585104751533025091634) (lf 9297933719155262193694) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711852185) (lf 1071955127537877012) (lf 16711852185) (lf 16711852185)) (node (lf 17114816747) (lf 7231862345302922264590) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1597587) (lf 3178765) (lf 96767358402586) (lf 1597587)) (node (lf 11342766215) (lf 1035935128759353396) (lf 11342766215) (lf 11342766215)) (node (lf 1581121) (lf 9371783753541599313964) (lf 1581121) (lf 1581121)) (node (lf 1585337444088922204) (lf 140749501890668) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 95118293049477) (lf 3522881) (lf 15972810856) (lf 95118293049477)) (node (lf 1433647) (lf 7084252369413516525592) (lf 1433647) (lf 1433647)) (node (lf 13490512009) (lf 9298167918430513791028) (lf 13490512009) (lf 13490512009)) (node (lf 13282196222757367775272) (lf 882780300735184904) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10671546515) (lf 3285391) (lf 9445732885811436437596) (lf 10671546515)) (node (lf 9002839869819446395028) (lf 7822257242551085383708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569875) (lf 16577003528) (lf 14698569875) (lf 14698569875)) (node (lf 8121131109) (lf 8117450174931155845132) (lf 8121131109) (lf 8121131109))) (node (node (lf 990895282651873428) (lf 878294296917508126) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 33539064504365) (lf 7822194198753371848744) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832853203) (lf 16577691740) (lf 14832853203) (lf 14832853203)) (node (lf 114852675792889672121417788) (lf 846754802251038734) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13221568645) (lf 3490073) (lf 107763145932836) (lf 13221568645)) (node (lf 89464347826474012186542088) (lf 963877535526600768) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 9445602264933595545776) (lf 9150539918246993887276) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15772459235) (lf 5682236760618164142088) (lf 15772459235) (lf 15772459235))) (node (node (lf 3288457229) (lf 3260747) (lf 990882085223497764) (lf 3288457229)) (node (lf 131404458745999) (lf 7822131141761518780444) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695939) (lf 9371846814931498893376) (lf 1695939) (lf 1695939)) (node (lf 110016824868412175078228012) (lf 6051198665889813790732) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 101715094446217) (lf 3187075) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466519) (lf 9298059818845317169180) (lf 1466519) (lf 1466519)) (node (lf 16443416773) (lf 806241099718197260) (lf 16443416773) (lf 16443416773)) (node (lf 16443547861) (lf 999876090070286348) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606218043535) (lf 774711499381112872) (lf 122606218043535) (lf 122606218043535)) (node (lf 95509714830349899919622172) (lf 9297969753449839362088) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 68725987057693) (lf 1112496871106445348) (lf 68725987057693) (lf 68725987057693)) (node (lf 2089087) (lf 999877189581914126) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355786375) (lf 3457321) (lf 140749300564016) (lf 13355786375)) (node (lf 12550791341) (lf 1144024264971190339) (lf 12550791341) (lf 12550791341)) (node (lf 97926681115943860034904130) (lf 9298194935630231552044) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 125909316706469) (lf 84671522357256) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 46731190542357) (lf 3277149) (lf 990888682293264432) (lf 46731190542357)) (node (lf 106114751783081) (lf 8412471988117571960860) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832738501) (lf 9298185943824139583560) (lf 14832738501) (lf 14832738501)) (node (lf 9372022478413690945710) (lf 90169349013516) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 120407194820755) (lf 878287699444989976) (lf 120407194820755) (lf 120407194820755)) (node (lf 3825541145) (lf 9298185919634883772444) (lf 3825541145) (lf 3825541145)) (node (lf 9076798001593970114710) (lf 882803942785318926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515448) (lf 9445399576558056931342) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 29140078338083) (lf 878297596391964716) (lf 29140078338083) (lf 29140078338083)) (node (lf 139101174472877) (lf 8265096200508301541416) (lf 139101174472877) (lf 139101174472877)) (node (lf 139103053717661) (lf 882808885621522483) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023841377) (lf 103364025614356) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 548871) (lf 17249018081) (lf 8117450179329202356244) (lf 548871)) (node (lf 6641602578041397330052) (lf 1026927929101942830) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341871) (lf 7084360466799689891884) (lf 8523341871) (lf 8523341871)) (node (lf 140202833862815) (lf 120958292394076) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 900803497552822404) (lf 3440955) (lf 130855172161606) (lf 900803497552822404)) (node (lf 59927477723149) (lf 1035953271707844708) (lf 59927477723149) (lf 59927477723149)) (node (lf 8486430125394151096454) (lf 7084387492795500675124) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 7231916385199915925512) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7822230220957885309074) (lf 3211625) (lf 8781650085962545086532) (lf 7822230220957885309074)) (node (lf 93091568007182266614972436) (lf 7895990175650529263644) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1695945) (lf 9298276031209849946212) (lf 1695945) (lf 1695945)) (node (lf 2023651) (lf 6936768482219049484300) (lf 2023651) (lf 2023651))) (node (node (lf 86322065875085) (lf 878297595318222876) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107355) (lf 8264952079822667284510) (lf 12685107355) (lf 12685107355)) (node (lf 16711753881) (lf 882803943590625306) (lf 16711753881) (lf 16711753881)) (node (lf 16846119099) (lf 738668411462385678) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1409359877) (lf 3326221) (lf 120956614574106) (lf 1409359877)) (node (lf 15503581351) (lf 878307492936286266) (lf 15503581351) (lf 15503581351)) (node (lf 11806492703664705601592) (lf 9371810775139363586092) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101321437) (lf 76974940848136) (lf 15101321437) (lf 15101321437))) (node (node (lf 112161730035853) (lf 3227973) (lf 140753461313646) (lf 112161730035853)) (node (lf 11879702695) (lf 9297861658262689251352) (lf 11879702695) (lf 11879702695)) (node (lf 13490495625) (lf 8265006138411358617658) (lf 13490495625) (lf 13490495625)) (node (lf 16040943843) (lf 8191345235418162102280) (lf 16040943843) (lf 16040943843))) (node (node (lf 14429642887) (lf 3359091) (lf 9445804943405474496604) (lf 14429642887)) (node (lf 466967) (lf 9150422815860589019164) (lf 466967) (lf 466967)) (node (lf 12544308438262509879364) (lf 891811141637423112) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389566549) (lf 8781532961585907662860) (lf 8389566549) (lf 8389566549))) (node (node (lf 17044242358287) (lf 878304192522305566) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860077) (lf 8486276985408123666472) (lf 68723570860077) (lf 68723570860077)) (node (lf 16846151899) (lf 2023528) (lf 16846151899) (lf 16846151899)) (node (lf 141304224768189) (lf 882783599270068238) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 11074183301) (lf 3244315) (lf 11006705700) (lf 11074183301)) (node (lf 97318121824393) (lf 1116999922857476160) (lf 97318121824393) (lf 97318121824393)) (node (lf 1153027620096901296) (lf 9150548925446248644652) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 8634112179769926238370) (lf 6936615357632695353352) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 149536802717708) (lf 3391829) (lf 1153011673151143972) (lf 149536802717708)) (node (lf 35737416622125) (lf 8486213928416270598172) (lf 35737416622125) (lf 35737416622125)) (node (lf 1925315) (lf 9371954901322555981888) (lf 1925315) (lf 1925315)) (node (lf 69826438291503) (lf 8117234002149041668108) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 828746454143238280) (lf 3416479) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1368215) (lf 9150539909450900865052) (lf 1368215) (lf 1368215)) (node (lf 9003002017000365523092) (lf 891811141905858572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 991351) (lf 1071933684510949388) (lf 991351) (lf 991351))) (node (node (lf 999903581552459926) (lf 878304193193394216) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115557187741) (lf 9297996775047603634216) (lf 106115557187741) (lf 106115557187741)) (node (lf 105180088500219139439820828) (lf 1071955128611618852) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 115457138711704186634747966) (lf 78072574181390) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13355901063) (lf 3457327) (lf 122058407919676) (lf 13355901063)) (node (lf 15772115119) (lf 1026937276360065108) (lf 15772115119) (lf 15772115119)) (node (lf 8412670172896167502018) (lf 8486313017503677579310) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 125909249589412) (lf 103363220307976) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 83418980840616371656237074) (lf 3211615) (lf 1071953475720249392) (lf 83418980840616371656237074)) (node (lf 11879686313) (lf 9371702679952213475356) (lf 11879686313) (lf 11879686313)) (node (lf 6375989319) (lf 9371981927318366765128) (lf 6375989319) (lf 6375989319)) (node (lf 2105521) (lf 108861046964236) (lf 2105521) (lf 2105521))) (node (node (lf 981886983952629915) (lf 878297595049787416) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416622761) (lf 9298275991627431346204) (lf 12416622761) (lf 12416622761)) (node (lf 14430150809) (lf 999897533097164814) (lf 14430150809) (lf 14430150809)) (node (lf 16712114361) (lf 90169483231246) (lf 16712114361) (lf 16712114361))) (node (node (lf 55528894341157) (lf 900827139401121836) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100905971869) (lf 8412724196293774934056) (lf 139100905971869) (lf 139100905971869)) (node (lf 9298167940976811278492) (lf 103366106349628) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70927023611969) (lf 122055723565076) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1106053) (lf 9482770506747171569856) (lf 8117459186528457113620) (lf 1106053)) (node (lf 8412526040113556504708) (lf 1144021519413788718) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575583) (lf 9297969755648862617644) (lf 12953575583) (lf 12953575583)) (node (lf 8265145767599913156766) (lf 135804585050206) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 900812294652502148) (lf 3277117) (lf 14764834908) (lf 900812294652502148)) (node (lf 12684992677) (lf 1144039662764933220) (lf 12684992677) (lf 12684992677)) (node (lf 40136939708425) (lf 7896071253637961613364) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500754985) (lf 792708308187611144) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1237015) (lf 3244397) (lf 9445804930211334963268) (lf 1237015)) (node (lf 134702591025301) (lf 9150368772665060474908) (lf 134702591025301) (lf 134702591025301)) (node (lf 1843401) (lf 806221308240166920) (lf 1843401) (lf 1843401)) (node (lf 2056403) (lf 792710507210866700) (lf 2056403) (lf 2056403))) (node (node (lf 121506572230797) (lf 900827138327379996) (lf 121506572230797) (lf 121506572230797)) (node (lf 16845889723) (lf 9298059819944828796958) (lf 16845889723) (lf 16845889723)) (node (lf 1117010369560772760) (lf 16577331248) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 68727732019293) (lf 8117360104038119899150) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 2483134469) (lf 3457297) (lf 130852219371546) (lf 2483134469)) (node (lf 57727112241161) (lf 1008913531397734458) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691421873) (lf 8412616112101741101100) (lf 106115691421873) (lf 106115691421873)) (node (lf 1843421) (lf 7305541231908302716936) (lf 1843421) (lf 1843421))) (node (node (lf 81605370723245044522893318) (lf 3162439) (lf 792723701618835492) (lf 81605370723245044522893318)) (node (lf 97318524477583) (lf 7822284261949826400280) (lf 97318524477583) (lf 97318524477583)) (node (lf 745539) (lf 9298167921729048674362) (lf 745539) (lf 745539)) (node (lf 2056427) (lf 8781650052977196253192) (lf 2056427) (lf 2056427))) (node (node (lf 1261021641035644936) (lf 3252619) (lf 1153052355081388136) (lf 1261021641035644936)) (node (lf 93696104730989123072213014) (lf 8412580074508629049372) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832804051) (lf 1071955126732570632) (lf 14832804051) (lf 14832804051)) (node (lf 7852433461) (lf 891789699013197836) (lf 7852433461) (lf 7852433461))) (node (node (lf 10551816850382935736334) (lf 963877533244899358) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 68723839311925) (lf 6641611585233067819048) (lf 68723839311925) (lf 68723839311925)) (node (lf 9224371956933029675162) (lf 15973376110) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224522429) (lf 8191246159524894654478) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1006706695) (lf 3490077) (lf 103365904662576) (lf 1006706695)) (node (lf 101716705222793) (lf 963880284506996808) (lf 101716705222793) (lf 101716705222793)) (node (lf 680003) (lf 9150593961442522431532) (lf 680003) (lf 680003)) (node (lf 59930162520133) (lf 639585920856735752) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 10134659219) (lf 3359063) (lf 8117450194722365145136) (lf 10134659219)) (node (lf 4362477615) (lf 6346436651858344083484) (lf 4362477615) (lf 4362477615)) (node (lf 7315497029) (lf 9298113886230101524552) (lf 7315497029) (lf 7315497029)) (node (lf 16040943847) (lf 6936669403027247153164) (lf 16040943847) (lf 16040943847))) (node (node (lf 85232590957989897477251082) (lf 3359103) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515577) (lf 9371909845535072895004) (lf 1515577) (lf 1515577)) (node (lf 12618104419007622332438) (lf 1071955127001006092) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2040055) (lf 5682263785514463297550) (lf 2040055) (lf 2040055))) (node (node (lf 1335331) (lf 963877533915988008) (lf 1335331) (lf 1335331)) (node (lf 139100906021045) (lf 9150449844055423057960) (lf 139100906021045) (lf 139100906021045)) (node (lf 105181121531399715324264476) (lf 1112496871911751728) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 140204578824415) (lf 6493947549655459119124) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 2751537157) (lf 3424565) (lf 140750105870396) (lf 2751537157)) (node (lf 128655344107682) (lf 1144030866671910996) (lf 128655344107682) (lf 128655344107682)) (node (lf 8412670172895966150788) (lf 8486367060699206123566) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 122054918258696) (lf 1892455) (lf 1892455))) (node (node (lf 99516071190675) (lf 3408225) (lf 8117459208518689669180) (lf 99516071190675)) (node (lf 434227) (lf 7084324429206577840156) (lf 434227) (lf 434227)) (node (lf 6375989263) (lf 8412724220483030745172) (lf 6375989263) (lf 6375989263)) (node (lf 958547) (lf 9396125708) (lf 958547) (lf 958547))) (node (node (lf 15944730714125) (lf 900827138058944536) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526425) (lf 8412471989217083588638) (lf 12953526425) (lf 12953526425)) (node (lf 16711868617) (lf 1153019920428040206) (lf 16711868617) (lf 16711868617)) (node (lf 8523849851) (lf 108861181181966) (lf 8523849851) (lf 8523849851))) (node (node (lf 88255274414894044227608580) (lf 1026927928967725100) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9298023808194401632412) (lf 9298185926231953539112) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332690034719) (lf 107764152860740) (lf 53332690034719) (lf 53332690034719)) (node (lf 70926620958785) (lf 140747421515796) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 8781650059574266019860) (lf 1204359)) (node (lf 6912548903) (lf 954870335466537012) (lf 6912548903) (lf 6912548903)) (node (lf 17114325179) (lf 7822257251347178405932) (lf 17114325179) (lf 17114325179)) (node (lf 9371950412022486253726) (lf 130853897093224) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1155085) (lf 3408193) (lf 14899052638) (lf 1155085)) (node (lf 97318390243469) (lf 1135043458626453624) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512069) (lf 9371810779537410097204) (lf 13490512069) (lf 13490512069)) (node (lf 57731139051561) (lf 8117414143935113560072) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10268893331) (lf 3162479) (lf 1071965570348154950) (lf 10268893331)) (node (lf 134702322458773) (lf 7084360458003596869660) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698586323) (lf 1112470480947937288) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 8117414146134136815628) (lf 1728691) (lf 1728691))) (node (node (lf 121508719730837) (lf 1026927927893983260) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738222026805) (lf 6420241649148895789096) (lf 35738222026805) (lf 35738222026805)) (node (lf 6376104027) (lf 16577495108) (lf 6376104027) (lf 6376104027)) (node (lf 68727329366109) (lf 8781442890692871716878) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4630814725) (lf 3277077) (lf 891797395594592282) (lf 4630814725)) (node (lf 57727112224777) (lf 1135014320964337722) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197728441) (lf 9371846803936382615596) (lf 141300197728441) (lf 141300197728441)) (node (lf 1859683) (lf 630578721870413832) (lf 1859683) (lf 1859683))) (node (node (lf 113261375774854) (lf 3408201) (lf 8117450188125295378468) (lf 113261375774854)) (node (lf 12819226767) (lf 6198817663272125448220) (lf 12819226767) (lf 12819226767)) (node (lf 1695949) (lf 9298194943326812946490) (lf 1695949) (lf 1695949)) (node (lf 13429788191944845590604) (lf 5682236762817187397644) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1261038683667202056) (lf 3449251) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1515671) (lf 8265042150715703230492) (lf 1515671) (lf 1515671)) (node (lf 121510330785941) (lf 12013633548) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114357) (lf 990868890815528972) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606218076311) (lf 1116999920575774750) (lf 122606218076311) (lf 122606218076311)) (node (lf 33538661785629) (lf 6862999535715749363752) (lf 33538661785629) (lf 33538661785629)) (node (lf 51133398294557) (lf 17181892736) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345000124) (lf 8191345238716696985614) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4765048839) (lf 3309861) (lf 122057602613296) (lf 4765048839)) (node (lf 828755251310133384) (lf 1035937878545055816) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1728707) (lf 9150611975841031946284) (lf 1728707) (lf 1728707)) (node (lf 57731139018789) (lf 7231790284410349322248) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14161240211) (lf 3539287) (lf 8117459201921619902512) (lf 14161240211)) (node (lf 4362477609) (lf 7084306414808068325404) (lf 4362477609) (lf 4362477609)) (node (lf 7315496973) (lf 9298167929425630068808) (lf 7315496973) (lf 7315496973)) (node (lf 16040911023) (lf 8191048000041778364428) (lf 16040911023) (lf 16040911023))) (node (node (lf 102815008792731) (lf 3506559) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639541) (lf 9298167905236374257692) (lf 8120639541) (lf 8120639541)) (node (lf 14967038151) (lf 12013649934) (lf 14967038151) (lf 14967038151)) (node (lf 2039929) (lf 7305577264003856629774) (lf 2039929) (lf 2039929))) (node (node (lf 15235063971) (lf 1035935127954047016) (lf 15235063971) (lf 15235063971)) (node (lf 106115557138605) (lf 8486403086197690269736) (lf 106115557138605) (lf 106115557138605)) (node (lf 123709890928845) (lf 98418102698032) (lf 123709890928845) (lf 123709890928845)) (node (lf 9445881518900173848766) (lf 8117261028144852451348) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 40134926082057) (lf 3359031) (lf 13154189380) (lf 40134926082057)) (node (lf 26941055082509) (lf 1117010368419266646) (lf 26941055082509) (lf 26941055082509)) (node (lf 98530627489893313900199942) (lf 9298113871936450363438) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118569510) (lf 140746616209416) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 99516339658901) (lf 3514795) (lf 891820485338775620) (lf 99516339658901)) (node (lf 1466531) (lf 8412490002516081475612) (lf 1466531) (lf 1466531)) (node (lf 1958095) (lf 9298185957018279116896) (lf 1958095) (lf 1958095)) (node (lf 811091) (lf 6936714439023520940044) (lf 811091) (lf 811091))) (node (node (lf 51129237069837) (lf 1026927927625547800) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622809) (lf 7822194193255813709854) (lf 16711622809) (lf 16711622809)) (node (lf 16711950549) (lf 882803943187972116) (lf 16711950549) (lf 16711950549)) (node (lf 17114833147) (lf 9530343438) (lf 17114833147) (lf 17114833147))) (node (node (lf 125905692565667) (lf 1144021519279570988) (lf 125905692565667) (lf 125905692565667)) (node (lf 4362592315) (lf 9371981909726180720680) (lf 4362592315) (lf 4362592315)) (node (lf 69825364451415) (lf 1112519962998456388) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304359002337) (lf 7231916391796985692180) (lf 141304359002337) (lf 141304359002337)))))) (node (node (node (node (node (lf 286725) (lf 17249050873) (lf 7231970434992514236436) (lf 286725)) (node (lf 125905424130181) (lf 954870335063883822) (lf 125905424130181) (lf 125905424130181)) (node (lf 4228341791) (lf 9297942734051098345516) (lf 4228341791) (lf 4228341791)) (node (lf 123710025195679) (lf 108863664521286) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 110511187370117) (lf 3522871) (lf 122059079008326) (lf 110511187370117)) (node (lf 33538124849165) (lf 1117015865977405536) (lf 33538124849165) (lf 33538124849165)) (node (lf 127008023044231) (lf 9371972905825460846638) (lf 127008023044231) (lf 127008023044231)) (node (lf 1108012517094375590) (lf 738665112927502344) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 117110136283269) (lf 3408231) (lf 8781641078763290329156) (lf 117110136283269)) (node (lf 33538661720085) (lf 6862972507520915324956) (lf 33538661720085) (lf 33538661720085)) (node (lf 16040845519) (lf 9150621013826612281444) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 738667311950757900) (lf 2007251) (lf 2007251))) (node (node (lf 51131384569869) (lf 878288799225069596) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 9371720695450234617886) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711950537) (lf 12013748250) (lf 16711950537) (lf 16711950537)) (node (lf 17114816731) (lf 7305649321597894688782) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1597603) (lf 3244301) (lf 103364428267546) (lf 1597603)) (node (lf 15503532199) (lf 1116999922052169780) (lf 15503532199) (lf 15503532199)) (node (lf 70922862567473) (lf 8412580083304722071596) (lf 70922862567473) (lf 70922862567473)) (node (lf 193522637217886) (lf 1153052358504087662) (lf 193522637217886) (lf 193522637217886))) (node (node (lf 94568470126724) (lf 3547567) (lf 17180917864) (lf 94568470126724)) (node (lf 61026184060943) (lf 7379400274593406222360) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490512009) (lf 9150611980239078457396) (lf 13490512009) (lf 13490512009)) (node (lf 13282196222757233557544) (lf 8117459179931387346952) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 14429642899) (lf 3309935) (lf 120953527664732) (lf 14429642899)) (node (lf 9002857884217955877012) (lf 8264979100320919928860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8043744303020015894674) (lf 806234502379896840) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131093) (lf 8191237151226128269324) (lf 8121131093) (lf 8121131093))) (node (node (lf 990895282651873420) (lf 878296495940796446) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 33539064504349) (lf 7895981175048344272936) (lf 33539064504349) (lf 33539064504349)) (node (lf 16846135515) (lf 14899634270) (lf 16846135515) (lf 16846135515)) (node (lf 114852565098911132447113276) (lf 846754802519474190) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10000375941) (lf 3522841) (lf 108862657576996) (lf 10000375941)) (node (lf 89464347826477860678582280) (lf 1008913531800387648) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1153027620231151800) (lf 9298113870836938735660) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369789603) (lf 78074452492296) (lf 15369789603) (lf 15369789603))) (node (node (lf 3288457225) (lf 3293515) (lf 8781641061171104284708) (lf 3288457225)) (node (lf 8781505959783715618958) (lf 7895918118056491204636) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1794255) (lf 8412724209487914467392) (lf 1794255) (lf 1794255)) (node (lf 13429788191944442740780) (lf 6936642381429482881036) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10268876937) (lf 3219847) (lf 10268876937) (lf 10268876937)) (node (lf 1564839) (lf 9371846795140289593372) (lf 1564839) (lf 1564839)) (node (lf 14295802005) (lf 1112485874379390988) (lf 14295802005) (lf 14295802005)) (node (lf 16443547829) (lf 999876090338721804) (lf 16443547829) (lf 16443547829))) (node (node (lf 122608365592719) (lf 878296496611885096) (lf 122608365592719) (lf 122608365592719)) (node (lf 95509714830349899516968988) (lf 7084387486198430908456) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 68725718556749) (lf 891811143516471332) (lf 68725718556749) (lf 68725718556749)) (node (lf 70927023726687) (lf 999877189850349582) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 10134610055) (lf 3522857) (lf 107764756545596) (lf 10134610055)) (node (lf 15772016813) (lf 1144024269602144328) (lf 15772016813) (lf 15772016813)) (node (lf 97926090784102505085681668) (lf 9298276000423524368428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134705543946405) (lf 9445426594857286320136) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 46732801155093) (lf 3293533) (lf 8781641067768174051376) (lf 46732801155093)) (node (lf 11879702697) (lf 8486258964412544385052) (lf 11879702697) (lf 11879702697)) (node (lf 13758931085) (lf 9371972920119112007752) (lf 13758931085) (lf 13758931085)) (node (lf 2105583) (lf 96766418878476) (lf 2105583) (lf 2105583))) (node (node (lf 120409073901723) (lf 878288798956634136) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639529) (lf 9371972895929856196636) (lf 8120639529) (lf 8120639529)) (node (lf 15101255893) (lf 891811142040076302) (lf 15101255893) (lf 15101255893)) (node (lf 13872496543863466164280) (lf 84671925010446) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 29140078370853) (lf 878300894926897196) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472861) (lf 8412670153098246389800) (lf 139101174472861) (lf 139101174472861)) (node (lf 9298167940976811344076) (lf 882808893070671932) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70927023841345) (lf 107762072190996) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 286731) (lf 17249018049) (lf 882786897804951572) (lf 286731)) (node (lf 8412526040113757855906) (lf 1035935128356700206) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341855) (lf 8264952087519248678956) (lf 8523341855) (lf 8523341855)) (node (lf 140202699612319) (lf 135804450865244) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 900812293645844612) (lf 3473723) (lf 140750776959046) (lf 900812293645844612)) (node (lf 11879686309) (lf 1117018065000661092) (lf 11879686309) (lf 11879686309)) (node (lf 8486466157489704943750) (lf 8264979113515059462196) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273498697) (lf 7305703361494888349704) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7822230218758660702340) (lf 3309929) (lf 107759388131396) (lf 7822230218758660702340)) (node (lf 103916265447589) (lf 8264925057125391384604) (lf 103916265447589) (lf 103916265447589)) (node (lf 1843407) (lf 9372063007504822370404) (lf 1843407) (lf 1843407)) (node (lf 2023635) (lf 7231916387398939181068) (lf 2023635) (lf 2023635))) (node (node (lf 103914386186389) (lf 878300893853155356) (lf 103914386186389) (lf 103914386186389)) (node (lf 16845873339) (lf 9297969747952281223198) (lf 16845873339) (lf 16845873339)) (node (lf 1117015867253227720) (lf 12013830180) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 9372081034554964132026) (lf 8781388847497343172622) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 2483101701) (lf 3162383) (lf 122056126218266) (lf 2483101701)) (node (lf 15503515783) (lf 900827140340645946) (lf 15503515783) (lf 15503515783)) (node (lf 11806492703664705601584) (lf 7822320301741961707564) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1843423) (lf 6493884492663606050824) (lf 1843423) (lf 1843423))) (node (node (lf 918828892453707908) (lf 3260741) (lf 6936768495413189017636) (lf 918828892453707908)) (node (lf 12819243183) (lf 9297933715856727310360) (lf 12819243183) (lf 12819243183)) (node (lf 1646729) (lf 9298023806540972556346) (lf 1646729) (lf 1646729)) (node (lf 16846282987) (lf 990866691792273416) (lf 16846282987) (lf 16846282987))) (node (node (lf 7895918115861830975622) (lf 3391859) (lf 1071978764487688286) (lf 7895918115861830975622)) (node (lf 516135) (lf 9297996768450533867548) (lf 516135) (lf 516135)) (node (lf 12544308438262509879316) (lf 98415418343432) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389566517) (lf 9445615748240659480588) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882915351) (lf 878307491057238046) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723570860061) (lf 9150359772062875484200) (lf 68723570860061) (lf 68723570860061)) (node (lf 14967070875) (lf 1466476) (lf 14967070875) (lf 14967070875)) (node (lf 139105067049149) (lf 882783599538503694) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13221666949) (lf 3277083) (lf 11006738468) (lf 13221666949)) (node (lf 101716705222821) (lf 1135014321366990912) (lf 101716705222821) (lf 101716705222821)) (node (lf 1597507) (lf 9298122878036193493036) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 7231763262812585050120) (lf 1876069) (lf 1876069))) (node (node (lf 149536802717704) (lf 3424597) (lf 7231970450385677025328) (lf 149536802717704)) (node (lf 3288719405) (lf 9150296715071022415900) (lf 3288719405) (lf 3288719405)) (node (lf 1925339) (lf 9298185939426093072448) (lf 1925339) (lf 1925339)) (node (lf 13503584176538450182222) (lf 666609717644263436) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1269787) (lf 3441021) (lf 1269787) (lf 1269787)) (node (lf 2023591) (lf 9298113862040845713436) (lf 2023591) (lf 2023591)) (node (lf 1761367) (lf 98415686778892) (lf 1761367) (lf 1761367)) (node (lf 1040503) (lf 1152998479011577868) (lf 1040503) (lf 1040503))) (node (node (lf 999903581552459918) (lf 878307491728326696) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139101174472891) (lf 8265006128515753967656) (lf 139101174472891) (lf 139101174472891)) (node (lf 105181121531399715726983196) (lf 1153019921904435236) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 115457138711704186634616894) (lf 1071934784022609934) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13356032135) (lf 3326257) (lf 12617318460) (lf 13356032135)) (node (lf 102266259734690) (lf 1035944475614822484) (lf 102266259734690) (lf 102266259734690)) (node (lf 7822338331541218279556) (lf 8486340039101441851438) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1099004218327990436) (lf 107761266884616) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 83418980840616371454885892) (lf 3277151) (lf 8117450201319434911804) (lf 83418980840616371454885892)) (node (lf 12953460909) (lf 6420241642551826022428) (lf 12953460909) (lf 12953460909)) (node (lf 7449731143) (lf 9298276015816687157320) (lf 7449731143) (lf 7449731143)) (node (lf 17181819056) (lf 120955675049996) (lf 17181819056) (lf 17181819056))) (node (node (lf 981886983818403986) (lf 878300893584719896) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416622745) (lf 9372062967922403770396) (lf 12416622745) (lf 12416622745)) (node (lf 15101255881) (lf 98415820996622) (lf 15101255881) (lf 15101255881)) (node (lf 17249018041) (lf 96766553096206) (lf 17249018041) (lf 17249018041))) (node (node (lf 88253503491431971867082756) (lf 954870334929666092) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100905906333) (lf 9298167911833444024360) (lf 139100905906333) (lf 139100905906333)) (node (lf 9298154428528259072156) (lf 1071960077420576828) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70926889590881) (lf 9932963860) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 891794097059708948) (lf 1204357)) (node (lf 8412526040113757855876) (lf 878304193998700596) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114341567) (lf 9371756731943835041836) (lf 17114341567) (lf 17114341567)) (node (lf 9371954918371161194654) (lf 135804585082974) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 106507) (lf 3309885) (lf 130856648556636) (lf 106507)) (node (lf 11611185293) (lf 1117019164512288870) (lf 11611185293) (lf 11611185293)) (node (lf 57729259986953) (lf 8265006135112823734324) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273269289) (lf 792708308456046600) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 2080579607) (lf 3260781) (lf 999907975907491910) (lf 2080579607)) (node (lf 103915996881045) (lf 9297942725255005323292) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159128408264) (lf 1112466082901360648) (lf 123159128408264) (lf 123159128408264)) (node (lf 2056371) (lf 792710507479302156) (lf 2056371) (lf 2056371))) (node (node (lf 121508719730843) (lf 954870333855924252) (lf 121508719730843) (lf 121508719730843)) (node (lf 16845856923) (lf 9371846796239801221150) (lf 16845856923) (lf 16845856923)) (node (lf 1117015867253129368) (lf 12617932860) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926889492573) (lf 8191147080333092323342) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 4630618117) (lf 3522833) (lf 140747824168986) (lf 4630618117)) (node (lf 26940786647049) (lf 1026927929907249210) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197744829) (lf 8486403088396713525292) (lf 141300197744829) (lf 141300197744829)) (node (lf 17248821469) (lf 8117197971152999383048) (lf 17248821469) (lf 17248821469))) (node (node (lf 96217938911367) (lf 3211591) (lf 7231970443788607258660) (lf 96217938911367)) (node (lf 105015240155279) (lf 9298059816646293913624) (lf 105015240155279) (lf 105015240155279)) (node (lf 876611) (lf 8486529196882861523002) (lf 876611) (lf 876611)) (node (lf 59930565189677) (lf 74774039298056) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1261038683667218452) (lf 3375481) (lf 1153052355081388140) (lf 1261038683667218452)) (node (lf 1515699) (lf 9298023790048298139676) (lf 1515699) (lf 1515699)) (node (lf 14295916741) (lf 1153019920025387016) (lf 14295916741) (lf 14295916741)) (node (lf 16980582645) (lf 8781541968785162420236) (lf 16980582645) (lf 16980582645))) (node (node (lf 10551960982613777399830) (lf 1008913529518686238) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738221912093) (lf 6862972514117985091624) (lf 35738221912093) (lf 35738221912093)) (node (lf 1810525) (lf 15972884590) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 891790798524825614) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4764803079) (lf 3490079) (lf 107763951239216) (lf 4764803079)) (node (lf 6789194545579406164104) (lf 1008916274136809539) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 811075) (lf 9298167914032467279916) (lf 811075) (lf 811075)) (node (lf 59930162520101) (lf 81372987424776) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 10403094675) (lf 3408215) (lf 882802290967740464) (lf 10403094675)) (node (lf 35737416605737) (lf 6420223628153316507676) (lf 35737416605737) (lf 35737416605737)) (node (lf 5167947789) (lf 9371900862525073948744) (lf 5167947789) (lf 5167947789)) (node (lf 17114718443) (lf 7231817308207136849932) (lf 17114718443) (lf 17114718443))) (node (node (lf 85232590957988797898440714) (lf 3383707) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362543157) (lf 8412724189696705167388) (lf 4362543157) (lf 4362543157)) (node (lf 12618104422856248573974) (lf 1112519959240359948) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2089207) (lf 81373390077966) (lf 2089207) (lf 2089207))) (node (node (lf 2617548835) (lf 1008913530189774888) (lf 2617548835) (lf 2617548835)) (node (lf 103916399599773) (lf 9298023796645367906344) (lf 103916399599773) (lf 103916399599773)) (node (lf 123709890978005) (lf 891811144321777712) (lf 123709890978005) (lf 123709890978005)) (node (lf 9445881521099734106334) (lf 6936669407425293664276) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2751668233) (lf 3473717) (lf 108864805060676) (lf 2751668233)) (node (lf 128655344124066) (lf 1008923977362178134) (lf 128655344124066) (lf 128655344124066)) (node (lf 1630279) (lf 9298059828740921819182) (lf 1630279) (lf 1630279)) (node (lf 57731273482279) (lf 9127657480) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 99516339626131) (lf 3440993) (lf 990895279094595644) (lf 99516339626131)) (node (lf 483379) (lf 7379472334386467536924) (lf 483379) (lf 483379)) (node (lf 7449731087) (lf 9298185950421209350228) (lf 7449731087) (lf 7449731087)) (node (lf 958515) (lf 130851279847436) (lf 958515) (lf 958515))) (node (node (lf 33537051025429) (lf 954870333587488792) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711688377) (lf 9150341752166807830558) (lf 16711688377) (lf 16711688377)) (node (lf 14430052505) (lf 12013699092) (lf 14430052505) (lf 14430052505)) (node (lf 8389615723) (lf 120955809267726) (lf 8389615723) (lf 8389615723))) (node (node (lf 99517145063587) (lf 1035935128222482476) (lf 99517145063587) (lf 99517145063587)) (node (lf 9298010295745849426076) (lf 9371972902526925963304) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 69825498701911) (lf 135802840219716) (lf 69825498701911) (lf 69825498701911)) (node (lf 14167680482238421467232) (lf 6493992585651732906004) (lf 14167680482238421467232) (lf 14167680482238421467232))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 81371109064724) (lf 1335431)) (node (lf 6912598055) (lf 963877534721294388) (lf 6912598055) (lf 6912598055)) (node (lf 12819226783) (lf 8412553061706957799468) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 140749501890664) (lf 1843297) (lf 1843297))) (node (node (lf 3020136461) (lf 3440961) (lf 130856782774366) (lf 3020136461)) (node (lf 103915728511117) (lf 1144050657881211000) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490512069) (lf 8412616116499787612212) (lf 13490512069) (lf 13490512069)) (node (lf 66527500509225) (lf 846751503716155400) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10671562903) (lf 3211631) (lf 1153030364848783430) (lf 10671562903)) (node (lf 6936804533563976614036) (lf 8412526031313100505116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916691) (lf 9127223304) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056518695862450) (lf 846753702739410956) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121508719730829) (lf 1116999920441557020) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738222026797) (lf 6641602578033813061672) (lf 35738222026797) (lf 35738222026797)) (node (lf 6241869851) (lf 13289021510) (lf 6241869851) (lf 6241869851)) (node (lf 68726792364093) (lf 7231970431693979353102) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 9463472261) (lf 3375385) (lf 8191345245313766752282) (lf 9463472261)) (node (lf 57727649128457) (lf 1144021520219095098) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197728433) (lf 7896161321232462676012) (lf 141300197728433) (lf 141300197728433)) (node (lf 6913040483) (lf 8781280757807751200776) (lf 6913040483) (lf 6913040483))) (node (node (lf 113261375897743) (lf 3162443) (lf 882795694166409252) (lf 113261375897743)) (node (lf 16040583343) (lf 6346391615862070296604) (lf 16040583343) (lf 16040583343)) (node (lf 1679555) (lf 8412616123096857378880) (lf 1679555) (lf 1679555)) (node (lf 13429788191944845590572) (lf 78074720927756) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 84122774184073) (lf 3473785) (lf 84122774184073) (lf 84122774184073)) (node (lf 2023609) (lf 8412616103305648078876) (lf 2023609) (lf 2023609)) (node (lf 14832804037) (lf 16577036300) (lf 14832804037) (lf 14832804037)) (node (lf 16980549861) (lf 990868891083964428) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014032031887) (lf 1134993975838007326) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570810925) (lf 7084360464600666636328) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718605853) (lf 806241101328810020) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606779068) (lf 990869990327156750) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 9597689991) (lf 3326245) (lf 11812012080) (lf 9597689991)) (node (lf 828759099802173576) (lf 1117002671837872200) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1859779) (lf 9298185928430976794668) (lf 1859779) (lf 1859779)) (node (lf 59930162274341) (lf 7305577260705321746440) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 7748434236364146507923) (lf 3178845) (lf 891809490222497840) (lf 7748434236364146507923)) (node (lf 11215908654132681343016) (lf 7379454319987958022172) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1679557) (lf 9371954905720602493000) (lf 1679557) (lf 1679557)) (node (lf 17114718415) (lf 693631315408535564) (lf 17114718415) (lf 17114718415))) (node (node (lf 120407194837147) (lf 3539327) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362543145) (lf 9371954881531346681884) (lf 4362543145) (lf 4362543145)) (node (lf 14967038103) (lf 16577052686) (lf 14967038103) (lf 14967038103)) (node (lf 70926621024313) (lf 8191020979543525720078) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1368227) (lf 1116999921246863400) (lf 1368227) (lf 1368227)) (node (lf 106115557138589) (lf 9150485872852442087464) (lf 106115557138589) (lf 106115557138589)) (node (lf 139103322218709) (lf 135801498042416) (lf 139103322218709) (lf 139103322218709)) (node (lf 9408965512754617893054) (lf 693635713455046676) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 79791760605869319544422404) (lf 3408183) (lf 13154222148) (lf 79791760605869319544422404)) (node (lf 59926672416805) (lf 1135024766928781398) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217785703672605851654) (lf 9298167915131978907694) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 6493992579054663139336) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 117108525703317) (lf 3539297) (lf 9445624786226239815748) (lf 117108525703317)) (node (lf 1466515) (lf 8486276978811053899804) (lf 1466515) (lf 1466515)) (node (lf 1695887) (lf 9371972933313251541088) (lf 1695887) (lf 1695887)) (node (lf 111830139851395718072385586) (lf 7231862344203410636812) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51131384569883) (lf 1035935126880305176) (lf 51131384569883) (lf 51131384569883)) (node (lf 9150449853405299277976) (lf 7895981169550786134046) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15101239449) (lf 1112496870032703508) (lf 15101239449) (lf 15101239449)) (node (lf 16980599019) (lf 130851414065166) (lf 16980599019) (lf 16980599019))) (node (node (lf 125906229436579) (lf 878300895061114926) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362592303) (lf 9298275998224501112872) (lf 4362592303) (lf 4362592303)) (node (lf 69825364418591) (lf 1153029268759904324) (lf 69825364418591) (lf 69825364418591)) (node (lf 17249067257) (lf 7305703368091958116372) (lf 17249067257) (lf 17249067257)))))))
set_option maxRecDepth 524288 in
private def p38949 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23f442b453d8a7a4ace952871ea4db0b0493652b18582455a3eac7d50e3d497e0e0925ea55b139495652af8692110a956c4590bce152c29d92a0a557124428b483b926a20ea954c93b11ed212642489451151236649e88d8a54f076c10952a588be1acc26852a38d6a1acc38f52a189a24a7e35786ad0e3d4a7613b801f018124b6109831306a5233649688cca5370094268529983c209da94bc7050e261f0294ac0c71ce14a4e0248297015d4a4622f871ea51b1ac4946528f8d621342946c29723594a2e0ed820ca513138c0545287979a0e745e2528580be02f2941c4af011d4a061ba8442a4ff18842e8527d860207d293dc2c124f3017c8ab52778626043a93ac297233d49ae02481db24d549ce48b83c5112b249444a482d913220b2938c01f017949be2a185e891c3251c470526d8d6209dc01384d0a4d70a5c10652698582499e35891aca4cb1d043dd47c381ae1f0a931c05f017549863588276a4bf035c2d7816a8c3b1d6c3ab861ca4bb130425e925b8eb61d5c309525989860ae40ef8270a4af0d0c38d8684a4ab00c432e823d121f243c234484f924a213a929c1db04ed1eb63d687b30e3d494614a81db0421493e30d88e6a49b0bfc17e8028a497456c3615249843a44e248cc4dd0066028c8ad86c08c3723c448c46178c36131c30b46df8992133c30a46d78dbe1b5c26851cb8eae10748e547db8eae1f6a923c3d90f061eea922c045095a11ca921c37b04bd490617c80fd06de0c8a901cee702fa416a464c8c90975255690189549227251c489523f8e761dc291ec4171006112a1c3c2f702a20e1a91dc2f7070d48e619e83390391255e4ab89548ee31d541bd8770a46f16840d98152a46b0d2422548ab928e22aa919c15322c22092918c82d113222ca917c147011921d649e8874a45b039c185488992ae2222915c17d1fb148a60be8e64a44f0db412f5225844e1a1a911c11b0a321552910c1cf061547668ec830aa43f1d543b851bf8eaa46fa90ec5350e3d486e39f87b8a3df1d341ae91eea4331d541bd91bea42f1cfc3dd521586e6105c1788444a427040c2f452118e9a1c9c8a6876711ab480c46a516787fe10a276dc33522ce218243dc1851db5207e40f887a86170bd4185520f8eae1df43eb520d929a2332905c0c31ecd482610d920780f647da902c1792051480e4ab8936a3ef0d9c3a691f690cb24ac4325201913e24ee49e893aa3ff0ec48f851fd827647ee40e8940864f0be419351f98efa1eea8fbc2470ece47d6432892b127d47ce17c836b064547c61b3874d05ea1ca40f391ef8ece0c240e7c8731271072e0e58349039d47b68189029092640aa8f5c1791da147a639f866923cf1c4c3dc4fd79fae05f480448a5903e22928f2c6350bcd478e3218668a3c3470409d4843927a210a8efc0e1026d477603b813a921324ac48451db8eaa1cf41b88770a3b3475409b492d929a2102410c821125a1bfa8ebd1b1107d47564398840a3a70cec19c87d90e261a1272cc0e703d639628e8c6430d0d473e34b84791d5119ce19a86730851473644e8873929a21ca8e5c7890fb521f6410887d0669472644f8863927a218a482c9571209471e03e8e611cba124c72f51c5866a459c41f51c3845a1b7434451c1908624f444f51bf8e6e1dc28dec71706a546ee3a38324908b05f47f5481d903a21128dcc2fb0eae1e2438f432185f20c82192c2f9064946de86c879721a946d620291b38ef20e1617b8384a363255c46a51af8efa1f628d6c1db04e120f6492883c8f8716a40b5431f85f20c7a3dfc7c30e061efa56ecadd177e0e9c5e351ab8e2619aa5ecc7410f812f561ff8431066a19ce8b3889a8cdb1d64115864b0d09113633687050ce51126226833908912f3e5ec8bcf0fd22f528d4c339068e09728d3c0d702d5469602580a8a3471d143344805900a105c3ed51a186f2097a8cfc04922b1110602380a88873110421c8352a33b1574245519ba30e1964487c8b10d46206640c890ea3332454456c9351159155e3a98556a32f13a4023819b0151451e0259146a32b0cd4435893d1101123622d848ca327012c27380aaa3230a74055486d925621b2130c2270d11096e12d833b04c1463e11686430d09463605d80bd011e0234095841f06f245228c5c4e309f2116c035848b0052145c0549157017604940ad841f2313182c0e6518788a2135432c803108d1461626a86590d81460e2e89181905245fe49288e4a2fb114426a865f007a11a28bdc73f0e3d45e6458885d91e221728bbc5af09a145d63cf86c4a2e700648b8c29322b145be01e82390cba07ca8b6c94d125d22d64a288b4a2d7007c00c808ea2d30cd4438916792ae21f28b2c251011d4576013801922b9458e33c8c36a297108c3be914a905f25144175161928a21228afc84b128e20c28aec4df08e1456e48c88f11055456627180aa90b724d442d515789fe02f28aac4c30992145a8a9c32d066210b28a8c5c10e5a1e8a47dc8fd11f5453e1fe82f7073e0e128a6c5190aa5452e3ab860d0ffa1f6a8a4c759044e0d4a103c41d0f120e620fcc1f9040e00a28a3c4e708e145162008430a28708b43455141844e1a1289fc5650246166289ec35705ea07b41d8830899f31d443a98cf898e30ff41ff8c70a27701b424751398c7e19ea3b0c74d0ec12ace1ab83611565) (ReplayFast.packedGroup 6 0x42a9bbc5590a4d49260ed92488c9b0784326537584e209d41118419058d4dce31085caa6e306cc4a3536f83ee00a29b6c1090e92042a23dc4ef0cf211ea9b5d23108d14da6084810b0e920c829b3c747064d4d960698175126149f6294846324fa04329b1c69915d14d86160827691db22fc476534589de4d12089c02304210436089801702194d7e2d8871ea66b05d499a535789a64d5a301c8ed0c054d7628280bca6b7124c9acc65d08d14d5e2958466a6ab10743c487dea6a7190c3425351807e02aa9a7c84f09754d362d088c910a6054a9a5c5370a8a1c7a9a4c47d268e119a9a2c65d09264d129a3c8b511514d162348679115222d423f534388324b2a411c8b510454cc6998933aa683012414e80a6a63300ec98c533f8a3e037a99ec06501194cee069817902a54ce63c68398a66f0d4c094c125025200a299ac0d302a54cce26c87970d8d1ade295803b09b21ae435b85d311ca4a72998c84925394cbe00e808ca65b0a4c978532b9152167c44152bd86024af28bbc50722ed4ca623793278e8a19aa992c4ad08dd4c8e01c81f501de193c2948474a64313643cb86c2a63f1574244531d892a119a98bc049262d4c6e97e808aa6331b048cc929ca62f0a5c05351a589ce469298ac2932325079607781e500254c4e445889ca60f0ac405f52e18b3a23224afc89312bd4b3e0c1803301454ad633286670e3d4a76295846aa4ab1ce44a65249851e084291bc9270da1055e2cf80d302ad48ce33c847ea4471b448f7c9271175474e02182510115467628580be849b093412a8352a337141403580baa31b019422d9306a29b142c94e453d85f614f2487c451121d44fe02f918ca2731c2c96749618932495248cc09712312536321866a92971d6c89f4947806648ca4a2c28325c124f639491ee926b12648cd49338ea6488a498c09b246d24be3a89248908b05d4422492b8eae474a492c501233924063a891388cfb1d4433e467b8ea219ea233c45108cd11ae228846a88cb1144232446988a211a21c4c2f707110e0e17b83828aa71d4c2a948fd8ea645323b2c74d0ec91da63a687688ec71d343b147678e9a1d9a2aac7530aa91f3e3a787ce8fa31d3c3e847cb8e9e1f2a3e6c74f0f991206229848082b3026c0ac41578136055a0aac09b02a911ee229847a88ff114c23f41538136054a184c2f506110c3617a830c816b026405a447d88a611f2051c0970145229e28492b49127229c4494867914e219a423c8a7108d20de4538836918724f4461487f927a21fa467c93d1201226649e88ce80272264009485f9132217a429c89910a522fe4a388be90b3251c42c48db91fa236a468c8fd11a1215647e8854920724ac4814835925620d248ec94d125d23c64a6894a91172534445489791e2225a475c92512c122e649a88b8910725144414817928a205a463c945123923164a288ea8dff24cc37f48c392621bfa25dc8c50975230646184ba917f230425d4885918e12ea441c8bf09750cd644283349103220c19a487f91020cd240dc87f0669004e40d8012902f205c009531188a2126432c803125f3135497c52e9808a11c2922c459248948963ac9224a35f1d5c8d751c38eb2470a8e8c75923a148564019214900b1d5c402518f8eb2463a130c75904c1461e24c9186891f116c247448988b6122289dc45b22751f5e3ab87d695670d8c55947df8eae1f7a3ecc7570fb1149e22e852688df116423747dd8eae1f7206fc2ff01bd0c8e17c83228d0f1d6434351438eb2450a345c7590d151a0e3ac8682a27b1ccc89e51418eb24502342c7590d091a263ac86888917116c245464d88be1932236c45908d911d622c847488e71164239447188b211c22b2c75b0ac9495e22c92e88e231c4492b530f89fe498a986c807243133e63a68cf8a28f11648a3530b80d61414491c2b1017923be3698605124624944775233812e05d40699233014509a6011826902dd4c2614791aca5d30144272854b0cce11d22d3c5a725d14c1e02181db00514c1625e84c70bd14c0e15a8352924f23c449353018f8e1b4a97fc04509ca116429f84ad08dd02562748094a5fb01840318352a5f71aac36952f988d24bde8cc86c0a5eb00fc0544095852602b2049c093002a0252979c45909ca14fc028846ea5e31ac41598270a2db1e7c2e84217866a1bfc8b6887e841f085c00c820ea5df1cfc3e052ed8a3a16d2975c1bb06a54ba62d2871e910f0cd445388869097251c42552998d664a62973c45909be11ba95ac5af03824ad2972cee920d605f481352e1850a4b82971c45900a211c2879d0ef0f2e43ca970c27904fe49a477e420785f6081a96fca4714a21fa452648e591ca249445752dd8b4617a295ad2b502d540fe81f8f3b02fe3b7281fc17b030e40fa96dc7870fb54b663cf86c2a5af2ffc5f787e91801443e80f852b221d4b5615e83528a7b17b42f487830e8214f2957c375255e05321ccc2fb08360e62969d2d3030e05fc76852d39dde05ec81652d18aea184a967c7130d5e1a1c37252cd819239e2965c2fb07314b2616086b104e14b1e3cc879f21314b1635a871ea5870a5c960c1db04e921be44c886ea573005495c526f8c5649ba95fc375011524be49786fea57b011c0c680d702214aee00f8210a573007c10652b782e24ad600e80baa53b0b04358929c90af)) (q (ReplayFast.packedGroup 6 0x53760ed826ea9b72a3c3f78a82a9b3119c47285caa9af22c430d86bca9ab159c28b54d38e0a1532a68d1692819533e26f849d08dd53362719448a997130428b54c98946145a670c8ad08c914ce1ad8ce0865b046c47e413d8b821cb42994135827a0cb409a47cb8eea1f2aa63c35d0ec94bd627192f4a98b52140e8537b80da4deaa61c4e708dd2ac65589070a7bf06549ef54c192861d9aa5fc18120e152f62d185010c2511d60258474a977252c2c754b9803e09baa5bc243296b47d43b354b383b60852953d2a7054552c634c8766992714642974b33a73e0c32558c42720c12a965998aa501ca2ac255ac69b23ed2ac60718c92954b2a9455880e91569085e31f8216a95f01ac282848aa95b0dd4223529ba53605ba495c92b0c254dfe00a937ea95713ec28b41cf839e0c32a54c4e508e9529e026810f0046084aa52c4f128ad2cce5528b1d01ce2ccaa51c0d31261047608e80dea9431c9c3b2549f8bbe1d043dc4faf8c1a108c3ee4f8b9f5e3e147c586591f193ebe7d7949d8cba197c7e64faf9f5e196c7d6549b89d2067c05754998e9a0da408b887ea92f0edc1de83ab1919302e6058c1915e20e7457a4c1998160e841d38c0c98172bcc60583b318313c5e85a8f16a7074e0c6158c15073a308a9c1d38318320ea4606538387460ed460550d18bf24e0a81ec11f03a51b1e08190d08d7f3edc0d9903c8243048408e802889671afc25986c6a92b4bf40145493806200bc6e1549185760afc1a9548f84720c1c0fa548d88d245e68bc81f4a9171d6c3aa8592a913015402c8e34a90f049c014496188a22582a3ac7590eae1b92868c749064942eea3a8f0ca15f0a3414590aea16b42ec8688287216942ee140827d21753d2e13d8f069e0b3c1432f8f4aa90b107c20d92608df7255c3a7840d28421bec43e54838a82169aa40c81f0dfd51fe168821b17a951f602c84f1016951ee142827f05063bf29d4c729275151e64448948a8ef006413a547585123beaa39c04d021151c632c865b1b854f3e026810d02160be49e7546f850a1b0aa36c06b124951ae0be859f02a551a645593568be3016423f45eb8bd613042f85285899e059c13b526389fe017c9429263095e519e046808f04464e52a2ec05f28b9519627f8516a8c71f1c3025461833e0a7c056545f8526456400a945d8562455aa2dc4e9273951661bc825ca497137492580a2a8af016423e545585da514e1738270a8a3055c07783a90ba5513e3cf85d2a677167c99d544d884e2e4aa25c8e50ba551262528516a88f214c4745445904a028aa21c46711ca1732a20c299015950fe2718440a87b0514188c311021150ee26184c1071a05bc0118274a873015c23e5437802a00742d4819509a205bc13580aea86b18d428b543381ae50c61c6816ea85f476c106542d8e4a1d82a15c6dd285308b4342542780fa1a7c8fb54258276189c42388fea84704641ad8137107e21048d888730aa61bd41854229805249341148352a39347242184781822e04ea3bfc77f0f021342a10c40d0f99507e3468900a83b005400f8214a837116427284d0a8331ac498447fd8efa1ff43dc54178e521d9aa0ac77b2475504e20892caa8231cb42e487a2a81f0f7c223535d80d64d72a06c72d06c20ed4916540ba0f250263cb907ea80f019424585730119501685190a70f2e424aa01c7fb08421b848d751fb8e4e04dc8fd8764a803100c21653ff8db61f729fec40108594fee26f92e899d30fb49204ce3822e3386073813697bf33845ef8bdd0d1a2f6a670cce30d361a546704ce399d21a4467153f988024fde3f883630eca480421653f58efa1f6a9f9c015091949fe2ce927ea7e3168c28384d0a76f114c9db53ef8cf24fb6351881911754fae3c18274a7d3108c3ef53e78f22179a9f2c5e90be2166c3c893e3910624443615191809246429f0c4c90dbf1b7c30984230fb14e7e4328876a34f4e7c8d353df8b5217a29eec4cf0bd14f6e023819b015d4f662d4816ea7af12ec9ead17f0b95217e42f891aa76f48cc35593b6a69b034c9a653b188b64ec297cc4510cb24be29e9c01d01214f462d781d0a2ef1ac48bb53b38e8e4eca9b0c6b126c14f3e06a8352a79b48dc44253cb8f064b2a9e4c27f0d564ef49cd53c7a2f207ca9e2d34708d14f0e0e280baa783007c13853bf8b5a1ad426853bd8c3622129ddc50901754ee601e865f08d54ede45c88c0a76b011c0c680a8a4df168c0cd926ea76708241905263a4c6107c94253b18a064a8289fc50500ca44fa9d7c06508b6129c49253ad807e065405453ab8f8e2d1a9d4c35d0ec54e7601f939ca74f192424753a589aa119a983c1c1260d4e8e2f685e90e821dfc38f53a18f1210743ec539f883605ba9abc03b26ad212e8bf84ba9067249c41946039096180a9cec29301554e6e32f9396a73318ac2f353978d561b029cac14b02860d4a9c9c73f0cd54e462798882a27f122c89f848ca60702ec98180bca6d70dbc19142c5a6d6028a161c2c3058a0d4a96ac2b925a94e3e0e281c706a54c0e20f9302a71b0a9405e538b8322035c0b7538983fe00a29c3c33903994e1631b85e6a4ef052493b523389de48ca975c1bf25d54e0e28c85530a5e483446b5381828a4bf29bfc01f04254df643e8861048d05060a4814106a54dee0378352a6f3035c0208543028e) (q (ReplayFast.packedGroup 6 0x1414af752d985064b6295bc50903824adab0dc16704ed586648888c70d9d4f8e35593e2a4e70a0c3cc92730d854f2622893c8ac2b076cb0a5617861e08320f9c03d0cbe4e6c42f81f2ac2b0e3414a826eac270c4c10656118c361b12b07c2992875206e445881aabbf026caef55cb8b5e572ab06c41b0399582e32f827f0d8158269d184d0ac0f0b049ae5605882a110ab01d4850399058e20d816303995806a4185e90f6e169aa41c5ed290617aa9c5c5a9271557fe02f8043249957f642295fd030640b2afec8451fa54e2610593888227005c08955fb85f20bf410a55f98352572c0d355f789ae00dc0be95f32beb460405153c380ce4f0aaf9c59f02fa1742981c069260557c615b80beabdf1d643ad806b091d57b6af6818703063f92af6d06b03023faaaf5d073030e425aaf4c0a32462119aaf3d35710924ceaaf2d35724624b3aaf1d09303063fbaaf0c759091d577e2d08882a83b083ca0e95dd85ce02f2aedc0572b79573612795ccabb30bfc17d816eabaf14240e080baabab076c9a155d381ae063c0268317022157462d9935ea68709d49a18270a967013418b94b2ab9f006c013820cab9b0c3c10755cb81ae05c2ae4c74706414e36029938cab8f1d6c0958352ab8b0fc40ae83f8a60313cc98055c3892611a2abcc317041d4f1e01e93c6a9e30a34a78548f8072523aa3fc35f28fd4cc601d9330a633136498c54978e6a55e2a37c4dd28dd50de27494369833525c60c53718b424dc28fdc36923f5338e1ad8ce2a7f31c8c9fc5345807a4d1235bc4b90d6d515e2789456aae31cacab854b18e4a52c2857c285215d50f6020943ca81f0daca07535b807a4d6a9cdc4d527354a7601d929ca4db142c936493d85ea24f2ae0c415295955861ae9560a9ef010ca7b45f189e217c2aa5c4092a9553ce39494f2a9cb0a54a72546189d251829dcc4d52771505e1ae9416a82b1024a0a53778b564dda937c4e924dd4b3e26d92ce82af05e40ab492f8d2224ba97bc4d525ee11a29edc4e927b554c62749530aa7b0f7ca9e555f87c2557aa61c04b298511d627384748c9b1acc32646c786de1b1a674c74319d156fe39c8770ab7b124c91955bb80ca12948b255b9823e0742adbc413058d518e3109462ab6b1d1c334492588b62492ad9c2b329d556c63219140a9fb0134a7e47c383221f0a9fdc4ab27f556be270863528c94e6e13f939aa733168c9cc55ad8b52065c2f755ab85220e2cad4c2af04dd14f627084fb0c5a14f2a70c4e129c1569e33c86d0ab4b187ca32516580864592ad1d3950121568633c890eab3f13e4245559d92762232acdc50109a1566607a8028ab2f20844a487a2a5231174948518b89c602ac251935d04c6462aacac26b09a1564e358827291c3136447089130b9a12e436052a188b214ec2eb92a0a697116426892a50d6a4d2aac8c4530b3a13b4441558f8c1a1f6aac6c4a9228d562e24b93b6a7bf193c236533989d24f7a0b3c16726714f1e9e38468a8af1254a2b5589809614fca6153918b3a4e42ac3c497246544e689c92caab0b017c987946724f1457e069915e92bf13fc05f47cd88121dec1c2895f0f99560e06b8168ab03157c30a541985665062abfd027036641b2abec7790f451e8639587a0a5cb4b4c972557b8bf20cb2abcc0e90b86324aabbc74902064daaabac7250d3655ce1b38762aae30efc0f683088f431aec3bc83ad0f4155be1b494a0aadb01dc09a556b8a860c8aaa2c4092a89478608b836123c24ff2ab4c5850211559e08c8136aacb086c12155638e5e0c2aab0c7290611557e1b5955d8e860c82aadc0fd034155663fa94c78e52531aaabc7792475555621087dcaaa71dd43e751cd885247341845551903a1e02aa7d1c1026955364788938a7ef1c8c9fb554b8ef61f3aaa4c6f50aa5551e1b68747040a0c92aa2c77b0bf61f3aaa1c415088d47261af91c9048555061b88322aa7f0dc439e8320aa7b1d2408291f2aa7713740515539915a2302a33c41f28cd54de2a18590a45f0104917515f836624c48af947caa6b0f8c224553380860c3c129820caa63067ca90552f8b5250c2a96c7b70e3d549e2d184fb2a4d54962d481972a4954ae1a992d5071609baa19c18f286554a60358028aa4f18b430c5525871a05b2a1dc193287602b2a90c0492a41548e02482a10155548615080aea8db116ca3643c5884e0f12a8fc4e3295554761b7831ea63f140498f54bd8aba52f2a8dc065011d546602c9232aa2f13340145515828e024aa89c27905e533063f68cc0a577005495d5511803e19b4246550f89de11fa911c4ef244611faa86c0432491542e01f9170aa1313e4252950780ca1232a64c6430d05208e27c94c880ff208c03f550584de540e011816eaa0300fc8ac54ff8a9e1b3c33a8488878b1e6c1e253ad89d24eb2a7ec317041953ee14a91aca9f3063c92f54f78496076410646a58eba476c35286a10466193c10748ef817602f40d582a511dd53d60228472a9e70d7418654f18f3e1aac92554ef856202fc2648272a9db0d9403b8240910f0bdc2038886a9d70e34139529b8b660e4494d52e389be4b8aa66c4e3232152ae31794aaa80f12bc01f84f9280e5332992c03f09ce4c92a74c03f05324562a73c4d7006e119aa72c1db29c70e3413a54e189f218d4a64447f80ae11faa6fc62d0a2d) (ReplayFast.packedGroup 6 0xdc23488b10c36506473d96d30f221aac0ed95ab1a423494457883d124e22a422884e1254a4d94b0a8113046609248a095a106a639c489d8563025639d4a92968f1cc9044e1078113060203bc0698e65032e50c2b0ac4e10a5247929b2c4e102e605d42f68e650c7218b4b0a8e7d26ca39d2b0bc5bd2b2a506473d8d211a4a53f4b0b82332b4239c2b11c4c909f6539473a934f1cc956568c285bd006e39a414596f52a071bac73d51859cee16f62de91871162186ca8195952c460ac48ab801f051e4612b11c279051a59a41589157003e01a4033941920e636d46dc9622acd30a3413c9187115222d4aed82b126ba455c8348d9f1b42007c03480672c4754ac127843b05e556562de9503230e22cc41688b10c3600dc26b96232dea028c158966922ae007c01091852d7e06040bd86eb09fe57ac7f9903509c24e2c2d49594ad7f1bac839566985620a448ab801f230b09c43549184ac47461c45488b504f20a2c158930b22ae411c00f95db25e24142a81d6230186540c7b68d5d1abe461c45488b522c200dca0c828f03b63dfc13796f52bb60e041468f751ee258547b396171eae53840ab8f76ac2f076cad594fd0492585ab11c0c32a063db46ae8d5f230e22a445a88b10c36196401b9419055a0abc7bf96f52bb60a347ba8f712c2e3d5ca708f772d9a1bb47c0561788b6076c02694fd049e0d4c9bd9668aa07030c01b828b2dea1bac7bf5445871a53ac13784cf2a0516f60618f7b2e020ac4a2290930b7a506485245bda2ae005400f806900ce585c9ae908909de16f4abcc6ed214d51161589157002a007c03480672c2e13fc05f8dad1b5600dc26b84510dd61bb485290a70d56588432795791fde5b1483795cd271e4baca225579802a007c03480672c2e36b46d59579049e0bb4b11941d20620c5cb5f906eaaf3005400f806900ce585c6d6892d2af206fc83796bf2061585e6d68dab04f20a34837952b049e585aa22d09b288a40c2b80d04d05165c0437590a4ae03590cb7fc0372c415bf63199090925b0134b1d801f00ce24b2b7dc26b02dd5a4617c9690adf30acc93056f7916a209275dd433099e53aa755d6e91d76124c75556e989325ba2b7ac6ab25f12a9e56f8077154d5bce20191c8ade3128c24656ef8f325952ae6c29b2b9952de1b394b68b7b1e5c01b84d7012e114435596552496244448a8883115a16f49d256ed85624c22b75c2b105e55ba624a911ea197197c32c90caa463135c967923125395b9e67e8d0d0fea333ab72c4f511054f5e27993d6adc71e5cb2a56e1a3b6084ab6fc65f20995b7600f801901195b6e3a3936aadb312ecb6bd17f0ba54d961529300a69f025c2d0934f26c94f5e3cb86ab09ae025c22886210b3a4e449eb891108c65b4aa86c7150f714cae128950c9a634cac9ab4d2f9a6234bc1a956cd89ae1e5c0c196cc8ac74dec2b1848eadab13842f656d38d561af2b68c79909655b3e14884af18695b3635b86bcad97535c23456c9851e09d2b62c6ab2d895b1e32f964722f95b163cc818124955b0e32f9620ad8306040515579853655e2b5fc79902f6492ab5ec1ab01695aee35593108b7f025c45888a91166186c441882d0d8a16fc05154f1830e53c2b5cc55d0a021852b5bc1490a92166290ec541243957a601b85e70bda14a40b995e8ad6b16a40cb85ecad670104ac256b1abde01ac22d8041249a5612962c27725324b12b57c4e1273151160ba968f28895ab61c6938aad5705ec83856a98d564612ad0c6592b415a9e26b80372b871964ae155a189ae00dc24995a0a89f14ac2ce944ead4b007400a810ead47060c3cb924aa4ef013493b56a189da577ab4fc45f03ba00a2b4ec38d05455a6e2b2858ead331cfc33856978a361592b4ac1470a861662b49c6b504e15a461b58352a663167c998568f89e6577ab46c549063a043ab45c6ab2799511eb42944726755a2692784b2ad0f4d5c4729684acf745f432f82892cf55a162cf852b02f21732b41c31302195a0687190dd0cf2439ab3fc75b0eae185ab3ec2830f3e12cab3dc79f2c8d59e61fe93f6acef1e4429485eaaceb1e7c0bf85d0ace755dc19187430bd559c61118258acdf14ac536566d8eaa165ab35d1990d8959a606a8028accf1aac9c856658d5613bc44156638d5613bc45f566190261122b2fc2830f3e4f8a29cc4170fb9036629c80d8acbb4094b079054acb7067c0565659808e066414c80a6a6ef193438f40d981b24ddab2bc7b10bcd49ce2139272acab1aac3615653921224fab28c313294d24be48e8907125d593e0ed8295061e0852b26c2c10d621b9291bc4ef0cf248dab25c3e9042548de32c86ab09aa11a497b890f11620b2c91b56498d5658fab23c8b10c3612ca9a6c09b2699591620a83e30885590e32f86592099590632f92f681b7036c014563f807a197c13f92f6ac7b1d8c8fa8244ac770be417e8212ac7316242c185e6ac6f08041b683e9063d4d6601e9358ac6b0664053563384a6092c1a95631a5623bdab17c18f02dd58b608f8352a9fb076ca7e562b916a48cab14c02901aa4b520b1c0bd098a1324284802904ee02e40928162a9fb0a54a7e5627852a49a2b12c1db235a083410886b32b69588e97587c2ac431aac97b4fd5a75a3f52b0fc6111029584e02182532c2552ce14a94b2ac3b10842098814abdf)))) (q (q (ReplayFast.packedGroup 6 0x5bd4b5480012c562442336c261299219b410856f785121e7c78047bd8f061ef2669ccd311754e060239380addb0374b7b567386de59caaedc4c32dd91b7e264862b0ab21b7a8e9d1d3104d4f9e272925700a252a432786650d7a169c9f3558780ae561aa75c2b105220e341375271871a53ac13784c924e14fb624a865d0cf208f49f695daae130704ae5570781ae58baac5c05709de562ab71c4d92dc55c168269703a30e4d1caed57018f2e5b4ab67d07d2a1f19e424b823d0cb64fb4a87543b853e50ea03fc49700ae08f403f9232ad9b0a2478c56bf871a06a2b5ac367048554162d481972a094cd63a183268c0716843019334ad571164022924cacd312bc9175635808a12acac2400b801648cab0bc65b22f154b64f381eb13e9546e38a87baa97f196c48c4c0f981e2ea40f58c52a7870a3414590b6a7030a7cb1a45bb8b761192490c91f124222ac45c8469000248ca9bcc65d224d4d6628493c2a453010c97851d3915a11aa8dec57f012545e662d8bab0d2a31728b1d3590cba45e281dc17520753f7625796b29faf12bcad74fa785620a441794e239c42388c1a94f8d9fae05ec0c38fdc9d7736bc6d8835299a7249c367493d83d61a6c49e4cbf823e073248cc28b123132c63da96b492331aac48c47af8f5e54b264fc29104e11f0e38591bc8ebf168c92d45f1876a2c0a1c1d6171cad0956b11811309ae00dc12a83832d7e48a4257875f0146209441388b5115a11a49ac864f209e010c12895bb2b5a5454049908b003e052c2f88213064619d439e8bde8ebf05cca5f96cf26f25aac81945bd894616bca8d892503864dea1c1c2552c460e0c91495bb0536044c84595ad095e018c375868922c642a21c1c2552c46044c26b803708c2113491496bf07064d6432e88a9116620bc41680a302e61d7c84a85bd2bca1f0c7f84bdba7a205ba3e1c291071a3aec61a9583054a12940d5947d21151d7e9ac88a9116a53843af43838226413a143c3e9021d0956b11811309ae00dc1c1922904aa0a1cadd908b28324cac854864f278a5462143c1132d990956914838304aa09e4b11811309ae00dc7d382871f1a076ca0c932b008609447e7864f041a11a43a388a926d622d48e9805300ca48cc7dc4383813e0954b1181130f865afc7f89381212a4d5c45488b5070656ec3afd08b00b248cc37590a88707044c7f8909526ae22c440c852b0736118404e82c9089a413c32e96690346053c1c684af19a632c41c18cbf2a7a327c0f382f117b50e0e1fe83831116227421784290ebe0d7c3535381822609e426b80372e020944add908b00b256b495d86eb0c9e42a49c08468ae03044c26b904f29c2422c3758059268a42a23e1c7c31ef95bfe02c9344a97f52fc7f856f78a6a149ab5cc5a32d710926127824906a5095608996bf04aa030c29e8e78ad9f41c40c3909484ab044c12a96cda0e20a1c8274255ad7e044c3e18db11b5e0952b5fc1131ef959a62578b3eab3f0194252959eac47044c8515617830239b2a82c38d2a094fae9f59342ac2b5bdc0515613908e04daaf5c79b24fd565626785eeaa3718bcb5c549583be09da914c11324523df296ec62d25b94da60618e76a453044c3e1c0c31cf116f684a817d206504fe2d79432823b48a47394113823a5174089411d827e00dc26b85bd0cb211a4459882d01465bd43e1811d03021bac7f9411d823a00dc2de96f52d7d1f0e01b84d70b7a196423488b3105a028cb7a811d0f861bacaf547c3806e135c32c84690b7a22cc41680a302260474b7a96bf02f605cc3759379206914f61289514827f16f4089811d09ae00dc837813f0a7a3fbc0c080a310561bac30d90a50dda5bbc853453d82260474230828f292904fe6d6906f09ae00dcb218469116620b40518173030e05ec0c0909320623fbc2d487c32716035c020841b0a7a074419e813f26d116f6089945d051a0a2c089811d09ae00dc2de549584a2010c978932b03b60834b0987470cd21c3422f87130c8a4d0c13880d7055e52522decf7120de410c32c85bd283211a402c9073270358ac454531b8082023c9c080928b7b56ec834411d8b7a0a6c08e81128b7b044c2de8461089a590cb6752f185f20bf410645bd8226517408982790b7a0476230825129fa04722dec5bd006e135c32c8469115222d44588819124e186c145811304f23db497882332636542433a86a2a5e34bc498dd04700b248cc3759050a5e3542498d867500324bc482886ab2da613dc36786a10dda1f8c8294255aa2a0954257922f003e56ac97e5515895e545298dc4a52a3516f613c811308c216f4aca811d84a2010c99581db2b5654cc10682f9063219a4386871908be191498d92fd0052539408e55ad895e45922dec1130b7a5656145904ca30b12bca5545bd84a253f2089d5950b7a135c01b91850cb211a445488b502264c2c15894191ce2455c73d80532465044e8c286592b2a16f408996ff283239eaa97c1972a5d4d9629496ae82270a3401b84d7230a196423488b10c3622b445495950b7a025c2288e471cda506473d86ab2da613dc3c888c10b36585c72b962302264d94230845109c24a948d195ad2d5e3994b478e74822716f41468e6d2c2e395c2cd84d70cb200dc23488b10c3609e408993659ce65b342b1c6ed1cf9044eaca95cd0b7a585c72b84d70cb2) (ReplayFast.packedGroup 6 0x5e0613c86b702e602b2bbfc4d708d1564e1599592a2670804899531381120de4173825e8443088401442cd859a453c989842aaefb0a5c96184c301555dee3c287d6a58b197c962566980ca59a2bbcc037030e0b129eec223058d46568ca82a88d435b4c3f186a083eb126408941f189864f72003c1f5000e07c2bbbc78d26855dd632f865b22055dce31d8822aee3011c8b8576f8cb6410abb6c4d90b3e026cac5576b972241f28d5c70323555da638c87130b695d9eb6b8916aec71184b218b912145559e1b49566aebf047c30681cc9727116c5c94b919722413cb59c65d20fd55feabf8f70972713e42684b918cb2196c8224b8f8d3a2e260f5904c96f30d1c19c8256937f138c832975f21425d8c73e92f52a02465c9da962904f254d484c903720ea167404d90ab0f7e13643cf96b31f02072c27a81b3137e2e4c9f182d5215a0b7493a8b8916f20aec132825917220db41ce8b8ead67465c84c84e32c5241d4855879f2a0209e46dd8dbd2c6a5acc93a908309225b1c8295765818e4192bb1d76324ea414abb1d0ab20ca5d7c8509197213213642ce84e3018e4ed4b148f81206e026c0b390ad09e64f240279082aebf4194a8f8e7d09c65d7c3775761853209c2bafc0c72c52059c7c0518b808e462abaec01f016e09da301c1b30c0555ae25494aaaa3f12bca8f52c585163c1a60ac4af29bd3036049808f00c64e521decc15181a0f0c1de8c9a981b305461583c1181930561db83bb07663052910c21b05a601ec123513386da55723d4d133219644423d2c7a50de21ea264ec3712ad5325617c836d06a510ce20a81d0885f101c8d9432988660ca42174c8d8ffe5ce25c5cc9d192a17fc5c54c59877e0eb46464397872e4b12628c4c709921e3a625cb8318d217fc6264b818e5248849d44b7f96fe312c5c085ff18b12dfe6288b7f0bee2e1a628c5f90bf63142648c39f07720ec4648575b86760d34027814c9e1b41c4a3d90af1e19128602284a100ca0242ba3c237047e4132b6fd6df21e1511e2699446ae3b137cba34ccb8fd6332a783c4d71e0d32961d48ca4a7fb0d849fe570189b25c02b15c4932c555ade3b696b6ad43114cb50568589a65a12b46c04d2d195a1e2699686ad631294b585437804250da89fc2ff227d4cc62699330ab9713f4ae54c0b86ee302a8d3c0d7234d2c7639a8b1caddb1024b8e54df89c2537a2d8c5b12dd95b266569634ab67076cb6452a18d6256ca94ec4d3253923be27988ee8bbb1774950527d807a49f29dbc4ef276d4e8e26793a2aeb31e1426852f389524bcababc6db0c255d562498254aa6f18d4a9b5753a6ba5d0ca9457518f1a1c7a03fc02f00fd5d3e319906c8da31aac27986d0accb114cb32546d894651b2ae5c45909be4a3a0e1c1c30726572aba6c4d9277b1aac9de9396ae971c64335546f8d5651ba2a3c8a9116a56f2027c04f0a8d059e27f92b10d620b0400f802109a202fc0b39260ae93013ca6757478956145aba2c5e1298556262549588ae871b748c7541b89c218d42d4853f0bce12a4236873f25e65c84a0d57418ace1222ad9c2912b6516ee32c86ab09aa114448988ab117e16ecb69532f802e4cba960c295258157de3cb95f6a307060c8c192cea3df54648f7973f8cf21aac27786d0ae7b153c45488b529495cee1e68274ac97592c10857398dc210843ec573787f209941f946bf8d7e445ab9ac359164142d600b801d011d42be85790b4ae6709f414290c4ae6309f48e9c65f2461332e3f187e919953c1e01b91d29933326466783b1195132661dc83bf19313c167838f04a3a7474c051572f85160a148584effa0fe196c77f4f078cb219747834c3598b630d43498c5cae5b35bc6ee80c51a9d59c617396708a8f12a42a392e6ae57116c0ca85a90c6a5bb4268943727461924246572980de5c320c8c5430c6a16a40c885e88dc71b8c116970cab4b1244ad243918b660e42b93c04525d211bc3a29720ab3716bc22d959aae4b019424695b1011d5c8e00a806f26a611c2b90c6b30cd558a60cc8440a5b31aac26c92d8a9bf13eca6f55f383821862305d19b28ca182ca5754c189b657ca99fc1932a41192e115864b0d0d3b1e0ed96289833045c44394c09817203c90f4b2186124e7c1224b1d86b6039c186492f8ea218fc4974b1b981630645908b1b073e2c72590c3b1074a2c820adcf1d1d8e05e476a40f9824a056c07c933eae3f02f420f80baabc7578c779571d8ef60e12093c523024e037a04ac195012954a6035850509190bfe17e82ff08b654a2b8dc307173d4d8617e82fb26c135de17e82fb24c2388264bc2fb192e061c0bd8d771b464e2c6c35719807e1c6c38482fd05f20a843348214ae2f0ecc5de5715852e5c42b89c29923255c461a1834105fa0bec13782750d620b1ab87cd35046e3732b7cc45900964932b66c29f0349576617e82fb2df14f461a0834505f60bfc0b493d12bb1304638d870905f2078c18382890cbe19c4608522984a248a264bc173030605d46d18c971b0d4ade0ca8c96996b16bc95b4cad80be5aaa652c72f2af9325e2d495d8991f0bec17c8c97191e32d41ce8ca4991f0bec17c83a3076a323a64bc2fb05f2325c65683a9199558beb668efe8723035c1c8962eae1b1924342550585225412187c30f08760dfab85d39f06115bb62ad96ecac57)) (q (ReplayFast.packedGroup 6 0x1a7c5724cf782da252c1b792f502992f7e949951c929703f40d2416d997210541558b532aee33dc26184cf02da05c467480fd17f6005c224951d270a2f7cb1790b50b12252a67bccb9082a2ff45a98cf709824b4c0b84cf7997210541558b5319ee50fc5fd579ba80e12bcaaf562f840202aaa1fc4490c76252e07e951d0086490439e870719d255dca1f8bdf01560804257858f216a023c0b880650b5e252aaafc68716ed50fe2d485e696bf2d6c5938b5f27871d844aa954a975b2eb459f4cfd96b62d5c34d8ae299ef2ff45a98cb9082a560c929951c82b70aacb30815a83e30124053415b82e632e420a8bfd16a655dc1b7815b2b064f0c97285eb03e2494caae4cf599ea170c2e28cf699eb33d42e48cfca78705cca1f815b82e632e420a8bfd16a60dbc0a692f502e6056c0b4816d099e4b4e011827697cb2f942e48bee9f1b12f4260861899730dbc155844297fb0aac1b7841308850aae17482ab16a6130c177827297970dbcacc80292a3a010c0a6487b882a073221cc36f01ea10e2155d3c30b120bc417482ef06de32e419087212aee5724aaf953f1f1a58bc43d8bfd27860aac1648b530dda17acae08577295a105c76a92d32f4a0eac6848bcb164e59ce1d68afa9a132db45818b1703d256525e5c617158e2f2c2e08d08a9731fa45b8538b96b62d7481dc7e316bd32e61748cb89f1b21ec07e81a503425474274919097f70dbc5fd487b96a621ec07e979b2b0521ee43d93c297fb4f0c15581731f1a2ff481d95e297fb52e40b98b5301ea4e2c0b784c117f93e3617781731f1952e617781731f1a0aaca5c415b82e659cc0ad534182f640a281dc5892ce53e369a080a7020254720ecc1d9042105fe25f84cb0bd1056e0bf815b1f1a060c81d415b82fe056ab17d341088254725fec17305562ff4a8e93412bc52ff60b98b5306de0be407a844117fa2b2481f9690ab2b086ca5b54b584365ad41b3872729694f0e1b793c316a60bbc17494dd064153be575807b16894f0ebd481472f52040417780fd014e0aac5a993c31e3e3a7cbcd80c329de3e929e1c7010e421d0c39e87472b2a5ea408082ef01fa029cabb8473063a03d417882e905562d4c1b782f927862ff4b48962f207f560c0b7903f196d58be39087430e7a1d1caca97a9063a0aac5a980fd2aee040423982ef05d20bc405392e527870b2477e962f27864822bd4c2e905de2d4ca6e951cab2b1d1c17882ef06de5654a8e92bb2f4f45940a65595aaee1d0c17482ef16a603f413984c32b2958bebcb84632f494f0e83f93c32c5d48265808aef24122b52bd2caf9164a0eb45a7432d8bfe0cb2bcecf051e512d0e5a387e316854c6e126931aab270a3ca6e54b99de640c40bd906ea48b52e41d68b2d160e491456d54b995aa2bbc580924584362d52879d24521e641c2922c79b0f32441259ccb39168a170459e4487890e3b328ced1f52d69449640791daa07f131c9814efd968a2c8c1d68af6996f105465b4ed58c2e2b1c8364b4196821a4c34f8ae696832b7c34a8b409d9b149c3c7871e9d8311643344d0f8eae105cb484d0b8fd21fbc6884d098fde4492683c367048247d43b24cbd81061214038919d0d110aae17482ab19732d4c17794dc996f2f6c0e44bfd882a560c9724b6996862ba434b8b6890f70dbc43d4bfb81fa05325fcd24502992f7e07e81a890f712bc0a6417f97be21ec760817f1d9921ee0bb887a97bf06047c643ab87562b6c57583ad15a90eae30b903f16fe0f0c1d58bcc9797185c5638b01165a0eb48364bad95be1a6c5a14b77aede2f7a21cc3230e0e037a155c36f06421c14380951d01fa03d4080955f2a7e57245a982f929725a4421c8415082e104c0b48bad04f20bc415595930d090aae13c80a716ee0aac65b8b611a0e342468583ab0fc641d2155cbcb0d2a2f245728bb917ea2fdc3bc83ab043e1b341554bcb9972343c5f98b63190634343bc83ab0d9a08741554b77997a41d45fc86910d1a2ba45e58b77013e054476a4bf997f21a6c5fd87e317f92fe65b48bf9013e07a477e576faede1a3c34e869917f15dbebb786930d2e2fcabb7cbf10d3e341a5d6c2f12a3a03f41b783210e0a557ca9f95c9175a1a141779592975b0bbc8bc8bad2ede41c2a5ccb5305de0ba4a5c951d16a65e740ef9598975b5e94346869b17595e966338b01075e308262acba90d363152bd1cb690d222ba2bd0cb27165a1fa45984cbd997a0eb41e18adb0d362cb265eccbd07562bac34d8b6c997b32f43488bccaf3f343c68687e519f52f6e5ed8168a5a74b4cbcbcb6516520eb457e422b84565e5abcec027099a5e741728276af3b009c010979d05d208c2bcec22d099a009c13b579b8dda5702bccc5c90b8a29aabcbc22f2b31058e0ef806902c52d56b5a872316a92eb65738bad07862feabcad6b516ab47d43b04b5388220dbc22186ed29592b4e146879f16052b2669f8da5030e3662563cac715922d4c2ff8b5e959317ec2fc8b54958f2b2456385f715a50ad603482b501715e4e26c84dd1e495e4657d8b030b822be2bc7c577091a1592bc6d3892b915666080959884430894110486991125bb2166c3ff05990aae20282cf05560e144458868af171274a6785e10a2d5e2626c92f52a0205cc13c96890ba95e1e24894aaaf0b18cc377527f8f2e49fabc1d2570f75) (q (ReplayFast.packedGroup 6 0x89667a82aa83bf095c11281de95c75e445718af318ad2b8e2e485c518812b865878ae30b8a17045704b0f97d22fbc2e18aea96075ccc5814b05818a3dda581cf3f04fe3c0257dd70707224d7a0efc1df2a2e09d2571cbe515c52bce2e18c4695bf132c014424b882a092c0e44433882a10cc125d45d0895020631a80b907be0f841b785eb020602040a641d984960762040c0b907be0f842f586c702060f7429a858315be132c2d480df01022b0256fc0b907be0f84b6a4acf897e0206021808126dd12162429030959713d49a74ac5a0be03147bd4485890a424a560c04310234aec0474487869e4c0a242c17d1de508a60348228887338bc78a823d1df508a61a3834f045202f2207c81308950aae5b28b4b0b822d5a05cc36f055602e41a384428757053ca0a4387880e0e1a0fdc5fb081e554a0fbc3af2af905b64a088fb0c51056e0f194b6827b4aa431340b9a24a04f40b681fb2ab610e40ad8cb9082a2ff468782ab2aee0dbc40881f7017212f425f83ab2f1a0304b3085eb19fa3e34560848515ae2bac55e8ae1161e17040598fbc87570dbcabb8b531a1e32e41a5815b02da10e40fd955b027a204415581f7017212fc26084c3075610545fe8487090632f45d6448786de55dc5a98d0f19720d2c0ad816d087207ecaad813d10220aac0fb80b9097e130426183ab17fa4ecc2888adf1dfa2c2457b82cb20a90eae17c849125a62d043a3978d23a2190c24341f786de09648d080850102022410281f70756265434c899f005126564ce80288757265401440b9902204f40b681fb2ab6056c65c841517fa0aacabb96610bd60eac9698cfd175a120c65e80b91582121456b8aeb157a2b842e080b31eed121634d8b6516222b2c5a585c101661212560cb4d16da2c549b18ae90b8212161698f948907120cbd18b628907120c572868d15cd120e34a869b16c10eae0b681fb2ab62044abb82ab2cc217ac09e843902b632e420a834b17fa343c5a9836f27662b042428ac50106143405f807109063b5492083ab0d2a2cac5b583ad15fd2b161b787472b92082cabb82f92f1a5a7c26584cd0aee3b32242d1d108b61214bc64ac186de1d1cae4820b027a05b40fd955b02b655dc23791e316812afe4058448827b04f4408c80b1021255602f80b890230aac224413d82da07ecaad815b197210546878b532aee0dbc40893b3157e2bcc09e8b2915962d9c5a58b6316ae17ec5e58954827b2bcc55f816d03f6556c0ad8cb9082a343c5a99577035e04f4bd08afb19ee40ec5ad494b96921fbc5a6413daaee056c0b681fb2ab62bcc09e81af8e4a1cc45a6413daaee2d4c1558d0f19720fec20a815b02da07ecaad8811157e2ff41b793b315822bcc5828b032aee04f456281af164e2b3a0d7d577035e2c944a58b4e835f2c9c5968b6d2a8a17040d7895c964f1d844aa8937165e255caa94ac596de2d445b887610b8218964a081af91f6189209ed5770bd658bc5638577161e086c09e85fb16de2d44598874d0ec20d9c2e082f7126e21f40d7902c827b55dc5628acf158617043b08463127e24e4481920d027a14b407086fd2a3a078c3314b0f95da17ec55e4b0586de2d245ad87310ec22d7c49f8ac710ca15dc59e8b0315c60d9c9104b03840209624a5cb4d12962b8257dcb712c5e2d744aa8b6c95e72afc0b681fb2ab6056c65c84151a1e4912560cb0b15822c1c58c8b1716222c3c39885fb0fca554c4aa895b162a2364abd857916192afe155966092971de417b874d04360d9cab989371112255c43e9553035e0e22408c16d03f6556c0ad8cb9082a2ff468782ab16a62044786894b2cc255dcbd287310bd62c9c57d85c116062afc5828af30bf62554b4d8b0096071aec8724afb965e2dc4b1789552d362db24a5cb5317fa056c0b681fb2ab60aac6878f0d17be0b3c4a549558fd24f0a4a5c8112aee2d4c0ad816d03f6556c1558d0f17fa3c34bd28731197210541fd8abf12aa49044a5966115f5252e5818b050fc617ec4a54f0daaee5a6c7868b0315f22c145798b010ef21f8c83a8869129245449cc4f0da9ba3c324aad53f06de1cf4191898b15de0b4c56a81f72b32020412f481182da07ecaad815b17fa0aac5a9881112a95a6ea6e953e92ab41541b7895516220b3c57e4955a9ba5722408c16d03f6556c0ad8b532f2e0dbcae4820502b605b40fd955b1972105468782ab0892255440892458af2185c563909a92ab0aac22481e32aee2d4c0ad816d03f6556cbd28cb9082a0fec5fe8d0f17962552920cb2d16da0eb458049558fc22f7c4aa924116da2bacbd58b02a4831f849229241157e2c142fd939990262bea920c3ad05962b6a5efcb07162e0eb457749559296255458383ad162d2f2e393872d16d925564a58955165a0eb45b649558ec25eac49b8adb15da255caa5494b96062c14580955312aa1d820fdc16d08720aacabb894b09d22f7c674924101fa2fec22487070e7a5474021863727324e14265969b179607ec05551f5a3ea0d9c10d8244af5b2ecc34d8c60af570b2caca569b80ca020cb4d4bdf929613a48cb8bdeaf530d9ca50567392ba23ec3134cf78fde1f945b7494b99ee05b4080894b251158be5ae8ad10bf62dc2593cb272ce62d725b4d2d317592d065a08b68a87f138c0575363959e02cc58a52d3a5a61a749b152d396c6) (ReplayFast.packedGroup 6 0x15fc2c18ac1044a5a4421b81030e921b1c9fd854d0dde147c27e8acf0a2d089638793fb0a99077e20994dc83b3010c0ec4087a40a3f9a042c1df020202e41ee83df014e021c2398317010a2ca40ef810101720f741ef80a7055a03d404283c907c20dbc17c82250c5e18ec77a8d3f1df208a43cb887b1da22e645b2815119750ab60ef81010172021404083dd07be029c7774229ab065c1c65b92eb098e132c11441df810202e41ef83dd06de053415a80851dde021c1b7814d01720f7c1ee82b517f2254404283e103be2b8c15687971876311c5a68c5e855b053415a82ad087e3be2156c14d056a2c920efc36f029a254404380b907be0f84156841512be077c35d840f0449077e043836f029a0ab44af841503be02e41ef83dd056a02141f08ee71696163c3ad8b0e92bf02e41ef83c906de257ca2e8017196d0ab6043836f029a077c05c83df07ba0ad45fc8951010a0f8457082ad05922d245a58413059e32141678c7d18ee2d362318eea96970b242074b498f2e2c9620784371df10ab61b780b9010e02144a8814d03be2b845928797055a10dc593c43520c90ab605c83df07ba0dbc0a682b5010a021c207843f055a356cb4842ad87ba0f244af8019055a09ba592c3df07ba0ad47738b49064a1c0421a969104320f7c1ee82b500e60f241f082f91692257c1268325002e1c840b48b1116d22db48fb8aea962347ac7614ae187be0f7415a83e105f2163c112875b0d762c3c77384351692093457081e91dc92c3e16c82cf15c22c3c20982232d212c3e5888b1692a3021405c83dd07be0dbc0a68ef5056b00fc05342ab90d224da0d7d07903063f9a042c2ab035e4494043808101720f741ef83c907c20dbc15a814d17f22c3c00b80850086254421f843528ba2f6cafe8b6920fa5014bb18b6492a325440a64b0f86de053405c83dd0792257c4a8c951161d255620a841312a92c3e409844b0826537459280c520823f8c8308b0f20ad2c967b68f6f1eae3dccb988f7c961f0a2c8e9495f87ba0be421a8b49064a1c041268c0c856b0aac0d78087020211cc0a380b9062e187c1ef83c906de15cc15a863b08961054209958312be2c3a15ac0b9062e03d41ef83c9087e10d415a8bdb161f2c940618e691cde39e473e8b0f1cc92c967b68f731efa3e047b38b0f851657da15ac0b9086a03d41ef83c906de0be4a5782b52d2236746928ebb1b421d8624a8112855706bc043808101720f7c1e4836f05f20aac07a8761165636945878435056a5a42587c09d160b2c3c82d47618ec21e844a8c05f09fe5c7c20747a1960a416a3b0c4351b4a4c6a155c087035e0aac892808101720f741ef83c906de0be40a68bf900e61d8419287010e421e841648435049a5174b4890b517b60864afe8b0116d247dc56a47a1829a1d848249079212a416c32f80c515fa3ddcafe8cb50c7610cc9874761829a2d245608da520b658cc0628415082625547bb41af81720f7c1ee83e1035e2b8c89283c90ec2317c6218c1f18ba314c57e87ef0e5a07dc31488fb12a11d8605c83df07ba0f840d78ae3224a021c1e4839b06de0be43d08c3315ee306c6178c3b18721de439887ef0f46253c4a4893b11121d84bd483870d1a2e8c5bd8c37082a45223d0c0b907be0f741f081af15c64494043808107921e84593846301022c9483c4b3982da50b2593cae31882311c60e8c450fde1caca16893b15f2253c0fb4b25810e252e26f846c8f431a3c34c869d188a318c5d78463044e0bc48d094f520f106be892808701720f741ef83c907c20dbc17c8b27044a027c59c8b4b08e61e84231894b035e0bc45b441af8592027c112907f0d7606ba4a5c09f0f42118c2398b5116a506be0d782f105d2342457047a1969e2c945a6894b0d321e84aa6942c96a341fc1428dd5258253745a8925096a72d4c04f8b5b08c65cbc85f4b5b969a1a648264b5384fa0a2c86c865d21d52d2e05c808707ba0f2400c915504e92c9e04382ab810202e41b782ab00320404593814d00864122593c3dd079209f41458e0f21ca09bc21a82ad2d210aae04082ab05164252155c09d010202e41ee83c906de0be45938b4b05560a1484a42ab9bb60aac96094dd16a31ac4209822325aa0b1a5a5cb0321652c9e04080b907ba2c9c8248b4984a22b0237ec93f1272240c90686630dfa14b259ec779070e51e40fb41df86de1cf40a383250eaa02e41ee82f91582476c21b9632810f163405c83dd07be0f841b78589010e029c59e8225095e053418b81df09522ca67828eff2f39077e05c81df06de12bc0a6831707c20f7c2c48b3d044a0f745718435013e2d2c5a442b5869e40fc59482b49697089417c84ff090e5a4412e875915c2120c0f4904c9693124412a84a92ed52cf60ef8087095e02e41ee83df014e10d404083c906de0be40a680f51b4a5a4481f8b29056a3bbc595ce7301863dda594ccb7039a14242434b2781720dbc0a6831701024122588cb1118fe170c63e4b118b92171463d41df83be162404080b907ba0f7c1f0836f010e029c257814d062e2c3c57182d904b62b82587ceef019239ca0efc589010202e41ef83e120b608940ef84af06de053418b904083bf02e41ef83dd07c22b8c04383c906de078c0f48ae10112077c07a814c810f0dbc080808702992bce32d90d68557439414592512165))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c2548cc2845708ac11f8daa84570b2419b83410686097c27187090e3619aca9184450e2e1eec1a28ebb1b76365c3cc842717ad0896aec8d9284170124b1d41f1853241520efd3611a3106d6308842302561f6c38a85648173102c08b887c8107331c3f88cfa810302e4040808306de053418b804f08990406ace876681eb3a4471781831cb5018e031808e810712bc04081b50106082c102808e81070dbc05c81b5062e0204105820503e2077c21b80f5044a0f7c1e483e105f20074031808300be4bf46878cb717b61d6c3ac967f02022d045638e1483e302e41ee83df0569077e05c81b507ba0f240ef81f083ef03147bc41f186de07dc05c83df07ba06d40f8822b062e0204105895f01ea0f241f082f9089604045ed801d2b59040611485eb0b0630340808d3e84570dbc05c81b50102082c4af80f507ba0f7c1e482f9045615b42c181f7011e42d465b80631a1e185c56383fb086a36a460643fb8896104c82e83fb15aa0b3c56b43fb85a60b6457742ab88ba116425f85ed0a9907fe10581ff0e8e0be49c4951715be0472115c1b50102082c4af80f5044a0be41158413095e163c3ad8c0c845702e40da83dd079253720fbd45d12aa112a0dac08106de051c8dd4169836e48f437784fd0dc904763c7929081eb0dbc040863b01ea0814178844b068e0962080cd8902ea35e207ac36f0b1203d408080b90afe18ec0db831701021d1c1e492e7087d03d61b7863b01ea02e41ee83df0792053415a85890c6a08a408e85af216a05ba08ec433216a05a207ac63b06de06dc05c83df01ea2b5c08e85891611047605c83e107be2c5c1e48b070ef2089458a87230c760e6c1b78863126e222408e82c908960fec1c2411d8afe02e41ef8b0b044a2c541f08b170e46218c49c920d127e219449b869f06ce1d341e48b070ef20bdc31d80810e8e0dbc08e91f7048601cc0f1814d0ae603845868519104214c431e84610ce104761f083df162e086410e8d0f16262c643ac87e3164e5a4207ac11d044a02e41ef83c907c20e6c1b782cf036a2db45968ae9080a46d410d888f10da0aa40589363196e005c00e80f50b12023c0a641b5823a02e41f083c907be08942bf81f704561624155839b036a086c1678811049624dc5a28b23111246d2115c1f701720f841ef811d06de0f24040863b059e1d1c1cd8aeb13122b6c57687e30f9a419436486cd15ce190c9a9822b045e1454bd3866a83ef02e41f083df044a15fc155811d06de0f2431d82cf0736343c2b98acf043216240fb8aeb15b62af420291b50166223c43682a883ef1d341678367049607da155cbcb0e462d3a0fbc2cf16462b0c59d82f7080a02cc08d9194836b06d45978b4f168a2dc45e582ab10c506d65a187230fc62cc4431959d2369047605c83df07ba047456a857f15f2089431d836f036e2bbc16981b50b122bda0dacb010e4e06d456a41b788260ba422541b58d3e482208ec63b0afe089405c83dd07c20dbc08e8bb118ce311c39381b5082a16242258c3b05920ba434f807b23ee086c60341b581720f841ee822518ce15fc62383c918460bdc393874d06ce2e1420385890ae630ec627869f10c6046c49b921110fa17fc10c8d0f18d5047611280b907ba206c08e81b50ae631320dac22501720f741b7863b079230843bc81b518d21d3c17b85c901020e6c0db81f7282a053c317887a83ef14643968747111a2264461852d0c7a118433441b78a9e31a42048c4b170605441c3811b1122215c0db41b5873615cc567923d189a2e0c174811b02a2101c1c381b51809047640d872d01720f741e4836f023a2e840fb8c251a1e48f410c82c90496162460d41f7817215fc1f0839b0fc61dd44a7411d90361cb42e4863b01720f741e4839b06de1de408e81f717661f8c5709411129222244ab847283ef0e6c2b98acf247a2e9c5b982e9023605442038387173a06d644880b310ae06d208ec77905ee1d3439685c901720f741cd8367023a101c1c3888d112624ec4a981f70fc6218c5718d0f0ae6086443f811b0b1230c2571c0b907ba162461e486386ce1a7c3b3411d8ef21cb42e4863b0afe02e41ee83e107360dbc5878b1110c62b8c08e4863882a112c1b3888d1126218c4a981f70fc60ba46048589187a1a7c9104b1195c62e1a587c63b01720f741b784171a1e2b3c22582190592092c2c48b7a84971a7c903411d87362e1c20a844b05d23024202923b029e092c43d814d0b1218ac9c08c3d00f60472571c7790fc6253e4a79410903718ec2bf822501720f741e483e107360dbc5d28c45183a0d9c3bc881b18921f8c5878ae3070e50545be817d02f2105477c8ff52702112a571cae31119206e2bf80b907920f7460e82f7044a31143a6863b07360dbc6878573159e086461f8b7d080e0e1c08d881a961f15fc05c83c907ba30741128c450e460f840fb894f929e2b8e49d881095c32e8459e8b72959f105c30684330fb621ec1c8814c92bf02040a3954692a305f469f481186ce16243b287690e4e1c8c34f8cd488e75054aa5814f0be621ea08ec11d1c6d10fe94c8670881f105c3ed42ad835e3baa114d5fd16223bba112c0810e8e302a042ced71e4a05e47644081810a040c36380b907ba0dbc040814d008609442c1881081030214081836f029a02e41ee80850d8e076408187490102) (ReplayFast.packedGroup 6 0xbb4137422b83be02941a0834506860cdc7118e1d05fa0be4115823d1b9a53346aa81f51bf6176e028828f041908ae0ef80a50dda389c19b8709243e0d0438b87d904560bbc5d48bb30fd22eba115ce2706821c5c3ec8709179e02dc3dd829117521fd45d740b7979e4b5c3f387f10fe6340a052c4350456077c05b80a51a7a364c11581df1b6a36ac6cf80c92c5634846568d9a85ff00dcb7a40b78e221322052c22b1b26138c27f834306820cdc17e834505f649d405282992c1e45648c98275002a1aa405d81cd1b1e3aec6cd97872c7d02961a1822b1b26226419b927504ae1c6c38482fd05f602948ac919304ea011c33886a9016e0bfc4478dc11bce197c5d542ff9b260d0c19b8257016e1c6c384867105fe349c6e1931120990bfe17f82371a36304469542ff85f22eac5cf865f060e35f205bc2f91a66372c8388d83046e5c6a052c3430456364c44c833724ea095c05280b71a66372c838823710d902de0ef8d93045622641a1833704ae46942718441016e1aac17f8d291bce4c446f642ff86860cdc12b82b510d902de38d87090ce20d0c1a08337068a0be4b878e231b9a37bc6c28dfb060e197c5e040a58456364c19b927509c613fc1a080a505fe224c01080b7017e099c26884430bb618f46cb83430456364c44c833704ae252440d8bd6929308ac6c98899056918f62ed83430456364c44c833704ae252416e863c8bb71c5c38485db0f8125260ef822b1b2622646f78d29129e41c205bc1df0456364c93a88930686029417f8899066e095c17d80b72eba5914354871b0e1219ac15a894912aa2f44ac6861092ab0ad416a82fb05f22ee45db8bb503e20e746f7894f9bd23704a878dec92930ad41a1871b0d1634cc70d8e211c0e125c33c922305aa2f4a449c0a50686226419b825709fe1c6c38482fb05f25be405d924d0ce2591444982b51396273c4e68611073a41c244cc4e30e361c2419b930f195a017c9a8803f25ea591492682970ce2224c44c8dcb28e2413244cc3e12d66386a1f0d47107c1224e1a1833714920b7412c89da8bfb342cbcf44c9894654a2239c49d2a5108ae6c983430682077c19b83450992388c264822b12aa13240ef894912be36ac44c9509045611cc1a18341058e0cdc17d82f925ea54042fe8679177631bc63682dd18ea0f8c222880b20e20ea464545fd8992257c44c95091c0d13260ef894912be36ac44c9509045611cc1a18341058e1bbc6da8d9f0cf247bc5dd869f05ba32244078c7488e70d0c1a082c705fa0bec15382771c1235dc26486a9112611ccb8a8dfb1b9a124cb1f422b92be2264a848dab12920d0c1a081df058e0bf417d8d731ace114c277867904ee1bbc6b884c90d52133c115962b1aca5aac23980531a72025c26e9397122222d4463888309021b3c2a785fd0f8a35b431d8612913322646b880c71a66226644c8dab03be25241a18341058e5c540ef8abd129e031c0f8494f83be2af4384871b0cd60ad44a78bb8957b1c2438d866b1ae634646b086ab2a1e4c446b3843f1ac9257e0ef871092ab03146a9494f854e031c69a4949866e0d0c12c894904065c424a4c1df066e0d0c12f82590e2254246d593fb1292378c6e98de12c56375a4a4d3fb12925c5444949499b3610d4b158d9e9187138ca914899913234640628d14913303240638d38912735540628d72911f370411b8d2890db0bec17c888f10da2b72447c2fb05f2223c1d09716911f0bec17c8ad9073a2b6a43dc5c50f4521b61cd8341066e110a40dc2fb05f22efc1d48bc68c7b0bec17c928705f60be41d183b5177910fe24e914687c3197c6fa41f18c9e0d0c1a08337068a34bc32d86591a4e07c4695422b8c9e35bc32d86591ac235940f8c0512c75077e0f886eb03be354c6f080c50455077e0f881df10361bac1f093612e590f8638486e70dd613f438d93610c7a21b4021829507c219a410184df095611bc8de851687c34fec21f887b018a41946e983e120a921ee6ac8d4b07c2352221fcd75087e3592436cd411ac203146df481b866e1c24373921f0dd607c40ef871b06860bf417d81e304b219ac93093610dba5cb4408c4af16ed1f365f98bed17ee1fa43e6463da6c25c42308d64328e237d22f5c4dd09aa352a0f8c1f1086911ce239971c886b0cdc1a18341068a3aea0f8c1f10592077c38d870906860cdc27e86e709c6487c257851708e619a421a971904b25e6c6d54473895e540438d870927f64c943358203237910d6384871b0cd20b2421a8d9a887f0f846b144359b76365c6d583e18cb20f82219c4af28690fee97a971d09565d12105c693151d07c6aec86e703be1c6c38490651bba378427e95010416374c334865903e20f8638b870906820cdc17d82f907361e6422287bb044b333c654839d1975082e27192f51bc21c6c384971d27f612ac30f864f0cd6530ca9185290bc237446ec87992f11077e373822504160f8468a80c503bd0f8606380c926c234e2105c225041634cc063822ba6c235c2105c225066e0d0c164825f0456082c15a8341068a0f846978d270cb62eac14c8d370e2e1c243dd8d290f322fd21f0c0c726c2357215ad74706860d0419b83451a5e08e4693422b866e0d0c164825f0e12487c38d871706820d14334866b09c6548c3dd8445045634cc6948d371a5e1e642138cd117ae)) (q (ReplayFast.packedGroup 6 0x1ccc0f58b33048907c61ed93ca83bf1cb41858879103e23444a9852f0df21e8a05bc4952c45029635584f71191020e0ef80a5010609e438d870906860cdc0f88de1051636fc05b825f008657ecb888cad0cd107c60ef80a5010609e41a1833705fa0bec142827d0682372a0efc0a5010609e41a1833705fa0bec0ef81f104560ad46a08341ae2209d405b84cd2bfe097a15ac0830506029413c871b0e120d0c19b871d09c6540412f80b7056a370433580ad232658a40cf8dc30c2215346bd8dc90a562f9a115c0a505f635146df80492ef907c6052808304f20d0c19b8dcb1aa602dca80825e83bf0d0c1a08337068a3aec052808304fe364a052c0a51a7a020c0ef833706820d0c1a2828b1d75077e041827905fa0bec13782e71b1e02de38d870905fa0be4106820f00a219a2052c3370e121bb490f86eb0e22020c13c871b06865404a66825d232619ac05b80a5209a37346938dc316ee5c0c2518dc6814b02dc376808304f21c5c38482fd05f60be414481df014a37b20efc08304f2464ca6680b70c221c2438d866b06860cdca80825d0dda487c1a087170dd61f6438882f916ee14540ef823d03ce34dc6558ca30fd2329a0efc083016e0a2413c9193299a1844384871b0cd60d0c19b950104ba1bb490f83410e2e1bac3ec871105920bec17c8bf317922f045f88bf717da0d743e696ed08121b343f4888b17722274174842b17a102de384871b299a19ac041827923260d0c19b950104ba1bb490f83410e2e1bac3ec87111a66204470d8e2520fe08f45bb865d17e614545fb87e917d9029613782e907e251843dc4083886a02940f8828f066e0d0c1a28341014a020ca2e81f1016e077c6978d4f00560b8c9ae8e0304560f843088df5092a58821f0c1f10e121c6c3358083014a0b8c8ab801509be12a423840b7814a020ca2e871b0e12533405b866b2b19077e1a0871703be029437687d9010607c4171935d05da0bbc388822b0d5651741f08d4d1a5a382c0158485053637a43cc8c972495121638d87090cd6371c32d823d0c7a2fc43668bf687c302940f882e30106455c02983370e121bb490f82ed03be1c4411586ab0e360f843358b772ede48cc45b8913095251c42f586c087c3029414781f1814a020ca2e81f1232602da0f8c0a50e361c2417e82fb03e219ac3348051111d07c619b8709014a1bb490f808309fe077c388945d06860be4a0e825d07c207c470f96171b9d0f8662e8baf1826318c112c691171107c6052808328ba0d0c19b84ff05f2507412e83410e2e077c37687d903e2318460b8bb32f5a2e220f8c0a5010651741a1833709fe0be4a0e825d0e121bb490f81df0e2208ac35587c70fc61fa411281f107c22ddc28a8c5487c30bec17c904d1a9e384c0178c0f249632d43168484844b0cdc384921f0e2e45e462f8c531c2618b43dc4083845602940ef871b0e2e1c241a083370bb61bb438887d9243e542404192292a0219ac9fd822507c2184462d8c6118ba1b343f58c0305d2309a112ce1b1c0e354cbaa907e8107176c0ef80a50e22542438482fd05f60b8c0418e1b1c0e0a4c13b828f1aa65c84baa93fb1bf1020e05287090dda1c5c04182910f75020e052881b0bb61c2438d866b27f6184411586ed03be1c44a8483e105da0bbc19b921f06821c5c3ec8343044a020c28a955f052237b2041d6e70bfa020a1f0c3e11c3d08962ed80a50e121c6c40d866b27f60bb417781df0e22542419b86ed243e0d0438b87d904560894a388b770a2a323c2fe83e19c1658ac6ff422585f60be470f904d0f320f84112463d866e1c2490f8bb918e6320c6438c810fd61a5470f45db8c7a176c02880a505fa0bec40d888fa5e20b9c137481b851e02922edc0a50bb6206c70d907f1a66354c436c49904a9206e6d585db04561aac40d931110da352a40dc709014a1c6c33483370dda487c0ef87110bb634ac68a865904aa1244bb782ed186918f605283370e121bb490f81df0e22176c38d83430cd6097440d863d2ede224c44794931a56044c68a48939a6635c40618d52911f0d0c052833704ba077c38887090dda487c38d866b0456176c40d863d2ede5bd46a58d2b10db030c6b2463d86860d0419b83450c79206e1a180a5066e0974384871b0cd61bb490f834103be1c442ed834509522ddc31ecd6f1a5e030c6a745db816e4c5405240b7814a077c38d87170e120d0c1a083370e22176c6958df50dda53343348df90fb2487c6ff825d1b86585c5bb823d05de0a7c28a87bb016d176e38d87090c7a078c3378343066e18f40f1825d007a1c242ed921f06821c5c0ef87d90e2208ac052977110361974bb78b7722f25bd428a82ef053e34cc71287bb047a02da40dc03d06860d0419b83451c3634bc6c086ab0cbe4c6497b8e0d092a5384701463d814a204431e94cd20992046a668dca8c7b08ac05286ab2622533469345db8dda0292115c0a503be1c2419b86ed243e08ac2ed863d051e3874388871b0e1219ac408463d86820d141a183371c463874388871b0e1248a433596171b99176e0ef80a50e2208aca848e0928ba387438d870905da0944a80866b1aaa4fecbaa8dfa8457077c05286ed066e1c2490f8e1d0e221c6c17e82f90456145431e8b770cd6176c334463d814a0bf417d863c8457077c69a80a505fa0bec115863d85ce) (q (ReplayFast.packedGroup 6 0x196424996a72dea296c4588f7f05ba145440c86e70d4e2a0c3fa8f80962311647b98b0904a92c3e32c8f7a961b0d745c04b07960e3df422c8f73097e117c7bd86591492468c2268a43161a3afca9895211eee06642958f56961b11647b98f7d1ef61964524844d08b63dd42498b0704aa3dbc0ec829513d52c1e7be84591ee6117c7bd8659160e292437386690e7e2bda585c2971ed92bbe22c8f7316122bba583c45b1eea117c7bf86830cf2292a57bcf711f022bdc3cc8f7c95ef3dc422c8f7315ee2c1c5848aef1ef92c2622c8f7308b63dd42498f7a960f12fc00d89fb1efa0a3457cc0ab1d7d2bde7c08f711ede11242138a4e95df044c1498ebe95db22bc8bf88b10c3606143cf85d309721af2575c59d0f2e4dca574c19f28812b8e3a1832295c3034c2cf852b26ae22a44579161107a45fca284add8efe499256dc3470672097a55ac72515692b6607e951c8247048cbc7485790ae2242121c21b05a2090a3bbc3ff27ed190639587770c821bfa408c59d10212b5e17180bc959f13643cb968924fd2b1e29493de957b09fc82a49618ef20e1a4aac22304ad253e1f184469253088c567825e91c3076413c8ef5109241c413d919f209d21260ec8ef504f2583c15e919320fe21247be84e309fe45640569629002a067c7f880bb212a06acaf395a5288d212606395011cf10c660ab88492539076613c827d050a0a046d89071209e36bc0ed889311c224a402181d92a66085418c92911b5e36c40628f7d24f21c449874929850a4b32470c28511c241fc9668daf1b6258d40628f7c91c3193c1428daf04fa413c6d8827909ae00dc16c80c9018a39e47be804324d2561485190a909221294487867921150356a7e80d52c65224e35a838f25811a066af95ef1b4116ae0648e6e8a1b03147b943fb89f616ac26842df871a09d40f08afa857b0af416f8ed0857b0af428690251b12361c064827d018a399481183fb1ecd0b7e2869025057a09e48cf902304fe40ca15ec2df20521a048f6903109323994a038ed12b3e15849d7850d204a224c93c930f057a0732340c2df205240cc28690250d0239940648ed124ea255481146818d023d9c81982df205240c493c82c1206a5bd4b15803b20565ac47e9468185be40a42869025018a3b44340803d15791a06286902505be40a481890330cb2031476884d52dea11a481a88b10c3612cc340903329d2409c3cc86e7206d21beb8f81cc87f7010c93142df8a1a409416f8ed11b120fecb64894e87f70b7c768850d1126409216fc4a9158e40ac02584df2062451ca61864f0a520b7c732849700ae0fec7b384ff2512145c0b9861f0bc240b481988e1116e48cc81a86e7206e2574a55902e87f7258416fcad7298614a48a3864f158e40ac0258d891b0e56147b3903324ea408c16f903509fa1b9c1fd971d206e40b430f87972f110b7e818850d204a0a9cb9f891f1252244c42c886f29d212cc00382df076a409a56bd0310a1a409411c8abc959f0ce41634ac78a1a409424e91472ea63d9ca038681818e3992246c06f0d0212322ecc50b0bb12af693a902292c3399428680c72049257e152827692bb167426c93330f2e18849ea891692ab1434812865f09aa45f4458861b272e40d43588237278e031c0ea8f6709c60b04bb08166929f03247324893818a3d9a2ecc5e10bb21794956450da0661434248894f1da2044c25490288cdb464cb6691a48a1b224c814804f206619b4732889320521bac81a804525ce1434811894f1da23f4c81894bf0a7e57f2449d033129e3b44449902b0a1e40c24a7c66d2a163992336c66d206117762a585dc8cdb224c815850d204640cca87866c91271434811903309f21bac81a90310d56224c768977109c6501c73284a30a2e252481494c32326469414f85e10349252627c84d52622258413c867527e64562449c8931cca1294375903511263994a2e8f6709ee019481984dd0d56143481190310cb60a2c3608911118e1bb481b84f92a0e19d436787c7124a40ba449c0c326163d9a350d17326591436286866d8dd640d2287c4930225143681986c9299a3b44818850d205656ec73281f520521274971920b08e6463c9ae450da06640c435586c9299a3b4426e8d891b0e11dc27786790a1a0a3c4498f6728ba39940fa9587092e488c81488b711760a940288913124e20648ab80bf0cda1b3c03486ed0a1e40dc81386a10f8e193c81795cd271d224e818850d051e19e423b86c9299a3b446c48d8701625d5481480510cda143c81381db2b56224c25591652a664bf2287c4df08b25334768903307360a3437690370f3231943df877f2f05143614794cd1da240c427f97552052014427d902f0cf211dc364866d0a1a1bb428792e7206e14fc027902d2bfa068c3108b589133015c9a2489381863992447c4d72689206e11e904e90230264b7247cd809a3b1a3d1c3c101d2077a196c727065a23543b2471d86ee487a38dc7270a322472388c41f266d1be620f962c8c7b1cbc1da83088c23146407385308bfb2c748ea85328bd701e4a1245db88061fb409b87cf12ae20fa297c6f10df214ba242c119027510d646d895c826701f409943e18e7a55021a0c73d06e20c9219bc7250ecd04b6096948685fb048404042eb85d654d209cc11902710ad608c851901ce15548eb81388457) (ReplayFast.packedGroup 6 0x178c40487be820733c46628363177a3284081893f10ca0b341b78323187a0cc41cd93b319ce0edc67983bb07462d1c65980fd2c6e2b645f181e30d36090c5d343b786de0e6c9d98ce706c633a45d7955d168e2f8c0f183a10d362ea2198c323187a2ef465082cd06de33c46628cdf0fea0cc46748baf07d62d1c5f195772766335c67385c30d362ce2198c323187a33c45de8ca1020624e44788cc519be1fd467988150e4641d41e883e919662d1c2e2957c86470b346788bbd1942040c4a188a5198a337c3fa86c707720edc6798ce9168d0b361668be319be331455c8cf1177a32840818943114a250440e87f506c60b74218833123b90b3666f8cc5157233c45de8ca10206250c4528941103a1fd41b682cd040230f419186c785b60ca2191c36307360ee45d98cf3172e1d0c08b91df06450b365de8ca106da337c6628ab919e2040c4a188a5128220743fa8363059a0e6c19087490b310b36216832922a60ffc164813b18f201cc4aa4103998a337c3fa836314ce528466b810315721d94391872519e6339c1668be32a8e0db410280e101f6041caae82210736097412c8073059204d48e08328859b0d8c3b2872519ce1c8c67987690dee1bc43a482f90e9a1a5467687592e86190c63c939307fe0b44a3f82090862046461e889b19b2222428d914f176a1c7a081ccc506c6337c3fa94a119ae55dc0818be30d8e30f4aba8ce707360d8c3b287690de21c8c34a8cf319da0f54ba18cb3059a31e2081ccc506c61fd4a508cd70206551c67387250ec92ef66788cdf198a1fd4a638cc519be250c4528cf1177a1fd41948cf106c62ef44a188a50fea10b41ff83fd18f232cc13282db18792ef63fa836307620e7461e8cb304ca31e45ddd4c7128622945d64bb98bca2f62363d4a12aea335c67382090d8d2ece1dc8bb319e52ede08c85fc976b1e0c6594bb3873e0edc6598b4703e3057420d81f097631ccc1844baf87d644ca5d6c2d507fe10c25d5d1b5196510ae1ff842a865f0dac1ee844286570cac1978431240255d25d4c24319662e9e1328c78974b0bc45f142cb859655920c4d55703122154448448fa6f6123a5d1c73b0e392e863a9833511b6155a0c5c18902ea062a5cfd1fd0ecd2e7603e8b2097130d6cab14b8781d203944b74b839fce05d47754b218e6607ac5904b818ea2087c05c4b7daca619ea5bdc117110d2dbe1b583dd088908b63ac822d06a52dae14f950096d34efc959464b8c961a1c22f802896cf0ffc10d835f26f92d9625484df28c92d86882977521792d7e10191ac96bb03148304b5b818a4162286c50d20ad2d6602292e696a713849c24b0f8b825a02585cb0f16152d462c8923f0b2d2d3e3ad966c969b131ca654b4b8d62498464f820722712d2611186f896871f7c40a4b3d89c210ca59dc689238608bc8ab417582ea0af2599c7c709e619e466995869663520cb0085350f5d2cbe14a9266965b125412a4b278a76169cb044b258eb61d642444b239a0634143f88ccc962f0cf419c81d0962703a41854b1186f20dec2cb4b0f961e30ac3f18c28961f1fac3f38c66961731ac61687f118d10a1e143810a96130664a904af98532526a577c4f9094a5c92353c0250036116422f84bf099613347b98f7d09aa2c24353864f15de2c5c7b78af91d7e00dc0ec8469116620b40518173089a19a48d187470e7e17bc08894e504512be6577829915de0a7426684bf004e006cb9d80ae95df3df425f801b16162c445778af896173dc414e84bf00363dbc2248b0f1d7e2c2c0554b0f9efa0a0c353864f161211647b984d5053a132c25f97791eee18e440595e896172c2c7b78f7116123df414e84591ee6009c8be88b10c364e6c7bf8b13161e110a589c41108264982587c6a708b2117c0f186710e8e1d147b9803d1efa0a0c3278b0909aa0a7400d8021004a0dd41b9810f01163d5c7238307046e5232353cf7d053a006c0108b0f0d4e3db45918f7116260a244fa8aef1ede110c940837313b608dc0458e46964712fc00d8b231ede2c4475f829f01552c8e22c8f731efa2c243538f6d22fa22c430d8b0f053a132c013801b004a357c6ae827f273627d47bf83e307ba0f2c14c9261133a05bc51b8ebf05760af40a8817513723d5c91c86f902111a9e59182950d4d2c8e591801b004e0a7458c8b1308852c8e25f8b1123223afa58cc36b06e6084a589c29d099a009c5894b0f88b23dcc5878f7c9627104457bc41304ed1a9e14e84cd004e006c10a83c925810a763538ebf16123df414e8f6d08b23dcc58b8f6f04fe5b1c3c8917d1162186c9cd8f7f0dce11345898af68d4f2c247be829d1eda11647b98b171ede09fcb63879122fa22cc41684d50d4e00f458380a305aa0b740b983bb291a3dc41809737089a283258bc01b162245c475f4b15853202aa589c6a7053a3db47be827f053227d2353c4591ee60a74a4e8f6c853b1a9c5898203053a3dbc14b8ebf0036008406492831c8d0a7614e8b111d7d2c4e58a8ebf162e391c0648b12962f1a9c58a8ebf16122c5c32784591ee6135c01b8469116620b4012820504a23dbc0ec89ed13ce028c044817312d651cc0718f56962f1a9c22c845f004e006cada820c8d4f2c1c3538ebf052e2c5625f801b01551a9e35381d916272c447b746a788b23dcc01b845b1eea3df45888f6f1ef6)))) (q (q (ReplayFast.packedGroup 6 0x116c54d922513c5303e22f845b149648944e74c0d88be116c546922513b5302e3ab877d25213026526868d149118f61ab863c980f2a443478a6097a7133426286e58aaa0dcc0db86e484172f4c1058a5a97a71a3c5e94c0588b2116c83b86792101300e529868f14d904e65118a6d12fa29e41ad813897fb039c7fc413981ce04e25fcc6950d2e297a5f4ca5f14c21f8c5334be78782280a5f2c45908b6436c33c90d297c72f1c4f04bdf8e7219ba5ecc58d01152f4e3468a5e979f009c00d91db179756fc1064bbf977e2a625e3c9cf0fe2277a5dfca970fe2292a5d5c47921f92ea65208a5f0fe229825d3ca210fda28aa56bc07d1305174626d95f50ba126fe8558ad708b626fc5d58ba71d56044a4dfc9bf17523be256bc45b211e2e9c56b8021003651745d584bf08b2131425795ad0866145c046922f089a5d542bf902122561ea4b374ad797562ef42668ad7004e09d417d801b1b7a498a5ded065176b03147c04bab937e3be256bc9bf1df22b5c5d4d0650106006c06480c51b7a39f49318f8095af2eac13c845905da2b5c5d49082976722b49ad4ba98dd626fc5d482551e9e3d44b158f529753006c010845b09222ea25d5c45b211d2ea60478eaa972f1d0c1094ad78042131456b4b21818e39f24dfd275137e2e9c00d917108b21134832825b214e2e5c59089da972f08fc11c8e8a937f26fca7490749643590c5cb49bfaa020a5c5908ba9137e3fd25d4d2f52a022c848328ba7214e1164226905301c208e432e8ba92c6e276a5d4c3070cba288a5d3c45921052e961cf89eb074a28621cfc39f073a279a0f7c4bf003602ac1f180a8802300440f74b978cba43325a5c5f30ac92d263558b47ac864bda570c17715c12c8600d917095eb03248324af1897e13149554ae189a600ec5704ab98e7e19a2532c4d72bd1298e4c98a2d075e293a4aac33d246917c657885f115e9152e26197268a77168c22c854b0a762da24a9c7072a350ace1598b4a929f169c8f248ed818e3c52466c0592b792306269859d0c42536243dc17524564032424c4d328964a723fcce61092a405a3dec7550b1d1e9e0618e708f4b0d84aa78430850f043c143953e8edb1364a6191470a52193cb4485d2895b01142568c0c8de348e4aa146c7900e1efa329c379169119063be87370ff21eea302c7230eea21ea2e3c3650e5e079cb8594ec8ad7039c5c4455586e60bc491e453183b60a54a9940dbabda036c76181851ddd14be3c187c088571ce4334441b909241821e0ca130fe228421dbc7f10fd63002199c7fb235d0cc61298043012645ac1b7820c81b757b4774406180c2036a191c5af0a1257ca181cce1118108ae07183b3061621e4439881d113a454c09b413386b61ccc0f5869d061a08ac43c8333103a04ca175c415082602fa172c7270ecd0b861b287250d361d9a09cc5190272233429842d78e461fbc3b242cb8e5e079c184939f059508d61ad80e30e5e0f048ec420f841e302a116c1190a65083e39e8ca10e76335c39b8cf30ed61db4107822d198a0b5c1cd83a919661044223422d8e7a32841078ab906b61cec66b80e70ed60bd439c8ce70e6e33cc11a83b5281a21c443c881f23622344172857119be17043f981de841f1dac39e8ca10e76335c39b8cf30b1615e466f8cd9045a2e5cabd88dd114a083c662835708020ed4191842c841f1cec66b873d194208b45cb873719e61dac2c58cdf0b8215e466c872105c243440748b472af6235c445887311b617e430b875305ea1ce4673820f18f2102c1819571066a30f410d82eb17c50c0e181833120d908b63b5876d0e72339c39e8ca10e76335c39b8cf30e4208b41db8cc5082a5704225839b08360d645d2441baae22c4c61e894f168d0ede39d8cd7045a15e466c85190ea61cdc679876b0b16337c2e0873d19420bd439c8ce70e420d5c1da83230c7a44f45899075187a2d1c1eb8cb30ef2565c32990a6845b047c2bc8cd90a321cdc679876b0b16337c2e0876d0e72339c39e8ca10e421c243aa887110f221cc40f888911a222744a99497192614b45a380e1029a01cc20d939504320edc63c820f045a2d246628ced17c60d5c1da869116410ede20d876b0e7a328439b8cf3076e10ac1ab8cc488371dac39e8ca10e6e33cc20a841b198a32cc1918ca48857047c3b5873919ce1cf4650873719e61c243aa83b7198a0ed4191842b0f4a432c168963317c50edeae0839b06630f345d542d78e7a328417a873919ce33cc39683771572039c1ad830b10e221e440f91b1103a23444a982d7172e1054172857119be170429787a70d7630f4177844a85cb2ae4396852914c6299466c85910ea6146408c88fd0aaa324c30f864109da167430285c711d90b5e39e8ce3194108d68ed8ca106b60bd417081ab08020b9466b873b0afa15ac3b88cdf19b2185c5f187530bf20b5c67983b50fe64ff48f09131113e08d443f42d786b60cc4a11906d01c62d1c1f78c3d03ce0b5c214889f10ea2364aa4830886630e6c1d9839d168e32cc2f287bc85cb476c650835b0e6a14cc4208873245a50341d8839d19e630f46598737248d0b8608b811b157215e466c420fa3b6104c1bb871d0e0a1ce41078be305ca112a107cce70826328411981eb0662413410782e108950cc6348942b19d90c8e1be858b237e337c3f98cf2859b) (q (ReplayFast.packedGroup 6 0x116483344338586116483f86bb13d626fc3cc82a1050e1ff425f84c5190e273c176843304b5321e6198459216e54fc0f58a189867116483f8c8720890a863fe80270542006c619964b07360b0c5248287099612fc22c907f07d2286410a873307de322c5268c898ee21cec8f243e987da0fa452786bb13d530ce16182a1149226fc22c8c89149e1cac83f87990d7627ac6198a4d191608044e7869b21e1322e52481e308be009c00d845b1432084cab0922510ee292c481868d0c7e198a619cc8905420a1c26584bf004e006c61985e70e7632743b88212986711644df82c31912293c83f8799050e1ff400d80250bc2290c8ed858b143225cc0878c3299130a8414385b70ffa0b0c2f185e5148e290c1618a4903c6009c00d8c89149a4864b704c898e620b0c4df87e914a21df460987bb14961d0c3468a1919031bf4a0b42a1850e117c22c8ab908b2132c25f845f23464792143c7fd050e133416182a11902293a150c2c3137e1164150844d149250245b04c878d7607ac4f583e914310a8615089bf08b20b0c83f8797149a1fbc52387e314a2440c6098a4b0d26321628a8a408543116422f842b137e116483f879721e6440c8ed82c3004e006c524964b042a08cc17682a1181e46dc792868f019229042578ea098df0fa46374287850e320e4df845928150a1e26682870ffa32063df8c2387de009c1ed8274850f0a1c61187fc98ff26fc54e87eb154213340138c7a98fb3ebc4e04c23937e2a743f58aa1099a009c6118c7b986e09c263cc45f08b2079c0f48a29152231de3a38670986f133401397390f1209d2611c9bf153a1fac5508c37151200842628bcf05da308c21086e104463ebc63ac0bb058d308e4df8bcf07820bb44df84cd08b2009c61182d5219e0f5c13b4bcf937e2a743f58aa1186e2a241618bcf13062f7c63483c1053a2704211811f0c1a0742634c2e3184b1b843774bdf8042131405d80bd0dc23eba5e7c131179d2eae1f48ad917562f3e4f0898308b2006c010808b00ee39ba5d5c3e908b221a61768c24850f1ff44348bcf0c220a1c1f4953e850f18445148c69050e1dc22bcc0e708f2402a143c8d11522116400d80250e7629cc2bc898317be0a1c07390110cb6403a2bcc45f08b2116c2c68579244a298453f8a990d1e2eaa634ca2911a22a444f08c0783d62ff622c904497bf260c22c801b004a29cc1438bfc91a3117c22c8bde8c23117c22c842b03c6009c00d8a9123b628a41098733180e2a242be8a730b16260c58e887911a215c43088a7e980f26fc22f845908b61fb45508771244a0bb4381873b153232345098c690b1a15e45308c07175629fa634ca731452116400d80251306043c07382d51ff92f3e013801b18d22f3c8ed821498d31ff422f845918ea2f7c6344c75899a009ca9f8c6f87a609d2634c869152227ec16189bf099a11640138a290e660ec489e81ed10ee42dc48183f104e20e3c6218c8d15322a8431f87ed0cc62a242c38c0690d31ff426680270f7e1cdc3dc878307de09d23fec2c3137e264c6348c6f133e1ff43f987ed1342268c39b877d0f711ff63fe898f18de267c4cd858b004a006c2be810b07c21d5417c873d2522224c1a047fd933631bc4cf8c690586264c22c801b08ba0094180835718ea25940848c7713421efc39b839b0a9a1ee43fe89970f06268c39a922d132221a44384c77860231bc4cf8c690586264c4df845f08b211743c887e721e6268c1f9907f23721e5c39d900d01ce265a63acc6f0b16267a637c2c3132626fc01084c50fe21fd43f589a11336268ca01914b018226344c3829d81660a72634c2c3132626fc265845f08b2117401084c5004a31bc63a899f0fea1fac4cd89a30eae500c8a5877d010603044c6816b130e1ebc94882070e8626444c7839d18d131d6161899318de26fc22f845d0eaa18d44cd87ed134631ce04187af0c8131be4df84cb097e17b44d085ef0fe215f44cf42ab89961cec1554c6b9afa1eba634c0b31f3d319e03b8e9a972f009c00d873f172d0f3e2668027079d319625f801b0151318e25f801b03de02ac62ec2ef0891316e4d0899f0fde266a626c08d04bd0b0e62684cd004e316c62e8c4d0dde2554632845920fe020c6318459050a0b0c226907d172227d2632c4cb097e0f2c63180c524da1a9a631c45920ad0b0e22c801b0042131406480c51b3a1a9c1618e6e98c30dd491e42c3817a5c7c1619633257d317662681ef08b23baa62dc2e9193d315e30691ca98ab13340138274970711645c14c5388b22e0c627c01b004a04242bf8110989b1334013844918970bbc17482709827117c22d8c1290f727845308a91171e28a2042c87b010931266248c4b15161f8c5444c4b8fd21fbc5504c49953a2a7c3f28a86988f1d042a64c45935e06d45224c4388be116c36e91429883054481c4c3faa5a079c0f48a2295af2b5c5304c3d98722a843f68a8898731fcc3f38a8a986f1fcc3fa8a9c983f307c54e87f5151130d64eb87ed2806278a619c0e7200d0cde1b4833698632a7c3f38a9c985f108c8d74c2d937e307c3f887e71f5e2a7a614c9bf149e29343f187ef14a23ebc5234c2781863a32612d0671847109c82b43cf879e0f9413a4c218fde291a60fc7f10fe62a1a60ec9810fe225ca60dc41104ed305e22c907c98271b6c3414c1188be) (ReplayFast.packedGroup 6 0x290c2f480e92296401c0b583a7040e28b2398c9bf08be116422e87eb0e621d042a685df188a1d5c3be808324391cc6398813902e612fc22c801b04861efc09c81730ffb132c01294308e6711640b984bf0036090a398c13902e6132c25f84590bd21cc47f381730996116401286fd229605ac10387330ffa285c0748a308ffb0e846204733935603a44d9473188be117432b86fd0eae234237eca7501d228aa32bc45f08b211746bf8c6a8bc704e41618a4d0bc618463a1878307aa1eea2f1c45914760e84833841d899a009c1e0c3eb04e90a1e0b9801b004a0444143433394e21efc09c817308b2009c00d80250f72486c3a18a8f144e0444074828707b208544fc82a183da3fe2143c45902e6132c25f801b004a05bc121c0a9010906760b984cb097e116400d8025188a2a1c3ab877d01064a443a087430bd204445388a270b8603a480641398666067409c81e305420b0c4df84cd08be116414386690e061cfc60f841d144e2a7461883570c7a304cb9c8877177e0f04432824316be2f8a121c2430a2a2fe220ec459137e0674161828708be19a439f82a10e061c8409c81e30fe21fac63f8aa10406304cb9c8be3177e0f0416e86952b290a1e199819d02720a8414387fd058626fc22f8459004e006c22d8213042a489430887f1083a2efc548868d20f910763fa845f08b6489422c85e307de1bf454282ed0d1a10748784611866604e4013801b042a084c15087fd137e116430883ef10d1184622f845b0272006c1998027042648940ce8a97151e18fc513873303c60a844df8c1f153a18f443b85151206082c331457988be1164ada4333937e06743fe828705420fc4166c635183d067609c8287097e117c013801b0eaa0ccc0ce80830856084c39e82cd193a19044a7442b88be116421542cd8af21ff419982cd050e17840418755097e117c39e894e8af3009c09c819d003650bc15089bf1872184439b96e10a5b117c760419d866604e415089bf08b2476c434819c86670ccc3fe813908be1164013801b0856592a199cb790af10676013801b1796085209cc2870ffa04e4199953f033a0d02199c13905420a1c3fe89bf099a009c19987f10fd60fc45d58c7b15410fc64df85e307da14b2199c13905420a1c3fe89bf07e20ccc2f1852d8e8647e462243f1899a009c6374333937e1164161907f153a1e6415081390ffa2b6460e8333178e116400d80210116319a199c45920fe2a7439886bb18d104e615082870ffa0b0c4df845f08b2117409c864f0a5a0ccc60f907f0bc21d2c1f88a9d144e30c435d91b913f22f7c22c8bcf0cae2f1a5e7c4cd004e31ca1f8c52d0272193c19987fd050e26fc1508c1f0bc21d2c16184cd08be009c22e87f10fd628a455091b9147a0e745fe83f1179e2f7c639c2ed191e09da5fec459216e07ac0f689e110d227ea199c9bf054214b43fe82870bc631143ab813908be116422e80830f5e0ccc3fa8a2717fa07ac0f688cb18d321a44fc4333810626fc62287570efa4a44390940314422a1c505833313ae07ac34d82d12b290cce22c907f137e117c22d9225150a1a3419986eb2dbe107621390d68667500c26680270666107413b4c45988a2a2c3f58a86988b1fd43f68a9e9197275c3fa89de8a5b0a8414387fd137e14b42f1873711962de43208771180f275c3f689e296f31d54143845f08ba234604187ae919714b439b87fd050e178c09c864f054226fc22c88cb0e2e370c3dd83ef187d232e39b875508be116422e87af252219043c18ba703d642dc1ce8a3510431fb451f452d8272193c296882110f615e62bc828690430a1c26584bf0b02161c2f3452d82720a844df87f30a5a20846038a20904304e42c38821180e286a410c459027208cc00d80210d3a023c03d8ea48caf07ac822452d82721cac15089bf0fe60a1c2db87fd08b241fc3c985791396275c17a85e10ae2274c4ea87530a3214b446588d31042207c32b863c8af3132c25f8c8882730a8414387fd137e117c22c801b004a116c21981390e6223445488a2313b61fcc54192250bc2161c2b88a8d0b1629b452d8a7912fa043c2bc473188b2113454887f1151d10ce22f84590bc610ccb4c86fd95061fd4547443388be11743aa88d115061fb46398a9482730a8414387fd137e0fa45488a230fe21fcc3978a8f150617842b8858714b601ec2c5813887d3116422642a188b20a8422682a1050e16dc3fe82c3137e117c22e845b1492020c2198a4f0bc617945238a430e620fa44e79225261a292c5268c090fd229443ab94030f5e280c622821f1432505c49b86fd120a07b448089eb0d920bb4199920f0546547c5bc43e9858629242198a4f08b241fc04182a1050e1ff422f845d18d20fbc1f487af187e3712634c2c30ffa0a1c2198a4f0bca290c39885e3148e0a842db8c45143207ac6348a4d0d363202634c2a1058610cc52787fd050e178c5238c45143207ac26680270e6e1eec3c182771886292c348904c988b0b0c4df87432a7e1eec526877d18671fa4528443388b241fc15082870ffa0b0c4df845b0e561e643c986bb13d610cc526874d0fc61fbc5288a470bc2290c64b89cf18d21a6c1b38a03043630cc85b8de50cae07ac50c8ad912e61d9c49b893901721c6c6224c978ffa133401382ed190e0f5c13b8bdf191f108437093dc990f))) (q (ReplayFast.packedGroup 6 0x29f451d836102320bdc1fe8137107e222443e8961043e26f45f386e1185908b6211975e833b108cac7413982e626fc3f88425099612fc00d80250bde044408591db183e2f2c5388c130b922efc22d85890ae62ea453e8479210902be057819d0271074e28a8ba8833b26fc60f87f103a60a1c2b38a270afe29f44c08119046904e60b989bf183e2f2c5e784cb097e17bc6328228815f0aac0ce80af02e604e4042845b0542161c11682c31d9e4bd43fc42c38926126476592f51cbd0a860578173054204e41dd89bf0fe61094bcc900920320b0c1f942ab833a02bc0b982a102720eec4df87f3084a021422d82ab202a402480c83f3092608b42c382c3810a26fc22f845d187a46e439c8a830cb2406a116c3bb137e1fcc52c8a1b14a6162c1ab95630ae225d443c8a55103a08b2155c173010a116cbcc85c902fa29d42c38bcf14a63f6c2498fde815f05cc1508755099a12fc26282f9015d06760b984cd097e13140ce82f905561d5415080af8e7a0f840579291253608a2155c173137e1fc42128085183e2f2c5e7817503a60a1c538852b01ca30741558747151e118c2c48ba885570dbc5e58173084a12fc22f845d23724dac19283f52a42080414d8be305ba3c4a143c45908ba090e3a4854c83a70b344df419d82e626fc3f9819d027206242c58a2101d229aa0cec7f1084a307c51380e301d230742bf8a7083132e1c50e80e312ed04e62be82aa810b26fc22c82c3027205cc04281d303120a1c12182a1066641fc0ce8aa10f2e40342be86fc833b26fc121834108b204e414381890fce28a41d0819d13050e8604289bf03a6090c161858b06650d0609c8173010a090c14382a103120b0c4df8459149e286483f8797201a038c07489730b0a290a199cc3d14a2293c3f28a468487090c042875508be117446880850e6e0a1c09c8173099612fc22c801b004a1eec3c1816f01520ccc0ba8f1902ee3b5a199d0071fb205ec7644243810a1cdc143813902e6133425f8459003613143df87b92536090a143c189010a04e40b9801b004a55a408841d383a6021439b8b5e83a7021409c8173099612fc22c81d30b0a17bc143813902e6006c0c48025010a074c2c28111097e132c2f78459145229cc074900d0b862a245e7873283a7074c09c8173010a0a846414287850e41fa150c4cb097e17b42be85ee850f26fc3cb845920f1074e09c81730312006c012810908b2260c514819d81c63f9a0c4d1db010902be1a0952107c1021609c8173058626fc2658459004a02bc0b7808507820e9c51d82f707fa0e840ce8c1f153a41fc609841d0f2e2efc3a88b8301c22f7c0c48151137a108c7d7860d207a074c3708c1d022a2f9c1b0821f05aa19ca0cec3c1027202bc1d38a3b074202140128173099605bc4df8459033a0a848a589bd02a2363460583330e860a1a1d3c3c1010a0f541d3873105f21d0c60543d5878226fc3f88085004a04e40b984cb015e05bc1618c1f182610745df8c170d1a2a442bc8c5287830214012813902e6132c057816f058626fc22f845908b62934516874d05ee0f045278a6320fe304c39187930f2e1fbc5df8a47186226bc6148423036a183436486e1148a1f6c5f38703043e19a45248c090c7e240487e910b120e154448e43c185862934042808318161cfc3a18a490fd21a6c3468c0e874f04e40b9801b004a0f045bc4085804a04e40b984cb015e05bc16189bf08b20f545268a510fc6293c20e85e3074e21a404243a785860f542f18a19149a26fc52887e3149e0ab409c8173003600942ef8111074d178e4df82c307aa10745268a510fc6293c1e08baa883b2f1c09c43d5937e0b0c1568bcb07aa18d420e88690e611076012813902e6132c057816f08b22f1c1e0808487ab26fc5e582c3055a04e40578a3b0742020c1508333083a0a1e0b9845908ba0a1c3a08c4f0a990cce09c817308be116400d845d004a178c2ef87af144e044453880e91afd0a8609c817308b2006c01287bf0bc6177c513811114e203a480340af827205cc16189bf08b2006c01280af055a0a845e587830c22527c088873114e2289c07483b30666195c80342a1937e0b0c05782ad027205cc22c801b004a293452887e3149e1e0c308949f143204445218729074e03a43df921b07360f646458a49054227aa156cc4525bd02be16189bf08be11748dc83d5015e307c5268c21149d02be09c8173099612fc22c801b004a18443a081110bd21efc1ec80af05590f5622e845f23721e2409c8173097e116400d8025179e081c61983d5293e1edc1ec8111015e0212619c13902e62f3c10384cd0f120b0c4df845918265ce45df94fb0a2a11341058c16986328b40a88387112221540c54bfd8afe25ca5e7c4cb004a05bc62b816a979730c43f887eb15412f1e0b98c649757009409c8173099618440b78b828783184409c802502e6132c0b784cd004e0f040b984bf0882116464393411dd51fa609c8173003600943f48b798222150c4344b5f8eae1df44a7c083252121a609c8173003600940888741058626fc3dc8c4f0efa31146198a468fd304e4161845908ba1cc450c835d0e520e9c3df839b282e24e44398b13188e290a1d3c9bf058604e40418459074e29443f48a470bbe290c0748fe6874f1df43ab8173099612fc22f845908ba00943d792910e82) (q (ReplayFast.packedGroup 6 0x6262158083042e1f144df87e503122a0c2be82d10b1610ac51185870afa006c012810f0afa29b44be80e706b6296c042845b0ae229e41128c0d08f20ad424c9016844b116400d802108b608cc04891c683131dd44df87e50e9e021426584bf08b2006c012872b031216342c3858112f615d48ed8a6b0bce29dc510810f0a32039c11290190f2e443a0c4c9bf0fca085c16682e503122e8c53541898106085c3e2857d05a2162c2be8a1d003600840c481e303da07ac4f789d305de023412d41898afa15c4534801b004a043c215845f004e116c19989d305e24894537868f08f2413480b8215031254d44cb4333943a009c00d823304262e3a172ca590afa294a166c775137e1f9410b874f010a118c1668a5885a31d5426684cb003600942c5873d25221e3c20883c9281e042c1f042cd810a118c294872b08b2006c012858b23b615c44ba8a1b021e295417a80e70a32089416688d30dfe324c32a910e859b0d6c0428463103e55c42b589ed07363172112c2f50cba1944a408b1c842f1f140578085137e0ccc2be8a43018310ac2c38a4908c62902057c085137e109405787c50fce0ccc5e585870afa10ac5308a7308c62a42057c0af154226fc10b8c1f084a2a741b180c11522074c54e8085137e1a642318a73296224dc4a18905236208947d789c1274228f4166856714fd0b363a6811b110e0b0e4df845f08b608643458bbf043e11e45f385570be65552112c6c90dc21b6c5f38bbf043e2402060c0af042e2a741b189bf183e1094550822517520b0c5f1869f058e304c5df82d117ce030436482cd2441030622e8021098a116c7d789c101820b9423c8a7f0c1215941a487dc85cb116c0598fb685a326fc2128217015e2a846098bbf183e2a741b1822505862f8c1638ba908421b84b9c87dd1f5e1e242f98609138228f453f840105ee11e408d8ba0859b219c4a18861120a19ec3798766858f087410d8bbf18862f9a161c9bf08be116c9128bbf0586087c5f386e105ce1bba161ca9d137e2ea422f845b244a2efc16382cd058629ca166c6930e4e1d9c49b8905236215cc53f84790cfa24cc3648c7c858f2a744df8ba908be116c9128bbf0d261d344c182c314e60b944a1859508b618240da91cb13822dec51e42c388be11648d14225842e26fc28a8c1e842f10ac0578aa118262a643a891db14520bd41ab80fd14c2160453981370ee215d42c6870314fe260c6468119142614cc1ff821f238904de5148a91004e006c4f08213044903f68ed8a91010a009c00d849108c629cc39d8771042621ea057c9bf0fe602bc07e8137042e30f4b9c87030ee20b1a10bc137015e03f4042857d0856161c62183250ae2108437097391f5e1f7438187730f1217cc2c58771042e0aac20082cd13a629bc4bb8a69058628c2166c46313b62a344be8a79146e0b0e1af821d023211e417b8ba0842f27445298a5b12ea29545178a5d06be087439681190ea6146417b83fd042d04de05780fd010a04dc161857d06820b342c3842b06490b36042857118ae3ebc0ce87730b16161c21586c9059a27445298a5b14aa28bc36d872d0a320bdc4978a5c859b1b6c1b78463141a276c546897d14f228dc16887510d2e0b321b7ca0713a629bc4bb8c0314d228c41688751059b01f408c82cc86830214adf8587064a06743818770864b299c54a846314e90b0e4df87f3010a117c22d8c3d141606d41ff8a770ea60b0cadf91db0ee248945418a210e762a1417a835714d6087c2318a590b1a25ec08c94d0858726fc1638c3c826f02bc07e89bf0fe604dc61e8a0b136e0b0c163c2c708562a0a166c2f716cd0b1e32789d7004e006c8ed8c13042628841128a8485870ffc4df87f3010a117c22d95bf23b61dc49128a8314421cec54282f506ae29ac3a8821f08c629642c6897b281a045c8b44137815e03f42c38021010a006c15082c3011e162c09b42c3804213140608425010a56fc2be82ab053a28342318a06855726e423189b28543008426280c1084a281414e89b0826f008426280c108b604dc4b6828780f239c411ac4931ced04de212845b053a0b544b389a50ae201e44da8d231a3e39c408c849316cd03f64df87f1084a0084262899f179604dc4de80fd14761e24b9c82a081fb04dc4df84250fe2133401383810ef20e8c11a8c1d050e0d7c1ab8be3144e03f4b1b8274850f26fc1558c1f05ee10945e58287137a100401084c505861084aaa860914fa046c16389f905c60e14446887f043231d2163c9bf179609e461b42c3937a109401084c505410aae4de8bcb084a008426286e105432f9c060829c846b0e8c3bc82f7084a26fc3f88c1f17960a1c09b89bd08020d8408b823510fe06e60dc86db0dc22efc10f8be6837308644df845f08b61a2c5df821f043a2f9c5f184212aaa0b9c2f982c7016206e442b8384850f26fc22f845b0ea21d4c5df8a7d0db61a2c30483470fb908d64df87f1026e26f41d18401111a46ca09bc9bf1796307c21287f108b6108c6168c570c1a06d49ff86e1147629f45df8cf917ce31c417b83a3043e04dc4c08361023221fc4469557029e04e65ef81ca826f26fc60f8bcb0c1a108c08f8bdf03a102be05781730036009409c813723b655a209bc13901c20eec4df87f1084a117c22e8c1f1796304c5df87510a9215fc2b391b91302) (ReplayFast.packedGroup 6 0x945788151060204e4545820f0b1a16044c285e714ea043c07385c11fd504e61bb923d082e1c74381813882a32bc40808377036e10ac07e8085097e009c00d8021098a074c0a8923d05de084405580bd23b609547828a2282a303f40a841d38aaa05468ed8a2a82731bac3ec413384360874507410181fa02bc042845f08ba294409c8a19020210ac60982251492292c4b9835b0266118c3478a430e7646e43b88a2d139e0ea410e8b9c826702bc0808151148e089409c84cb097e29042c085e70265054608080af018315f452180c101090406057813914321cbc17a80fd14a226fc22e845b149a1fbc1ae8a4702a2472c51683a9020229140da85650ae626bc2b3834912e6290c3ee93ff245a1b845df887117022f9a080c9bf015e03f4528813914321cbc526835d0fde291c0a891cb145a0ea428a8ba90ef2074c1208c29045a1b8436d814f17ce2efc2028693020248ea120c1d3015e29344df80fd14a204e450c872f06ba1fbc5238515175226bc2bf8a4318262efc23c8693126623543b341d3937e02bc07e8a51027228643978a4d0fde291c0a891cb0a2a2ea4265801b004200944b98bdf011a01e40e989af02e20904353824383660af20e9c9bf01fa02bc528845b1852108c58b81d10db61bac1a68bbf04be473c5f14151815e26fc52687ef148e04e450c835d0e5e0bd407e8a510be618243068a45135e046c0e98a2d0ef20ea40a8897304822ea416188fd04850b0e0578a4d06ba235c439922d048715ec5214241815e293417a835d03a628b408d874d137e090446e88db110e250416394170d26303a120c0af149a046c3a680fd14a202142ab84790926292c60c86db0585074e08d80af149a1d344df80fd14a2117c22e878923724e84b9c86c90db62f9c5df840b043e220419a890911b6507c47e8a490e8a290a0a8c0af01fa29444df8a4d0fde291c3048a450c1a26bc08d85f3027228641ae874d05ea15fc52188fd2422235c46e871b110e304c33b8bbe827303f40578a51137e117c22e91db149a1c8c3f78a470482074c8dc81390c1a054209cc0af01fa29448ed8a4d0e4626fc3f78a4704822f3c1218139135d090e22e845f01fa02bc52881d32372476c5268723137e1fbc5238241035605420e9c0af23b629344df87ef148e02143a487471486292423181d2848326fc0e980af0482290c52689bf01fa2944042845f08c6292460987470cd62efc0f18209040a1a4c4f58be32f56280c21086e10c5e1f72120c45908ba04142f08242844b10ac52480850b0a290c231858d148104ce50c842b1492021400d802512e604cc521810f0b82118c0738a410aea4064522865d176d04ce2158a4908b2117439d85810a9a1dc452080e1139e01f409941b9939a01dc4b8418b8316262c1d789e883170f0c1d6899082a300942658171015e26bc5168779137e1fbc523899314c60e1c0a8888d112221540c585c914862ff420382f701fa02bc52889bf022e06e4a4c41ff840611320f3c15101663af40ba8f54826f1334013878907965ce413840fd815e26fc3e280fd189204dc3f18a4d03fe26fc3f18a2703ce0b3411241e78e5e0b2417782e905e227e450889df077e086c1ac81e70b8e0c244c0887710ca090403d858914bd0b362088a27004e006c012844908960f2c1e6837306ea27e44cf89df041a260408481e701c63f82112c9bf0fc6289c3ba874f099a132c01380251476102410b844918aa0f8c4cf816f044a277c1b981b704ed08964aa83a906b20b34508821b044a112c20a89bd02a20af2112c2f506720dd44c080e32ac621c405c822510f90b361ac83a905ea104c62181b7152e0dd410e898101c6558c438888910fa0e1c112c119137a462453e4217899a009c62541ff81fa02bc4df81370fc62934266802706d606dc13b818986d610441e48446826f26fc07e87c5189214540c48a73015e293c09b836b137e03f43e28083010a117c22c8021004a2fa42318a910e8e0474a0782170102111c1a8866f079207fa10bc9a10e8e29cc1b5801b004200944c1810b01ca47ccaa391bb0792278404881ff15ae34720c4c13701fa2a740578a4f137e1f14624801b004254f44d0857f130615ec5f4818905de0bc463289fb011a278404f80790d3e38ea0c4c7c5137e03f404180af149e04dc3a4811d189215ec5f4857f130654f44d0836b099a132c25f801b004211145b783c913f602ac046878f013e01e468b9290823b1334265834b0822047209bc0fd153a26fc3e2845f08b6085c9128a99189204dc539857b17d21a4c0578a4f05e20dcc514872906ba0bd400d80210afe062410c8c4c842f04dc53980fd153a28a4394835d137e1f14624801b0042116c4f0857b17d21a7c2bf85670ece2b5c0488a7f127e473c4328a991886488450941898e9e15fc2b38767130629fc49b811908f2241443e87c90cf904de10b8225042e2a6407e8a9d08b2278409b8695043a062415ac1e308990626514835d0e521d9c49c887313c24134a5b94f32b9e0b240c44225815e293c266816986e60bc40b4421781fa2a745148729137e1f14624845f08b6489462189e11426086c169824b0a2a29820c4c0af149e03a4a9a89a081fb062407e858d0b0e16044c185751512476c5398a7f145217dc08c80e706b623f4b0988dc81fb10ac0c480fd14c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24ec1b187648b4b291c5438a21076a4fe22b5c07d0fc223f446b88d910e623dc3138a470c7a28822abc45d08b604ac2b2455188be116439087230e5619a4547453388b2116c70b8e191c2a37ccb158e008a332a7c2fb8a86891b0da43b2444586d20d84526441d8e5e1c8c513441180fa1f844bc8a7714fa29141b087230eca24dc4a0888911f6189c2f99355074628ca205c5f7284910163ba807d0fc217dc5238a8512f6100c1b08485107e20744ab88a3080a10c450582db04ca27ca105c20b181a297434c8a96880f07bc94044058d9a50821fdc027003600840128a8f14460fec4ca4401950e28844cd83fb961a038411443a38ef20ff41d1838487ef480421843f5815e117422d812b0aca18c4b0f413382660fce17684cd004e514a057c0af00fa293a1eac07d01fa2a821e8c01b00422f6404743a9935a0ea44d543c980ee25f2118c9cb076a273a0f4ceef0f3e3ba2099c1330dda01f2099c45f08b627841e48a91026607a4826869115321bac34141e982660f245488231153a1d544f084cd0996117c22e81e903d627ec51482f90e7a54fc8ed871f07a21ffc3c7413384622a7401383c90036084c10881e3152227848ed87e10592117c22d86e9101e0b8c3418a4f142604cc54c83ff0d2247221e4c231078310ac54e423193c20f0411883c91426086c3f082c908be116422d86e9299219a42268a990e42078c34a979487930f0422c802700360b8c2bc820d089908c60578a4f05d208c217bc1e318f108c60578a4f01fa2a8420b8757078227841b3874d0592117c22c80270042284c375821b27421f6451e870305ee101433782ef1826078cae7823115325a4434a81151db65ad21e0c3c114261bb40578a4f05de2784548869b0e4a27ec0f497aa878327841e0821d0787310c54c43c19522278434d83c10fc255d449f886505925ad40f482e313f50f0605782e9149d08b62d2822c877f133c9f0419d830a06721dcc80117bd0ebe26c8aea875b1cd458943a788ba0fea0b1c2b902c50e8626c927e870f1d2464e436f8772316209bc033026d0d6601b977e83f71f940fd434989d22ba21a0c4f92de10cde26a9792866b088c98943338c565ae217ac4e125b90b4626f956a859b12ac5ac42cb8a06123203ec79100f90b1e1738c8e856b128cb95424789b216fa120c4d31a6108b638a86de841f00f48b141f389a6510a0f3c0332d4506de034892c833b1364a27418989aa4f220b4c4c32745054626d918282730a34b7b4137851a5b1208ec4d52c150406229966281c709fc0f940b984f6523a03ec0b9020226fc09c807d1892155420b8085097e117c22c80270036008426280e305d2318c05e85170dd6124412a87d90e0619a41088f0529b5038e080844901721334013973b137e04e403e81010172312491e836b089204dc1fb40b9820226fc09c807d1892105c26584bf00360094177953516de48f42248c5b0bda318c1ba83cb021205bc114407d8a2a0404266845f08b601f4912816880fb04e4080807d023a304c0c489df13a227740a886930e461d3420b845908ba48f44aa8449041e0d541ba836b073627244b489cb043e0bd43b38937127202e443989a5171248b4306819d01c2038c4e981cd0e0626240cb854c8313304c0c48a5f14ba1c8c5fc8c1314ba08741b384590ece24fc43281b705920ad4a5b41b7a47a083c1ba8a0505860b4c12341899826105c3ab8083004e006c010818906ea15cc0db923d04620b241a98bdf011e047c0f387230266092a0f3c45b152e29f450889bd08f201ec0598e508313304c0c48a9713021a5c1b28151099a009c91e8449041e0dac1cd8a11144e0b2c4fc83cb04ed062639183670d3e08b410d8241247a11240c4839b06d6006c012896f059625ac1e583e312e22f3c084896518c62f7c91c81e712cd0906164824a845b1c8c11682c905d225b4507821d284d08b634f83670e4648f4224836b0736083c4ff896d0ece47c449c89e510e60f8c5c480e31319083e91e833b0dc22f7cadb411d80fa04e408080fd137e2a7c5f489e30e460d9c34f811d1456083c50a82e9036e11241ba839b130a1d9c8f8893913fa21cc1f18b8901c6268a107c0fd00fa26fc09c8be913c604745158a9f0d3e0d9c39181010436083c1ba822d0896111c177839b059627f2116c3670e9a105420889c3147e15cc54088630236221c4a1420f93c6086c4c2818985a6509a08ec0fd02722a7c391808302021334265836b03121d1c0db878f023a2854948844b04360d4416480810123509c4c2407d810604e408080fd010a26fc0488a9f064a2a545f489e30e46083c0db8a15043601f451587490afe04744c2844b0592509a03ec1eb00fa15fc4c2407d8d320cdc03e91f4841f2a544f1802700360dac58c8b8f145502461168101027211241cd801b0042083c1ba809108be116c19d955f004e2c641b58c630482277c4ed89cb13a225a419b8079127239a443981ed1712271c07183e313110906224801b004a0b0c7348241187e0f8c5e78109131e18d411442c380ee01ec4ba4241804e006c01080251cd230fc0f583e312fa04244ca80e31cad08b60a88100841f48f40a8c6eb0c5e14e209cc10101fa021409c857d0856161c0a8832483a730fc4ed89cb03da271a0a8c71d0e0618bc4024139820203f426584bf0036) (ReplayFast.packedGroup 6 0x160c2c091a3274a08ac4ef88a9167216e44414407810204cc25f84c50dce101c31d8516880f116c22f868313ba116428a83f50b02468c4ef868d13b50fd64eb845b08be1a0c4ee89e1099612fc2f38b0f13a50eee3f0813308be116c1dd86e70d060f2428a83f50ffe203c215858d0b0215d42038a851536292c4bf8a7b06be01dc08c840a880f12fc26585e708b61a44b408a6d1522170454143f588b6117c34184cb097e116416b86910d2a2a745478a87234629c42f38b0e85af117c22c8a9715322a141b387230d360b5c54689390af2468c4398a2514de53cc58e83090c7a03844bf839b255e292a1e4c45b08be1b9c34184bf098a145c4068bf914ba1a7c54b43bb8fc204cc22f845908b61b9c87590df21ae3a5434190ed0d56125403b83bb153225fc52e9223043616345aa8a96877704cc74a80770dce1f8425f84c5043a0eec409880f0a2e0f2454e836707e90eee31d821d02663a5403b86e70fc212fc262851707760f245278a9d06be0fd68ce87688793087426584bf08b62d544c08a872c72160cb4085c114e10eee3f087ff0b1a2614b798972875310541b584428413082408b4385950e565450542c5806e0b121b4c729039d08c611889e0858f284414e89bc84570f244ed420180ee07ac4b741df899a009c9408c1b038b104c203411788be116463b40fda0e242bc7a58f16810304cc04081df022e29fc07e83a9153a07144c18379066a02242c18a1315b629cc100844b015d08063f08803149e0d8c16a83ff07ee52820e2c08103be045c53f80fd07522a743ab849108be116c9128a99010604cc25f845d00421314098811906d20eec0578a4f0fc22004544859307ea284c11186e108420b1c05d8385038207142f987d3192a080438f921d145212143908549045601cc4d0825b03461016a9181a4870b04641fa8a1308420da422f84590fbe4d543818773147a0ff43348a910e4a18fc346848d173e24dc49f894100e62224481881d04b62ce41c283892ace078c570866287eb0da43a8821f05aa2eb45ea889f0dee24ec24643bb8aaa03f21d4c5810b1a1ffc5398983015e476c38e921514521c0c1cd80e7081e17cca1140fd8102045c53f81df0106117c22e8aa101fa1f841d48a4f08060eec54e87550b0e16042c6876b151229cc4c1871f0bee04643b988fd086a1f3a1ddcaa101fa1d7428a88148753020455080fd022e29fc0ef845f08b6489454c8133099613141b98813101e2a243098a9d0bee0ea44c1833501121b9c5098adb0d9a101c7a490e901923ad21d4c5f701fa1f8408c836904021214039825f0432088c3138a1311e61b3437d4201823220fc42391b11286154c37a848c822f077c04081330aee15d42b7856913062a745398369022e01cc1008a2906da0ea462489bf2ade20544a0881d0f0204d44e080e513420f7cb0243a9822e01cc04081df0aee260c2ba8a9d06d215a453983a90fc2200cab783f5128255444e043a98aaa02ba100ca9d0e4e0da454480e7026a2104423887312860c2ca5095590736312490a8a4e822f02040ef8575153a15a453987270ade15dc4c1813308b6096c0f182011452039c2fe81cf022e1f8462481b513810806099813b04b62b6c3ad84cd004e080464a822304e1077e25f84c50a2e020422f845b244a18ec31780fd015e2f4c29c8aa0810301f431d808082770cf41a6825e8237282c14e89b6810312fc2628517095e046c04084c500fa1b9c3f082330266117c22c802115b6096c0ef83a912e6303c1dd822327ba490c05d92750aa22054526844507ea1d942088593128204648d1881d027630240648ef28777008426280bd14061a9c15383b5818e39ea1d4cadb004213141b9844304be07bc11180bd0d4e0c76063818b818a38b208dc081097e131428b807d0dce117c22d9225010604cc26684cb08ba008425781df02361d543ff876b0aea490c38f82230f1e02f435384cb098a184c21282d5018e285450484051ce9046e03e85510dce04cc12d81e30236077c12d855100fa1f8422f845b244a13340c583630eca25044a188fb114a2eb416d831d040608045118a21144a27fc346862904ca428c73b85b725860a5406481e8863b27944f38223244d077e22c845b20be4164735906120c65c0c82b418b944e08141008a8f13f20b6c35d9060823701f43f083570c7a0ed4439889d12720ca4216876507fa0ffc51d8a1105b609944fc4081897e131428b807d0dce132c2c6833501121544b1c85770b060de409991a1069a0534070825b03c62b6c03e87e1023602041d481cf149a2a1c0ef8a7081030de409991a1069a053412d807d08be11740408bfb063a080440a856b2372062a0e7c35d039e531a1d4ca19144228740efc4070b822c1208dc0e103c6131401080bd00fa1f840998425102a046c1dd8bfb03be0d8c3b28939128621cc452863d175a27fa0efc07d0fc22a1c5388a270b820d5c1da81de823710940f184cb098a0e6c18b95d3039218549aa83a902364fe453e456b83c601f43f0823308b6303c5268a471406290c2e086292d0223dc167887513d655841008a18877715ac508899f05aa0eec82a456b80fa1f841b187651282250c47d88a5175a01f43f08a0b140e26342e48628875326bc4d489bd07521dda08dc07d0fc2046c2d285f90c4e15ac47b8a711486)) (q (ReplayFast.packedGroup 6 0xe6c03a845f08b211743f080830f5a302c3ac875515162a14543840306c610b41d4c89f12760d9c3348a8286cf1c9434687628113047c09980750996117c22e84c508b602241b380830f5a302c3ad875924b60b5c52586e71c02385433c8e1886cf04cc03a89bf06ce12fc26283a8811312fc2628089077726fc1d183a98b1a145a1d1c13300ea0d9e5af82ac85ef1d543ab82ac8113047c03a84cb097e117c22c845d098a020c3d68c0b069e496c28b86e70cd21ff417b808923410bde3aa875905ee362c6ed8d471bbe05f424142f785ba0b6c040853285b304cc03a89931336267c4c789990fea531c16c89be823f01d408f87be83a709c4a0182ac823f12fc262851700ea1fec265802505ee05ac08f816f0726008426285770b06184c0e880bd18860cd4132880700360094297873f0e862e5c0e98111209a036c24142f7826601d425f84c525ca264c4cd85170aee160c2c68999132e267c3fa8363137e528416cc7fb1282268c47d85f70c4d0b5e52285f714a1085e16e82db01022ebc4f885f713f9020604089e2826704cc10b8abf00e9091619f834b088508ae26580250f061eac0b792e481ff03fc115423190163172115c74103bd07ee6058a7483df29c454f87411815077e22c845d0bca153209ac1e308be116451381eb2d322a3a099c3cf00e902be042842b0b0e276c23189d08103077c2fd89a480fb0b7482d40758102006c010928300ea04cc1ea807d015e02044f082d3184a284a03ac075015e04cc22f845b0dce1a0c09a82dd047e08e41e4851503de292c40782d683df132c25f845f08b2116c348869503de2a745438a8f2346179c53885c11d4e19e475941ef901e10ac524413588b6117c03a86e70d061f8404084bf098a27844ee81ef0462275c28b822b03f61ffc2c0813513a6170484a423188b6117c373868313ba203428a89df0d262742115c08100ea07bc22d845f0dce1a0c4ee87e103f610ac4ed8659180907ee4e789e108b2277c2a883630d1a1d944ed8939089a15e443981e3139608c418441ef8102116c22f86e70d0627744f087e102661164013801b1026203c4eb89df0aa21a344ed91a3089a15e44e981e3139608342e0835d0f46073c4c480e101ce0f8c9578968838b031c7bd4075810202bc03a89e1038a187c25f84c50dce145c2488e7708b202bc83e84bf0036032485190a51de61aac055963f052e41320efc5f30bee155c4ea41c58fc2275c406881313be273c39182d505b60d8c3b189c9138e24dc44482650746273203ac0af05ba0b4c03a81c503be310c52588131509077e50588131405071605782d300ea071416c82dd0fc2077c5078a031006203c50a8a110e4655cc49b895703f626a40f785f30bee155c50441ef8fc2117c22d87cb0d921a0a0efc7e11886292c4fb8803101e2a6c54b87232ae624dc4ab81fb1376077caa582651471077e2f985f70aae29ea0e2c3c3142501d603a80af05ba293c4078a9d06ce1f843b4894111f624fc43288131512200c55090a3043a12fc22c84c50dce145c24881c500ee189c4c185f70aee29fa0e2ceb91d4a59241224075815e0b743f084bf098a01d440088030ffe291c52683670e4655cc4a0881d11f6145c31485c1148615a42c18a4512e601dc242407580ea18ec05782dd097e131440a85170b1a25cc03b8e76826b132c25f84c50c72179c40a81178b02145a03ac21d0102132c22f8459004e006c409880f022e04d420e81c50736428c3cf8075209a0ea410991a316a501d605782d9010201ec03a84cb097e117c22c802700361b9c82682130c9e468c2f391032c4244a20e2c80f0fc20714b9a8a2706ce58f20e2c0af01923bcc0f7906e826b045c4078813015e0b4c16c87e1010204cc013801b0af2077c31f82f704220f740e281351415071605782d9045601dc0648813101e0b4c3f084bf098a145c0e290a30f3e41ba0e2c72b0266132c25f8629167223dc4c08a11119e58e40e281e90cc108ae40984cb097e006c11580a92a7a179c1d4ceb71d3e1e7c757422b899612fc22c84c51d4a145c75b8e9f1c7612443cf8a651d5d077e50689f5026b58741974117815e0b6409981e3075204d408b822b13e904d61d480af046e078c22c8135089a30fa09ac1e3101e204c3f08133099612fc22f8459004a04d41cd81ef07960f8c2f6816f160a0fec20085c50b8219c43a28996826b078c40787e102660a8c0ef83bb14462a3c9d48941103a04d21ddc1e307d104d6511897d026a0c1c73643a9815e08dc22c8e6f0cbe39e217bc22b13e627e44fe9575126e24e44ab88f103f6269c1d4839b07be18144c5422b86d6133425f802707ba0c84151831f0e064ed4197941315ed02be0408133015e08ac05783bb03c604cc25f845f08b2006c22d86e7089a1a0c17b8a8d078200f41fa90eb1d2a43b403d8b4904f20a2c055843887eb08f474786791d310f0622c8be521ad0bde17b8af320fd0bde32e865f21d502be1dd81e3010204cc22c807d015e0f544f082f7082e27ec5b78a2903d6113454843bb81020eec03e83d513c20fd46098a990d221a541e08a9087eb0eec0408133015e0f5403e89e11d2a01dc63089828777020409983bb0457101c4b189e10fc2117c22c844f08b61b9c87590df21ae3a5487684d5092a00c427786ab13a214544eb83f50a52) (q (ReplayFast.packedGroup 6 0x1bb44df4309899a009ca2a807c85b704cc523807d00ea0c2c51081d30e421cfc39b8a8305b6275c0f5830885b70bb417389f314160ffc16d4309950e0b2434d91ff070a0b8c4f941d38266291c1ab8083059201d422f845d18162a2c20183090e3e1e0c51a839d0852227c43a81d3137e0ab4986842b13ae2a0c0f58bb08617020c03a8743181604cc523807d03a626fc8ed82ac83a7020c6058a8b08060b2422f845908b61f8437488070cd21a0c5438a8303a62a12184ca470592117c22c87590eaa0bdc5428a8706c60ea421842db86ae0b2422f8459076210a444f8875227a0c2454181e32d31077e07f94c70eca1c9c50e41d386c60fdc1b341cf88060ff451f4105820a077a08cc403126e250c4ab88a50f9e10c416e8080822b0084262845d0996186409183630eca24dc4a18957114a046408a8bad142904561b184030bee04543e88a6f0d9a281a08ccbad141104562fb832d0fa226ec36689a881cb133401380750266074a044c3ef0f7d01f604480e5022a01d43f081330106302c156830b261a0464603842b05b606e40e7807c85b701d454181b905b50c2e215930d004e006cb2587be85b741040f58a2107da54fa0e7c133055a132c25f84c50c424174968851683730b5416e8c35139104662158075261a04cc013801b0042476c50c8225139e29241098973011601dc0f58e68822b022408a811900e9045607280750a5e02240d3814f137e04540998075099657e440387fb149a28ec54f83fd0ef60e2444589590f9e17cc28c816f8aae29f208ac0e5011204cc03a84cd004e03a40418c0b0232069c0d4816f022a053c07089f3148e2a2c1b184030a5e1f041518a350ee6078c13b8389188622345428875127653cc1b38a2104122a0a08cc4cd1845045604480e501d2020c03a8c0b022a05bc0dc81190a5e27a208cc9fd080606a407081a7029e0d8c03a84cb07021decafc81cf111650541cf8ce9020a25ac4f791fb2942046449b89f112ae155c2f987ce837302240d480e1034e053c07280e9010601d46058115099614bc3e082a32bf21dcc0f181cf10e6222ca7981b907fa0e220dcc075142e33a40828baf041228c44e681b9146e1c9c16e832b1a0d073e1b18959127252840e78a3f08061f3c2f985f7042f155c51941cf913a256403a83fd085a10c41ce81cf05b6552c2fb8217143d0b6e515810514e9073e47a85570be6189a08ac075181626fc09984cb14a204540d3814f0a5e1f04afc8a2d0ee610241c4888b12b2552c0dac5f30aae0b5a0b7c16f1dce4154146906082df076477481178506238208ac13300ea117c22e83ef0f5a27ac6ca81d91a7d03a63ae83a281cb01d439b80e501d204cc4df82ad010a1d0401084c508b604545238a6b280602f450586a702360b540da905b1dce14ac06185931fc6051c7354115937e01d43a1873f0266008426287f514922864a0180bd14061a9c05989af185e1b2436d8a4b0d1a087ca0b9653283d03a609989bf055a01d425f8021098a2934a0180bd14220b1c35382d508463b9c9fa80c3230a39aa072c08901ca01d43d987e10e861cdc39f8741011204cc013801b1432287451383632942250c4528bad13fe045410a89e705b642bc77340e580ea1d0c00d80250e821ecc0d4810f08b2039482b8eeb028e16aa072c0750f6606a407087e10e861cdc39f87210266009c00d80e9149a2a3c1ab80e5061a21cc44e8bad1422045410a89f905b6410208ac743003600943a087b30352043c39f87090e02132c95382650ca657e2074c0e100ea1ecc3f0873f0e4204cca6381cf06ba24e40f1887305460c2c07289f507622922072c1e32ec5022603a84590036009404480e50fc203a439087410f661cfc39b874326da036c4b28997133a267c4c780e71fce3fc432f81ce81d3045c0998089010601d460580e50fc2132c22f845d004a03a44c989651346047c3d6871f0a5e1dcc0b78991057a0eb408a85f3045759ccaa54115857a04cc4c9836108b2117401084c508b6155c2b280bb130e0454abf85fb0456176a1d6c3611346132c22c84c50c26266408c85f70bb641b4115d07b0bd62b84848411f899613143ad925b1b5217dc4cc40e981ca020c03a80e9159236944a887fd057903a622f845d0f5a03a208bc0e5010601d422f845d13360f0456480e984561c7a072c1330112020c03a84cb08be117401289bf05ee0394523899b01d20e8c38f8783261a05bc4eb82bd05ba480a074c99b00ea006c01287410e6e1d0c9b683ad0736036a072c9bf0266022403a801b004a039408b810b01d21cdc3a183bb055903a63f6813305ee020c03a83a31816047c4d18a750dfa03a208fc4cd097e117c22e84c505f20f84605871f253608a44d14117937e01d425f84c50e82045c1d140e5937e04cc0448075097e116400d845d098a009408f80e50a9a042417c8c0b022e0ab2072c9731326006c012810b1486170c0728fea823f04cc4c98075003600943a0874326da2a9452180e98b863faa044c13300ea006c012811f073602243a087b30e6e1d0c4df82ad02220eb41dd8993148628642e180e91fd50eee00d802502221fd4a018a71133e289c50885c301d20b5480043ad82660ab403a8a47133629ac5438a2106c60eb44399403113a282c16a91668113047c25f84c501120eec1e0c133148e) (ReplayFast.packedGroup 6 0x3fc041839b08ba1cdc320871f174e1e0c1ce882103a50466a9f83f0822b04cc059807501061f84013801b07e62e5c60582ad020b10acb7040ff81fe02cc3f0808502660bdc03e8075097e117c22e845b01061ebc838810520aa41a408a8ee92322410c32f8432822b143c8374105816604cc03a81b905aa4c34156940314161fd450840ff810601d403e84cb097e17a43a0813301660bdc22f801b08ba00843d78c0b055a4c342c285810116301c1618e6c816701f403a845f08ba26fc3da87b10f5602040418c0b0e3e02cc2f284cb098a496c3ad8da91b3203fc08283b3023e268a082ca2b0bee287a07fca210766266a059c07d02fe26fc0408075099613143ad835106961d543ab925b016628845358a8b14ee2a1c1ab94c7065a24dc4db888903e228d40e6839d075502ce4df80b3010201f42db807501fe0d8c0b681de81ff132c262925b0eae1d543ad8a9f14fa17dc6d440b381fe02cca4540ff80ea01f43d587b1129d039e041871e8167020403e80750f561ed425f845f003600942f280a90212020c90e875b0eaa35e469f8d9903020b62040c07500fa1eac3d887b508be117417c871f067e2b8c04085432915020626584bf19d2484a03ec075097e006c03e80a901560fbc04082f90e8633a40828baf1816039c059852f039e03fc4c28a7513c60d8416e807708621e9444f80e112760f84a508a9e81ff02cc04082f900ea1d0c605801b097e01f405580a907de039c29781cf041233a45d7811512f6275c51a8a8305ba01dc07f832b1569045603a801b097e01f405580a907de02043a180e701661f043b982f9181614bc0e7820919d22ebc082812306c2045408c8a3114da274c17080fe824725c44b482dd06be10c444d89572a8a552c4b385f30bee155c4bc411580ea006c25f807d015602a41f780810e86039c05987c10ee60be4605852f039e2ebc1b081192942048c16e807701fe1e9408a8a3a824701d404084bf003601f405480ab175e0fbc36389de81ff0d8422e845b05ba01dc21887a5113e226c070884312ae2b8c1f084852a960cf45a58a7c8167039c03a808105f21d0c60584bf003601f40548ce9026602ac5d7810507de291c05989731486273c5288a2d06ca03fc4ad893b10865284ab68a4d022b03841f040818266020403a801b097e01f405580a907de045452887fb0f7d04560998081016628b450c8a4700ea006c25f807d015602a41f787bf0fc203fc4ad893b00ea006c25f807d015602a41f794c70d8e293207fc77b08121f14aa287cf036a26ba059c13300ea006c25f807d015602a401084c503e2099405d89af140602cc583408180ea006c25f807d015602a41f7808114420d5c07389bf0d8e1fec5438a8b0e521d9449b89431112229407f8a3504ca2eb450540ff873a5bb2073c075003612fc03e80ab01ce02a2040c075003612fc03e80ab01520204073c7e10111020603a89bf0ff601d407f80810e061dcc3c181cf02462acc08a80e7126e250c4ab88a5085a04d41ce8a2b0f9e55142f985f71356155c50f4135947e1f3c2f985fb0bee085c4d6412380ea006c25f807d015602a41f786c681cf1d94a6387250a5a288a040c0ff137e01d400d84bf00fa02ac05483ef08be1164012845b17724bbc3e0810f0e421cdc09182d50dce1a0c0408a1113fe2834503896d141e039c3468369203e197c8074081937e01d400d84bf00fa02ac05483ef01fe2ee497787c10e421cdc09186e705ba0b24559809d04ca04543b2893f128220d447d862701020a5c12d967100e60ce406580b127b9048e559812304ca073c218889f12761d9408a41239566006c012810f08b205bc44f8875127604d43b2812314e2289c547898105da039c58e8ffd0cbe400a0b7c431175a100c50a4135956624ec421876514e2289c4c080e72ad9048e4e489cb1776277a08aca27022a28ea07fc0ff00ea006c25f807d015602a41f786c7024604d408a8a26826b1e0c0e787170e160d8c0ef89371286255c4528bad086210b416e8134824701d400d84bf00fa02ac05483ef0d8e1e0c0e7877308be117401084c508b628ec50b8a3f06c6531c49b811912ae48943e785f30bee048c51940ff80ea006c25f807d015602a41f784cb004213143e0873701fe289c54f8115147607c413280bb0c3226f450880b30bf60b541498f96822b0d5c54f839d2802226c4ab954b2a8a17cc28c816f137903fe39083630eca24dc4a18957114a2eb407f81cf086210b416e81150e121c0409ac39d139628ac4ff95450ca626aa08ac4bf098a28044e683350a2d03fe1b18075097e006c03e80a901fe1d944a188a5175a02ac22f845b03e2099408a89a9244a451416e89c880fb01f403a82db03da0804390873f0e6e1d0c1858233059204cc03a87e1055a500c17987bf07360f64184835f0fea31c4513813523990c265268a49127a2862100c1ed05b6020c03e813300ea302c37689bf055a10ac09989bf06120ab4042823300ea009c00d8021004a116c8ed91bf04260cec1be83d10c96590c1868eb704024132186c6910cba3a1c03b897e861329243f68a9483db020c03e813300ea07b460583f3139e301c18541ed80fa04cc03a845f004e006c22d873f0e6e1d0c1848a49139e2864176922513d6085452581ed18124132184c0750e6e01f418488cb0617)))) (q (q (ReplayFast.packedGroup 6 0x6debb481b481f7035c01440f783ba01340db969f042607ec07b80fb0555037e29280de84171ac40f881db02d904be146828520a9048629b846e81ab0c5c02681db0d620a54960853129f653dc1c5949104164bf406a8121025a04ba17bc0d724ed0b963cd907085c3167cb3a42dba8d222da16cc5a903e10b5ea3581ab0c2d0b560c395ea85a71e5c2a783af0bfe14a43fb875d0b290b1e35881de8587517c72640118072061413d8307002209ec1839322855b0ce418f42abad064f3a134c50704d10a863cf9074853b43cc88442878d625392134c5ad0d5e06d2125c38d196908ee1a8834b03921872113c7070a8252ea112c5a30a1206d2110c30510fd087e0c991a4843b005c9e9417782ee0af2030c03500663f8200dc01b00c1086600d8b68842f006c56e4129803604a2105c01b0e21082600d82fc825b006c096420180360882090c01b024107ee00d959883f3006c3e641f180364a3a0f7c01b22ed07b600d924c83d7006c3bf41df80364fc20e9c01b277d073e00d86d68373006c0fc41b580361342014c01b005105f60be82bc8303108c30780fe82ff512c232417b864e54fc56c85410b3105be29585cc82db5ddc13a416b8036495c272850b08e211bc33285d90bba2c9a0adc29902cd04d62fc9438826700ac0188eea8247061c8b6411f8f2e423a08dc22723a1046699492e8822b16cc9d840f1ab3e54249fd82cd2b6215b425040ed8036035c023816b234e07441348128800b03c400280ec81ff006c96d97590fb503a627285090a75039675c82391d11030600d84e109f618b426892a524b605a2059d203057902be26e93968123019428184a70915021611d887e810313e426f849d09165c8c244407d89c20bd427d853a80eb128ca57402785122af2012c75b0f7900869dc91990239006e040807d137e009c0998075015e006c2c3857b14e21fac53a914b28060ee44d9829d140d006e057808100fa02144df80270036008422d80c1004a1fac0488a5f14e215fc046828713010246013861f00ea006c010857d0b164c3417289d314da0234161869d1ced00960578083004e01d4012857d0e6e07ea012c0af010601d40f780c1004e18d431780af00fa021403a84cb08be006c010802508b60244119922504160394059808d0afe15cc5378a5314ea29a48a583b9239611e40b886bf0555039603e8085004e04cc03a845908ba008426282e70dd602f43df920f064a28543a0854d293e0a741c881cb138502ce22f845b244a08cc03e807508ba04ec56d820b0aca4fd45408a67153611e48444091818202bc04180750166024460587410e862e5c4e98a6d143a2e3c5294091810201f40428027064a2a5453389e3153615fc39282dd043a0242059c08108be116c33a8c130d0e304454a8a6704320b7405940c1818201d2057c02700ea18bc05780c18e7e14b2057c0270a2a14a4040807d010a04cc03a80af064a452ca0183b90542118c155829d141902be03e8085004e145404089bf00ea006c01087eb0182162c986808d015e0b741618e751cd61f1ca8140c194be118c547408180fa0214013813300ea02043a0873f148629242318c8481671c941254081804e02cc28a81330a5a2924040807d010a009c03a845908ba008422d8a4108c6290c2ef854d0ace15fc9178a4512e611e403c8ea8816704cc2968a49010201f4042807508be116c5258c0f188648943438a0304320cec16980b32c86413487581eb05e628641f58320816704cc03e802701822934524872502b60206099807d004e030403a845f08b22ae45268c0914921a6c607407d8c76009e09980750166009c4df8807149a04cc0598027137e020450c872906ba01d403e87ab0f62291c2db845f08ba020c3fd871f0eb60b5c3128764804f04cc059807d00ea117c22e87e105ee020c3d78027055a29343be8c0b2806485c3a08743140629245218a1901ca03a44e7869b03d652d2074c0b302661f8403a8083004e0ab4605845f00fa0bdc22e87af0efa485c524874314322934a018a03148e16dc22d92251496302410f9417126e250448288fb283e1b2490785f30c4503965248a4d08be116c16482d3139e489452586ef181218fc10f86c916fa505a013c7e100ea1cdc07280ff026602cc0748a4d05ee01f403a84cb097e117c013801b08ba17a404187af070e4c342158a190426273c52481eb208503fe09980b301d229343f0807d00ea12fc00d8021004a0e6c3dd8783261a08944e7808b12e601dc07280a913264f64716817b0579039609980b300ea4c344e7822512e601dc00d8021011610ac524807d004e00942f291db14862864109810f1cb102ce03e813300ea132c25f845f0036117405982f701fe0e6c04180e5015217a43a08c0b0e3e0ab43c18387261a10ac58d811f254d039603e80b3097e01d407f87e1010a006c07280ab022a4644bb18432822b109c1cd87e1010a2ac414b8433020b197c82040e5899a04cc05984c500ea1f84013802101ca04141569403017a09dc0f882c70fea046a082c075004e006c986810481cb045422f807d026602cc17b807501fe020c1cd87e108ba0a8c08c80e5174a1cdc320871f174e1e0c1d889e8822b01f409980b300ea03fc1cd87e1022a046408f82ad00ea500c266802704ee1bac9d0411f88be04cc05982f700ea) (ReplayFast.packedGroup 6 0x9d4371826e864f4d9c193874908e9163695a92e28b075d3c83a457989f6074a2a3c0590a8d15be0628c268adb197c9dc82892cd515ae26c92d90f3e5d9a075c17901d5133626a84cc807b00f4b614459807a11622abc493246d0ef61de85f0856b4adc15a4431892610c2209c63708250d7e38b835e881300c4204436986760da2169c5f905a50446b5681108aab1364b2f430388a20c0a07bc70d01ed05ae028816a856b13a415a45538922537a2a8c1eb0f7114ee06390608a73031482e44cd88a213dc04c86ab099914ce06390568a6339cc297c0c720b514b682f80c71ced149e0618e728a4b5e1428b424788a200d4355828b0cbe091a291c03505164f5cb614519818e38e2282c27f12b914060618ea08723137c27c849d299e145c23883912e81139e71c8f332a1e3d1a272c05909a3134c9a244cdaa724ee2258c5d50962173a265c0c51d2d131606184ba897f031482b44bb818a39aa253c0c51fc512860618e6e82431374090449f851a54ea247c6ab05064c42246c2792cb6009a10dc65909aa244c455821b2da5103631c8cb08423076c94595b50421086e232879126c907461579308810b0a3c0e8405d89c213e425285170c721bba02dc65d007a19e427786ab09aa10c402e973f268a243c367886b081a086c02d808489130a245a44487822e5bba242c0c71cd111ee72b8463818e3f8a22fd05708bb031c737445b818e3b9a219c4330c29116632f82892c41113e73695311cd1074695281d088974a8c5c944459e22031c71a44398a02168c0da423b89aa08ea21ac4e109f2012cbc591a4886730bc30942cf886258ac167973e85530a9c8f7405d88625cfc27786790d561b3c20684d5268a016402e82a88863196426a8920885b543c85e442baa1e411220bc0c520bd0f7627483dc87a341541e8906487bb16a420b4185851214ac0c283dc8853197c1dd42c789d20b1a211d47b2175107608b827f2085105e0ca85ec882b1af4b3b846a88271504b2b436b85120daa208c0c520b5001e13f8006881f076c0b182952c9e54aa205c5af03690eb69498e8885675214159438790664bea1a1c8a925390cce14496c681db009c32f8342814f011c0c693b5014e1304076411182220e34a3b423b847a0a241838386809b013407d416982d208ea090c28d0759045602584e70a06127c0909147164a04520b4c1950b5216c427485010aba18acacd943724b64e9c0b4423b89d214042ae85a304760ccc1ff81b52472108c24781c9069a5c32204c02f005a3fe2203c02f005a3fea201c5a303e110062b394ae87ff18aca5e41d1a49256d49454125aa4a54bc157812503a10ff601594f087f71c148f342d784f2538c097400988a6167c04b86ab0976213c080891f116e19e49db847b0d9e00242a787c505ad0fde0c18e56822b4ad4333811487bf1e2c1ef43f5a3520bca1f9c1e104e1048624f812085431e5c15043f19036428a1f7c2b1052249c21f5c50500d615842ae82f887d315cca5743e5a9ca0f8e267943287bf1e340da43dd8f3e134c32f93b907b222c425c961087b3134ca2593b887ab1e5c0a8439381f200a205cc65b0171049e8c68393024d0f463cc879b21c9091e12393b886d7197cb68431f864e54fc18f836b0e062d0a1e7d1992cf90f2614183070472196c00343878cbe0e1a1e2c7010e1e1534a4543c38d56079a1e0c65b26650eee26a94d725390ee60c18797259e079c41484b92dad0d6e32c821c82af311c3a0950c81d7167c069933b02ae174c07580ef085e0d6c44688430f010c6e32c8212821b0c6c08643b3806a09f405143b189264d5c9a39518875b00ccb604345abde37c2165d6330595008635580208687591c9dc41ed868a0d0c03881ec825b16640968596833b067447293568757076c09443a989265b1a096c51b02590e96a7281a887471c1cba54063a3a2046c031439f8a1607c2011d665104a4b3a00bc023002d0e5e295838526ad0e463219326871701942b6812703721282003d67d10be001a1c4c57d0b0e11b21b7d77b0fae1e1c0da42818fba1f5c19c8703243d077614081dc8247136409140e5ae8e0392060c5a3018102ce04e80b286bf1c541b74241813609021aec2fb06bd005e00b835c866b133c19a42d589b60b52170c4d905c105b6267816c86d30d0c1b4423187ca08c20c0c4e3039e1b9c28586e1030202fa15ac4f905690e1e01e948c870b1364576436f8e160e5a120c4510481029604c80a486d30d342434367aec65daa1b2c18715a505fe269817e869f0cfc1a7825e86c72b7c29343618086023c19892fc86bf1e34292871e86bb148c096410382060d746658cc086bb337c66e87e319b504b6096856486af13d430142cb8a06019419084a70596568a19ac78d2ba90cb621180fe86574e2c67b94b916d904362a4810c864b2c8c6658d010fce3322190c75b2bc10c5e18b938306de326c1d28cae862f10946489382861b0e0418c430b8cba05ba184c49926ad0c16ba3905e85fb061415542f990de02ea0b7c4d302dd0b7e02080fa82df4a74472816e843b14ac424410b821649f4119821c858b18842ce82ab8a5600ec0f9427b8afa0dfa12cc65d0427135c162420184020962107c23904f60c1c10741fb905e5af20eec18707890446a1982df072216bc2a48707063616d406b818f0221)) (q (ReplayFast.packedGroup 6 0x3bcc32c84932cfa244448a8917116a22b48bf88eb294a1194169854f0a523be431d859080373b9c05880651dea043400d83b985461b9c1c2cee9022e3bd40f487bf08923be42138c2a803704340f480d7008212bc0ed918d00363bb4a628ef309262e5416fc6e70f7d04360a3818f021a0b7a163c0d529661c043868668857f4fac5c242698162029a0eac811058d01b603284fd167a465c716406580ca030c032806d0a661a84775406d80da0194375853a839f126424a911a80db075403280c300d903ae251855d070901b6075862f0a0e019403980b1039e0afc251855d263e01b4260975680db128c492806d263e19fc2838b250aba18bc13480830db61b5430b959b074e48e438f814d0b221cec2cb42bf89aa0ee49ab88b10c360afc06386590dd63b9c27186e720ca0f063cb85f92f0212ca1dcc499072f125484441cf80e60e5c0e786eb0a610e5e3178507057e031c8c388a9116a1bac82d90590b461384a2b854f0b910afe37585ee837b06f4ac040eb81d6075603280c308c61a84761419d850a0ee2075c06501d61bac2f040eb80ca030c075415983ea424a075c0eb00ca075415f86eb018e417c24c819d02b2597215fc6a10a5d075603280eb1dde3bcc06384991dce06740ac8ee925420af20acc1b32bcd03ae03280c300ca031c07586eb29c24162075c06501d61bac7f140eb8dd64174773803109c213f404184d508a2015404c8d950c6a417c0759187057a090c45480d30b425a844179161102e0564a3e86a903aa0e044af4065857e019473742c7922217e2075c5db26721abc356921c80cb0afc73c8065018a0afc3758e6a80cb0afc72b8065072e0afc163803b09c613f426a862f07821b9c0f781f11ce6166c2959357115222bc8b0883d22fe0ffc2e987970f3e03ac73343ff82f20af2163c397058e019615f80651ce20afc72b82bf07fe1b9c73a82351ce614ac9ab88af22fe0ebc73e43ff872e1bac15f8e6b05b202c473b8e75039649d432c85d48783138c9554397857e38b2190c4fd09c2100a15fc2bf20fe1bac15f84bf057e0b1627e8b3d20f23bac97a95012a3e1b9c0b9827920f6420c567927506cd0afe15f82c50dd6129a162c2bf0dd62d7437584d7016203d406287a1030614ac3739065158a1e5c1dc86590d6e0eea15fc06501ea0afc1628ff125ea54047f5827902e6547c3738fef1fda3fd4165c659159d0b1603282bf01ea0b2c84a92f502e6547c37390a32116427416290aa8597019415f86eb01ea0b2c295950104f24bd40b984e309fa12bca8f86e70a2e187c19085eb210e0f0484743218a560c8484d90a712ba49d4b2143218076196424992f9097205ba162c49305890b2e26a803b2126416c8428659092611a4458927529d2217482480b9817241aa15fcec31dea1bac07a8ee71dde3bb4779865909264a741cb88b11dd2186c2ff8ee5061a160a10ac76f0b3104be32c816e81eb13f459e4065825e39bc0978e79025e395c09780f500ca53840588e690516197c9188b2a825f03d409786eb097d04be07a86eb16ba019407a86eb094e4ebcb2180b129c204bc14592310f4104be82690492096049e0c1812681eb019407a8e6f00ca03d473c806501ea395c032964300ca03d4a7086e71cd21bac7358e731cee39f494e9199061903d6a038eeb280e3bd4a038ec30dd653849d78ee71de23b9413f96431dde14ac4ae858280cb506410a80650ade132c06284a31cb603d498f8e950cb2073c7489231025e1b7459741cf89c20ffc2d181ce81eb396c04e8e9329c23a4407a8e95024f167426b84510cb20d6c918929d0d7220444544065ab3e158428180650642010c0418126842b0afc1658e6f042a39e427186e70a06395c73e929303e21e5c0b9859b06b639da1e0c65912b908567148e3d1c7614ac32c821525390e1698f8b4d2ead0b2e15f94e11ce50afeacf94070ac2140c0328321008634f4093c2cb0d620afc093925286c71fec309435d8f2e230219ac7072a190c3613f83c08247460409141df89c2077a15dc4e1087108563588659070a38c414392c1061a38aa038c6a12b96137c358804b03da0a5c94681db25864a4c15d878d02c20cd41e9926b042a04ec1a786650cce4ad4038835d0a3a14841b145838dce3be2172c2e50b0642aa302ccef19d61a545f045d996121762301d2c720e917fe69f86b101aa0a1c9608ec3061a0af222dc45b1c5917f63cb8ef88bf31e5c35e45f1818e418a2f7c0c720bd17aea0390888bab090c226825b0baa39a22f2c0c31cf5178e06290628bc3031c82e45dda0b2421c8458fe903b213749b845db8b5206d21a8c4a526790b7e06b818f287a4f441c683512b061c340f09299083e0b7a206c4e108190b962c182e48bb30a5c0ed929303e206340b645d584722dd22e7c5292e91035635892c105f603522e4c1cf0c250b6627084fd05b1171e1838b8c805f138c9da402d805e00b476245838f3e1e5c2c144e59fd23fbc7f384e51fc1170e8aa840a8b7f41dc8238fe9030a41a22d8c4bf1dd516ae0628ee885bf4bf416f45a5860e326a2cad4cf29aa02021a8c0d7031e0e349e88afb06a20d2c5ed440b89f6102a292c0c701863b9a0cbc57920b9049626c939681bb13ec29240c1832e54bc09280dd018104960929504889713e459295d1089511d68ad80ae84eb) (q (ReplayFast.packedGroup 6 0x1417981a307a620e415281fb02e1042e3758033016236e484684af0dda42b416f9081059a4bfc16885290a6e425c84f84db0306167431085cd11d220b496790a90516042c82881a720e50b7ebaa90a485b70314091906085af13842f342d3895e18d48aa844d00860944ad9828f235a1064108870d06c10b1e26d86ab051a45d2162c4a929bd0a1e31c84e1004e14fc25492f3098e252c2f38807074652ea134c55304a907460e88360846b4c7c49297290871080624a935683df1c0c1af41e180a2163429b92e68387386427d875e837b1aac59941a791261632094d5bd09260b6a091c5472d4d043683384a925c500d601a828b0cb611d4051410b8246127a031d5cb00c60434358810a821b45740f09326821709c493082a3071e0e34976409189524b9c4a585990b2200541d18739243e495419e83410ac901c635894752ea2494a032d2d718022fbc5d187ed17ad018eae586b125ce252c00c91ab074609c4930969d0b69006e00b82d1002e013c00d80630dd601c40c184a680c7006c37585390dd6006c26280b10122072c00b804f09fa006c04e86eb004e068c254824315860af426f93fb008a01942ee80c50a2e3f8c031861f021a0d5a048c01b0dd61314038801709fa006c37586e70952137c9fd82cd0c9e14dc2a280c516ba145c0418d9520ca15fc94f8acf2dba0b5a038c0b1002e13f400d86eb004e1e82032c2cd0a8a4fec02784a909fa0244a83838b1299009e25484df2869006e00b801b02e64694375801b002e1b9c27e8ef100ca04a200dc0170dce013c25484df09fa1bac0d39589298614dc2a2801b057a042c298859f004e36a46d3905d21424a7c0da85b5213a1e5c3b6811704fe41b4449904a804f005c254804f2b12006c08586e70326005c027801b057a12a4ac4810b0a62090c01388df298614a41d78070804f458499d847a8037005c25494c30a8a14dcac486e7009e137c27e81bd003636a46d3905d21424a7c0da909d0b3616cc3cb858d0eda09fc825401b802e12a402786e72b12530c29b8545037a02c400d802703275d9473e40278162005c254804f0dce5624a6185370a8a06f400d802700e314ec73c4027802e12a402786e72b12530c29b8545037a16748a3864f01620e84473861b0386064c01393332cfa10746cb811500e1009e3cb84df09fa020c6ca929f036a16cc2c69041004e1db20e1d1a5002d006e25491470c9e530c02586e7009e13f497a971d2a02006c2b3857f04f254d499780932a8e080c10091ab06722c5c3ed81c321563fd48299065214e0f2483a41c3959e3fc48388ab1209e0c1c5c541bd802e137c27e90991b4a368c7f5905b253e06d484a85b30b1a1ee4824960f20d6112419392c7084e16920d3c6eb002e1b9c0278ef11dce3b0c77c81a7057a034c498916111be031c71682cd25fe14a477783af1de9069e00b86e70dd63bc4032c065034e116a0dbc30d1dc9069e7778ef91dce4fec166864f0a523bd44ae827904fe0e141438ee48253013c25484df286a08a2086c4791599042e02584df09fa4bd40d295230a9606dc08c406589fa506a00dc19325e9005e00d80170dd6131200bc0172cd2019200bc6eb002e12fc00d40178dd6006c5ad86eb0036131437386eb003601940588147095e005c3178b5d158a545424996a72e7a2d4200bc6e70dd602c400b8417018a2d743d0905d20ca1964b538797116222bc30d917f0966027c1d04017895e051c02085430c6a5a54a9b91db002e043a07ece6f092e41f2075c42301f903562e296c680371bac00d907f058a117a053c36717e9006e00d80650dd6029c06a810b018e4184937965920aa416c82f9041037a03ac82c410b89c6042c03240d5aa3e39e40588065034e18bc023850701aa128c2ae848b263e007c36d810d0c2d0356032926f2a3e04a406a85311cd239b473882352cf506f6249967a834f138c0f7412989c6042e28385d8814f1bac29280a681d718bc28380ea814f3bd400d86eb014e0c8471693af0dce3b9c7778eed1df23b94779879704fe0ea2053c01b0dd6029c1908e2d0216069c97286e70f7e11247738ef91dd207a42138b36821b521409481c882170b1c03240a79dea02c403282d9003634f47168d3f1dde029c0868eed1dd23bcc249967b1dca020c28385af0c5e496c0de9515038658ca053c5af0c5e036428384a30aba16f498f86132d6e19fc3ea401b8036019405397710a76178427180652ee2011c063919722b21b9c220905f20b609e4832817305950356b2c8064814f006c375852480db114426992e080370194058806d00365dc40538e7504d2072c12196590dce39e47398e6d0f3e39ac3df8449289a39f2053c4e300ca5dc425792f52a02501c37395152c5205cc044953504f207fc053909520e24184855908b2146109c3cd84931985029e0588065014e072c271962909fa145c06a810b21360b94843865909263392085c065048617641b38b99159e180a06ac0b103964244849908520d6090c24992c71729006e03686eb1c5a01940588ef51dce34fc7788eef0036072c121810b01aa4b940d381e905be2b42085cef500ca051c2578ee50b0609fc32f80410f2e4ccc4ae8acf2d8e2454294817310b6042a00dceef1de23b9c77a80650162043400d83b90162043477480d709aa051c257918d1dda) (ReplayFast.packedGroup 6 0x47c355816d02ea136c27b801701320af4737859f08a2220c48886ed1cee39f432c970082eb005c16880a082db05d40628017000a395c73b804f02da39ba0bac017014218bc27d85af24b60314364808302ea128c2ae931f0b7a1bb44954175802e1e9a08fc0171cf1031600d85e5002f005c00280b1018a4bfc0e894e1023e095410684931fdd047e0028fe6818b006c002811f018a59a47f940c5823e006c852811f0216005c08f80c501625d54060411f800a05d408f8feb2cd2421208fc175018a005c0588477023e424c0bac0c5002e12bc0ba9185098607ec0a395152dba51520fdc017018a05d49d78005041a07ec7f3420d800a3fa20fdc00501625d547f74175802e00140ba84af1fda41ec29e922f2cd2426c8258053111e421a0bac4db002e1bb4002817503f608347f48fe72b7611447f8836702e1083600280170dda07ec29e966920ee411c291908a83f7423cb348ff482eb005c3768175214e41f4b1193d7214505d602c8017000a05d43768ff5210614f4447905282eb05d400b800501625d547f3417588a6136c00b80b10a7a5d541b3817120fd031600b86ed00360014022804f27f60b443278aef018a3fd47f58fed1fd2136c22981711fe1048e26e8034818b00147f94017818a2d7400b81fb02ea105c091966920b108260ec9062802f05d423080170bc507ee06280051fc505d6002817483a3545425786350a865a545a6930d05ad05d606281379fc6013c82b411187c60442050c0c30141049e2ce9462814339e473a8127026e02840ba8191a9c239c20bac0b1098a095473993d70ac502860508137826e013c250416d8162048cbaa84ca828739cc73e82d51cd904de0028e56824f030c037c01b1cf501762708190800b006c002805d214a428c20b806f20fa049c84d93af26d1049e002812729c2424a093d62327ae55e2037c05d000a03c49b4405d80de017400280b1024e020c06184c529c21bb47348e7d165639e409b87970d5639b414a8143094219641dd414389f2128ca888b2509be020402881e10ab6533c381871311264d2c225816c824f001427c8b3d000a03c402e8127208a56ec25f4127800a4ebc02e81432092412c093904e828700149d795bb02860314208812720b9050e00295bb16b901be02e800520a21794add85e280bb0014061805d00de03c473d406f800a017407880c329c239cc0c194bf1cf101760618005094601749d7931f124a39ec737806f09ee5c3415d8e731cf214ac123405d800a038402e908120fe52fca7081ae80bb017406180050286427c854812729c2425a0a1c005028639d473c812729c2149a0a1c0052a121bb433a94e102864274848828b03f5050e27b81430306049c2ce830b0c4242aa0a1d09521321aac14596a90f8e586202ec0c3000a02c425f80c51cd6418482e812700ba1e82002c0c30009042e00d908c8183005c84040af89520782002c0b1000a006c73d84bb015e39e47348d2101c239dca5f8383030605d40608b2a815f001473c801b1cf634946908033015e39bc25492f303c239cca7888931cd902be0028e71014312ec05897551ced0016062800516b6006c83180a1097e0b6c82f40a18036418c9fd82cd25fe0b4432785370e8a416c82e90610b3a136c2298d950106026435596651596244441282bd058e4b3c9519055013f0a2ca729040800b1bb400290a7095e1bb405786350106042c04f90930786428a04fc4af0dda02bc31a862f0106042c04f80a1214613dc04c86ab2112114c84d90930b3a212c1d040af8106042c8aa90a3211236b485386ab08a602bc84981e704f20a2c826825103a102be851813720de1aac26e80830162537c84d8acb01820af2002c20d000a18d40a140058106042c05786ed09ee027405890852132425408f867909ba1aac9fd82d10c9e42443e386cf123e244c9cb8279013e0a2c00290488287020c97f82d3095e537c8aa820d0dda1bac070820902864d54aaa828116ee0bb41394209895e56b41288ac126fe2ddc14d83e0828712bc8aa81432dba51540494143810612bca6f8b3d09c245545a6820d0dda052c1178b77044e0b9c1768143069608241269377072a3142126c24d0f0609ca126c34b26ed082611387150a6a4c142f387bb07b609ca0a1c4af041a1bb45a6814b045e2ddc0a194df25fe020c08582090e1e0932117d1bf0b0a0b5a106c083021602bc25786ed0dd602c434186892992098438c87050e260d3419d8347045e4fec049921f0fb2459408f863529be08261b380b10aca56e42c78529041241dc847908b208e421c3e384cd173617d467f420981625d54841907f208a41ec09b828b16fe0a44833411fa10a5d5483c40af83061bb408580af27f6046435594bf0412048c32c811f07750826995904483f74b3c415861b2d525b8c8414119a1160ec483f40af8306136c376810b09ee1bac32794c9023248c4967882b1052186c8bf80af20fe42ac16682d10a5242742ce86210b9904660c185b7095e1bb4070809d04f2046422680432b5a094400f8093041a50bc3a396db168219a40d1864529c9046613c81830b6e12bc04e84df008a001408c854b0e1a191c13882af05ce12b20b8c6ab03a9001616687450a52011425786ed01c256b41288331003a007c0298093041a487c098857f06025b6c1048b41169a))))) (q (q (q (ReplayFast.packedGroup 6 0x533a009c493018a56f2006c01b0186138c0b8811f09f200340258594801b05c405a81190026003406184e3032e07b47358e6f0cb2075c73784510d56136427b80c309c602642ce8811036201544548b0901dd07b60cb80b5001a117c08f80b50026046426c80c309c6031c11387972ee641920eace6b20ae5c0c82c411f823e02d4006819703aa39ac24b905883ab065c006811f252a004c153811902e202d426c84f7001a006c06184e30132114c24b86792d1603742ce8e74832f003405a852c823f02d4006852d0162030c0068013023202d408f804b03da1364271809903aa365473590592a1e562c820859d032e02ba0eac2a723de4a520b8c0b50232004c00684910952128c08fc11f20ae41dc154907c823f14b427b80990b7622dc466929520b102d600981190d5613dc00680c32ee2533405a84910952128c272810d04820af4a1d85bf00b204a4826818520dd043683b8e6f2d9e411205ac0c3299a5dc408c8013001a006c27186ed2956043408f84f906de02d40b881ad80960e420b8c6ab09b2420c1b3844d0f8e2a4c0ea40b581865334bb886ab09b2114423097630169047e06194cd2ee2043435584d9023e114423081ad10220d0c272411f8186138ca669771021a1aac26c8099023e422483e90a72b22095208fc0c3299a047c737842b20ed047e98a80c28233004c06182212146418408f8201023211840b842018186088483094cd2ee2428c10080130036138c27c84a32ee652ac08690ab06de1f1c98a907f1722113424c8ce68443031c100c00d1cf1075ea558e74836313dc04c845d0312121205ac811122222a4b8080b4835b134c22886ab0cbe204473490471fc222a4100417181864c5483f410da09642748508fed0d561e5c214931520f503be94e8e56816b420c94e8ff480ab39e42aa8e6c8027003400d80c31cf6004c82894cd0be1004e00d800d1cf60434060803108a201546db8db30186138c04c80b520c65dc414980ad1fe605cc29590a903f6061432f88af116641cc41e943b057a167c998831901a606c40d683d9085e004c077888d03ae0882086c01b0186012c05a917120c502d600d83b5001b006c00690a9001a030ca03908b00b205c405a84d321464d140864171818649d400680c32a0205c4149906082e3003402793fb0186501c00d80b1054e428c164904f1fe2422c33c8239299253a48389367060e2f0c636967106724f7208fd0612ee23fc2086c0c324ea413a05ad07f001b12bc0619407001a193c8a380b5020311442299076816b030c257800d0c9e451ca8f8099016a040483d865f24ea412a080c6ab095e193c8a384d92a0209e4a0384e3272224441b395230d861e7c837810d2c5641a205ac0c3095e003432791470036030432f927520a1003626c80c325ea05cca808279095e547ca03801b09c6047c376863b0a2e13ac00681010216427c83190a50b3a0a5ca74905120e61e7cb3e876d122a2ecc060400d89b2030c97a81732a0209e422884b708a6003425a90770d82421c0859059059a244448b82a70a5220bc463917f016a1b4c2fd85cc823f030c97a81732a0209e408f810108a6421c567908e823f4bd40b9950104f2427c56790ac8203030ca808279013213dc080909b0b3a5d32080c6ab09b2030ca80827901324e5c48888c72722421cb9f82a72a164172061c0050036030c14a826909b2040408f829108a2196413886ed1dee3bb477c93af02e23bc2138c01b000a3bdc08f829108a2040413484d9018612bc002809909ee1aac7738eed054e13e49d795071de219d42ce93cc823f0404061801b000a03c47764101800a0404775826109e209a414a8099023d0986002801b1ded040600d80051dee00141688ef1052a19e413486ab01860b3429493fb0c9e013c02c84f108a613642db80990b3a5644080968b1222237c45b891f054a1b0424086cf04f217dc2e681730452511406d412784aa231409340c38036001477b826904e60a54061829104e2136400282270f2e098214ac0051de5089e1139199230d0a460028eea84e700140618e331a2e006c71f808304d238ec32c829109f618bc14a859b0b3e38ac1578273122222d44668e350946157498f892b0b790abe3768270852b001471d8269018638cc32c801b1c7e114435584f704e2136404c88850c361bb4139429184d200140618e330cb2114400d8e3f04e2136471c81710dda3902140c01b000a38fc71a8e2f1c7638cc27b86ab08620a9cad342739c7e5c047204271863a00142928e2e84d3001477a40c3800a3bd400d80051dee0b4435584f70952137c002824d0b3a030c27c82511df21f1c3108255118a231ca7f860081870014134844504d209342ce84d90132040448f80c3000a38bc153973f1c75030e04c958b018509a612686ab09b212a426f800501323bb4ac8825504c31bb477c425591be2444b808ac7075d094626f9772849b001477842478d564c02117c4312e7d089e32c96d2841b14ac01041fb8cbe4a720bad2a307e61c7a0b6c4d3092a11a208fc493119a03162dd88b68187001447640a189ee0e1c05a401789464c7a002c005002e028405882c5098a09a42504005802e131400b80050162030c0628eb12036013c882886d224d031600b80a105a2005c06180c5002e030c28040c582b239ca061c0c3018a) (ReplayFast.packedGroup 6 0x1404c802f023e01740488e331c7e38ac22884d50d560a9c0d985a1117e20c4a3e81908123047c037c1d1007900be006802f20f2465c01e402f80de0884017806f02e200f412180b10be6072c27182c90036066c97a8eb90cb24a4c072844d04b62dd2037c17109aa1144271803d09ea0264355806f03364f6c31a854304f24f92037c2a702e200341439093045e4212017c02f007b024405c806f275a00f4ac48e6f012202e40509589007a01bc04a819509c605c406381d721a6435ca879293216102860d6803d817201bc0488095003600f48318091017201bc0ca84e3252605c404880b900de041431c8095081a00f482a86ab014213541ee8791275a065473f8227021500f605c809100de075c01e803b020a18e499c8529032a05c4052802101da155c085c4e325264132076c0b9020a18e4048806f267214a40b88021275a065427180c725263a02052c0910172041431c806f07ba1e4499c8529081a02549d6819509c605c400d80c701da0eb2037c091007a01bc97a940702e60af42d094a3109a214c4568177014a042c01d817109aa006cae190a482ef024403792f502e600f40bb80b92b1212bc05885f30396090c0cf8105057a528c42688b910a2249ca03863909ea05c400d818b20aa436c86990d70d56016433c86cf090217dc93a817b0b8e42c20c5c0c1054e08b2037c2bd02ee064c73584f5007a024405c85a1032606ccac4817100de1aac73781b108a21354a98818b1cd901be0378193812202e4ac48177018e53840b8801b03aa418a052c17108a2135405241778dda041605c8091020a025404880b9020a5184a6685f302e2006c05881cb048605dc35486ab20a241cc85682890f3245cc14982be82ef0af4121809101720414a3094cd007a0a5401d817109aa114427a818b269a577c8218173122222a431a865f0829041601e8295007605c426a84510172024427a81770d5618d40c9824704860af40c5934d2d1e41540b98911115254c40828414848f05dc0c980b902e20a542308091275a075c0eac1d520bd064e0b881770d560a5426a84510172024427a8099054e064c98080c7123e244c45f939b090e168415e93ad089d064e0b881770d560a5426a84510172024401e84f5032641d412382430315091e05c8091275a2c820c9c19f25ea064a0bbc247052a02e404884e3007a17cc0b8801b0162418c6dc90ad1b6a414413f863502ee067c57c8b3129d2583c14c80190d6639ec0e5824326ea08dc5b9417782e2006c831827f20e6109c1b583070f32245c07688950a520f1c99c8176852b0a5415a80b901225334ac49044852b02e414a8090856b02e404882b52b12030215ac091017205c400d86ef03c65624a70950b02190a560d69589052a4bd422e809101720abeac49056852b024405c958902e6065482b8091007a0a9c22f9407045b0af48af9076835b006c84080b92b120242062c1710cbe1354228809927ca14a43609199277102e611681ad012200f40b8800d048e031401c8221052a0a1c82d9085054e155cb9f9079123e5c4c42c80b8852b00342974287a80e39ca139c171001a0884a87908484d305c4006950f21ea122487d422d801a424a0d6c22d0122003484994cd001a41241108171299a0034355950f04d2128c4a481ad20f109a60069084845b0244a85822c848f49d4048418b857a05dc9a640a189aa4ce41ee85290f2215b2048c171000a024408f827304c209a41438295054e3bb477c80590f8e091c06380a1123e062c0d5891325fe54942d885ab09aa121a14ac0051dcd0a1e0028ee7048605c400282a71dda3be402c87c7014109a6139811f0be60a1c01e809104e609840b88005052a3c447878f1500b2135401d8268852b00f4048827304c205c40028eed0b623bcc01d855684e7538408f4091801a00140488eee84e31aac13940918dda006c0028ef7007a09c40028e2d04e20a5404894e102e200147758ef305535c0c77640918c6a17cc0b8801b000a4bcc29f84a912964b9c04880152eb63bcc9a981bd06823bb214ac0051df109c600292ff1dd6538400d80051dee00ec27a8171000a1aac13887c71dda3bcc139c67908621b3a138c17109aa001479c8f4f00b209a6ade865909264f1201ec0051d8609a413982690552006c1388ff7200a562401e8ffc84e309a4154817104e2135414a82bb29c23fa4b7f8fee84e3562415a82ae84d30aa413482708577006c7f9403d82e213a4a708fff091a1aac32f84d50d8200f448884952d423f5472d42b582e2006c80994e1201e402ca87950b1cb90abeac48ff8855300347f542959fc209cea668fe284e349d47f0426980363fcc0638e5704d2562427a817101324eb47f382bd0b420622134c0051d8508b60068e728443003400d909682e3003484a94e102e24184110908b003642a413482a71cf24bd4a8f93ad232e05cc84e82bd22be3fc2110c0c720c205c6006909529c2422c134958920fe05c400d8221214642a49f68e788443516c13442119e52125479a417182e2413a100c22d074d07b60ed81ed042224a456d826f2d264b2a0f6c7130d664d0a0ebc2b5032f13e42518b2482e349d4134411f801a00147774119a43a0b5a077c4a30469031600690488187126426986ab044e19642e085b9060502d61df86130b5a1e140da40558096)) (q (ReplayFast.packedGroup 6 0x72a002c00528c209cc0029461053e464c06294cd01ca02e418e800d05921aac24c805b0576128c4a4400581220a9c0d68005051208bc00694e1057e58ac0b8422f854e00140d682892d76047a002c2a70122001416994e10476543c11742a7a62a53340488295054e0394a70970501d906b698a809104360314a7081ad2a1e05a2048d50b29d20e3c25591470c9e530c29492f502e6540413c84e300e61aac1ca809120aa13643cf86c5122e45fc2e984b10b3e167430f82e50b86075a1cac38f00e60e5497f800c872b0e3ca7484ab298614a497a8173045a15ac2ce951f03a90d1e93a8346871f540413c940705020644b15811e871705a4b24904c870f340428a8cee870b1cfc2a8421d82f208721c1c71929a50dae27085e907ce0b5a1b0c659079e461a1afc1d507420a1a1abc3570a560c0a1abc06f06060674143434d89225792159c50b05620da49858923017e007c15942c389b25992002c00505850d2e0028680868f00147c54343800a3afa1a0c0051f81033600280cc867700147dc4339800a3e6a19bc0051ef90cc60028e4a863b00146b54319800a3d92186c0051ec50c2e0028f5e860700147ab4301800a3d6a172c0051ed10b7e0028e4485b700147b542d5800a3e62169c0051f450b1e0028f5c857f001472842bb800a3eca15ac0051f050abe0028e4c854f00147c24295800a3922149c0051eb1033e00280ce819700140654291800a391a143c0051f010a060028f7284e700147df4271800a3d82134c0051f9109860028f9c849b00147e84247800a3dfa121c0051f8508ee0028fa0845f00147d2422d800a3dc2110c0051f61086e0028e4e840f00147c84201800a3ed20ebc0051f2d07560028f78839700147e241c9800a394a0e1c0051f8d06ce0028fca836300147c941ad800a3ea20c9c0051f6d06460028f74831700147dd417b800a3f3a0bbc0051c8505c60028e5482d300147d6411f800a3dea085c0051f1d04160028f6c81db00147c340e5800a3e22063c0051f9903160028faa818300146af40b9800a35a2058c0051ab9029601b84d703b2028a04cc3a50345025600e8015021102460068fd700df00147b7400d801a416c739800528ba3dda02cc893015d0036739800d212900be06d8b40801b0034a80940704f200f4017909320f258ac842403d800a3dda006c0051eee0034017cda52d9100360069093210a41e400dc493059d003619b9279054a1294a84913f0cea010c58190790d56590c3608911118e1b449d79090800b00f4063802f001a006c002809100de3acc7578059050e3a9a02cc03d054e05c424991ee805f0244002802f001a016475082d11d5902460378005005e003404c406f823e0016a708091000a01bc01e82c902e2031c1404091982a01bc05c400580de00f4017800525fe0b1428c406f80b2024403795892a3e39ba048c03d018e024401e817100de006ca8f926f0162348472b8169007639c42ab8e76812300f4063801b00de547c73d406f805e006c84f805909d200f4017817109ee1aacac4863500de41b40cf953125ea3a14751827f018901beac4802f20f600f40b88283005e426c0b8802f2c5653848434059818e00f602c802f20ba00f403784e9273a01bc01e958929c20164048802f02e239d483d909b2e06421a02cc03d00de13a400d80b10c56168c27d951f00b25184a6680950dda537c05a855f0ad25abc0f5917305260394a9386f10392107c1fa4059807a05c40608059012203b4052905e81db00f4157806e8183030401e85a30c5601bc274801b0162518404a84fb0dda537c05a855f0ad25abc0f5917305260394a9383992b520722072c2072e7209ba05ac0b50369030604180b1003600f4037816920b101be03780b9805e0932037c03d09c202440b8801b000a4614077948900de02e477980a58926029205cc03d058a0a42052d233043622da037c00502e2006c01e84e101de0b1404186350b4613ec92d80911c6a3cd479184d5044e1e44b57853500dd0246130801b20c600f4a70803d005e05c400d8091223244bcac49461299a5dc4886906d21924074249823b2a163ad2048c03d24de006cac4951f0106030404880310076398a048c171299a562400d94df09220304b2184d50b4613a427d81b50d5218ac3768201005e070c23488b10c361af43c896af00df150410c403d805e006c0068005007a439c7a0912309c65334317951f218e208c7598273225100f608f803d005e003403780910133547c8484091805e00348489771299a138c0b886ab001a18bc16894ab1046124404c84070122440c82690f705125902048c00d04d20244861409982e2003474e8e8308b23a82048c171001a5c0c216403d801a00f482d84e3005e0034a669049212239cca5584a304e6424a01ec02f001a547c5b590e0805f00bc063803d01220264002804f1dd50266048801b000a3bdc0b884d508a2024401780050d560264b4780a19152461c7794099812200340028eef007a017415e4091807a465c01e977100df003482d402f80de00f48cb806f007a5dc40278047005e05c400d800d21ce435474891592cd209e486e962b21c501be017803d09ea05c400d800d000a013c0378f131e8238dc79286ed1e7a3d0cb3487c704e23cc2037c00500de38b2017c03d009e00f427a81710036) (q (ReplayFast.packedGroup 6 0x2c8b741ed83d645ea0efc4ff0369046631a811883bb138c0adc2c125621ac40ad93c0839318ec5b241c7847a08fc820400989de00220d6c4e109f6168c2c085750866179a0d3c031092a4d220cdd0f521f2543c85c418d979a2f141ce8bd682e31364ac5416386e6325418b41558cb619748894151892a5922074c4f9289102960a1839e811332d49d0832280fb071caf8405b9cf2054473d8d1f1a4601f424884a9094639bc7388e77059e39ac02d850f1cd25334716407d82a239ec03e8e790d5639d414884ff2b5e39cc2ce80a51c5a138ca32861f0c7639f41b787c70f2e23bc00a806b22b24a24738817101120634689407d82a239ec14884ff1a4a34840aa8e2d014a39cc27082250c5a537c35484911cf213740b18e6f093a03a403e8e771ce205cc01a8e6927ce244445a88c724664e34b9f416382a239ec0aa8e2d014a39cc73c94df092200dc0898e6b03b25bd473b4155852213fc2718155015a11040549293234a395c00a8e691cde02f427182910532099c73c8e6d044a0614739415589c6054473d829128be49d47358e6902aa0d24b1497131ce6395c737820d1cf10556148945f1cd6067c15e809b02a239ec7368e7902c639cc2cf92d909b22444b32815482c7054473d829128be39ac73c86ab1cda49d4734819b29be395c12d8491060e58fc737804b086a0c9c0b18e770d1239c433c82391785067e27184ff038232d4205819584da02fa0aad46d1ce1054635882910582054473a86e71cfa077c73984ff256202fc00a801f0356070413b92c9057a0acc1c082791cf239ac0aa8e2d09c6056a0aac4d90b3e0a449ac8d251a42067c0aa8851109e186c44b8829266607741d9864f1cda103c734415185220b0435884ff0be6581c95880bf028639c400f8067290a572c0f88277039a39bc73c84e309c20e347168e731cda00dc0c3849f104e22b4b538e7682870b0495880bf003e019ca4292850399029626d82911cf2029473e81ad033e06547358e77006a39a40a1815105a239ba0a8c2910226143c248860b1ce1050eaed8290814b0a440d38e7502a2050c30f8e6b014a2d9473740a583b2025c26a84511cea13cc35581510b3a01b49f1882d0b8a02920a8ce75028639ac0ec859d09e6137404b81511cde11449de86591ced054673a81510f3a1e540d68e7d028639ac0ec84dd012e0724b338825259e013c72b41c988c2347c691845308ae1154738891d093a22f424d863b14ad05460a18e6b03b2167427984dd012e51bc9f18151122e11442298e5722fe39bc73885cf0b9506b673a81431cd607642ce84f309ba1aac04b879703ce4f8c72b8451009e39ba0a1c59d0b6e13743558097052213fc3768e7d0f8e1884477801f00d639c4ac888df0742050ca75817c834f069c3768e6a834f0764319829128da2d947388e6f2c5639da0cfc17302fa497c1fb419589ba1aac14881d903ce395c0ca925f2e1253e40b9838124e639b20cac1d90d564c8448d882d122e45fc3cb829102fa0af405294c11cde187c5b2418d9cf619e473b41778b3a1364b32825482e32cec14841498292594208ec0972b1503fe27f84fb03aa13fc07f8287066e0474376806e823b136427e84ff048e13e40c88453000e0d0c04b9667104a244435584bd050a51bc06486c10b8a0a4432780a5095e4ba414040ff89f6188427f81d481cb3c7c71890711e423c6cb818f18818b108407f40b1a7d21f7c21080be81230af482b95e71fc5015683c8e732092424c84b93ed2109005e15e859f0606087415e4011808e4562003c00509c602443648017000e012c14880b100220414a66933f00de047c11692d9122222d4ac38191299e020424e843f0a36199c332844a8023005c003821f000e004498a806e8023001c025822d01220a4400284e3046e4b6448a883b10b60044024c04f0605001e00b800501220a44140805506065dc403780c5020a012401082370cbe08b429492bd000d031602a8303002e063498b405585020244148801709c6015408294cd267e01bc116848f023d015614080050a56005c010818500de50ec116401780aa001400b82bd0b3e01bc1409771299a0c0c08281790a560f643cb80b98dda0a1a02ac005002e16dc03797710cd9005e15e800509b20244355809b0b3e02e4148811f047e562c0c880550502126449a82410cea13cc00b81d480ab02e4002859f02f2047c26c809b01220a44ac5819100aa08b427c85b709c61b2402594cf0102127421f85450aba146c06291ab0cd64bb495240c5818202c40d3405581220a4400283610ad60a04294805481730c0c0488291023e013c140848f2cb208b2024c0050d56041413f865f2cb24c6418140058172001493a80e4800b5624140800501725624062811d032a067c0bb8105012201240e286ab0d9205c4988417781221aac364820705aa0ad4988804902e309e40f6411d89c64a4c05c8104818b02e42718091052a4a4c04895890436138c05c8295000a0cc48cb8177007654c4157828309aa114435586c9032a0b7c0b896f52d5258ac2488911057e5a3c11a81c8817302e400286ab007a56240628281262209fc03740c581220a4205cc0b9007a562414040b989aa118422881e3000a138c04886ab0d9200f431a817105aa00841c5811d0a52124424a89112672064c16d82352d1e) (ReplayFast.packedGroup 6 0x428c75d803d039e0c2412c931d02da3fc482785290c9e093c0a4406f800a14242f984d7005616dc2d1832109c218b403186ed29be02d424881132152428c2b4803d05ea561c0b9961480c7006c0244059a15e03aa024c005010614242d1862d24b6046201ec00528da422a00dc01b00670c84013c00509c2142c052401ba1220af400b8eef00361bac82d402382b2425200dc00528da42146d18da5212a424c00281d90926032418d805b1fba211200bc1dd0009001e252805a800b047c00d8017000a009c0248337000e0d0c019966901ea008a019c01b004e1bba003c0170092001402780072a3e4bd4a80824d044209a40b982790595009e19b80330046009c1a186eb00de196400b8005050a0324999805b122a22b4b3496a7032100ce01383430dd6006c5de402780461bac00d8287066e001402380170f2e1964013805b230e22c430d84b304f250fc0cc822d022e01ba013c659002e1e5c2db8005009e051c25794e90126547ca0392f52a021efc0b9827903fe339456784930401008e002804f0501006e19b86ed00360d0c00386e7048d006e002804f004601040a384af158a0d4437380930466143400d81b12b42098200dc01b0321008e117805a802f00f40118247000a074400b81c500b5008e01e86c9002e00140e880b6802f0864002c02700660c0c002802301721bac373805b023e0cdc143805900de0a041b084d90a561964116819d002e583c1a140238046001431984fb2e3a008c37380050dda0a049d78191023e0cdc037801b8036091a011c0330606008c02cc3370f2e0a1a011c023023e0cdc140835b0cb212e41dd403385a20012011c17303064bd41a14005818e0cdc0118343004e001426986e70dd60d5a011c059004e00140118033061608040e5849326ae22c430d81c30cb2138c26986e7078206ca019c033058e018c249827080c70c3437383190f2e0c34350927506020a4c13f96c6806700cc19d852b0dce062c1d788e3115a07ec93a80ec806716742718063095e4bd40198173068e05ba031c03b00b6125437380ee80b30164013800500c60d0ca0386e700b6031c018849906060754077c52b050e0d7419b40c780460a02031c06300b2009c002802306061b9c5de80ef018e1432077c1f703ad031e0c1859d066e1884097405980b2018e375800480b30164a0380ee804f009c01e4005804e018c0b48005027d018e0ea802306060a0402484af0b3a018c1a184e3280e4bd40198173055605bc07880070676124c06340f182f6197c93a810a80c714ac0c1833700c6091a060c4910065008e0ea8083004e008c06082bb01e203fc01386eb0f4103c615d800501e20482060c02301820124078819081ff0d0c02584df234a0e4408a84048047009c01e80230183079c0c986e70a5203045da833709b6067418140c18dce14a41a1958d050e193c8c9833704f22572011c083004500ce30f80ff0a2d008e011821d0685001612180050681008e01181e3004e00f41818247066e00cca7880c08047025c0138105007a0c0c12383370b3a136c145802283cf0b340f384a9298604820f3c30309be009c37384a908da530c97380510686193c01e8287066e04140c180e985162b3a013c0e903ce13f401341e781d24bfcac48121816e0d0a074c0e90dd60a0407485b703ce0d0c090824683cf538408f80f5aeaa0642074c28100de13840f38037066e03d4123811f0192155c02d81910c6a03a207ac1e701ea06220f3c343066e001c18182470692079c08284fd09c20a5c16c820a83cf0d241168007048e135427e84e10c6a047c955820e838b03240c9c6eb00dd05a60068242827f0d0c03980b7838a012409f805b019202e412381e7040e087c0c980b702d1087e02d886d0501081e16a833903625c0c10341e7a5e6079c16a83390362543c15a41e78dda0a1c0ea8337032206f408f41c580922caa09fd4e1007902e6024824700b602e4090834316560324037886d058a0a02090c005066d02e616880b9018d03be02d81c505a902e6024824700b6001c1a180b904e605a42708b2d01de064a05cc247000e016656283428093012408f805b043a0d0c19b821f0172091c01594f1010608b402c8280817307d403740498092091c19b86ab00b608741a1802b051602e43cb81e729e2492c11681d502fa04fc18140b9843e02e4037404980b6091c10e8343066e08d411d808305020124967828b024203061168059820a030402c423b868608d4140804f06060d0c04b84db104a20a48bf859d2cca0d0c0c185f3032209441af4235812e136c22896671152461c08f422f819201ba10fc21d03120d0a10ec247000e0cda10cd19706850626064805a80e30b049588143017e007c03394332c0501b6279818880c7167427986ab09ba025c228803700da599cb6c882d1152028c35d846a80270cf4b4b8b1080070b0404184fd095214dc2a295cb00064b8c332807080070b04031400189de155c00080030025046627081190ddd074e2618437087a0d4c96a92590796525208cc4fb03a618bc2d18413254a086408c855906c50656270822509f607040ca8cb4843712a4ad7420d89fe248c00f82b1017e077c64f961a81034d7426f8081093a11cc41185672e86252a004c4db001107c6156831e8017197433c84930d4624344858859116a)))) (q (q (ReplayFast.packedGroup 6 0x1c04a2e805b0cd2040c08e87970232367204ac0050b6e1bb403f8053010613fc06680b906d2517402d8b650dd61f7408580950f860d4c380870d0eaa57bc3dc8669023a1e5c08482e905e20bbc8ab92d7257608f46a181f51b8904263cb87552dce0c9432c86211be5025600285b70dda042404a84c926ba0feca154095800a16dc37681090f7e10ec19a807f09fe03342b28fa7000a1efc5b282e706f202548ab810d02ad0426002833f021616dc03f80b90dda1bac3ee8b6500a613fc06683690562248c98580bf003a005400f8689023a53ac08a812104de0bcc0ae8379192a0dec08480d482430014985828f024104be0de8f2c82430014a2e844d007600143cb945d00b6048408c412d800a13fc1b482e92d224ae48ab4121800a1e5c24884d928ba016c11380d2823b001426c945d00b642842ce811d03ea047e79c97031ea5047679790ff023a445208cc4990cb23392085c005261600140298b650dda1bac03f945d00b6042c108907d2dd2125488e93d7222d042e002805316ca3bcc089907c82070014a2e805b2bde37dc70287611aa102561bc837b0b2501fe00284ff260d014e8518005056213fc05f81c12616014ca2e805b0dd61bb484a84e10bb61aa403f90aa80a71bac00282b109fe02fc0e080530c7642ac002930b28ba016c289820d0d5201fe84590a916664272029c00509fe248c00f94eb28be16dca2e805b021600145b2907f09a6517402d849909fe248c00f94eb0b6e02e406682b1017e1bb43df930b06d21a24838945f01060d4c08a805306f60dc41be82f3051e040c3cd807f02ba09ac04a820d01b614445a2407f8f360fc40c64053800a16dc98584ff06d21a2408a8b6520fe134ca2e805b0932248c00f94eb056202fc0e086ed0f7e07bc058907100fe014cac98103064a188484e4103a26e448444c90cc80a700145b284ff1246007ca7582b1017e020c06680b902ba014a03fc00509fe248c00f801526160ac4a2e805b025a45540818131261244dc890807f2199014e00284ff06d20d4c3df89230562517c288820d04d60bcc1bc8249192a113404a83bd01aa014c64c4115800a13fc0668369010602e41a98b651246007ca7582b1017e0054a2f82f105de5a441ba83772c4a09bc226815d0906025406d4089800a18bc044410d802a00740c7831082173694080cd991b6234fc1fe8db881ff136c84a40ed9e92139c7a240d581b606a419540d381ea3bda066c00500ce06ec05d40cb9e66015c7a28f3b1e663c9c7a484d11e0502e600284ff056e06fc05f40ad830e00ac2e8408787da0dfa02acb612c864de486240538f52014c0aa90cc80a7590c32d90c08013001400c945f0172002201dc10d21010026002800905a218bc00c83670a1201f49ac945d0076020c1b48353089a016ca3685f3034608a45ab805315ca01ec03b8aa906fa1bac344848301e23bca029cc9506f60dcc58f8b63166a55643fa813c80733b9477b8ef31dd64fb47764019800a00e400c88a700120b44317808326b214242f9844d06ce015411480cd16ae014c3f0807300be49e48c286272e3e497447c88ff106a229406581d915fa0a8c15c92d503a60e6c9ca8355166a454ca128aa880ab001400482d106ce113401c8019114e0af4317946d09c6547c05694ab00b6096c02a805304f21244ba38179010e2fb47f880d51fc10336002800905a20d9c22680390032229c11486ef24f6014e02d825b2e8e2b9201cc00500320b44a3681010012410482d905920be001482b84d3114e0af47f181790a56034c01c809b0a12124c9ad8091115e22cc0d5883d105a02ec00a8053251207940518ee68033001400482d10c5e4d642f980b903460694a8f805b0076113412d801906ce0334075c1c706090336002839b17da2f240668bf703021bbc40187fb0ffe2f445fa967917e5033611587ed0fca2f441f38bf480ab17cc83c801b00a9006600284e30c5e020c9ac850907b60f341eb9159002a00649dd80bd02b609b415c952b0dde077c3b7860f102902e605c80a480770cfc0a683c48013002401d80eb000900ee05281a280130014076805b05a2229c98b8229019a00ec0648b0520ae002482f40ed800a18bc041805f261e49e48c28043095e4974a334009800a0af42cf862f28da41847f1905906b6196429584930f2e3c1c00490650dce082201dc005019a229c98b8229057a0b44a368eeb1dda3b0c7778ee70b3e3bd4779800500763bbc2ab835b1dee589c0f440cd800a229c98b8229057a0b442f982c928ba016c0768ef31dd63bd40668ec31dde126432c88370a56167cb43817f11fe1e5c31340ed800a0b44a3680ed0dd603fa076c00501da51749ac814d06ea093c02d862f114e0af4168946d01fa008c13c96ea81db0014317850900fa229c98b822905a2020c9ac83c50492576c07640fda0fe41e483b907d01fa0022082c00528ba016c33c81f5211503fe84090a9211a143c85240ed800a517402d82d128da52ac3758491167603b407780f10cf203d68408113215103c6b11907c81df41dc089908a81db2aac03b8ae681d7067c46181a4818f3b9c11f8ef28173067c00240b78412251c7f940a5800a32d4b5f88a680df575c0024023800a01bca36802302fa02940fa839702250296002802b09ae028c41388ad28da142403e836926b2) (q (ReplayFast.packedGroup 6 0x42ca2e805b037a3bda06bc0050dd6020c27f8369005601ac8cd935d2e3e0be404495c7295e44ec28880d68103001437586ed0056517402d8edd21423d2479d809b09b2167c3cb958b044e3ccc0408f2681af0014a1486492ed2077a06ac00500560aca05cc0050b120fa2044c33d270d02168cd800480ff00142bd840080f332d40024065a6ba0012029c00528ba1d8402d402b8dda00aa017c005071211c45bb80152bb900ae08480650a2a001403284a9094612440858053010613fc06680b906d2517402d86eb0112144401587910f7e254c0f582170b52176c02e8565242e1eec2f486a90e021cdc3a1817306a6164c158892306f252b49bf82f3081209e45a3924b00f500ae00286eb00ca12a425184910216144407d9157002a01e40158ef3000a014ca2e805b0216128c254808900f61354248802f010613fc06680b900ee1e6419982271e82355c78485a90492021203dcf291e4e0484797402b800a1bac04484a909461244085802f00a6517402d81130056046487d9103220206f4883402b800a12440298113051a517402d802b095213fc2d485db0bda1aa40b9924b0f32420a03cc00500a65174072811320cd01de08f8f2e80cb0014029802f021656bc05c84ff019a01fc3df811500f2046408187990dd61f74041836928ba016c06a8b4f01960d4c06b80f706f6476c07d9157002a043c032807700f62ada07dc2b1000903de00284ff019a0da404180b9169e0d4c03f85970b32146c2b2806b26ba544417482e701f6041c1bf40d59b4a0d4c0a0837d01a901e60028079017213fc0668053005e042cad787bf022a020c1b4945d00b61bac08c844d26a603dc08187990196035cb4686690e1a001404184ff06d20d4c124831324ee09ec08ec2ef0259040e002945d00b643bc78e81f521ed03de002945d00b6162c6d28141049206a406d94ef168203da03cc005017213fc0668053005e042cad787bf022a020c1b4945d00b61bac08c80790b1615cc03a8b3b1b4a0d4c0a083790352036c5bb94ef01ef1e6487b4079800a00bcad79093000a02e427f80cd0106014c017810b2b5e1efc08a80790dd60da408e8103000a03dc3428b770afa476ca53411d800a014c017810b2b5e02e427f80cd00fe1efc08a8119010601e406b86eb0fba0da4a2e805b00aa04bc08e87550afa15c48ed8353021e01d41bb8015033602f464c879905c6317a097c00528ba016c12e836d06f60dcc17382ed26ba2c2c64c819a823b00145bb930b16750466002945d00b6442489581f51e85040e6d2824880f300143df945d00b606a406d80cb012a0a7403c80550cb2040c1244079967e01e45544115800a56bc27f945d00b62d9426f804f0dd6036c0d4811508e2252c00a857f017a0b9c04a4115800a020459d95af009e06a406d808328ba016c08a80cb012a0bb417895470232092470887991bd504660d49093033604e41de4115809e05341be83791682424a085d45f000900be002945f000a4c2c0174101987601e4557402f821200ba04acaa700f201ec551402f800a04040178371012a162c2be85870b6e1bb402984ff28ba016c15087bf0196035c098810e819706a406d8b4500f22ab2017c00502020cfc04a80830a2a144c0658115005e0b9c1769157002a11c497391ab074615140ba402f800a032c027810b012a145427f83690b6e1bac3448101023210ec0d4802e823300142db84ff012a144c065804f0562248c7d3820d05e600740d484cf2df50456002804f067e02542db808309fe033405c824900a2045497380db0afe0c3a065c0050216025428a84ff06d202e42db86ed00fe1bac3448101067e014c04180cd28ba016c08e8797019609245bb91e90c0a043624c849720ed032e00280530b6e01fc376810b012a1bac08e879709fe14541b4868928ba016c2268b7705ce455c00f810d0196048408c94eb0f7d04860978f22821b0014a2e805b03ea00ea085c005012a144c28a85b70dda1bac080861f00a613fc085804f2bc60454086864f026211c2086c13f209a04843cb810c827f001409ec6a90419043600284ff021a14a49738131802a248a090cf4f226a24648104115800a0cfc04a861f0dda014c04184ff019a02e4124805103c24b8c97385b30c9e14a42bf81df0d52043418782a0821b1364258924f0d79042e00280950a2a16dc03f80b90dda1bac3ee8101067e187c029808309fe0334a2e805b021a1e5c085864f022a0d9c12495cd0f7e048208ac33f05e20bbc096964320f9042e00280530b6e1bb4086879702020cfc27f80cd0172042c17882ef025a113408a410b800a014c2db86ed021a1e5c04a851500fe02e437587dd02020cfc30f808309fe0334a2e805b021647a42268249024304840988bff00f60e1a098c7eb076e01ec679412197ae01ec661410b80a61bb4086879700fe02e437587dd0216333c68887eb1a19042e2db86ed02150456002945d00b610ec1ba87bf157601dc5fa410d800a517402d911f22221d847a7410b8f7e04261f7800482030014158800509fe03341b4808301720d4c38680950a2614548ab801500a616dc03f86ed0f861c043dc86eb021211c4973932702020bbc93884468203001427f80bf017216dc37686eb019a0da43e1808306a61c043dc945d00b6040414d82f3040a5712084c0050e1a) (ReplayFast.packedGroup 6 0xc3a2972103be05848a681c90ddd02b630380b48103001400192e70e8a14a426f946509fe02ec040972103be181c2eb80ad234a4c9c05ac15f2ed102b600e80050056016c01d80030c9e3b947738ef11dde072477c85051de9020600284ff09be4b9c040800322ae5d0c05d874528ca00ac02d803b015a02bc04fcd3f013d02be40485df0aa102b68c991a503fa0e4a04fc0052a52020c015805b00763bb4779807f1dea125c5f08bdd0cf23bdc0b586e70bfa3bba040c005003a13fc05d971f00061d14041802b00b600ec26f834f008a096c10182050276097c0dc866523260dcc28f80f90e3e07b41fc83df02c63ba2015c4ab0055013e26e80fe8077001425484df09fe2d94ad794ab0392187c01a80c9007601d40278005003a137c82c906520b63654254808300e6000c27f811b04b656fc8308667015e417c37787970aa21abc24b86e5010233ca027c005003a137c064803b00ea416425495af20b652ac82e859d09b6118409b818316ca187c027809d012e02b497385290afe173404a88df11d206a40d19591105a1aa4967809f20c102b6002801d09be032425495af20b6118409b818303924194a55905d0006193c028904101d2418201dc01d000a137c25495af0192416c23081370306072483294ab16ca01cc00184ff0ace15cc237801500a2455c05d825b2e8604ac04a952905f2057c2b281b50e2a1b6490d803a810f5934002407f803a031a03ecb3b000901de5f58bf70bee2fb202cc01d00b1014e1be86f8808b0014034822322ad00d6002832d018a02fa00cd06f212602b47794003803a12a4027894b0a7e0064002801d0952252c29f80352b1a000a01ec01d01d500d600284a9129614fc26f8471002a563427f8b65017652ac0e4807f035600d400284ff0952137c0e48b65129601fc2bf8471002a455c29f854525c64fec2a88005003a072402d8af50077007404b84a909be52ac01d803d215e0764104841b20b641640bb905c807b007402d81010312416c3cb90608077001400e84df16ca187c230827904ce077c2cd8189026e416c1ea9060806b3be47768eef1de23bd477b84ed024d00be00e8ee680570014022805f09be0b34a32857f0119008e844849920ed0076002801d013a00ec10d802b009e068c114807b0952137c3758b3b03922d9427f945d00b6008c854908d214a425c8568497005e1e5c1c28b448047001400e809d0076086c015804f034608a425484df0dd6072401184ff06de01eca2e805b007a00d4851908b2156125c9d54035800a00ac03d80230076086c01e81c90952137c00e8097006a424c8538177211100d6002801d09ba00ac15e807b004600ec10d803d0b42027402781a30452137c37581c909fe0dbc041809728ba016c01a958b208e3684842908f015e1e5c3e381eb16e100f6002802b057a007404b945d00b6427484d9091210e13742cf958a80770014015807b28ba016c01d810d000a00ec011802b00f6007404e945d00b603bc376803d03ea41ec84181bd0566034a01ec005003a03bc015945d00b6427485582b300ee03d43548b3280770074078802b00f64224002945d00b6125483e4023800a13fc041801d01aa18bc168802324ba496ca55859b092200ec0898db08077001400e809728ba016c83f8df71bfa0d1426e958a80470014a36803d00760014a2e805b092a007402984d70a1201f49ac836906a61bb4a3680d5013a00ac85490a300462264ac3810504f2413c45b88bb01ae22ac40c94e706b21a94294864f010e0524004403b800a0354a36850900fa4d641b483530dda18bc00e809d0056517483f82bd210200ec07e80d7016900f683b803d000a0074a2e805b03ea422206bc0050a1201f4124401d8216007477a40b5ab5e06b404340a189c6208a040c3870fd6330a03dc00507d601d203bc00509fe00ac1588923017e007c033960d04ed00b67798ef705523baa00ec0050216517402d86ed0dd60204270801d016a035c03b80e500f6114426a80ed0d5600b405040ed800a1354228945d00b63d348c388a9027a00b2072c0050436020203bc00501ae020437586ed0216517402d8f4f043601da06bd4e1010102d604094e1000a042c00e86eb1e923d14040945d00b603b47998f032e064bcc793402d800a00aca2e805b005a02d476c81bd1dc102d6b50968f1e6d00b67a28edf2d423cd200ec0050102138437586ed0106042c27f83690056517402d862d29be08949ac807d0b46496c24886a9016a0d4c06b82e7049e51641b69157003a00542b4810f2d5e0bd401681a10f221edcb9094a916523bac26a96ca81af001427f836900fa020c9ac80810b4618b492d83530dda537c37581ad0216021e002862d09c213fc2d180b529be00ac2bb85692d5e0bd40f5808703421eec49183152d49021e1b5808681030014040946d000a0204375810b28ba016c06b8f411e623cf4b8182d11e49035e0858ef3000a042c06b879709b213fc040807d26b21bac041802b28ba016c0728d3b1db23b84a8784972b0e19e43558ed3116e488c1248913054a0474a89965481cb3bdc2cf809b0f2e136402d958b044e0b4479140d7800a1bac376802b28ba016c7718f531e9e3d0cbb68f388103001437586ed021600aca2e805b1de6020406b8eed01ca3b8c7a98f43013616840b840e5800a))) (q (ReplayFast.packedGroup 6 0x17203cc0430755007685490811dee135400e4053997e022402d8093008659c201dc00300323baa016c07b0031009ea1580f70706085200dd5e70182511a00ccef50032007c001802c8033006c01380188073023c09b40199dea007c77684951dde1b9c77c879700323b9402996c680333bbc77a86e71df21e5c00d8ef10c421674022812b1dd203ec0468018803f3bcc77a80870cea050200dc07b0be6011400f803900363bd4779808d230e3ba445886e70256186c0db8ef8807301ec0858003005a3bd200fc10b00f634fc001804b00de01e40a6806b013e007c0a480a5007600e200fc079009601ac04f826500de007c093406980d2034c03f4065817602e403240678096017c05e80b7008601c4040405d816e040201dc0031dd6017477784d302663ba420c82fb0076019c0348eed06a6125417b852908ce22c430d80c7005e3bdc96c8ef48197084c83e40bd8096017c05e40b580be010407c80bc815f017c0208081017a01c6038865300b501ce03980b480eb01cc057405b80ea016a038c07100b50196032805a8127024c02d40bb828a016a05cc25300b502de257805a8167051c02d40998296016a01fc03f00b50106020805a8087010c02d405f80be016a04ad33503e1024626c9666801708e40054085883a0212047c4c7028502361b080448117123c022408780b224d2042c8e101dd01ee064804480eb017c046407180be023a032c05f0115018e02280ce80b308fc0224053805e3bd413f8ee4808b00d409e803529c20114072807b00a60454b07811301ae0374056818501dd014e0488035028201ec029838d0946012ca88827480a7011402c8086809b00bc089818701b9011601a813d006a042c01a8075027200d4042806501a60504342871327d21b8c25194e103b649d401d807301ca118402694e501320e0c06d9297008a014c05c812f102a03da029c035094653842cc80cb0c7604ea022c03500ca02140cb8073010601140298094808f1354113403580c600d4038804722b2024613c8087816e039203bc11b046204743a540058096001435a8787027d01c600b806380c600ba028c051081500d601a80d680c700d406b80bb00c613842db80e509ae1144077807701aa017415e8321003613b404395df115201c2043c04b0d52050c09f407781de0394b8180ec80c702ec077809d00e6046407284950062018c03b8827115a01c68c380ec80c7039424a8097009602cc0c38063022603a42ce83e5015a45f445482c300e2035203bc0f501ca135c04b8083093e028c08982790516044405682bd025652cc2cf80d50c9e0b0c454835880c705cc07f80b2806b024401a806301c200240754063806a024403b814f01d2018c072407781d2053415e403d824203da01ac0bb006a043c07286e701da0354b8180ee806b00f401787e109da17cc048804b01ba03b4270803501ee039424a804b01de5a9c45488b508fe19d4043403d81220374072849524ea00f403b918701dd01de072904d22fa03c201ec8a9116a00f4076958701a900f693a863501ca04c401e8461089a125402b84ed115222d423e854f00e602bcbb18076812303940488495017502462db80e10012024407480e50062167405d8057026a188408780ed02521b9c06a413581ca14ac0f982fd0306044cb07802e812303949ab88af22fe22a445a80e108c203a404880bb057a13b409a968481cb000c072405180d6014403c826d013d055602d805f020903e61318028818b18ec40a4045808a03e205bc0ef01da5aec06a40b182360ddc062401d803a02da031c01d00c5012600e8048800b02c4002414382860012038c071000905360ca80048293092c00241418992001209fc1df0009024600e8090827b581c002413b803a0f4209cc3eb000904de1cf800482630604002412f803a4aba096c2f9000904aeb138004824f4b24002407580ea0012059c01d016504860ad8004823f0074122411d803a0cba08dc2eb0009046600e8b04822b462c0024113803a4152087c01d20c904360b38004821751b40024109ae3e0012083c1f9000904169588004820756bc0024101a8ca001207fd25f000903f696a800481f7251400240f9803a490a05ec0bd000903de00e86ee81eb00746ca406980d20012033c067000903c600e90ea81df007483040ed803a417a075c01d21c103a600e905c81cb007482b40dd803a416a06bc01d1fc5035600e906281a70ae400240c785820012062c01d088502fe00e82a28177007482c40b5803a095a02fc05f000902be00e825a815b0074820409f817e0012040c0bb000901fe8ab800480d7070400240518a120012025c4ff000900ee0358004805708fc9f79586800712a400e80050056016c01d800301020054025805122ae3bcc03f825b2e8654a4776849717ba19e4b184081803a001426f94650056000c040801f013e096c10192c9003a02d204fc005010201ac001806923a24b9c3a284df28ca13fc05680af24ea027a05ac63b0ddd027e015805b0076027a056c005010201ac001806923a24b9c3a284df28ca13fc015805b007600f4b9081df0bae02b47768ef31dde125c5ee86791dee1b9c0578ef51df21e5c5f040ad803a001426f946500061d1427f972103be175c28e91a5264e46ac05680bf016a16d416080dc816b001400e91a509be) (q (ReplayFast.packedGroup 6 0x423400d80350006004c01684e324ea01f4002810100c65d1c03a964317e22fdc2488bed13b21b2cb2480c32099004600d8035002600b427192750242023c008807d0af2018cba380752c86596406c80070c9a047c02a80e70a9201ba00dc0450192008401d40198032006a010c4e3024203dc27197728007000c016804c8007138c0098121008a49d4026806300065d1c03a800701ee204c080802100c21244b244029810600a2038c08300e1012e02580b480df012c03b4055809602c2019c04b01990036019800c8007000c019805480db024c087406980960422033c08301f901960498ef8800f001c5e8406380061132030c033212d016604980332259014601980030a99013e001809321050136019800320f101260498ff4808f024c856403d8006420201cc00320f900de04990a68063024c847402f800641da015c09320a5009e00190448047024c78540218066412200fc0931b79007602580808037000c0498f2e802b024c6ad401380f6004c271803d2ee618ec04381cf008a138c090801d2151004e001802d1e55003e01980b7017a000c024967106f6009c2cc8141002500260198083000618ec05b80670e021c3c2a68024800f00cc00780070096000c00f80210076138cb2c82991186002401c80ab2c1e01a400a82bd025a020419e81ab00e6008c015909100363fb2015c03301361684015801b212a4124036909680573fc47f0806d1fe5008e019809b20f241fc7f3904520f642042cf84d90d564cec11b827f09e6214c4e288c88043003c064801f8066007c05e804b00be020404180030042367483f80b700e202bc0218fe7035e41140639081297e41f2010c0b70066007c00781d90096017c04080bd010600846d8909500e202bc02180231fe100860498033003e013c00781d90096017c04080bd01060084015804300e236b46de834b1b4a00043738db8805700cc041804b209236440578fe100475d8c9184021803e00dc228800f03b2025c05e805f0106012c32f80c7004248c401181251222246c048882d014605f40378da9015e3fb2011c083009636e40578ff2804300cc0069096803f00cc003800b0096017c04080bd0106000c0078d3f1dde3bac05b8071015e3bd40218ec31dca14ac01080c71ded003e049800707360ca4450883500c5002e271803f1629001e00380f5008a020c00580670159002e01980ef0226002c017828d009a037407a804501ca061403080d68017011402e809e800f001c042800b003e008c03f9275001e00c40238033012600acb7e9098808f024c8568633213d00c604990ab0c664272015c09309c6187c96c891722fe0b8415e80510c764282007c0330126114431d9099215a42ac829859d09e6155411b800f01c5008e049800b000618ec841401f800e005e00b807e801700cc04980070006002c8419099010a42ac04690a68017001c0198003010a1b9c00f800b212a41e484b808b2125002e042800b000641fc83e879f00b2032401d927500ea1134053401f8dce000c3c8801f0066425483c9097008e424a00fc003001641fc840907d25b2244445a9587019241dc050803a8017000c018800b0922126424a90a3214a008ca78801f09c60402005c00b215201fc00ed0a30006138c93a882306ce00ac845400b80620234b3d90a5209a53c493a8018800f021402f81170006001c0058187020a00740308db11b3a36e401b94f080c3010402f81050096020405e8083000601c4248802906ce084c065907f2102048c82240298082017c0328106803b017c2128085000e02740258081017a007405f826704c6010c03c8029012a01840da816501bd025604980330e021c2c3aa87571b7a1f04062406180be012c0408043017a020c2888070803b00cc2128085000e02740d4805f020a01a40058187009604240408003022e002416e8ad5003a033403083bd06ca36c464a40618066017c08280bd0106000c94b930d22822ae45808aff15fa1a341b38dad017203f200ec033009e02740d582bd039a167c03c801d128e0184a788ff0801700cc02f800a800f00cc02f8007001700340829096800f020c001804b022e029404a8db120fe3bd47f880af09c649d4003810d209e428c845800b21510256052805f009602040d580030166138c01f9275015602a404a809f016a05cc15e80d10b3e054c428861b06ce59f2059c05d1d850296070809f1dea000c7758d3f010606140338ee4813f00cc271803f0152069404ac05f0096020405e84e3007e02ac054826702be06d2042c08520e200cc04a8ee90096017c04080bd0006419c8358d991b2e0554839809f092202bc03880db1fca010c29592c52085027e04a8ee903b2000c83382ff20dd0256025805f010202f400190671b32365c271803f20e249d4038810d20861244b249072810b000c833808909c641c493a810d010a41ccb5d906e802300cc008800880bb02dc02e40938fc2024c044805f020a03da049c7e1007b138c01e408f8066002202ec0b30082016a024c0b7012500ce01980490fc203da024c00300ba01142db808309c218d4047919724ea0d240908823020601f4ba3844d00ea0d9c02480f70c9a2fb404a8629178223dc49d94c717e61d543b58581100e169c16b408f80ba022603f8044810f000c83f407f819200ea02ec63509c2) (ReplayFast.packedGroup 4 0x24002800700060002004c70f0001001638080008007004c008802480030014001800100cd001e00680508003001c0008098800f00240008007002a004c006800e80130034000800900150056373800a802718ec00540038066000a003c00300d6001a001c0030002001400380b700ba023c029400d80020172005c0050002002c006801f00510036009802a8017004c01580010086001400080070016031c006804f00da007c0ec8049069a01c2005c001016e001400080070026002c0118015008601c2009c005018e004400580650002004c0208017001b00040068058802f01b413e804f009248c432e8036802700140038001003e01c2005c001001600fc04f928922b2016c079804a8023000405b4003800601a2003c0030039001600080bc8007017c000c01b006a0324000801909c6048400280030002006c01a8013006200ac0a88046800b000402740038002006c01a927501920062000c01b0026000404484e324ea04840018027005e543c01e40038072000600d8035002e004431d801b006a004c0018021092a00140009649209a49d403f40058c760044010801b006a01fc02b80110c76006c01a8013000613642719275000a018cba380752c862fdc0038bed10162fd484f85c109da17dc0d340218036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38949 : (runProg 6 (evenMask 217) (s38949,get4 s38949 0) p38949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3910 := (m.poolC true [19] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h80 h85 h104 h108 h116 h118 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s38949 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z3298 120),Z7232,(R u1 Z3 1)⟩,⟨Z920,Z4376,Z920,Z920⟩,⟨(R u27 Z1559 27),Z5417,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2403,Z6584,Z2403,Z2403⟩⟩,⟨⟨Z175,Z3575,(R (R Z7451 u16 16) u80 80),Z175⟩,⟨Z1109,Z4648,Z1109,Z1109⟩,⟨Z1791,Z5572,Z1791,Z1791⟩,⟨Z2639,Z6797,Z2639,Z2639⟩⟩,⟨⟨Z499,Z3778,Z7754,Z499⟩,⟨Z1307,Z5099,Z1307,Z1307⟩,⟨(R u101 Z1995 101),Z5850,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2930 121),Z6953,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z688,Z4112,Z688,Z688⟩,⟨Z1447,Z5215,Z1447,Z1447⟩,⟨(R u108 Z2263 108),(R Z6218 u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3137 121),(R (R Z7081 u16 16) u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3341,(R Z7289 u116 116),(R u65 Z27 65)⟩,⟨(R u91 Z964 91),Z4444,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1597 91),Z5451,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2438,(R Z6702 u118 118),Z2438,Z2438⟩⟩,⟨⟨(R u8 Z263 8),Z3617,(R (R Z7482 u16 16) u80 80),(R u8 Z263 8)⟩,⟨Z1138,Z4732,Z1138,Z1138⟩,⟨Z1848,Z5616,Z1848,Z1848⟩,⟨(R Z2668 u56 56),Z6842,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R u91 Z546 91),Z3821,(R Z7795 u118 118),(R u91 Z546 91)⟩,⟨Z1355,Z5127,Z1355,Z1355⟩,⟨(R u121 Z2102 121),(R (R Z5970 u16 16) u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2946,Z6990,Z2946,Z2946⟩⟩,⟨⟨(R Z718 u80 80),Z4184,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1503,Z5315,Z1503,Z1503⟩,⟨(R u37 Z2291 37),(R (R Z6316 u16 16) u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3180,Z7119,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3433,(R (R Z7399 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1010,Z4516,Z1010,Z1010⟩,⟨Z1650,Z5474,Z1650,Z1650⟩,⟨(R u57 Z2493 57),Z6730,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R Z352 u69 69),Z3663,Z7530,(R Z352 u69 69)⟩,⟨(R u85 Z1190 85),Z5059,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1891 101),Z5714,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2776 u56 56),Z6901,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u108 Z595 108),Z3863,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1383 91),Z5152,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2155 108),Z6046,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2978 121),Z7025,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z765,Z4248,Z765,Z765⟩,⟨Z1519,Z5346,Z1519,Z1519⟩,⟨Z2341,Z6358,Z2341,Z2341⟩,⟨(R Z3209 u118 118),(R Z7160 u118 118),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3508,(R (R (R Z7431 u16 16) u80 80) u118 118),(R u65 Z116 65)⟩,⟨(R Z1041 u116 116),Z4584,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1712,Z5498,Z1712,Z1712⟩,⟨Z2563,(R Z6760 u116 116),Z2563,Z2563⟩⟩,⟨⟨Z459,Z3743,Z7673,Z459⟩,⟨Z1229,Z5079,Z1229,Z1229⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5774,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u120 Z2841 120),Z6930,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z654,Z3890,Z654,Z654⟩,⟨(R u27 Z1400 27),Z5178,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2205 108),Z6114,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R Z3073 u44 44),(R Z7049 u116 116),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4308,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1539,Z5380,Z1539,Z1539⟩,⟨Z2368,(R Z6482 u118 118),Z2368,Z2368⟩,⟨Z3264,(R (R Z7188 u16 16) u80 80),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z3304 120),Z7242,(R u1 Z9 1)⟩,⟨Z927,Z4392,Z927,Z927⟩,⟨(R u27 Z1566 27),Z5430,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2414,Z6594,Z2414,Z2414⟩⟩,⟨⟨Z187,Z3589,(R (R (R Z7457 u16 16) u80 80) u116 116),Z187⟩,⟨Z1113,Z4668,Z1113,Z1113⟩,⟨Z1812,Z5578,Z1812,Z1812⟩,⟨(R Z2645 u116 116),Z6804,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z506,Z3789,Z7758,Z506⟩,⟨Z1329,Z5105,Z1329,Z1329⟩,⟨(R u101 Z1999 101),Z5855,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2934 121),Z6957,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z694 u16 16),Z4128,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1473 u21 21),Z5233,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u108 Z2267 108),(R (R Z6236 u16 16) u80 80),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3144 121),Z7089,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3376,(R (R Z7297 u16 16) u80 80),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z973 91),Z4464,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1627 u16 16),Z5461,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),Z6714,(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3632,(R (R (R Z7486 u16 16) u80 80) u118 118),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1169 u21 21),Z4915,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5641,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2700,(R Z6852 u116 116),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z555 91),Z3825,(R Z7838 u116 116),(R u91 Z555 91)⟩,⟨(R u27 Z1363 27),Z5132,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2117,Z5986,Z2117,Z2117⟩,⟨(R u57 Z2950 57),(R Z6997 u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z723 u80 80),Z4200,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1507,Z5320,Z1507,Z1507⟩,⟨(R u101 Z2311 101),(R (R Z6332 u16 16) u80 80),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3184,Z7128,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3441,(R (R Z7405 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1016,Z4532,Z1016,Z1016⟩,⟨(R Z1656 u80 80),Z5480,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u121 Z2525 121),Z6734,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u8 Z365 8),Z3670,Z7559,(R u8 Z365 8)⟩,⟨Z1201,Z5066,Z1201,Z1201⟩,⟨(R u101 Z1896 101),Z5735,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2806,Z6907,Z2806,Z2806⟩⟩,⟨⟨(R u108 Z607 108),Z3873,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1388 91),Z5158,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2159 108),Z6058,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2982 121),Z7029,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4260,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1527,Z5357,Z1527,Z1527⟩,⟨Z2348,Z6378,Z2348,Z2348⟩,⟨Z3220,Z7165,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3538,(R (R Z7435 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u85 Z1073 85),Z4592,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1735,Z5507,Z1735,Z1735⟩,⟨(R (R Z2588 u116 116) u118 118),(R (R Z6779 u16 16) u80 80),(R (R Z2588 u116 116) u118 118),(R (R Z2588 u116 116) u118 118)⟩⟩,⟨⟨Z478,Z3749,Z7680,Z478⟩,⟨(R u120 Z1236 120),Z5085,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u101 Z1940 101),Z5780,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2894 120),(R (R Z6935 u16 16) u80 80),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R Z665 u69 69),Z4060,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1404 27),Z5184,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2251 108),Z6145,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R Z3077 u44 44),Z7056,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z896,Z4324,Z896,Z896⟩,⟨Z1543,Z5388,Z1543,Z1543⟩,⟨Z2377,Z6498,Z2377,Z2377⟩,⟨Z3270,(R (R Z7193 u16 16) u80 80),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3309,(R Z7254 u118 118),(R u1 Z15 1)⟩,⟨Z932,Z4412,Z932,Z932⟩,⟨(R u91 Z1580 91),Z5437,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2427,Z6672,Z2427,Z2427⟩⟩,⟨⟨Z191,Z3595,(R (R Z7474 u16 16) u80 80),Z191⟩,⟨(R u85 Z1123 85),Z4688,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1818,Z5596,Z1818,Z1818⟩,⟨Z2651,Z6823,Z2651,Z2651⟩⟩,⟨⟨Z510,Z3810,(R Z7765 u116 116),Z510⟩,⟨Z1345,Z5109,Z1345,Z1345⟩,⟨(R u120 (R u104 Z2049 104) 120),Z5862,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u121 Z2938 121),Z6973,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z704,Z4144,Z704,Z704⟩,⟨Z1483,Z5256,Z1483,Z1483⟩,⟨(R u108 Z2271 108),(R (R Z6296 u16 16) u80 80),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3158,Z7108,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3384,(R (R (R Z7303 u16 16) u80 80) u116 116),(R u1 Z39 1)⟩,⟨Z985,Z4480,Z985,Z985⟩,⟨(R Z1631 u16 16),Z5465,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u108 Z2467 108),Z6720,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z300,Z3639,Z7502,Z300⟩,⟨(R u85 Z1177 85),Z4980,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1875 37),Z5666,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6871 u118 118),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z565,Z3837,(R Z7845 u116 116),Z565⟩,⟨(R u27 Z1372 27),Z5137,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2141 u44 44),(R Z6016 u116 116),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2954 57),Z7003,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z738,Z4216,Z738,Z738⟩,⟨Z1511,Z5325,Z1511,Z1511⟩,⟨(R u101 Z2320 101),(R (R (R Z6340 u16 16) u80 80) u118 118),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3196,Z7135,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3447,(R (R Z7409 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1027,Z4552,Z1027,Z1027⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5487,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2544,Z6739,Z2544,Z2544⟩⟩,⟨⟨Z406,Z3713,(R Z7640 u118 118),Z406⟩,⟨Z1206,Z5071,Z1206,Z1206⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5750,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R Z2829 u56 56),(R (R Z6917 u16 16) u80 80),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z621,Z3878,Z621,Z621⟩,⟨(R u91 Z1392 91),Z5164,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2181,(R Z6088 u116 116),Z2181,Z2181⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7035 u118 118),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z775 u80 80),Z4276,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1531,Z5367,Z1531,Z1531⟩,⟨Z2353,Z6450,Z2353,Z2353⟩,⟨Z3236,Z7172,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z139,Z3563,(R (R (R Z7441 u16 16) u80 80) u118 118),Z139⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4612,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1761,Z5529,Z1761,Z1761⟩,⟨(R Z2592 u118 118),(R (R Z6784 u16 16) u80 80),(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨Z485,Z3756,(R Z7693 u116 116),Z485⟩,⟨(R u120 Z1245 120),Z5089,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u37 Z1971 37),Z5787,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2915 57),(R (R Z6941 u16 16) u80 80),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4076,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1424 91),Z5192,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2255 108),(R Z6158 u118 118),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R Z3100 u116 116),(R (R Z7071 u16 16) u80 80),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z905,Z4340,Z905,Z905⟩,⟨Z1548,Z5403,Z1548,Z1548⟩,⟨Z2381,Z6536,Z2381,Z2381⟩,⟨Z3277,(R (R (R Z7199 u16 16) u80 80) u118 118),Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3326,(R Z7279 u116 116),(R u65 Z22 65)⟩,⟨Z936,Z4428,Z936,Z936⟩,⟨(R u91 Z1590 91),Z5443,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2432,Z6684,Z2432,Z2432⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3613,(R (R Z7478 u16 16) u80 80),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1129 85),Z4704,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1834,Z5602,Z1834,Z1834⟩,⟨Z2661,Z6827,Z2661,Z2661⟩⟩,⟨⟨(R u27 Z522 27),Z3816,Z7789,(R u27 Z522 27)⟩,⟨Z1351,Z5114,Z1351,Z1351⟩,⟨(R u57 Z2067 57),Z5958,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2942 121),Z6982,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z714,Z4160,Z714,Z714⟩,⟨Z1496,Z5301,Z1496,Z1496⟩,⟨(R u108 Z2275 108),(R (R Z6308 u16 16) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3173,(R Z7114 u116 116),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3412,Z7343,(R u1 Z43 1)⟩,⟨Z1002,Z4496,Z1002,Z1002⟩,⟨Z1641,Z5470,Z1641,Z1641⟩,⟨(R u104 Z2475 104),Z6726,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3645,Z7516,(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1186 85),Z5020,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1885 37),Z5695,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2762,(R Z6879 u116 116),Z2762,Z2762⟩⟩,⟨⟨(R Z589 u44 44),Z3859,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1379 91),Z5148,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2147 108),Z6030,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2974 121),Z7008,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z749 u16 16),Z4232,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1515,Z5334,Z1515,Z1515⟩,⟨Z2332,(R (R Z6344 u16 16) u80 80),Z2332,Z2332⟩,⟨(R Z3205 u118 118),(R Z7142 u118 118),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3489,(R (R Z7425 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R Z1037 u116 116),Z4564,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5493,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2553,Z6750,Z2553,Z2553⟩⟩,⟨⟨(R u65 Z441 65),Z3719,(R Z7649 u118 118),(R u65 Z441 65)⟩,⟨(R u8 Z1213 8),Z5075,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u37 Z1913 37),Z5767,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u120 Z2836 120),Z6923,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z644,Z3882,Z644,Z644⟩,⟨(R u27 Z1396 27),Z5173,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2197 108),Z6098,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7039,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4289,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1535,Z5372,Z1535,Z1535⟩,⟨Z2362,Z6470,Z2362,Z2362⟩,⟨Z3259,Z7178,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3569,(R (R Z7447 u16 16) u80 80),(R u8 Z159 8)⟩,⟨Z1095,Z4628,Z1095,Z1095⟩,⟨Z1773,Z5550,Z1773,Z1773⟩,⟨Z2600,(R (R (R Z6790 u16 16) u80 80) u118 118),Z2600,Z2600⟩⟩,⟨⟨Z492,Z3761,Z7721,Z492⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5093,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5829,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u57 Z2924 57),(R (R Z6945 u16 16) u80 80),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z678,Z4092,Z678,Z678⟩,⟨(R u91 Z1428 91),Z5206,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2259 108),(R (R Z6176 u16 16) u80 80),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3112 57),(R (R Z7077 u16 16) u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z913,Z4360,Z913,Z913⟩,⟨Z1552,Z5409,Z1552,Z1552⟩,⟨Z2389,(R Z6558 u118 118),Z2389,Z2389⟩,⟨Z3291,Z7205,Z3291,Z3291⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u120 Z3299 120),(R Z7235 u118 118),(R u1 Z4 1)⟩,⟨Z922,Z4380,Z922,Z922⟩,⟨(R u27 Z1560 27),Z5425,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2404,(R Z6586 u116 116),Z2404,Z2404⟩⟩,⟨⟨Z176,Z3577,(R (R Z7452 u16 16) u80 80),Z176⟩,⟨Z1110,Z4652,Z1110,Z1110⟩,⟨Z1800,Z5574,Z1800,Z1800⟩,⟨(R Z2641 u116 116),Z6800,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z501,Z3780,(R Z7755 u116 116),Z501⟩,⟨Z1319,Z5100,Z1319,Z1319⟩,⟨(R u101 Z1996 101),Z5851,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2931 121),Z6954,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z689,Z4116,Z689,Z689⟩,⟨(R Z1468 u21 21),Z5219,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R u108 Z2264 108),(R Z6222 u118 118),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3138 121),Z7083,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3351,(R (R Z7293 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u91 Z967 91),Z4448,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1598 91),Z5452,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R Z6704 u118 118),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩⟩,⟨⟨Z272,Z3618,(R (R (R (R Z7483 u16 16) u80 80) u116 116) u118 118),Z272⟩,⟨(R Z1147 u118 118),Z4905,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5632,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R Z2670 u56 56),Z6843,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3822,Z7835,(R u91 Z548 91)⟩,⟨Z1356,Z5128,Z1356,Z1356⟩,⟨(R u121 Z2106 121),(R (R Z5971 u16 16) u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2947 57),Z6992,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z719 u80 80),Z4188,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1504,Z5317,Z1504,Z1504⟩,⟨(R u101 Z2304 101),(R (R Z6326 u16 16) u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3181,Z7122,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3434,(R (R Z7400 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1011,Z4520,Z1011,Z1011⟩,⟨(R Z1653 u80 80),Z5475,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2516 121),Z6731,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u8 Z354 8),Z3665,Z7533,(R u8 Z354 8)⟩,⟨Z1193,Z5063,Z1193,Z1193⟩,⟨(R u101 Z1892 101),Z5715,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2777 u56 56),(R (R Z6902 u16 16) u80 80),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u108 Z600 108),Z3864,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1384 91),Z5154,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2156 108),Z6048,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2979 121),Z7026,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z766,Z4252,Z766,Z766⟩,⟨Z1520,Z5347,Z1520,Z1520⟩,⟨Z2342,Z6362,Z2342,Z2342⟩,⟨(R Z3210 u118 118),Z7161,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3510,(R (R Z7432 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u85 Z1069 85),Z4585,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1726,Z5500,Z1726,Z1726⟩,⟨Z2565,Z6762,Z2565,Z2565⟩⟩,⟨⟨Z471,Z3745,(R Z7674 u116 116),Z471⟩,⟨(R u120 Z1231 120),Z5081,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5776,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2845,Z6931,Z2845,Z2845⟩⟩,⟨⟨Z656,Z3910,Z656,Z656⟩,⟨(R u27 Z1401 27),Z5180,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2214,Z6126,Z2214,Z2214⟩,⟨Z3074,(R Z7050 u118 118),Z3074,Z3074⟩⟩,⟨⟨Z883,Z4312,Z883,Z883⟩,⟨Z1540,Z5381,Z1540,Z1540⟩,⟨Z2371,Z6486,Z2371,Z2371⟩,⟨Z3265,(R (R Z7190 u16 16) u80 80),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z3305 120),Z7248,(R u1 Z10 1)⟩,⟨Z929,Z4396,Z929,Z929⟩,⟨(R u27 Z1570 27),Z5431,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2415,Z6598,Z2415,Z2415⟩⟩,⟨⟨(R Z188 u72 72),Z3591,(R (R (R Z7458 u16 16) u80 80) u118 118),(R Z188 u72 72)⟩,⟨Z1114,Z4672,Z1114,Z1114⟩,⟨Z1813,Z5579,Z1813,Z1813⟩,⟨Z2646,Z6805,Z2646,Z2646⟩⟩,⟨⟨Z507,Z3793,(R Z7759 u116 116),Z507⟩,⟨Z1330,Z5106,Z1330,Z1330⟩,⟨(R u101 Z2000 101),Z5856,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2935 121),Z6958,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z695 u16 16),Z4132,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u85 Z1475 85),Z5236,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u108 Z2268 108),Z6248,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3149 121),(R Z7091 u116 116),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3378,(R (R Z7298 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u91 Z977 91),Z4468,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1628,Z5462,Z1628,Z1628⟩,⟨(R u108 Z2462 108),Z6715,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3633,(R (R (R Z7487 u16 16) u80 80) u118 118),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1170 u21 21),Z4916,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u104 Z1857 104),Z5642,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u37 Z2703 37),Z6855,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z557 91),Z3830,(R Z7839 u116 116),(R u91 Z557 91)⟩,⟨(R u27 Z1364 27),Z5133,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2135,Z5990,Z2135,Z2135⟩,⟨(R u57 Z2951 57),(R Z6998 u118 118),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z724,Z4204,Z724,Z724⟩,⟨Z1508,Z5321,Z1508,Z1508⟩,⟨(R u101 Z2313 101),(R (R (R Z6334 u16 16) u80 80) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3187,Z7131,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3443,(R (R Z7406 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1018,Z4536,Z1018,Z1018⟩,⟨(R Z1657 u80 80),Z5481,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2529 121),Z6736,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3707,(R Z7563 u116 116),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1202,Z5067,Z1202,Z1202⟩,⟨(R u101 Z1898 101),Z5736,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2823,Z6908,Z2823,Z2823⟩⟩,⟨⟨(R u108 Z611 108),Z3874,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1389 91),Z5159,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2160,Z6062,Z2160,Z2160⟩,⟨Z2998,(R (R Z7031 u116 116) u118 118),Z2998,Z2998⟩⟩,⟨⟨(R Z772 u80 80),Z4264,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1528,Z5360,Z1528,Z1528⟩,⟨Z2350,(R Z6390 u118 118),Z2350,Z2350⟩,⟨Z3232,Z7166,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3539,(R (R Z7438 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u85 Z1077 85),Z4596,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1737,Z5508,Z1737,Z1737⟩,⟨(R (R Z2589 u116 116) u118 118),(R (R Z6781 u16 16) u80 80),(R (R Z2589 u116 116) u118 118),(R (R Z2589 u116 116) u118 118)⟩⟩,⟨⟨Z481,Z3750,(R (R Z7682 u116 116) u118 118),Z481⟩,⟨Z1238,Z5086,Z1238,Z1238⟩,⟨Z1958,Z5781,Z1958,Z1958⟩,⟨(R u120 (R u104 Z2895 104) 120),(R (R Z6936 u16 16) u80 80),(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R Z666 u69 69),Z4064,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1421 91),Z5185,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2252 108),Z6147,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u108 Z3090 108),(R Z7064 u116 116),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z898,Z4328,Z898,Z898⟩,⟨Z1544,Z5391,Z1544,Z1544⟩,⟨Z2378,Z6512,Z2378,Z2378⟩,⟨Z3271,(R (R Z7196 u16 16) u80 80),Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u120 Z3310 120),Z7255,(R u1 Z18 1)⟩,⟨Z933,Z4416,Z933,Z933⟩,⟨(R u91 Z1584 91),Z5440,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2429,(R Z6674 u116 116),Z2429,Z2429⟩⟩,⟨⟨(R Z192 u72 72),Z3596,(R (R (R Z7475 u16 16) u80 80) u116 116),(R Z192 u72 72)⟩,⟨(R u85 Z1124 85),Z4691,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1821,Z5599,Z1821,Z1821⟩,⟨Z2655,Z6824,Z2655,Z2655⟩⟩,⟨⟨Z511,Z3811,(R Z7767 u118 118),Z511⟩,⟨Z1347,Z5110,Z1347,Z1347⟩,⟨(R u120 (R u104 Z2051 104) 120),Z5868,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u121 Z2939 121),Z6976,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z705,Z4148,Z705,Z705⟩,⟨(R u85 Z1487 85),Z5266,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u108 Z2272 108),(R (R Z6302 u16 16) u80 80),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3160,Z7109,Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3388,(R (R (R Z7304 u16 16) u80 80) u118 118),(R u1 Z40 1)⟩,⟨Z989,Z4484,Z989,Z989⟩,⟨(R Z1632 u16 16),Z5466,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u104 Z2469 104),Z6721,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R u8 Z308 8),Z3641,Z7506,(R u8 Z308 8)⟩,⟨(R u85 Z1178 85),Z4988,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1876 37),Z5671,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6872,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z586 u16 16),Z3841,(R (R Z7850 u116 116) u118 118),(R Z586 u16 16)⟩,⟨(R u27 Z1374 27),Z5139,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2143 u44 44),(R Z6018 u118 118),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z2955 57),Z7004,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z739,Z4220,Z739,Z739⟩,⟨Z1512,Z5326,Z1512,Z1512⟩,⟨(R u101 Z2322 101),(R (R Z6341 u16 16) u80 80),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3197,Z7139,Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z88,Z3449,(R (R Z7410 u16 16) u80 80),Z88⟩,⟨Z1029,Z4556,Z1029,Z1029⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5488,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2545,Z6743,Z2545,Z2545⟩⟩,⟨⟨(R u1 Z411 1),Z3715,Z7643,(R u1 Z411 1)⟩,⟨(R u8 Z1207 8),Z5072,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u37 Z1910 37),Z5755,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R Z2830 u56 56),Z6918,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z640,Z3879,Z640,Z640⟩,⟨(R u91 Z1393 91),Z5165,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2193 u44 44),(R Z6090 u118 118),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7036,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z776,Z4280,Z776,Z776⟩,⟨Z1532,Z5368,Z1532,Z1532⟩,⟨Z2354,Z6454,Z2354,Z2354⟩,⟨Z3240,(R (R Z7173 u16 16) u80 80),Z3240,Z3240⟩⟩⟩,⟨⟨⟨Z141,Z3564,(R (R Z7442 u16 16) u80 80),Z141⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4616,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1762,Z5536,Z1762,Z1762⟩,⟨(R (R Z2593 u116 116) u118 118),(R (R Z6787 u16 16) u80 80),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩⟩,⟨⟨Z486,Z3758,Z7696,Z486⟩,⟨(R Z1248 u72 72),Z5090,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z1972 37),Z5788,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2916 57),(R (R (R Z6942 u16 16) u80 80) u116 116),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z671,Z4080,Z671,Z671⟩,⟨(R u91 Z1425 91),Z5193,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2256 108),Z6162,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3105,(R (R Z7072 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z906,Z4344,Z906,Z906⟩,⟨Z1549,Z5405,Z1549,Z1549⟩,⟨Z2382,Z6552,Z2382,Z2382⟩,⟨Z3280,(R (R Z7200 u16 16) u80 80),Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,(R Z7280 u118 118),(R u65 Z23 65)⟩,⟨(R u27 Z941 27),Z4432,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1591 91),Z5444,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2433,(R (R Z6690 u116 116) u118 118),Z2433,Z2433⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3614,(R (R (R Z7479 u16 16) u80 80) u116 116),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1132,Z4708,Z1132,Z1132⟩,⟨(R (R Z1840 u40 40) u44 44),Z5606,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2662,Z6829,Z2662,Z2662⟩⟩,⟨⟨(R u27 Z531 27),Z3817,(R (R Z7791 u116 116) u118 118),(R u27 Z531 27)⟩,⟨Z1352,Z5115,Z1352,Z1352⟩,⟨(R u121 Z2093 121),Z5962,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2943 121),Z6983,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z715,Z4164,Z715,Z715⟩,⟨Z1500,Z5302,Z1500,Z1500⟩,⟨Z2276,(R (R Z6310 u16 16) u80 80),Z2276,Z2276⟩,⟨Z3174,(R Z7115 u118 118),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3415,Z7347,(R u1 Z44 1)⟩,⟨Z1004,Z4504,Z1004,Z1004⟩,⟨Z1643,Z5471,Z1643,Z1643⟩,⟨(R u108 (R u104 Z2478 104) 108),(R Z6727 u116 116),(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3649,(R Z7519 u118 118),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1187 85),Z5045,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1888 37),Z5696,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2771,(R Z6880 u116 116),Z2771,Z2771⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3860,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1380 91),Z5149,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2148,Z6040,Z2148,Z2148⟩,⟨(R u121 Z2975 121),Z7022,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z761,Z4236,Z761,Z761⟩,⟨Z1516,Z5335,Z1516,Z1516⟩,⟨Z2335,(R (R Z6346 u16 16) u80 80),Z2335,Z2335⟩,⟨(R Z3206 u118 118),Z7144,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3491,(R (R Z7428 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R Z1038 u116 116),Z4568,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5494,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2554,Z6752,Z2554,Z2554⟩⟩,⟨⟨(R u65 Z443 65),Z3722,Z7650,(R u65 Z443 65)⟩,⟨(R u8 Z1215 8),Z5076,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z1914 37),Z5771,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u120 Z2837 120),Z6926,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z645,Z3883,Z645,Z645⟩,⟨(R u27 Z1397 27),Z5175,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2198 108),Z6100,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7041,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4292,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1536,Z5376,Z1536,Z1536⟩,⟨Z2365,Z6472,Z2365,Z2365⟩,⟨Z3260,Z7179,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3570,(R (R Z7448 u16 16) u80 80),(R u8 Z160 8)⟩,⟨Z1106,Z4632,Z1106,Z1106⟩,⟨Z1786,Z5552,Z1786,Z1786⟩,⟨Z2616,(R (R Z6791 u16 16) u80 80),Z2616,Z2616⟩⟩,⟨⟨Z495,Z3762,Z7735,Z495⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5095,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5840,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u57 Z2925 57),Z6947,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z679,Z4096,Z679,Z679⟩,⟨(R u91 Z1429 91),Z5212,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2260 108),Z6178,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3118 57),(R (R (R Z7078 u16 16) u80 80) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z914,Z4364,Z914,Z914⟩,⟨Z1553,Z5410,Z1553,Z1553⟩,⟨Z2392,Z6562,Z2392,Z2392⟩,⟨(R u120 Z3292 120),Z7209,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3300,Z7236,(R u1 Z5 1)⟩,⟨Z924,Z4384,Z924,Z924⟩,⟨(R u27 Z1564 27),Z5428,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2406,(R Z6588 u116 116),Z2406,Z2406⟩⟩,⟨⟨Z181,Z3578,(R (R Z7455 u16 16) u80 80),Z181⟩,⟨Z1111,Z4656,Z1111,Z1111⟩,⟨Z1801,Z5575,Z1801,Z1801⟩,⟨(R Z2642 u116 116),Z6801,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z504,Z3784,(R Z7756 u118 118),Z504⟩,⟨Z1321,Z5101,Z1321,Z1321⟩,⟨(R u101 Z1997 101),Z5852,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2932 121),(R Z6955 u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z690,Z4120,Z690,Z690⟩,⟨(R Z1469 u21 21),Z5220,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u108 Z2265 108),Z6226,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3142 121),Z7085,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3372,(R (R Z7295 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u91 Z970 91),Z4452,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1606,Z5453,Z1606,Z1606⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z6706 u118 118),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩⟩,⟨⟨Z290,Z3619,(R (R (R Z7484 u16 16) u80 80) u116 116),Z290⟩,⟨Z1148,Z4910,Z1148,Z1148⟩,⟨(R u104 Z1851 104),Z5636,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2672 u56 56),(R Z6844 u116 116),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3823,Z7836,(R u91 Z550 91)⟩,⟨Z1357,Z5129,Z1357,Z1357⟩,⟨(R u121 Z2109 121),(R (R Z5972 u16 16) u80 80),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2948 57),Z6995,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z720 u80 80),Z4192,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1505,Z5318,Z1505,Z1505⟩,⟨(R u101 Z2307 101),(R (R Z6328 u16 16) u80 80),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3182,(R Z7124 u116 116),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3437,(R (R Z7401 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1013,Z4524,Z1013,Z1013⟩,⟨Z1654,Z5478,Z1654,Z1654⟩,⟨(R u121 Z2519 121),Z6732,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u8 Z356 8),Z3666,(R Z7554 u118 118),(R u8 Z356 8)⟩,⟨Z1194,Z5064,Z1194,Z1194⟩,⟨(R u101 Z1894 101),Z5716,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2778,Z6903,Z2778,Z2778⟩⟩,⟨⟨Z605,Z3866,Z605,Z605⟩,⟨(R u91 Z1385 91),Z5155,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2157 108),Z6054,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2980 121),(R Z7027 u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z768,Z4255,Z768,Z768⟩,⟨Z1524,Z5350,Z1524,Z1524⟩,⟨Z2345,Z6364,Z2345,Z2345⟩,⟨Z3211,(R Z7163 u116 116),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3512,(R (R Z7433 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u85 Z1070 85),Z4587,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1733,Z5501,Z1733,Z1733⟩,⟨Z2577,(R (R Z6764 u16 16) u80 80),Z2577,Z2577⟩⟩,⟨⟨Z472,Z3746,(R Z7675 u118 118),Z472⟩,⟨Z1232,Z5082,Z1232,Z1232⟩,⟨(R u101 Z1936 101),Z5777,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2858,(R (R Z6932 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨Z657,Z4052,Z657,Z657⟩,⟨(R u27 Z1402 27),Z5181,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2222,Z6130,Z2222,Z2222⟩,⟨(R Z3075 u44 44),Z7052,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z888,Z4316,Z888,Z888⟩,⟨Z1541,Z5383,Z1541,Z1541⟩,⟨Z2374,Z6493,Z2374,Z2374⟩,⟨Z3267,(R (R Z7191 u16 16) u80 80),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z3307 120),Z7251,(R u1 Z11 1)⟩,⟨Z930,Z4400,Z930,Z930⟩,⟨(R u27 Z1571 27),Z5432,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2418,(R Z6658 u116 116),Z2418,Z2418⟩⟩,⟨⟨(R Z189 u72 72),Z3593,(R (R Z7459 u16 16) u80 80),(R Z189 u72 72)⟩,⟨Z1115,Z4676,Z1115,Z1115⟩,⟨Z1814,Z5587,Z1814,Z1814⟩,⟨Z2649,Z6819,Z2649,Z2649⟩⟩,⟨⟨Z508,Z3794,Z7761,Z508⟩,⟨Z1331,Z5107,Z1331,Z1331⟩,⟨(R u120 (R u104 Z2043 104) 120),Z5860,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u121 Z2936 121),Z6971,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z702,Z4136,Z702,Z702⟩,⟨(R u85 Z1481 85),Z5240,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u108 Z2269 108),Z6254,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3150 121),(R Z7092 u118 118),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3380,(R (R Z7301 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u91 Z980 91),Z4472,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1629 u16 16),Z5463,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u104 Z2463 104),(R (R Z6716 u16 16) u80 80),(R u104 Z2463 104),(R u104 Z2463 104)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3635,(R (R Z7488 u16 16) u80 80),(R (R Z297 u69 69) u72 72)⟩,⟨(R u85 Z1175 85),Z4919,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z1859 108),Z5656,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u101 Z2738 101),Z6869,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3833,Z7842,(R u91 Z558 91)⟩,⟨(R u27 Z1365 27),Z5135,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2138 u44 44),Z5994,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2952 57),Z6999,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z735,Z4208,Z735,Z735⟩,⟨Z1509,Z5322,Z1509,Z1509⟩,⟨(R u101 Z2316 101),(R (R (R Z6336 u16 16) u80 80) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3188,(R Z7133 u116 116),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3445,(R (R (R Z7407 u16 16) u80 80) u116 116),(R u65 Z69 65)⟩,⟨Z1021,Z4544,Z1021,Z1021⟩,⟨(R Z1658 u80 80),Z5485,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2537,Z6737,Z2537,Z2537⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3708,(R Z7565 u118 118),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1203,Z5068,Z1203,Z1203⟩,⟨(R u101 Z1899 101),Z5737,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2824,Z6911,Z2824,Z2824⟩⟩,⟨⟨(R Z612 u80 80),Z3875,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1390 91),Z5162,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2168,Z6066,Z2168,Z2168⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7032 u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z773 u80 80),Z4268,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1529,Z5361,Z1529,Z1529⟩,⟨Z2351,Z6394,Z2351,Z2351⟩,⟨Z3233,(R (R Z7167 u116 116) u118 118),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3540,(R (R Z7439 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u85 Z1083 85),Z4600,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1759,Z5516,Z1759,Z1759⟩,⟨(R (R Z2590 u116 116) u118 118),(R (R Z6782 u16 16) u80 80),(R (R Z2590 u116 116) u118 118),(R (R Z2590 u116 116) u118 118)⟩⟩,⟨⟨Z482,Z3752,(R Z7683 u116 116),Z482⟩,⟨(R u120 Z1240 120),Z5087,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u37 Z1969 37),Z5782,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 (R u104 Z2905 104) 120),(R (R Z6937 u16 16) u80 80),(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩⟩,⟨⟨(R Z668 u69 69),Z4068,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1422 91),Z5190,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2253 108),Z6150,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u108 Z3094 108),(R (R Z7068 u16 16) u80 80),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z901,Z4332,Z901,Z901⟩,⟨Z1545,Z5397,Z1545,Z1545⟩,⟨Z2379,(R Z6518 u116 116),Z2379,Z2379⟩,⟨Z3274,(R (R Z7197 u16 16) u80 80),Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3313,Z7259,(R u65 Z19 65)⟩,⟨Z934,Z4420,Z934,Z934⟩,⟨(R u91 Z1585 91),Z5441,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2430,(R Z6676 u116 116),Z2430,Z2430⟩⟩,⟨⟨(R Z193 u72 72),Z3602,(R (R (R Z7476 u16 16) u80 80) u118 118),(R Z193 u72 72)⟩,⟨(R u85 Z1126 85),Z4692,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1822,Z5600,Z1822,Z1822⟩,⟨Z2656,(R Z6825 u116 116),Z2656,Z2656⟩⟩,⟨⟨Z512,Z3813,Z7768,Z512⟩,⟨Z1349,Z5112,Z1349,Z1349⟩,⟨(R u120 (R u104 Z2054 104) 120),Z5954,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u121 Z2940 121),(R Z6978 u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z706,Z4152,Z706,Z706⟩,⟨(R u85 Z1488 85),Z5275,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u108 Z2273 108),(R (R Z6304 u16 16) u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3166,Z7112,Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3395,(R (R Z7305 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z999,Z4488,Z999,Z999⟩,⟨Z1634,Z5467,Z1634,Z1634⟩,⟨(R u108 (R u104 Z2472 104) 108),Z6722,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩⟩,⟨⟨Z326,Z3642,(R Z7509 u118 118),Z326⟩,⟨Z1180,Z5003,Z1180,Z1180⟩,⟨(R u37 Z1882 37),Z5691,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6876,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3854,(R Z7851 u116 116),(R (R Z587 u16 16) u44 44)⟩,⟨(R u27 Z1377 27),Z5142,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2144 108),Z6022,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2956 57),(R Z7005 u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z745 u16 16),Z4224,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1513,Z5327,Z1513,Z1513⟩,⟨Z2325,(R (R Z6342 u16 16) u80 80),Z2325,Z2325⟩,⟨Z3200,Z7140,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3456,(R (R Z7423 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1032,Z4560,Z1032,Z1032⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5491,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2547,(R Z6744 u116 116),Z2547,Z2547⟩⟩,⟨⟨(R u65 Z434 65),Z3716,Z7646,(R u65 Z434 65)⟩,⟨(R u8 Z1209 8),Z5073,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 Z1911 37),Z5759,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u120 Z2833 120),Z6921,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z642,Z3880,Z642,Z642⟩,⟨Z1394,Z5171,Z1394,Z1394⟩,⟨(R Z2194 u44 44),Z6094,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7037,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z830,Z4284,Z830,Z830⟩,⟨Z1533,Z5370,Z1533,Z1533⟩,⟨Z2355,Z6456,Z2355,Z2355⟩,⟨Z3251,Z7176,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u8 Z153 8),Z3566,(R (R Z7443 u16 16) u80 80),(R u8 Z153 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4620,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1763,Z5537,Z1763,Z1763⟩,⟨Z2594,(R (R Z6788 u16 16) u80 80),Z2594,Z2594⟩⟩,⟨⟨Z488,Z3759,Z7699,Z488⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5091,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1973 37),Z5796,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2917 57),(R (R (R Z6943 u16 16) u80 80) u118 118),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z676,Z4084,Z676,Z676⟩,⟨(R u91 Z1426 91),Z5202,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2257 108),Z6166,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3106 57),(R (R Z7073 u16 16) u80 80),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z909,Z4348,Z909,Z909⟩,⟨Z1550,Z5406,Z1550,Z1550⟩,⟨Z2386,(R Z6554 u116 116),Z2386,Z2386⟩,⟨Z3283,(R (R Z7201 u16 16) u80 80),Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,Z7285,(R u65 Z25 65)⟩,⟨(R u27 Z945 27),Z4436,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1592 91),Z5445,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2434,(R Z6694 u116 116),Z2434,Z2434⟩⟩,⟨⟨Z247,Z3615,(R (R (R Z7480 u16 16) u80 80) u118 118),Z247⟩,⟨Z1133,Z4724,Z1133,Z1133⟩,⟨(R u104 Z1845 104),Z5607,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2663,Z6833,Z2663,Z2663⟩⟩,⟨⟨(R u91 Z541 91),Z3818,(R Z7792 u116 116),(R u91 Z541 91)⟩,⟨Z1353,Z5116,Z1353,Z1353⟩,⟨(R u121 Z2096 121),Z5964,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2944 121),Z6986,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z716,Z4168,Z716,Z716⟩,⟨Z1501,Z5313,Z1501,Z1501⟩,⟨(R u37 Z2278 37),(R (R Z6312 u16 16) u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3175,Z7116,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3417,(R Z7366 u116 116),(R u1 Z45 1)⟩,⟨Z1005,Z4508,Z1005,Z1005⟩,⟨Z1645,Z5472,Z1645,Z1645⟩,⟨Z2488,(R Z6728 u118 118),Z2488,Z2488⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3653,Z7525,(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1188 85),Z5057,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1889 101),Z5700,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2774 u56 56),Z6885,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3861,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1381 91),Z5150,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2150,(R (R Z6042 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u121 Z2976 121),(R Z7023 u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z763,Z4244,Z763,Z763⟩,⟨Z1517,Z5340,Z1517,Z1517⟩,⟨Z2336,(R (R Z6348 u16 16) u80 80),Z2336,Z2336⟩,⟨Z3207,Z7158,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3495,(R (R Z7429 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R Z1039 u116 116),Z4572,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5496,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2557,Z6754,Z2557,Z2557⟩⟩,⟨⟨(R u65 Z450 65),Z3724,Z7654,(R u65 Z450 65)⟩,⟨(R u8 Z1218 8),Z5077,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z1915 37),Z5772,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u120 Z2839 120),Z6927,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z647,Z3885,Z647,Z647⟩,⟨(R u27 Z1398 27),Z5176,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2201 108),(R (R Z6110 u16 16) u80 80),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3052,Z7044,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z866 65),Z4296,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1537,Z5377,Z1537,Z1537⟩,⟨Z2366,(R Z6478 u116 116),Z2366,Z2366⟩,⟨Z3262,Z7182,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z161,Z3572,(R (R (R Z7449 u16 16) u80 80) u116 116),Z161⟩,⟨Z1107,Z4640,Z1107,Z1107⟩,⟨Z1787,Z5557,Z1787,Z1787⟩,⟨Z2619,(R (R Z6792 u16 16) u80 80),Z2619,Z2619⟩⟩,⟨⟨Z497,Z3763,(R Z7737 u116 116),Z497⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5096,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5841,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u57 Z2926 57),Z6948,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z680,Z4100,Z680,Z680⟩,⟨(R u91 Z1430 91),Z5213,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2261 108),Z6194,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3132 121),(R (R (R Z7079 u16 16) u80 80) u118 118),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z916,Z4368,Z916,Z916⟩,⟨(R u27 Z1554 27),Z5411,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2394,Z6564,Z2394,Z2394⟩,⟨Z3293,Z7228,Z3293,Z3293⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z3301 120),Z7238,(R u1 Z6 1)⟩,⟨Z925,Z4388,Z925,Z925⟩,⟨(R u27 Z1565 27),Z5429,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2412,(R Z6590 u118 118),Z2412,Z2412⟩⟩,⟨⟨Z182,Z3579,(R (R Z7456 u16 16) u80 80),Z182⟩,⟨Z1112,Z4664,Z1112,Z1112⟩,⟨Z1811,Z5576,Z1811,Z1811⟩,⟨(R Z2644 u116 116),(R Z6803 u118 118),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z505,Z3786,Z7757,Z505⟩,⟨Z1324,Z5103,Z1324,Z1324⟩,⟨(R u101 Z1998 101),Z5854,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2933 121),(R Z6956 u118 118),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z691,Z4124,Z691,Z691⟩,⟨Z1470,Z5221,Z1470,Z1470⟩,⟨(R u108 Z2266 108),(R (R Z6234 u16 16) u80 80),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3143 121),Z7086,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3375,(R (R Z7296 u16 16) u80 80),(R u65 Z33 65)⟩,⟨(R u91 Z971 91),Z4460,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1621,Z5458,Z1621,Z1621⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),Z6710,(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3620,(R (R (R Z7485 u16 16) u80 80) u116 116),(R (R Z294 u69 69) u72 72)⟩,⟨Z1158,Z4911,Z1158,Z1158⟩,⟨(R u108 Z1853 108),Z5640,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2673 u56 56),Z6850,(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3824,(R (R Z7837 u116 116) u118 118),(R u91 Z554 91)⟩,⟨Z1358,Z5131,Z1358,Z1358⟩,⟨Z2112,Z5974,Z2112,Z2112⟩,⟨(R u57 Z2949 57),Z6996,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z721 u80 80),Z4196,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1506,Z5319,Z1506,Z1506⟩,⟨(R u101 Z2310 101),(R (R Z6330 u16 16) u80 80),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3183,(R Z7125 u118 118),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3439,(R (R Z7402 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1014,Z4528,Z1014,Z1014⟩,⟨(R Z1655 u80 80),Z5479,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 Z2523 121),(R (R Z6733 u16 16) u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u8 Z359 8),Z3668,Z7555,(R u8 Z359 8)⟩,⟨Z1199,Z5065,Z1199,Z1199⟩,⟨(R u101 Z1895 101),Z5732,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2779 u56 56),Z6906,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u108 Z606 108),Z3868,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1387 91),Z5156,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2158 108),Z6056,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2981 121),(R Z7028 u118 118),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z770,Z4256,Z770,Z770⟩,⟨Z1526,Z5352,Z1526,Z1526⟩,⟨Z2346,Z6366,Z2346,Z2346⟩,⟨Z3219,(R Z7164 u118 118),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3515,(R (R Z7434 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u85 Z1072 85),Z4588,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1734,Z5506,Z1734,Z1734⟩,⟨Z2587,Z6778,Z2587,Z2587⟩⟩,⟨⟨Z475,Z3747,Z7676,Z475⟩,⟨(R u120 Z1234 120),Z5083,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u101 Z1938 101),Z5778,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u120 (R u104 Z2893 104) 120),(R (R Z6934 u16 16) u80 80),(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z660,Z4056,Z660,Z660⟩,⟨(R u27 Z1403 27),Z5182,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2250 108),Z6134,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R Z3076 u44 44),(R (R Z7053 u16 16) u80 80),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z894,Z4320,Z894,Z894⟩,⟨Z1542,Z5384,Z1542,Z1542⟩,⟨Z2376,Z6494,Z2376,Z2376⟩,⟨Z3268,(R (R Z7192 u16 16) u80 80),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u120 Z3308 120),(R Z7253 u116 116),(R u1 Z13 1)⟩,⟨Z931,Z4404,Z931,Z931⟩,⟨(R u27 Z1572 27),Z5436,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2424,(R Z6664 u118 118),Z2424,Z2424⟩⟩,⟨⟨(R Z190 u72 72),Z3594,(R (R Z7460 u16 16) u80 80),(R Z190 u72 72)⟩,⟨(R u85 Z1122 85),Z4684,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1817,Z5591,Z1817,Z1817⟩,⟨Z2650,Z6820,Z2650,Z2650⟩⟩,⟨⟨Z509,Z3799,(R (R Z7763 u116 116) u118 118),Z509⟩,⟨Z1344,Z5108,Z1344,Z1344⟩,⟨(R u120 (R u104 Z2045 104) 120),Z5861,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u121 Z2937 121),Z6972,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z703,Z4140,Z703,Z703⟩,⟨(R u85 Z1482 85),Z5245,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u108 Z2270 108),(R (R Z6294 u16 16) u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3155,Z7093,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3382,(R (R Z7302 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u91 Z982 91),Z4476,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1630 u16 16),Z5464,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z6719,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩⟩,⟨⟨(R Z298 u69 69),Z3637,Z7501,(R Z298 u69 69)⟩,⟨(R u85 Z1176 85),Z4964,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5661,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u101 Z2740 101),(R Z6870 u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z560,Z3835,(R Z7844 u116 116),Z560⟩,⟨(R u27 Z1371 27),Z5136,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2140 u44 44),(R Z6014 u116 116),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2953 57),Z7000,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z737,Z4212,Z737,Z737⟩,⟨Z1510,Z5324,Z1510,Z1510⟩,⟨(R u101 Z2317 101),(R (R (R Z6338 u16 16) u80 80) u118 118),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3194,(R Z7134 u118 118),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3446,(R (R (R Z7408 u16 16) u80 80) u118 118),(R u65 Z70 65)⟩,⟨Z1026,Z4548,Z1026,Z1026⟩,⟨Z1659,Z5486,Z1659,Z1659⟩,⟨Z2541,Z6738,Z2541,Z2541⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3710,Z7633,(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u8 Z1204 8),Z5070,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z1901 101),Z5741,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2827 u56 56),(R Z6913 u116 116),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z618,Z3876,Z618,Z618⟩,⟨(R u91 Z1391 91),Z5163,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2170,(R Z6086 u116 116),Z2170,Z2170⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7033 u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z774 u80 80),Z4272,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1530,Z5366,Z1530,Z1530⟩,⟨Z2352,Z6398,Z2352,Z2352⟩,⟨Z3234,(R Z7170 u118 118),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3551,(R (R (R Z7440 u16 16) u80 80) u116 116),(R u65 Z130 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4604,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1760,Z5527,Z1760,Z1760⟩,⟨(R Z2591 u116 116),(R (R Z6783 u16 16) u80 80),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z484,Z3754,Z7691,Z484⟩,⟨(R u120 Z1242 120),Z5088,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u37 Z1970 37),Z5786,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 (R (R Z2907 u116 116) u118 118) 120),(R (R Z6940 u16 16) u80 80),(R u120 (R (R Z2907 u116 116) u118 118) 120),(R u120 (R (R Z2907 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z669 u69 69),Z4072,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1423 91),Z5191,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2254 108),(R Z6154 u116 116),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u108 Z3097 108),(R (R Z7070 u16 16) u80 80),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z904,Z4336,Z904,Z904⟩,⟨Z1546,Z5401,Z1546,Z1546⟩,⟨Z2380,Z6526,Z2380,Z2380⟩,⟨Z3276,(R (R (R Z7198 u16 16) u80 80) u116 116),Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,(R Z7261 u116 116),(R u65 Z21 65)⟩,⟨Z935,Z4424,Z935,Z935⟩,⟨(R u91 Z1586 91),Z5442,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2431,(R Z6680 u118 118),Z2431,Z2431⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3603,(R (R Z7477 u16 16) u80 80),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1127 85),Z4700,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1828,Z5601,Z1828,Z1828⟩,⟨Z2657,(R Z6826 u118 118),Z2657,Z2657⟩⟩,⟨⟨(R u27 Z518 27),Z3814,(R Z7787 u116 116),(R u27 Z518 27)⟩,⟨Z1350,Z5113,Z1350,Z1350⟩,⟨(R u104 (R Z2059 u72 72) 104),Z5956,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u121 Z2941 121),(R Z6979 u118 118),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z707,Z4156,Z707,Z707⟩,⟨(R u85 Z1493 85),Z5276,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u108 Z2274 108),(R (R Z6306 u16 16) u80 80),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3172,Z7113,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3399,(R (R Z7306 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1001,Z4492,Z1001,Z1001⟩,⟨Z1636,Z5468,Z1636,Z1636⟩,⟨(R u108 Z2473 108),Z6725,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z343,Z3644,Z7512,Z343⟩,⟨Z1182,Z5019,Z1182,Z1182⟩,⟨(R u37 Z1883 37),Z5693,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2760,(R (R Z6878 u116 116) u118 118),Z2760,Z2760⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3858,(R Z7852 u118 118),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1378 91),Z5146,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2145 108),Z6026,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2973 121),Z7007,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4228,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1514,Z5328,Z1514,Z1514⟩,⟨Z2329,(R (R Z6343 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3203,(R Z7141 u116 116),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3465,(R (R Z7424 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1036,Z4563,Z1036,Z1036⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5492,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2548,(R (R Z6749 u16 16) u80 80),Z2548,Z2548⟩⟩,⟨⟨(R u65 Z437 65),Z3718,(R Z7648 u116 116),(R u65 Z437 65)⟩,⟨Z1212,Z5074,Z1212,Z1212⟩,⟨(R u37 Z1912 37),Z5760,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u120 Z2834 120),Z6922,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z643,Z3881,Z643,Z643⟩,⟨(R u27 Z1395 27),Z5172,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2195 u44 44),Z6096,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7038 u16 16) u80 80),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u1 Z833 1),Z4288,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1534,Z5371,Z1534,Z1534⟩,⟨Z2356,Z6458,Z2356,Z2356⟩,⟨Z3258,Z7177,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3568,(R (R Z7444 u16 16) u80 80),(R u8 Z158 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4624,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1765,Z5549,Z1765,Z1765⟩,⟨Z2598,(R (R (R Z6789 u16 16) u80 80) u116 116),Z2598,Z2598⟩⟩,⟨⟨Z491,Z3760,(R Z7719 u116 116),Z491⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5092,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z1974 37),Z5805,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2918 57),(R (R Z6944 u16 16) u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z677,Z4088,Z677,Z677⟩,⟨(R u91 Z1427 91),Z5205,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2258 108),(R (R Z6174 u16 16) u80 80),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3110 57),(R (R Z7076 u16 16) u80 80),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z911,Z4352,Z911,Z911⟩,⟨Z1551,Z5407,Z1551,Z1551⟩,⟨Z2388,(R Z6556 u116 116),Z2388,Z2388⟩,⟨(R Z3285 u56 56),Z7203,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,(R (R Z7287 u116 116) u118 118),(R u65 Z26 65)⟩,⟨(R u27 Z954 27),Z4440,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1596 91),Z5448,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2435,(R Z6698 u116 116),Z2435,Z2435⟩⟩,⟨⟨(R u8 Z261 8),Z3616,(R (R Z7481 u16 16) u80 80),(R u8 Z261 8)⟩,⟨Z1135,Z4728,Z1135,Z1135⟩,⟨(R u108 Z1846 108),Z5611,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2667,(R Z6835 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u91 Z544 91),Z3820,(R Z7793 u116 116),(R u91 Z544 91)⟩,⟨Z1354,Z5121,Z1354,Z1354⟩,⟨(R u121 Z2100 121),(R (R Z5969 u16 16) u80 80),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2945 121),(R Z6988 u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z717,Z4180,Z717,Z717⟩,⟨Z1502,Z5314,Z1502,Z1502⟩,⟨(R u37 Z2285 37),(R (R Z6314 u16 16) u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3178,Z7118,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3432,Z7383,(R u65 Z62 65)⟩,⟨Z1008,Z4512,Z1008,Z1008⟩,⟨Z1647,Z5473,Z1647,Z1647⟩,⟨(R u57 Z2490 57),Z6729,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3661,(R Z7528 u118 118),(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 Z1189 85),Z5058,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1890 101),Z5711,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2775 u56 56),(R (R Z6886 u16 16) u80 80),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z593,Z3862,Z593,Z593⟩,⟨(R u91 Z1382 91),Z5151,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2154 108),(R (R Z6044 u16 16) u80 80),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2977 121),(R Z7024 u118 118),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z764,Z4247,Z764,Z764⟩,⟨Z1518,Z5341,Z1518,Z1518⟩,⟨Z2339,Z6354,Z2339,Z2339⟩,⟨(R Z3208 u118 118),(R Z7159 u116 116),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3496,(R (R (R Z7430 u16 16) u80 80) u116 116),(R u65 Z115 65)⟩,⟨(R Z1040 u116 116),Z4580,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5497,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2560,Z6755,Z2560,Z2560⟩⟩,⟨⟨Z455,Z3742,(R Z7656 u116 116),Z455⟩,⟨(R Z1223 u56 56),Z5078,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u104 (R u101 Z1932 101) 104),Z5773,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R u120 Z2840 120),(R Z6928 u116 116),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z648,Z3886,Z648,Z648⟩,⟨(R u27 Z1399 27),Z5177,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2203 108),(R (R Z6112 u16 16) u80 80),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3070,Z7048,Z3070,Z3070⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4304,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1538,Z5379,Z1538,Z1538⟩,⟨Z2367,(R Z6480 u116 116),Z2367,Z2367⟩,⟨Z3263,(R Z7184 u116 116),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z165,Z3574,(R (R (R Z7450 u16 16) u80 80) u118 118),Z165⟩,⟨Z1108,Z4644,Z1108,Z1108⟩,⟨Z1788,Z5570,Z1788,Z1788⟩,⟨Z2632,Z6794,Z2632,Z2632⟩⟩,⟨⟨Z498,Z3764,Z7740,Z498⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5097,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5842,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u57 Z2929 57),Z6949,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z681,Z4104,Z681,Z681⟩,⟨Z1446,Z5214,Z1446,Z1446⟩,⟨(R u108 Z2262 108),Z6196,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3136 121),(R (R Z7080 u16 16) u80 80),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z918,Z4372,Z918,Z918⟩,⟨(R u27 Z1558 27),Z5415,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2401,Z6566,Z2401,Z2401⟩,⟨(R u120 Z3295 120),Z7229,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38949 ok38949)
