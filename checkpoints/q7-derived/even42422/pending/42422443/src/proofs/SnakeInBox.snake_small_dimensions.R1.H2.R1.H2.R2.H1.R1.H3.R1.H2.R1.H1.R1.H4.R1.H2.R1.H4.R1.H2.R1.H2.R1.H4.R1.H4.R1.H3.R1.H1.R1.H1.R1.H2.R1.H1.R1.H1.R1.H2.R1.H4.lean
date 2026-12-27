import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s19026 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156980039726) (lf 57349) (lf 57349)) (node (lf 101716705222793) (lf 8191291205416773091360) (lf 101716705222793) (lf 101716705222793)) (lf 1513271053890756686) (lf 206716307144760)) (node (node (lf 1155211) (lf 120955406614536) (lf 1155211) (lf 1155211)) (node (lf 132503030833321) (lf 129755660517446) (lf 132503030833321) (lf 132503030833321)) (lf 68725987057755) (lf 1144052860462170336)) (node (node (lf 1253513) (lf 130851279847436) (lf 1253513) (lf 1253513)) (node (lf 35738221977645) (lf 8781641078763290329156) (lf 35738221977645) (lf 35738221977645)) (lf 15504007331) (lf 3342661)) (node (node (lf 8191210140627843104910) (lf 122056126218266) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 12953526433) (lf 62129856897071) (lf 3539327))) (node (node (node (lf 1597575) (lf 8855211861385427648542) (lf 1597575) (lf 1597575)) (node (lf 103915728511141) (lf 7231916400593078714404) (lf 103915728511141) (lf 103915728511141)) (lf 14832804051) (lf 2072701)) (node (node (lf 9961593105864873598986) (lf 8117459179931387346952) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1098981675520925860) (lf 103365904662576) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1826911) (lf 3326221)) (node (node (lf 33537319477275) (lf 114358605185036) (lf 33537319477275) (lf 33537319477275)) (node (lf 139100906021021) (lf 130855172161606) (lf 139100906021021) (lf 139100906021021)) (lf 1099008066820260004) (lf 3539287)) (node (node (lf 864779649745649816) (lf 8117450182627737239578) (lf 864779649745649816) (lf 864779649745649816)) (lf 8412670172895966150788) (lf 1144046262788374702) (lf 15302418532))) (node (node (node (lf 13221568645) (lf 8855446067257749012544) (lf 13221568645) (lf 13221568645)) (node (lf 61027123585039) (lf 8117504231320823922724) (lf 61027123585039) (lf 61027123585039)) (lf 14967038151) (lf 2089087)) (node (node (lf 810733705035399300) (lf 8117206980551277395980) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 8120639541) (lf 120958090969136) (lf 8120639541) (lf 8120639541)) (lf 1144037465621446814) (lf 3211553)) (node (node (lf 121506572230797) (lf 103363622961166) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341883) (lf 129757271130206) (lf 8523341883) (lf 8523341883)) (lf 1925227) (lf 3359079)) (node (node (lf 99517413499043) (lf 129752707727386) (lf 99517413499043) (lf 99517413499043)) (lf 1794253) (lf 16174948529) (lf 1080971124496269356))) (node (node (node (lf 11208351879) (lf 8117261021547782684680) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622121) (lf 107764756545596) (lf 35737416622121) (lf 35737416622121)) (lf 1794139) (lf 17114833089)) (node (node (lf 14429642887) (lf 8191075021639542636556) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 8707854098070271393852) (lf 1531963) (lf 1531963)) (lf 15101321425) (lf 3473719)) (node (node (lf 18144022421519) (lf 6936696432321592819738) (lf 18144022421519) (lf 18144022421519)) (lf 35738221944865) (lf 13429734148749317144620) (lf 3449251)) (node (node (lf 15503532199) (lf 96767761055776) (lf 15503532199) (lf 15503532199)) (lf 15906611405) (lf 8389566549) (lf 131951596797976)))) (node (node (node (node (lf 548871) (lf 131953878499386) (lf 548871) (lf 548871)) (node (lf 828759099802157192) (lf 8707854082677108604960) (lf 828759099802157192) (lf 828759099802157192)) (lf 131956429430988) (lf 2039993)) (node (node (lf 1206980094170578948) (lf 7231916385199915925512) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1080969475564863656) (lf 1704016) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 12839492374438441861204) (lf 1144050660901912768)) (node (node (lf 12416393353) (lf 7231970430594467725324) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311901) (lf 130855037943876) (lf 68723839311901) (lf 68723839311901)) (lf 64328745918533) (lf 3342667)) (node (node (lf 35736342749213) (lf 7231916395095520575514) (lf 35736342749213) (lf 35736342749213)) (lf 565315) (lf 69826438291503) (lf 13087522846))) (node (node (node (lf 1597587) (lf 6862972516317008347180) (lf 1597587) (lf 1597587)) (node (lf 130304812916909) (lf 8191147092427720228900) (lf 130304812916909) (lf 130304812916909)) (lf 14832804037) (lf 14020088513050675216444)) (node (node (lf 783713206178758790) (lf 114358336749576) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 516135) (lf 107763951239216) (lf 516135) (lf 516135)) (lf 53332690001951) (lf 3293455)) (node (node (lf 51131384569883) (lf 8781641047976964751372) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472861) (lf 8707854109065387671632) (lf 139101174472861) (lf 139101174472861)) (lf 1099008066820014244) (lf 3342685)) (node (node (lf 1008911880453079192) (lf 8781532969282489057306) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 126458200121538) (lf 62129856946257) (lf 16107724912))) (node (node (node (lf 1351813) (lf 5903588682303826657288) (lf 1351813) (lf 1351813)) (node (lf 131404458762415) (lf 8707854084876131860516) (lf 131404458762415) (lf 131404458762415)) (lf 999917328870719638) (lf 17114816751)) (node (node (lf 954862087519223940) (lf 6936669403027247153164) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 8120639529) (lf 8707863098672456384560) (lf 8120639529) (lf 8120639529)) (lf 53332690051105) (lf 3375401)) (node (node (lf 14832378013) (lf 8191237152325639897102) (lf 14832378013) (lf 14832378013)) (lf 12953575611) (lf 15906726115) (lf 3195245)) (node (node (lf 125906229502117) (lf 103364830920736) (lf 125906229502117) (lf 125906229502117)) (lf 1925315) (lf 1666398940121808978) (lf 1026927929504596020))) (node (node (node (lf 1122313) (lf 87970057289736) (lf 1122313) (lf 1122313)) (node (lf 62126769446953) (lf 129754989428796) (lf 62126769446953) (lf 62126769446953)) (lf 6241869851) (lf 17114734817)) (node (node (lf 1261038684137005078) (lf 7231862344203410636812) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 105016045559963) (lf 7674737355146901635140) (lf 105016045559963) (lf 105016045559963)) (lf 15101304993) (lf 3522875)) (node (node (lf 88521357615255) (lf 87971265249306) (lf 88521357615255) (lf 88521357615255)) (lf 11806208975238511067168) (lf 139104396091621) (lf 3187075)) (node (node (lf 15503581351) (lf 103364830920736) (lf 15503581351) (lf 15503581351)) (lf 5436465223) (lf 7852433461) (lf 98966650126366)))) (node (node (node (node (lf 1106053) (lf 136354475212896) (lf 1106053) (lf 1106053)) (node (lf 59926672416805) (lf 96768029491236) (lf 59926672416805) (lf 59926672416805)) (lf 14698586323) (lf 8523833403)) (node (node (lf 774704907278172292) (lf 96766150443016) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1387172460931514421) (lf 1802332) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 12839492374438441811996) (lf 3547567)) (node (node (lf 102815008792731) (lf 8707709956493916209164) (lf 102815008792731) (lf 102815008792731)) (node (lf 95509714830349899919622172) (lf 114362497499206) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 130307497681093) (lf 3293521)) (node (node (lf 53330676293661) (lf 8707655920994969059354) (lf 53330676293661) (lf 53330676293661)) (lf 1728707) (lf 140203907735783) (lf 13087703092))) (node (node (node (lf 872488965) (lf 7084360466799689891884) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 103365099356196) (lf 130303739076749) (lf 130303739076749)) (lf 1745093) (lf 16980549869)) (node (node (lf 1728659) (lf 122054918258696) (lf 1728659) (lf 1728659)) (node (lf 1515687) (lf 108863462883376) (lf 1515687) (lf 1515687)) (lf 105785658228184424664186958) (lf 3424537)) (node (node (lf 51131384569869) (lf 8781713105571002810380) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100905906333) (lf 8781650092559614853200) (lf 139100905906333) (lf 139100905906333)) (lf 131407143526599) (lf 3342687)) (node (node (lf 124255955353763) (lf 8117504225823265783834) (lf 124255955353763) (lf 124255955353763)) (lf 5436399685) (lf 16175194349) (lf 878307490654584856))) (node (node (node (lf 1006706695) (lf 8117197971152999383048) (lf 1006706695) (lf 1006706695)) (node (lf 855780697969049742) (lf 107763951239216) (lf 855780697969049742) (lf 855780697969049742)) (lf 15101239449) (lf 17114718399)) (node (node (lf 5838725143) (lf 8191048000041778364428) (lf 5838725143) (lf 5838725143)) (node (lf 12416622745) (lf 8781713125362212110384) (lf 12416622745) (lf 12416622745)) (lf 1585320401457348640) (lf 3178801)) (node (node (lf 12684861581) (lf 8191246159524894654478) (lf 12684861581) (lf 12684861581)) (lf 12819325103) (lf 1941613) (lf 3285391)) (node (node (lf 8412526040113556504708) (lf 120957017227296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1053962173263921290) (lf 1859795) (lf 1008911876090257472))) (node (node (node (lf 83572078723204) (lf 8781370829800298774536) (lf 83572078723204) (lf 83572078723204)) (node (lf 11216124835161333678120) (lf 120959433146436) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 14967087323) (lf 16980582625)) (node (node (lf 10805780631) (lf 96766418878476) (lf 10805780631) (lf 10805780631)) (node (lf 1126004373065261210) (lf 8117504248913009967172) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1843409) (lf 3408193)) (node (node (lf 105014166282383) (lf 7674584209669826576410) (lf 105014166282383) (lf 105014166282383)) (lf 12953575613) (lf 9298240007368016167084) (lf 3416479)) (node (node (lf 10920724715757726105608) (lf 8117450185926272122912) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 6375989319) (lf 16712114357) (lf 94569274638376)))) (node (node (node (node (lf 1597573) (lf 8264925054926368129048) (lf 1597573) (lf 1597573)) (node (lf 33538124849165) (lf 122056797306916) (lf 33538124849165) (lf 33538124849165)) (lf 1531274456545771588) (lf 17114816699)) (node (node (lf 1171471) (lf 7305793433487435923464) (lf 1171471) (lf 1171471)) (node (lf 12416622757) (lf 130856782774366) (lf 12416622757) (lf 12416622757)) (lf 9298167940976811344028) (lf 3195149)) (node (node (lf 8043618171440365453450) (lf 107761535320076) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399665325) (lf 122059079008326) (lf 103916399665325) (lf 103916399665325)) (lf 134706081079461) (lf 3490133)) (node (node (lf 10625756967207516225564) (lf 103364428267546) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 11953940565910645915652) (lf 131407411994799) (lf 14362894422))) (node (node (node (lf 4630814725) (lf 9298023798844391161900) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488437388) (lf 107763145932836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1761367) (lf 16980484285)) (node (node (lf 14295474329) (lf 5903597691702104670220) (lf 14295474329) (lf 14295474329)) (node (lf 1368215) (lf 114361021104176) (lf 1368215) (lf 1368215)) (lf 140202699579551) (lf 3195163)) (node (node (lf 10537361549) (lf 7231844330904412749838) (lf 10537361549) (lf 10537361549)) (node (lf 4362592303) (lf 122060555403356) (lf 4362592303) (lf 4362592303)) (lf 130857387704486) (lf 3375461)) (node (node (lf 55528894308389) (lf 120956614574106) (lf 55528894308389) (lf 55528894308389)) (lf 876623) (lf 132507191877809) (lf 878304193461829676))) (node (node (node (lf 10134560903) (lf 5903651732698609958920) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959783715618958) (lf 122057602613296) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1117015867253227672) (lf 1148555359906676926)) (node (node (lf 10671546515) (lf 6936696424625011425292) (lf 10671546515) (lf 10671546515)) (node (lf 12416524441) (lf 8781532987974186729532) (lf 12416524441) (lf 12416524441)) (lf 15101321437) (lf 3391797)) (node (node (lf 8117414157133615939724) (lf 8707863079980758712334) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 17114325167) (lf 62129722662957) (lf 3252619)) (node (node (lf 6912598055) (lf 7231916398394055458848) (lf 6912598055) (lf 6912598055)) (lf 14027432077) (lf 8121131109) (lf 1080987063388209219))) (node (node (node (lf 92369178402948) (lf 90169080578056) (lf 92369178402948) (lf 92369178402948)) (node (lf 132503030849709) (lf 130855037943876) (lf 132503030849709) (lf 132503030849709)) (lf 14967070875) (lf 16980385985)) (node (node (lf 10805780617) (lf 120955675049996) (lf 10805780617) (lf 10805780617)) (node (lf 68723839311931) (lf 8781587035567761784900) (lf 68723839311931) (lf 68723839311931)) (lf 6913040483) (lf 3547567)) (node (node (lf 122608365592731) (lf 107762474844186) (lf 122608365592731) (lf 122608365592731)) (lf 106115557171361) (lf 1957999) (lf 3383707)) (node (node (lf 97318121824393) (lf 8781532972581023940640) (lf 97318121824393) (lf 97318121824393)) (lf 6375989263) (lf 16443547861) (lf 123156845821996))))) (node (node (node (node (node (lf 155653) (lf 131953073193006) (lf 155653) (lf 155653)) (node (lf 828759099802173604) (lf 114359947362336) (lf 828759099802173604) (lf 828759099802173604)) (lf 131956429430988) (lf 206716307144760)) (node (node (lf 1171595) (lf 122054918258696) (lf 1171595) (lf 1171595)) (node (lf 1080961229026328744) (lf 130855172161606) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 68725987057749) (lf 1144052860462170304)) (node (node (lf 1515673) (lf 7231916387398939181068) (lf 1515673) (lf 1515673)) (node (lf 35738221977629) (lf 122058944790596) (lf 35738221977629) (lf 35738221977629)) (lf 8634112179769926238370) (lf 3162439)) (node (node (lf 8191210140627843072142) (lf 1261594) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 12953460897) (lf 69826572574767) (lf 1597451))) (node (node (node (lf 1204363) (lf 7822203200455068467230) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 7305703376888051138596) (lf 97318390243469) (lf 97318390243469)) (lf 14295916741) (lf 68727329366109)) (node (node (lf 86871016292486) (lf 108860778528776) (lf 86871016292486) (lf 86871016292486)) (node (lf 516153) (lf 8707709976285125509168) (lf 516153) (lf 516153)) (lf 69825498701915) (lf 3162383)) (node (node (lf 51129505521691) (lf 8781587004781436207116) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115557138605) (lf 8781713137456840015942) (lf 106115557138605) (lf 106115557138605)) (lf 1062975421309026468) (lf 3178845)) (node (node (lf 1008894837821505688) (lf 8191237158922709663770) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1630279) (lf 1144046262788341934) (lf 15436636262))) (node (node (node (lf 1155205) (lf 8855464099248444571744) (lf 1155205) (lf 1155205)) (node (lf 97318524477583) (lf 8191291207615796346916) (lf 97318524477583) (lf 97318524477583)) (lf 14430036119) (lf 1720444884832075838)) (node (node (lf 954848893111255172) (lf 78074720927756) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 4362543145) (lf 8707854091473201627184) (lf 4362543145) (lf 4362543145)) (lf 1144036915530088606) (lf 3277089)) (node (node (lf 121508719730843) (lf 107761669537806) (lf 121508719730843) (lf 121508719730843)) (node (lf 4228243487) (lf 130856782774366) (lf 4228243487) (lf 4228243487)) (lf 7449976939) (lf 3424615)) (node (node (lf 99517413531813) (lf 130852219371546) (lf 99517413531813) (lf 99517413531813)) (lf 1925325) (lf 1085498367919390896) (lf 1116999921515298860))) (node (node (node (lf 13355835527) (lf 84671522357256) (lf 13355835527) (lf 13355835527)) (node (lf 62126769446959) (lf 108864268189756) (lf 62126769446959) (lf 62126769446959)) (lf 6376104027) (lf 17114800369)) (node (node (lf 1253401) (lf 87970325725196) (lf 1253401) (lf 1253401)) (node (lf 1414197357364871227) (lf 122058407919676) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 15101321377) (lf 3522871)) (node (node (lf 34636831121423) (lf 7231844337501482516506) (lf 34636831121423) (lf 34636831121423)) (lf 11806208975238779568176) (lf 13429788193594314407980) (lf 3473785)) (node (node (lf 11745419427) (lf 8707655924293503942688) (lf 11745419427) (lf 11745419427)) (lf 14832738445) (lf 8389566517) (lf 86871887822876)))) (node (node (node (node (lf 155659) (lf 131954281152576) (lf 155659) (lf 155659)) (node (lf 1417261) (lf 8707863089876363362336) (lf 1417261) (lf 1417261)) (lf 16107962577) (lf 2056315)) (node (node (lf 1206988890263601156) (lf 7674638242969750470664) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1482805) (lf 129756331606096) (lf 1482805) (lf 1482805)) (lf 12839366271999406669852) (lf 1135043461647171776)) (node (node (lf 1269787) (lf 7305757406889440149516) (lf 1269787) (lf 1269787)) (node (lf 68723570810925) (lf 8781713136357328388164) (lf 68723570810925) (lf 68723570810925)) (lf 59930162274341) (lf 3178833)) (node (node (lf 35736342749209) (lf 7674638252865355120666) (lf 35736342749209) (lf 35736342749209)) (lf 581699) (lf 110621361578709332567834702) (lf 13087604776))) (node (node (node (lf 1597603) (lf 7822203208151649861676) (lf 1597603) (lf 1597603)) (node (lf 130304007577741) (lf 8707655926492527198244) (lf 130304007577741) (lf 130304007577741)) (lf 16443482325) (lf 16980599021)) (node (node (lf 1204243) (lf 8707800026287440527368) (lf 1204243) (lf 1204243)) (node (lf 516119) (lf 8707746005082144538672) (lf 516119) (lf 516119)) (lf 69825498701855) (lf 3326223)) (node (node (lf 33537319477261) (lf 122055186694156) (lf 33537319477261) (lf 33537319477261)) (node (lf 103915996946589) (lf 8781641085360360095824) (lf 103915996946589) (lf 103915996946589)) (lf 1892455) (lf 3162463)) (node (node (lf 1008911880453062808) (lf 7674737332057157451802) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 117661100425350) (lf 62129856946225) (lf 16644595832))) (node (node (node (lf 1613957) (lf 76974940848136) (lf 1613957) (lf 1613957)) (node (lf 131403519221903) (lf 129753378816036) (lf 131403519221903) (lf 131403519221903)) (lf 16711868629) (lf 17114816735)) (node (node (lf 954862087519273092) (lf 7305604284502109274124) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 8120639513) (lf 8781650074967428808752) (lf 8120639513) (lf 8120639513)) (lf 53332689952801) (lf 3408169)) (node (node (lf 103914654638221) (lf 107761669537806) (lf 103914654638221) (lf 103914654638221)) (lf 12953575599) (lf 16846266603) (lf 3309933)) (node (node (lf 6641602578041397330052) (lf 107762877497376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1925339) (lf 2056437) (lf 1080971125033140276))) (node (node (node (lf 2751668233) (lf 7231844327605877866504) (lf 2751668233) (lf 2751668233)) (node (lf 11215908654132681343016) (lf 130854501072956) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 6376087635) (lf 17114734785)) (node (node (lf 1261038683667218440) (lf 8117306059743079727116) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 138001394393243) (lf 8117459212916736180292) (lf 138001394393243) (lf 138001394393243)) (lf 15101305041) (lf 3309885)) (node (node (lf 105014166282395) (lf 8707583863400931000346) (lf 105014166282395) (lf 105014166282395)) (lf 11806208974138999439392) (lf 139104396091565) (lf 3219847)) (node (node (lf 1384489) (lf 8707709967489032486944) (lf 1384489) (lf 1384489)) (lf 6376005711) (lf 16980582645) (lf 116558836432926)))) (node (node (node (node (lf 1138821) (lf 131956697071716) (lf 1138821) (lf 1138821)) (node (lf 33538393350157) (lf 107763145932836) (lf 33538393350157) (lf 33538393350157)) (lf 14430134419) (lf 17114833147)) (node (node (lf 918820095354028164) (lf 8781442887394336833544) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1387172460663054372) (lf 129757136912476) (lf 1387172460663054372) (lf 1387172460663054372)) (lf 139103053717661) (lf 3383707)) (node (node (lf 6862900449933387776138) (lf 7305793435686459179020) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 95509714816837451367415836) (lf 8707800060372300988486) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 130307497681061) (lf 3342673)) (node (node (lf 53330676293657) (lf 7231970438291049119770) (lf 53330676293657) (lf 53330676293657)) (lf 1859779) (lf 132507192058031) (lf 13087752250))) (node (node (node (lf 4630585349) (lf 9297969755648862617644) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877965025444) (lf 8707709969688055742500) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 2007253) (lf 16980549853)) (node (node (lf 10403111059) (lf 8707863076682223829000) (lf 10403111059) (lf 10403111059)) (node (lf 1515671) (lf 8707755012281399296048) (lf 1515671) (lf 1515671)) (lf 105784551419033653416149022) (lf 3490073)) (node (node (lf 10805813403) (lf 6051225688587089690638) (lf 10805813403) (lf 10805813403)) (node (lf 9298023808194401697964) (lf 129756331606096) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 127008828350631) (lf 3440993)) (node (node (lf 1351717) (lf 8191291202118238208026) (lf 1351717) (lf 1351717)) (lf 4765294601) (lf 132507192107217) (lf 878296495940796446))) (node (node (node (lf 1543626759) (lf 76974940848136) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176731410598) (lf 108863462883376) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 16711852185) (lf 17114587327)) (node (node (lf 10671562903) (lf 84671790792716) (lf 10671562903) (lf 10671562903)) (node (lf 16711622837) (lf 7305793462074738245692) (lf 16711622837) (lf 16711622837)) (lf 1585320401457250336) (lf 3211569)) (node (node (lf 14832345229) (lf 108861181181966) (lf 14832345229) (lf 14832345229)) (lf 12819325087) (lf 68727060930667) (lf 3309935)) (node (node (lf 1368103) (lf 122056528871456) (lf 1368103) (lf 1368103)) (lf 14027432133) (lf 137455329886418) (lf 1026927930309902400))) (node (node (node (lf 92368171745412) (lf 90169080578056) (lf 92368171745412) (lf 92368171745412)) (node (lf 11216124835161333661736) (lf 122058944790596) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 14832853147) (lf 16980582593)) (node (node (lf 10268893321) (lf 103363488743436) (lf 10268893321) (lf 10268893321)) (node (lf 1548349) (lf 8191291225207982391364) (lf 1548349) (lf 1548349)) (lf 15101206689) (lf 3440961)) (node (node (lf 122606352326799) (lf 8117306067439661121562) (lf 122606352326799) (lf 122606352326799)) (lf 106115691323553) (lf 8855504637150434525356) (lf 3473789)) (node (node (lf 10920724719606218145800) (lf 8191237162221244547104) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 7449731143) (lf 16980549861) (lf 123156577386536)))) (node (node (node (node (lf 1138823) (lf 8855446045267516456984) (lf 1138823) (lf 1138823)) (node (lf 59927477723173) (lf 1343524) (lf 59927477723173) (lf 59927477723173)) (lf 1531287651155091538) (lf 16846250171)) (node (node (lf 9961448981879698046982) (lf 7674728314962298044424) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16443187381) (lf 1933420) (lf 16443187381) (lf 16443187381)) (lf 9298167940976811278492) (lf 3244301)) (node (node (lf 8043618172539877081226) (lf 108861046964236) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100906021045) (lf 8707863110767084290118) (lf 139100906021045) (lf 139100906021045)) (lf 130307497435301) (lf 3539285)) (node (node (lf 10625756967207516209176) (lf 8707709964190497603610) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 954875284410613892) (lf 140203773452463) (lf 15033524320))) (node (node (node (lf 9463472261) (lf 8855446056262632734764) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 8781532974780047196196) (lf 1433647) (lf 1433647)) (lf 1540282755446358038) (lf 16980353213)) (node (node (lf 14295670937) (lf 6051171644292049518604) (lf 14295670937) (lf 14295670937)) (node (lf 104465954029718) (lf 8707800048277673082928) (lf 104465954029718) (lf 104465954029718)) (lf 1144037465621479638) (lf 3277083)) (node (node (lf 12684861595) (lf 87970459942926) (lf 12684861595) (lf 12684861595)) (node (lf 4362592287) (lf 8707863122861712195676) (lf 4362592287) (lf 4362592287)) (lf 127008761233574) (lf 3391845)) (node (node (lf 55528894341157) (lf 8707854079378573721626) (lf 55528894341157) (lf 55528894341157)) (lf 876635) (lf 16175177937) (lf 1008913530458210348))) (node (node (node (lf 11208302727) (lf 84671522357256) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664227982) (lf 1441840) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 136353804877976) (lf 17114833145)) (node (node (lf 14429642899) (lf 7231844329804901122060) (lf 14429642899) (lf 14429642899)) (node (lf 16711622825) (lf 8117459208518689669180) (lf 16711622825) (lf 16711622825)) (lf 15101321425) (lf 3506485)) (node (node (lf 1302559) (lf 129751902421006) (lf 1302559) (lf 1302559)) (lf 17114325151) (lf 68727060930605) (lf 3375481)) (node (node (lf 11342766243) (lf 7305703374689027883040) (lf 11342766243) (lf 11342766243)) (lf 14832738501) (lf 8121131093) (lf 1080989267981631588))) (node (node (node (lf 106507) (lf 107761266884616) (lf 106507) (lf 106507)) (node (lf 106114751783081) (lf 120959567364166) (lf 106114751783081) (lf 106114751783081)) (lf 14698569883) (lf 16712081633)) (node (node (lf 12416458905) (lf 122055186694156) (lf 12416458905) (lf 12416458905)) (node (lf 33539064504365) (lf 8191345268403510935620) (lf 33539064504365) (lf 33539064504365)) (lf 15504023779) (lf 3178821)) (node (node (lf 7010483411371519295630) (lf 108861986488346) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115557105825) (lf 69826572574827) (lf 3408255)) (node (node (lf 101716705222821) (lf 108862389141536) (lf 101716705222821) (lf 101716705222821)) (lf 7449731087) (lf 16443547829) (lf 125355869110316))))) (node (node (node (node (node (lf 155655) (lf 123157382692916) (lf 155655) (lf 155655)) (node (lf 792726454291169416) (lf 8781587015776552484896) (lf 792726454291169416) (lf 792726454291169416)) (lf 15034097868) (lf 25233924152)) (node (node (lf 1269899) (lf 1114120) (lf 1269899) (lf 1269899)) (node (lf 1080969475564880044) (lf 120960238452816) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 68725987057693) (lf 1144052860462039232)) (node (node (lf 10805780617) (lf 7305703363693911605260) (lf 10805780617) (lf 10805780617)) (node (lf 68723839311925) (lf 8707863109667572662340) (lf 68723839311925) (lf 68723839311925)) (lf 1876069) (lf 3162443)) (node (node (lf 8191210140077751713934) (lf 129752707727386) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 7121298999747529801888) (lf 69826438324327) (lf 13087473688))) (node (node (node (lf 1597579) (lf 8855211866882985787432) (lf 1597579) (lf 1597579)) (node (lf 130304007577765) (lf 7674638258362913259556) (lf 130304007577765) (lf 130304007577765)) (lf 1745107) (lf 68726792364093)) (node (node (lf 95667109314694) (lf 8117504215927661133832) (lf 95667109314694) (lf 95667109314694)) (node (lf 466983) (lf 8117450194722365145136) (lf 466983) (lf 466983)) (lf 53332690034719) (lf 3211535)) (node (node (lf 33537051025421) (lf 120955675049996) (lf 33537051025421) (lf 33537051025421)) (node (lf 139101174472885) (lf 8191345275000580702288) (lf 139101174472885) (lf 139101174472885)) (lf 1099004218327990436) (lf 3195229)) (node (node (lf 8265006124671624773784) (lf 107762474844186) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 6912925767) (lf 1144045712696983726) (lf 16107044875))) (node (node (node (lf 11074117765) (lf 5239505895649074839560) (lf 11074117765) (lf 11074117765)) (node (lf 131403519221927) (lf 114360215797796) (lf 131403519221927) (lf 131403519221927)) (lf 122609976631495) (lf 1720444884831944766)) (node (node (lf 954862087519273106) (lf 5903651734897633214476) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 4362543129) (lf 8781641067768174051376) (lf 4362543129) (lf 4362543129)) (lf 1843297) (lf 3195173)) (node (node (lf 10805813389) (lf 1163278) (lf 10805813389) (lf 10805813389)) (node (lf 8523341871) (lf 130857722298476) (lf 8523341871) (lf 8523341871)) (lf 8255299691) (lf 3457383)) (node (node (lf 125905692598437) (lf 6493992592248802672672) (lf 125905692598437) (lf 125905692598437)) (lf 1679499) (lf 958547) (lf 1135014320024813612))) (node (node (node (lf 13355901063) (lf 8707556831907562078216) (lf 13355901063) (lf 13355901063)) (node (lf 35737416605737) (lf 120958896275516) (lf 35737416605737) (lf 35737416605737)) (lf 6241869907) (lf 17114800353)) (node (node (lf 31338296188937) (lf 90169349013516) (lf 31338296188937) (lf 31338296188937)) (node (lf 11585104751533025091610) (lf 129754989428796) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 15101305041) (lf 3359035)) (node (node (lf 52229017165839) (lf 7674566195271317061658) (lf 52229017165839) (lf 52229017165839)) (lf 11806208975238779568160) (lf 13429788191944845590572) (lf 3506553)) (node (node (lf 15503515811) (lf 7231970441589584003104) (lf 15503515811) (lf 15503515811)) (lf 15906480269) (lf 7852564565) (lf 131951865233436)))) (node (node (node (node (lf 286739) (lf 131955623329876) (lf 286739) (lf 286739)) (node (lf 33538393350181) (lf 129753110380576) (lf 33538393350181) (lf 33538393350181)) (lf 5839167571) (lf 8523849851)) (node (node (lf 1206988891270258698) (lf 8117360100739585015816) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 33538930286629) (lf 130855843250256) (lf 33538930286629) (lf 33538930286629)) (lf 12839492374438441861148) (lf 3416479)) (node (node (lf 85232590831888008332066826) (lf 8117414146134136815628) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570745373) (lf 8117504250012521594950) (lf 68723570745373) (lf 68723570745373)) (lf 13134604257418382426148) (lf 3211601)) (node (node (lf 53330676293663) (lf 8117360110635189665818) (lf 53330676293663) (lf 53330676293663)) (lf 1614019) (lf 110620845065368920025317422) (lf 13087637548))) (node (node (node (lf 7158066364012550996100) (lf 8412499018511429255212) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 8781442902787499622436) (lf 103915460010125) (lf 103915460010125)) (lf 1810645) (lf 16980599005)) (node (node (lf 1237139) (lf 120955406614536) (lf 1237139) (lf 1237139)) (node (lf 1396149973103722518) (lf 8781532981377116962864) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 69825364451359) (lf 3375385)) (node (node (lf 51129505521677) (lf 129751768203276) (lf 51129505521677) (lf 51129505521677)) (node (lf 139100905971885) (lf 122059750096976) (lf 139100905971885) (lf 139100905971885)) (lf 1612349146651181094) (lf 3277151)) (node (node (lf 11208532131) (lf 108861986488346) (lf 11208532131) (lf 11208532131)) (lf 126457193447558) (lf 62129856716849) (lf 16913031292))) (node (node (node (lf 13221798021) (lf 7231754255613330292744) (lf 13221798021) (lf 13221798021)) (node (lf 131403384938639) (lf 8781713118765142343716) (lf 131403384938639) (lf 131403384938639)) (lf 14430150809) (lf 17114816703)) (node (node (lf 2080579607) (lf 7674539165976971395084) (lf 2080579607) (lf 2080579607)) (node (lf 12953526453) (lf 129754184122416) (lf 12953526453) (lf 12953526453)) (lf 53332555735073) (lf 3424553)) (node (node (lf 121506840682637) (lf 8781532962685419290638) (lf 121506840682637) (lf 121506840682637)) (lf 12953575583) (lf 16040943843) (lf 3342701)) (node (node (lf 8412490009117514285188) (lf 108862389141536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1794187) (lf 2007267) (lf 1116999922052169780))) (node (node (node (lf 9740061028098481635332) (lf 8117288043145546956808) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11216124826914795126824) (lf 108864805060676) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 8255168603) (lf 17114603713)) (node (node (lf 10330428900450345598984) (lf 90169349013516) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 104466222637210) (lf 8191246189211708604484) (lf 104466222637210) (lf 104466222637210)) (lf 123709890896033) (lf 3350935)) (node (node (lf 122606352326811) (lf 6493992588950267789338) (lf 122606352326811) (lf 122606352326811)) (lf 106115691421873) (lf 139104127590573) (lf 3375485)) (node (node (lf 26940786647049) (lf 7305793446681575456800) (lf 26940786647049) (lf 26940786647049)) (lf 7449747535) (lf 16712114405) (lf 117658348077086)))) (node (node (node (node (lf 1204357) (lf 136355548954736) (lf 1204357) (lf 1204357)) (node (lf 59927477755949) (lf 114360215797796) (lf 59927477755949) (lf 59927477755949)) (lf 8043744303020015894674) (lf 16980599019)) (node (node (lf 918828891447050372) (lf 8117414143935113560072) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1387172460931489828) (lf 130856648556636) (lf 1387172460931489828) (lf 1387172460931489828)) (lf 9298167940976811344076) (lf 3227913)) (node (node (lf 8043492070650799079562) (lf 7674728317161321299980) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557187757) (lf 8781587036667273412678) (lf 106115557187757) (lf 106115557187757)) (lf 125909316706469) (lf 3391829)) (node (node (lf 10625612834976808796184) (lf 7305757414586021543962) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1613893) (lf 140203907735727) (lf 13087801408))) (node (node (node (lf 2483134469) (lf 7084387488397454164012) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693858444) (lf 7305793448880598712356) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 14832804037) (lf 16980549821)) (node (node (lf 14295474323) (lf 129751499767816) (lf 14295474323) (lf 14295474323)) (node (lf 1564839) (lf 8117504237917893689392) (lf 1564839) (lf 1564839)) (lf 105785658228184424664121374) (lf 3522841)) (node (node (lf 103914654638235) (lf 7231817309306648477710) (lf 103914654638235) (lf 103914654638235)) (node (lf 9298023808194401697948) (lf 130855843250256) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 131407143297191) (lf 3490145)) (node (node (lf 29140078370853) (lf 8707800036183045177370) (lf 29140078370853) (lf 29140078370853)) (lf 5436399625) (lf 16175194321) (lf 878296496611885096))) (node (node (node (lf 4764852231) (lf 8781280757807751200776) (lf 4764852231) (lf 4764852231)) (node (lf 1071953480082833550) (lf 114361021104176) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 136354475983060) (lf 140204578824415)) (node (node (lf 10268893319) (lf 87970325725196) (lf 10268893319) (lf 10268893319)) (node (lf 12953526441) (lf 8117450201319434911804) (lf 12953526441) (lf 12953526441)) (lf 15101321437) (lf 3309873)) (node (node (lf 14832607389) (lf 120955809267726) (lf 14832607389) (lf 14832607389)) (lf 17114325179) (lf 68726792478765) (lf 3482023)) (node (node (lf 3154452519) (lf 1310752) (lf 3154452519) (lf 3154452519)) (lf 14832771277) (lf 2007157) (lf 1116999922857476160))) (node (node (node (lf 756688309476966532) (lf 7674584199774221926408) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318524526761) (lf 1605700) (lf 97318524526761) (lf 97318524526761)) (lf 14967070931) (lf 16980517089)) (node (node (lf 1253527) (lf 107761535320076) (lf 1253527) (lf 1253527)) (node (lf 35738222026805) (lf 114362363281476) (lf 35738222026805) (lf 35738222026805)) (lf 1843361) (lf 3506497)) (node (node (lf 122608365609119) (lf 96767358402586) (lf 122608365609119) (lf 122608365609119)) (lf 12953575585) (lf 9298240007368015970476) (lf 3539325)) (node (node (lf 97318121824421) (lf 107762877497376) (lf 97318121824421) (lf 97318121824421)) (lf 5302181903) (lf 16980549845) (lf 125355600674856)))) (node (node (node (node (lf 1204359) (lf 8855148809891132719132) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 129753378816036) (lf 59926403915789) (lf 59926403915789)) (lf 1531287650685304900) (lf 16846119099)) (node (node (lf 9961593097067773902854) (lf 107761266884616) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12685058213) (lf 1949806) (lf 12685058213) (lf 12685058213)) (lf 9298154428528259072156) (lf 3260685)) (node (node (lf 1286173) (lf 8781541968785162420236) (lf 1286173) (lf 1286173)) (node (lf 103916399599773) (lf 8781650087062056714310) (lf 103916399599773) (lf 103916399599773)) (lf 134705543946405) (lf 3359063)) (node (node (lf 106113677910173) (lf 7305793443383040573466) (lf 106113677910173) (lf 106113677910173)) (lf 1026932878448541828) (lf 1144046262788374758) (lf 15033172035))) (node (node (node (lf 1122437) (lf 9372026947921477763116) (lf 1122437) (lf 1122437)) (node (lf 61026184060943) (lf 8117459195324550135844) (lf 61026184060943) (lf 61026184060943)) (lf 14967038163) (lf 139104127525053)) (node (node (lf 14295474309) (lf 78074720927756) (lf 14295474309) (lf 14295474309)) (node (lf 4362543157) (lf 8781587024572645507120) (lf 4362543157) (lf 4362543157)) (lf 1008928926708973726) (lf 3326235)) (node (node (lf 14832345243) (lf 7305649321597894688782) (lf 14832345243) (lf 14832345243)) (node (lf 8523358271) (lf 129757136912476) (lf 8523358271) (lf 8523358271)) (lf 130857387475110) (lf 3457381)) (node (node (lf 88255274378863047984037892) (lf 122056126218266) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12175328519692063621130) (lf 16175177905) (lf 1026927928967725100))) (node (node (node (lf 13355786375) (lf 6493947543058389352456) (lf 13355786375) (lf 13355786375)) (node (lf 1450033) (lf 129754184122416) (lf 1450033) (lf 1450033)) (lf 136354475983000) (lf 17114833137)) (node (node (lf 10671546503) (lf 7674566187574735667212) (lf 10671546503) (lf 10671546503)) (node (lf 16711622809) (lf 108864268189756) (lf 16711622809) (lf 16711622809)) (lf 1843423) (lf 3522869)) (node (node (lf 18144022454287) (lf 130851414065166) (lf 18144022454287) (lf 18144022454287)) (lf 1581121) (lf 68726792429613) (lf 3408249)) (node (node (lf 11745435815) (lf 7674638256163890004000) (lf 11745435815) (lf 11745435815)) (lf 15906480325) (lf 8121131061) (lf 1135032463510175844))) (node (node (node (lf 122891) (lf 108860778528776) (lf 122891) (lf 122891)) (node (lf 132503030849705) (lf 122059079008326) (lf 132503030849705) (lf 132503030849705)) (lf 16846119067) (lf 16712081601)) (node (node (lf 1319065) (lf 1146892) (lf 1319065) (lf 1319065)) (node (lf 68723570860085) (lf 120959433146436) (lf 68723570860085) (lf 68723570860085)) (lf 15772459235) (lf 3195205)) (node (node (lf 8191075032088930599054) (lf 114359544709146) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 12953559201) (lf 62129856929839) (lf 3441023)) (node (node (lf 97318121808009) (lf 8707755003485306273824) (lf 97318121808009) (lf 97318121808009)) (lf 1712209) (lf 16443416757) (lf 131952938975276))))) (node (node (node (node (node (lf 286727) (lf 131953475846196) (lf 286727) (lf 286727)) (node (lf 828759099802173576) (lf 120957017227296) (lf 828759099802173576) (lf 828759099802173576)) (lf 16107839692) (lf 2040053)) (node (node (lf 1155085) (lf 130851011411976) (lf 1155085) (lf 1155085)) (node (lf 1080969475564880040) (lf 122059750096976) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 68725718556701) (lf 1144052859925168320)) (node (node (lf 12416458905) (lf 8707655913298387664908) (lf 12416458905) (lf 12416458905)) (node (lf 68723839311917) (lf 129755526299716) (lf 68723839311917) (lf 68723839311917)) (lf 59930162520133) (lf 3195211)) (node (node (lf 1318945) (lf 130852219371546) (lf 1318945) (lf 1318945)) (lf 1597507) (lf 69826438324271) (lf 13087506460))) (node (node (node (lf 1335443) (lf 8855446054063609479208) (lf 1335443) (lf 1335443)) (node (lf 103915728511117) (lf 8117360116132747804708) (lf 103915728511117) (lf 103915728511117)) (lf 14295916741) (lf 14020088513050675347516)) (node (node (lf 95668115988618) (lf 8191291192222633558024) (lf 95668115988618) (lf 95668115988618)) (node (lf 466967) (lf 8191237171017337569328) (lf 466967) (lf 466967)) (lf 69825498701911) (lf 3260687)) (node (node (lf 51129237069837) (lf 8707854071681992327180) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557073053) (lf 120960238452816) (lf 106115557073053) (lf 106115557073053)) (lf 9003074083391570215076) (lf 3277149)) (node (node (lf 1008911880453079196) (lf 8707745992987516633114) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 98531217821735768159698950) (lf 1974385) (lf 16107044931))) (node (node (node (lf 13221601413) (lf 5682227753418909384712) (lf 13221601413) (lf 13221601413)) (node (lf 105015240155279) (lf 8707800041680603316260) (lf 105015240155279) (lf 105015240155279)) (lf 122609976533143) (lf 1720444884026638398)) (node (node (lf 954862087250788484) (lf 84671790792716) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 8120705081) (lf 122057602613296) (lf 8120705081) (lf 8120705081)) (lf 53332690051153) (lf 3227941)) (node (node (lf 12684894365) (lf 103363622961166) (lf 12684894365) (lf 12684894365)) (lf 8523341855) (lf 16040960235) (lf 3178861)) (node (node (lf 125906229469349) (lf 96767761055776) (lf 125906229469349) (lf 125906229469349)) (lf 1794243) (lf 1007715) (lf 1144021519279570988))) (node (node (node (lf 13356032135) (lf 6051252706886319079432) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446957) (lf 1540156) (lf 62126769446957) (lf 62126769446957)) (lf 8255152219) (lf 17114800321)) (node (node (lf 1261025489527685128) (lf 6936714439023520940044) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1414197357364863002) (lf 130854501072956) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 1843421) (lf 3391803)) (node (node (lf 52228882915343) (lf 8117288053041151606810) (lf 52228882915343) (lf 52228882915343)) (lf 11806208975238779502624) (lf 13429788193594314358828) (lf 3539321)) (node (node (lf 11745419399) (lf 8117414157129253093408) (lf 11745419399) (lf 11745419399)) (lf 8707854109071898083468) (lf 7852564533) (lf 92369580261406)))) (node (node (node (node (lf 548883) (lf 131956428636256) (lf 548883) (lf 548883)) (node (lf 26941055082509) (lf 130852622024736) (lf 26941055082509) (lf 26941055082509)) (lf 14430150867) (lf 8389615675)) (node (node (lf 9887652997285959254020) (lf 8191147077034557440008) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11363716799950966136868) (lf 122060555403356) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 12839492372788973043740) (lf 3514795)) (node (node (lf 85232590957989897477251082) (lf 103363488743436) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 95507501207548606221221916) (lf 8191291226307494019142) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 13134604253569890156580) (lf 3244369)) (node (node (lf 35736342732825) (lf 8191147086930162090010) (lf 35736342732825) (lf 35736342732825)) (lf 1630403) (lf 110621361578709332567638062) (lf 13087653934))) (node (node (node (lf 1089541) (lf 6862999537914772619308) (lf 1089541) (lf 1089541)) (node (lf 130304812884133) (lf 7231970443788607258660) (lf 130304812884133) (lf 130304812884133)) (lf 16443416773) (lf 16980598973)) (node (node (lf 1269907) (lf 8707854069482969071624) (lf 1269907) (lf 1269907)) (node (lf 1564857) (lf 7674737344151785357360) (lf 1564857) (lf 1564857)) (lf 69825364418591) (lf 3408153)) (node (node (lf 51131384602653) (lf 130851279847436) (lf 51131384602653) (lf 51131384602653)) (node (lf 139100905971869) (lf 8707863116264642429008) (lf 139100905971869) (lf 139100905971869)) (lf 1612345298024710182) (lf 3318163)) (node (node (lf 15235063971) (lf 8781541976481743814682) (lf 15235063971) (lf 15235063971)) (lf 1035945575395639430) (lf 62129722499121) (lf 17047249022))) (node (node (node (lf 1105927) (lf 7674476113383164837896) (lf 1105927) (lf 1105927)) (node (lf 131404458745999) (lf 103365904662576) (lf 131404458745999) (lf 131404458745999)) (lf 15101255833) (lf 17114718431)) (node (node (lf 5838675991) (lf 8117261023746805940236) (lf 5838675991) (lf 5838675991)) (node (lf 12416622761) (lf 130853695766576) (lf 12416622761) (lf 12416622761)) (lf 1585320401457348688) (lf 3457321)) (node (node (lf 121508719763613) (lf 7674737325460087685134) (lf 121508719763613) (lf 121508719763613)) (lf 17114341567) (lf 16846282987) (lf 3162479)) (node (node (lf 8412526037914533249156) (lf 114359947362336) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1925259) (lf 2056419) (lf 963877535526600768))) (node (node (node (lf 756688309476966532) (lf 87970057289736) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11216124835161333678124) (lf 114362363281476) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 6376087579) (lf 16980582641)) (node (node (lf 1261038684137005064) (lf 8707601870102859120652) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 137451705696443) (lf 108864805060676) (lf 137451705696443) (lf 137451705696443)) (lf 15101304993) (lf 3375425)) (node (node (lf 88521357582479) (lf 7305649328194964455450) (lf 88521357582479) (lf 88521357582479)) (lf 106115691421857) (lf 9298240007368016167116) (lf 3391869)) (node (node (lf 10920724719606218145828) (lf 7674728328156437577760) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 5436465167) (lf 16712114389) (lf 131951999451166)))) (node (node (node (node (lf 1335429) (lf 8264916047727113371672) (lf 1335429) (lf 1335429)) (node (lf 59926672416781) (lf 120957285662756) (lf 59926672416781) (lf 59926672416781)) (lf 1744981) (lf 16980598971)) (node (node (lf 7527046286980775231620) (lf 103363220307976) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12685090997) (lf 1818718) (lf 12685090997) (lf 12685090997)) (lf 8265136760400524181660) (lf 3178765)) (node (node (lf 8043618172539944263818) (lf 8117450174931155845132) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139101174472891) (lf 120959567364166) (lf 139101174472891) (lf 139101174472891)) (lf 134706081079493) (lf 3473749)) (node (node (lf 10625756950164884652056) (lf 8117414153830718210074) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 6778691653) (lf 140203773485287) (lf 14228676692))) (node (node (node (lf 4630618117) (lf 9297996777246626889772) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877965025420) (lf 8117450188125295378468) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 16443416773) (lf 16980484317)) (node (node (lf 12147990681) (lf 130851011411976) (lf 12147990681) (lf 12147990681)) (node (lf 1564823) (lf 8191291214212866113584) (lf 1564823) (lf 1564823)) (lf 140202833862815) (lf 3162395)) (node (node (lf 121506840682651) (lf 84671925010446) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362592315) (lf 8781713142954398154832) (lf 4362592315) (lf 4362592315)) (lf 130857387704518) (lf 3514795)) (node (node (lf 55528357437477) (lf 8781587012478017601562) (lf 55528357437477) (lf 55528357437477)) (lf 5436383241) (lf 16175194289) (lf 878300894926897196))) (node (node (node (lf 9597689991) (lf 78074452492296) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176731410574) (lf 120958090969136) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 123159665344664) (lf 140203773386943)) (node (node (lf 14429659287) (lf 6493974566855176880140) (lf 14429659287) (lf 14429659287)) (node (lf 12953526425) (lf 107764756545596) (lf 12953526425) (lf 12953526425)) (lf 123710025212113) (lf 3326257)) (node (node (lf 121508719730829) (lf 122055320911886) (lf 121508719730829) (lf 121508719730829)) (lf 12819226783) (lf 68727060930661) (lf 3359091)) (node (node (lf 6912548903) (lf 130852622024736) (lf 6912548903) (lf 6912548903)) (lf 15906513101) (lf 8389599349) (lf 1080987063388209163))) (node (node (node (lf 92369178402950) (lf 8117306057544056471560) (lf 92369178402950) (lf 92369178402950)) (node (lf 106114751783085) (lf 129755526299716) (lf 106114751783085) (lf 106114751783085)) (lf 16846151899) (lf 16980517057)) (node (node (lf 10268893321) (lf 108861046964236) (lf 10268893321) (lf 10268893321)) (node (lf 35738222026797) (lf 8707800059272789360708) (lf 35738222026797) (lf 35738222026797)) (lf 15101206689) (lf 3522881)) (node (node (lf 122606218076303) (lf 103364428267546) (lf 122606218076303) (lf 122606218076303)) (lf 106115557171377) (lf 9298240007367613317292) (lf 3359103)) (node (node (lf 92919941079177) (lf 8707745996286051516448) (lf 92919941079177) (lf 92919941079177)) (lf 7449862223) (lf 16980549813) (lf 131952670539816)))) (node (node (node (node (lf 1335431) (lf 6346436651858344083484) (lf 1335431) (lf 1335431)) (node (lf 59927477723149) (lf 6936768495413189017636) (lf 59927477723149) (lf 59927477723149)) (lf 1531287651155091524) (lf 9372081034554964132026)) (node (node (lf 9961593105863866925062) (lf 8707745983091911983112) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16443220149) (lf 7231970450385677025328) (lf 16443220149) (lf 16443220149)) (lf 9298167940976408625308) (lf 3293453)) (node (node (lf 18143888236557) (lf 8117504218126684389388) (lf 18143888236557) (lf 18143888236557)) (node (lf 139100906021037) (lf 129755660517446) (lf 139100906021037) (lf 139100906021037)) (lf 1099008066820260036) (lf 3408215)) (node (node (lf 106113677893785) (lf 7674728324857902694426) (lf 106113677893785) (lf 106113677893785)) (lf 1026937276495052932) (lf 1080995317913796782) (lf 15033983072))) (node (node (node (lf 11074084997) (lf 8855446060660679245876) (lf 11074084997) (lf 11074084997)) (node (lf 61026049777679) (lf 108862657576996) (lf 61026049777679) (lf 61026049777679)) (lf 14430134471) (lf 9335178535360133824700)) (node (node (lf 14295670941) (lf 7231763265011608305676) (lf 14295670941) (lf 14295670941)) (node (lf 3825639449) (lf 8191345257408394657840) (lf 3825639449) (lf 3825639449)) (lf 1144037465621479582) (lf 3178785)) (node (node (lf 103914386186381) (lf 8191093037137563779086) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228341807) (lf 130856648556636) (lf 4228341807) (lf 4228341807)) (lf 1071983720075411622) (lf 3539301)) (node (node (lf 88255274414894044026257412) (lf 8707863086577828479002) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1679555) (lf 132507057660081) (lf 1080958477897957420))) (node (node (node (lf 10134610055) (lf 7674539163777948139528) (lf 10134610055) (lf 10134610055)) (node (lf 35737416622125) (lf 130853695766576) (lf 35737416622125) (lf 35737416622125)) (lf 136354475966616) (lf 17114833121)) (node (node (lf 14429708439) (lf 8117288045344570212364) (lf 14429708439) (lf 14429708439)) (node (lf 9150449853405299277976) (lf 114361826410556) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 15101321377) (lf 3359031)) (node (node (lf 52229017165851) (lf 87971265249306) (lf 52229017165851) (lf 52229017165851)) (lf 35738222010401) (lf 13429788193594314408036) (lf 3424633)) (node (node (lf 11342766215) (lf 8117360113933724549152) (lf 11342766215) (lf 11342766215)) (lf 13758931085) (lf 8389566565) (lf 1135039060579942512))) (node (node (node (lf 221195) (lf 114358336749576) (lf 221195) (lf 221195)) (node (lf 106114751766697) (lf 1622086) (lf 106114751766697) (lf 106114751766697)) (lf 1810525) (lf 16175079617)) (node (node (lf 12416393353) (lf 129751768203276) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860077) (lf 8707854102468317904964) (lf 68723570860077) (lf 68723570860077)) (lf 15772475619) (lf 3227973)) (node (node (lf 8191210140627843104918) (lf 120956614574106) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288670369) (lf 69826572574823) (lf 3506559)) (node (node (lf 101716168319113) (lf 8117504229121800667168) (lf 101716168319113) (lf 101716168319113)) (lf 7584096337) (lf 25233924212) (lf 139649520484396))))))
set_option maxRecDepth 524288 in
private def p19026 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b8638283bc855b1b841564b6187ea01f45b04be580820e725eec38d17b92ef62798bbc8633020418c4bd9868a2f62176c38d05d92e460428b90822f021408b4113810a044a08cc0850231046e042811a875f0e3c1d743a9871e0ea2054c083015104560428114882b0e4420a40978102025a048c08101210e6e1c6839a87570e3c1d545038726140a1d0c38d07410e7e1c6839e873b0e341ce40a38106028a04ac0810129024e040809296a70e345f24751871a2d4a396c7510e59316e02e8c5981f200f403840fb857603ec14c80c098af0e3c5f24b8d87b62e323a9c72f0ea531561c684290741314e0208be387b60e345f14c3980b2016c15d4c258a86163a60ec01d00dd053604083e3029a307203cc4170872038c22b407780ee004403c4ba7871a0f6c214804d073513ae1ea84eb08110936312848c814b020c030824d0149279e2f9863e92cb0b3c060496192c204ac61c496191ba04944b246e3855a1be4371490d8d0e309434446b98ed61ae2392cba70e4923661c683d3073523264b088d91192048c486496192c2047c096899692c3279c093896098a3085c47946998ed61a62627c1c50409313610b8a68982f085c60b4c4b89b6100a624c38d009a0e725c4c3d91711311e2388496988b0f042024c438c4a158a4b3cb7104dd233e328824f0b412316462812b024204bc46748c592ce04c409488c492cf237c0928966988318841884b8381022e0a61fc36104dd30f62168494987704140d4476181fa068a3a1c7610e851b5e37686d6987304844664c37891630d6608870c83371a74361819a8e671d7c3994c3383ba094a618c625162d30363278c0c8a9b153c2a685d2814f020c0534c2f86c2066238ac011003e08dc0e646ad8d5a1c52276c3d509da1012616c8a303da28fa615c5cd0b9e18fa614c5b5184f193c2d04c258bd618fa611c3531843185c1774c1f8726174a60ec03b0125306e5f581a8983313dc2044c17846e1ff260ac05716f5304e30d82ee8d431bb435046c38ea21b0a608c76b0e49303e08382ba981b137425f4c0b88e2193c26c84be980702046014c09825e1232603c085015e2e42602c0831807015c0514c018062022a5ffc6d50e211aee3a886ba97fb16dc2d04bfb888212ea5fcc04100e918be31786350ba52fde304845c97eb2fa40454bf381fa2fc621880c297db18945f64bef81fa10c4057804b01852fb610f81310ac62d740464beb86ea0e0415d4be996ba158a5f3c68b0b2a1a1236ac72f0da92f9602583db17c710d41cd4be182de05c415d4bdf83ae2d1a3a5c72f0e950c661ef809685db01341cf41c186320a841768049038202bc0164bdd80820e7a5edc2db040d2f6630685830c852f5e2da840897ab03f40d548d791ae049c4ef4bd385660abc0c247098e120ef25dbc6a10dda1c4a3acc35305d91a563ac86948eef2edc3bb4bd18d4a1d263b58748979f198c22e4bcd825a26323bcc7790eed2f2e237816702191dd63ba808a8dfb1dac37e4bc98d6e1a5a3bac6a10dda1c0237bc6f70df21dd2009c01300362f1e08080708dcb1de43724859824e21625e2cab915620ec45544bc383c214ea5e0c023002603f40614bbf820a01c25d5c5dd17552ef61e284049777110425e44218842174a5d5c2c117552d5e07e80c08e3b0d642ca81dd04b51b761ac859e8c07180c5db871c81a303445ab468d8d1a0a4a348c6910db91d8e3b180ea9773176c3014bb78ef21d6a0f9c2c903e52ed646a88f90246231a5d9c6f30ebf1d843af4bb1824e23523b1c68f0ec91b6616086cf8bba1b620f9c1f30c061b3c3aa8762975f15ac11b46d985221a3636c868d0eba180a5d6c2c90bba06d45d5c603051e2e8c3ae418186b605ea0bec17d056e06025d4c1970d322e9e3b586c0974b1a4437b4b9f9372249408f8a068eaf139424b474589f6147a076cb9f01d91ac63b086b08d5f1d543a246ad8ee21aba349c6ad01d1172634987570b912e8e3b886d88dbf1a4c36f82ac97431bcc366c7610d991d063bc8740973f1ac43b086f2973b184c2e946b3820a01d2347c68f0d652e6e30c85d29733040403a4b979422297410e88f0949f087c527433f867e2e5630782e284af1de438e425584aa0ad412b4b9389d203f40a481aa972311cc08a4b8f8bea18fa294c1e50a0214e2291c5230b9a14a25c6c435092d2e2e16c8206971305145c3c0810086024a5c2c441075508c6040823107ca011404a46ff8eb21bfa5c1c3e30086054c0494b53808e2d4a1d6c38f07592e06040804707be02525bfc2d505b206a25bec223012908260f0853c840b0814158820896f7020c0524b7983d22dde27d853896eb00d4107808b16e709b45b8c6990ed61b4a5aac08301460294039807101be0d5c16c8b548d8f02043634b6f8d3a1c9e3a8872696db16fc2044b6b847a027a5b4c47907a106f601a81bd01152d9e3128564811701ec045409f80fa027a5b2c2d904051c0e3b4870296c716ac2b04b6180aa027a5afc6970d471da435146b78ed21ada5aec74b0e5e1a7a363c3d9012906f60de869b0eb21b1a5adc3c308090aae15382ab06c92d6624185e10c511cd639b873496af103421d4b5583c20aea5a9c3df07392d4619d818d06d12d3e0f4853e969b078429c4b4b8892035c22f450d89f214325a4c2bd05ea0d8a5a3c4f90a59) (ReplayFast.packedGroup 6 0x2ccc1d88b1e9ad711c425d4d69824a1cda1d0c0470741359e080845e8837103420d4d65871e0f426b1c11f0aed358603183aa94670edc45a495987ea2562488c027039d241e0b38c5e90730554062415787c6055c04b47f987fe1fe241bc51d106d2026403880b05ea202241bc04d074120d654d821f14cd20ce1098a4f14b920c64188a33122120c64178a4f11e120be515890684370bf410d88ff0432287210dc2fd0436087c47242fd85fa20e441982f5106d0bf6417883505fa20c2417c2f9060a20ba6afc037011535760a78aa38c761262519c21714551cde35b86a307f21cda06dc0db0059287e10f821d143d28ae5198aa3043228aa519c213041e28ca488c8e7122223be10688ee8137014404d40a187de0282473c217042208544734d5b8bba33826acc1250119355e02480c09aab02b4060495987e225626a9c54307da1b826a8c5af080132160288c850d2d2ff63278bfc9a9f085c2d585629a9b056c25e4d4b828e0df40d247698ed204326a4c03b00e1351e23183eb0779351622583aa893f0fbc62f449989320f0424f4d43823e085c0464d4187b2101a69fc0dd01a601c269ec0371a0d03de038807303ba03da5f4cbe9011d34ee0208ce49a732edc20040ff81fe34de14b80c09a6b1a7c354808b00020272699c1270aef00dc044422b87ca08aa2b8c571078615da698c59303d214e2697c1dd0405045e23c811683c700b40f182ba97432e841b44d2d8022007c0e8424f849e05c405342f186920bc2243c5e1090e18a2695c06316f534a602e83ab089e01c21b2c33d06c9349e19d83649a4b0f4c5f24d23858e18045d983649a430f5c2014cf380fa059c2378cf30139347e23883d09a3b00d410e808a9a3700040444d1986b6196268bc497093e11843108d158dc21d1c2b146f9808a1be265fccbf18c915ce1e585728d971cac3654d138796125a688c60117660d8a687c4d9190d34360218153012d342e09c8c649a1300c4683c12d01113416099816d18c9340e1c181aa8e271aac3894d0182ba027267fc64f098133f623483bc979705cc5e54cfb84da028467cc6a30da133de1fc8165014133d63518cee99e71aac3844ced8bf633b230dc2ef0c360f42678c61705e1144623b84750a2100e601c850b073133be02a83f5013933b60e482a09807300c1ab8c1499d712cc21c83aa99d308f40504ce78232308c08a4ce580ba0eb43a783aa99c701745c2c38f17092dae1fd8b6a99c30b043004cbf86a60462115c22b0129145e0b284c9197d144628885170ba5337e6498cb719bb1aac3944cdb8b1a1d4c3544cd982ba317a0d8c1e50a0206c266bc50b0211335601e843518aa030c06485fb01fe0a825b1c4d5092904262a18b6281ef042407b82ba99a70fdc3704cd189aa125a649c4c91925304e09e8415815e0462145c3d1182604620dfc0b1088a1052006c0ab001a032414581be999f057c237810c999b139c24a4ccb88860aea664c76f0235331e02583dd19191aee234815d0d760432662c54d16d1330e08180f50575330602482a0997f32dc0cb86c30d4d32f601e8b98969304f45a44cbb807e01c265cc067057532de1fc8165013932d60578cb3807a32c62168101018510f621e8414995f01541fa815d023e32b604e8b5f01112da60428b68995700ec0494ca9841e022a653cca316c1329616a82028bfb03042fe80c299471a9434c808a993f030406185fd054131261c683dd07a12fc60258bf081970f74065445388a606aa28dc3f9193d06f605884148197146c62440c5819600540624007800e06f2650c0630eaa2dec1218be106fe041e08381aa86a30d446104bf380962fca64fc167013910461ce839b07a2144428b841108ee174a64ec2db040532260208c889937010464cc1051911325e352869901191abe1158b808c331a2c34486130cb10d561aa86190cb10ab635782ac992b028c02f82ba98ff0fec63f45498a961524217c423085e174a649c46309151c063808c918d420222647c041191b10c41cd4c8b808a088c0484c8980ba01c2643c64f0975036606c80dd00593216351809c8d771aec353809c99070074038444d889a0eaa1d4c44107513206082807698ff01445b541a18706068263ec383035131ee0998c6498f31694260852b18ef10e41d34c7588c61c22639c063047602a20d6c1ad00591ba6374878098e3158c637c3bb091931b60998b488a3b145428e85d298d717b427d852081f7012407d4c69808201740394c678d6e11a4086800f0dc13196057811498c700c40444c5587b6012c62a4c6184962dea62fc0510139317610b8c00981f03c46074bcb8496029a5bec051013d1bde37b862896ab018c0544b49815e030a3b8c4bf0edf18641aa82ee8ed708f45b0473782ce1cdc3b4c0050139163e2a1823d0b1d07e60fc820105751d5603180a28e9f015c5aa473d842a314239bc07f17951be60408b7c87330e241cc43a787160e9a087c07f021d043603f810c814301f4050409b80fa026a04ec07d01391bb619b8b48811301ec044408d80f60232047c07b011d1ba637c86e88d6b1be435a46bd8dda1af2355c6ed0d550ef63b583bc8d8b1dac36247198e6e1c6239dc7550e791cbe3b8876e8e571dc439d46e78ee21b9a375c72f0dd51b863b486e08e0f1da43a747058ed21caa1dec7070779)) (q (ReplayFast.packedGroup 6 0x1b12058c425016120e621688389a3f18b43198d1e9c43057c23784b4887b14d41d740b1816210f2138c15b031609c270fc1af0a0509c61388b549c33011470c45638a86158a70ec2150c4a31c60978c70882b04e420a47398a1a2d1c3a087389c370c145d54e19845a07fa707c0031af937e6273880e9bb716b43d441ff82a20242079c03d01e602b406141f783fe07dc15d4d1582760462672c0d3057530fe10a8c3e985f057c6174c7389721a12621c26f02b631ca41cc29d107130be0908c2e980708546214bff88d22ffa437c063076e383c45a886f112216bc6c3444f8986113c25f46c58a8616ac68a400d8d721b140068cce97ff048c2454b33815e04ec0614b2d80fe11a46d68d530e151276239849c964f02bc09c80c291db02bc09d8d568e9f11e46ed45998a1608442b043e387c61d3c490859910f32c441d988a88e9f0edc1d888a31236166602b803b18050f8e03183ab075a0f8c2cc89210e9e06cc10283950a462ccc55c88a90a1607b43fa4599876e221403183ad07561d3c47e43e390f22c9c03183ad1a561d541ab81e904a616641d580df1242291447680451c1a02441f1813f02fd2c9e50188ed80c60eb41d58ce50e9e00fc4764a03876e221243cc20b00c60eb41d587551a56037c11d81e906ae094c2cc8e1b10f208dc1f183b7116a21bc707889711220fac26583610b5e2ffa1f1c15b01062b7c7068b2d02fe0f8c5018b3315722c9c392c12f099235e43928c2e87c70f8c6fc48799c320edc43c88529c3338644904e1b80c60eb41d58ce50e9e00fc11a4879845a21e270cc22d1489385e0958198982711cc6094e15825604c44ff4e139bb60562708c469024e12326dec3c1079615d20b8c24702e202a222cc4b70972116224dc3e10c7a126c1148dbc9c1f2e144584c93825a324a706c8a907660a9c5884271847609c2705c0af0276012414e80c89c13015c62c449b8796126a6c3c4cb1b0d381e34c8e058e1a3622701cd39011138060b980a69bff0d246104dfd8bf60a822e5c5cb0b9e149264acbe1192937ee06f82ba9b0b087c6c24cf387f233ca35dc1230d751d3e01d874e98cf01fc63343078bbe0c1a076c18b01d92f260938bc88b1f16ac2c74bed80f62fb26cac1231b2936e62718db89ab3087c6ac483385e620ca50fc217143d293e10b8a4e81ff00f407f4d2f85b634ba6e2c33d1b950d061a08dc49abb13bc6ae443d88ea10f2646c04b191934361f18d0c9ba30c946e84d71808e35c21d0c3df074136f61f08dbc9bf311cc6b24cb5827a32d26fbc0d3030537d61a582589be716ac2c644b388c612ca2c3c587096937c60ad876189e61d8269bc1031a6d37be099816b11920d240d24ded807a03e463646dd8dba16726f5c03d071e02140578d99005913ee27d8b4c9bd3303c69b4d8d809236326f3c3df0df10c660238318980f04f46034cd78422335a5b1c47116c535de2398143093931de1ea8d76897b14ac63b84bc996304046584de59b5a2edc6da4bbf80ae2efa5b6c3d716d9378e5af89069bc3014465b476d88c612322e4c5c90eda18a260fc391183d377e39d850e87e30e2c23183f10dc1341623c8d049bbb0fe4675473182ca0fe426484630e61376e057811a99a7110422b4c0587f20272374c4f308150d462318cd281ef015c60280f718290c7e18f835085c70d0430882e30dd2190a464c0af022506b61c780670359231646288c8895312a40684dd983b216045a34307860e15743134dd78bb20b243004dd585962ee2076c0cd058a03b46934b958dca2e52670c3630bba33826e9c5e3052137461668dcf8bee0a826e6c21d14290b9630782e49b9718343224ce197663382642cc8518c537263bc86429a47175c6914d8b8c5e1a125e4c4691b162f240464dc78c76126a6e2c6110c892e861618ba103dd370e16985f1054118e62de86390ae937063bc86c89b7f08a42ba4dbd8c7a15d23cdc79f0f3600b207bc35701ed0436001810c9b7710b422b4bc7807a2f1a5b8c27316e202326dcc65302ea12fa398c731096536de16c82ba996300f460e8cb097ff10045ff826e9b6b04b40464db384da0b0c1374ca9806a32a26d8c4430a6a0aea5c3c139170d36be63f823d19f1241e1fc890699f333e41364da9808a36a268fc5d30a9a0e4c68f4dad899a10026d5c045045a02526d4c22d012d369e2c985c29b4b018c3aa83ab02b610e42594da389e610126d0c4411ad530d661a848c9b3f092c6954d9d80a6058404e4d9b820201da6ccc01f0a520eb26cbc05d07591cc639886ab01393656234815d021d364e01d86c699572dcc046414187c605046554d91816605a408a4d8f829602426c6c29d0395362e093810c8a332dbc04645138a32144c2e94d89898e361e1f584008ae70f042b94d858c4a150c5f4452f83ae13e42974d8380c614c41d64d8187da16a42004c3b89e630ea6bfc4db080935f62348123021935ee01d8d709af304bc26484630499300e60a8c0301ed33ae23187050d46132465b8165009e33aa6bbc4e5080935d626b84049923085c045405f814606a402f806117d51716278840a89c312346488728883f0f5c27084198b76100a153c063170903be20f85c50831039e07782a701cd35ce1ec8caa9973019465c4cc1818a02bc2f882d31982030a6b8c3df073535be39b86969adb) (q (ReplayFast.packedGroup 6 0xe62736c34b06ae30ea67cccf9013d374621888d89aef11cc09e849699ab324c0968cdf0e52000421ac6a11a0d0bae23e82ea86370104057813d086a335418d8d7699a32e4c0a48e6d1ba229121d0c50507412f96238842919a114860208be5073617e427e85209d17193c2d24e89847a09ba208c38d0022006c2084e1388f2303208bce13022d359623c80851ac93a1e2d686a30e1636b2742c05d075a13ec0394e83806e0e2403d84690dc21a5c7394e818a8616ac6014e7f8b5630fa73ec3411cf71ddc6ad4e7981fa334a70ec4cd0b5e36b43868c110e9238726d4cb5d1b6910262d9840898df00c40474501827e36a20f2c1e50a0214ea54fc15d19dd1596046869f0d3a1d2c3938c6f0ac90c6e0aa80af0636304a149c2bf052528be54f8213041e28ba54fca9f0432288273bc049053a074206ac0d301aa028a73acb7b06ae028a739c127011139c60928213011d30160288c049cdf018c1d64e6d829203f47344e6b87de2df2734c42d0189399e1dd848e9ccb10c46b84e6396be15da246cc1107de01f4266812308d236b41de8553091939861f7815d18be1a8c38586a51822014403e84cd024611a435d8dad091a003c2a983bc9cbf33d434b456196ba158272ec4311c1539362658b029a2b141420b839e85d702bc1758d14825f04bc7264e5b86a21a5a72cc21f0ac914e627f85389cab17ec2e94e4f9caa393a72bc3b314e931061ae8c409cab0ed45444e53823e26820ffc04303fd2e061138b809ca3105c6b846ff8dfe1a6a2b8c5bd0c6e15c257ac3b515e9393e07b88849c9b18942484bbf80822efa51cc919043a28e2725ca610432284a0ffc22703fd39261d88b209c731c9c6bc46ff8dfe0e62470c4cd098e23826bec90f0242238a659c12d1af92db65b68a1a98fb041427a8c7c95c30554659449b82aa126a3fcc7f90ff926ee69c808a90c338e4544485990b204b408f88609337266c09281311375266e4cd812715c1391e19580c69413051c67f49eb93d604ac0988a0893d727ac0968ae0949710b45254e4587aa11cc3abc42d0ead321e0a38c8696db086453341e780ba0eaa0f1c1e303ce0aea158c4f316d9096e158825a9c83049c39b425b855e096a706c14706f606aa669c4df19a5311e26d8bba89af135c6234d7d823e26ea650c0af02660302643c37b19fd25ae504812712d532060ae8d7c86370c6c064485990b221b2611c1fd1b3522560b28cee90e7017465e47fb869e168213cc3530305091612282788b9b04ec632436d86da30e224ec5c10b8909e612482ba848f169c2754243825604b444a41fb89b6102a0fccc071826308c24e417189ba321a054c47909ba2eea003c00703f6090c02b8171015205bc0fc4243800e07ec6958e43199e21e20fdc00703f6091c1218c81040232520fdc007048e092c1218279199e15445018e0d10f21d5403183ad02de14e415d8c0f0b9a173c1bf81fb0cb213d43048ca108be1a1416f832f092618fa13ccccf000e091c12582430706280c706887909ea1d540b782bb0c1218644398551072a148c13c8a030ff507e60fc8c809c7f22141d98a7e81f704cc07d4e33824e34144314cc19982117a715c01f002e01c2439c873043a0edc50a4cff89e62f5251fc50b143512261dd848894630f04203459b81fa05242168e2b148903ee05780fa800f33fc003821d043e0e0c27a810500ee06ac0fe81471461001e67f8945020a0e0c6678e33006e01dc0f584f5035631f408e808f0d2e1a8c62d815b0b362a241d88007147d166e285859b076228fa003c3ef000e0272719c1fd190133fe5018cfe9b631a2c34386090ca2361665c83ab1b620eb26a9ccb9170933fe5448ccf8b821ba22b0c5430b521582439c21d10e530f60988d849843092432885a28137056c11d809a97c30efc204442b8866117a210c42b084103de01e80f691db0a744764b7587aa139461e449d827a12723b6c4c90ed92a8e0aa8498949705545514a4589d210b424c4317862e3082519c0fd09d2052424c81a51ba20312437c0fd085a38ca3fdc59b0ff506be1c981af0059166e2858a448a8b137467f403b80762a22236c54508da1b822bdc11f199d10062bd84b08077296c01d85af15350f8e3bb8642807700ec1d883b7006e01ec1c4886f07c6292c03183ad170a14ac5198c910d3e1a5c34c87530e1a100445b88b107da150c6a98e411b01100603183ab08862e141d688b10a6a0fac20084c517d634ac2cd859317c21a22519c3b107c628ca525c03b076e0ec443788a307c700dc1f1810500ee07ac71f8d2b04762dd4525821716e72dcc6484e3f83d6015c01b8b1f042e324434f86d504da08ec5bd486f807600dc54d8c910d321c3471f886f1c7e390e1d883b7114538fe71f89d49c83128c2c54e3f807600dc54d8c910d321c346c38e3919c62a5a71ec101107138ee080842d08bd38e61d88a7e97c310fc22180630c12181c1d6854d0a6a233c15d4b5597c22d5271bc21d142128761078a1c9b1f01146c743e3807e2efa01dca8907c623f41db8e370076221271bcbbf1109069e5f581a6983713d460d48138a46204a6c7c22d1b1d38d610a86250acd38ce0a480c29c6303f4717c147053a0312716c62502521232715cdcf018938a61ae83109c4f150c1a84e258a860fcc3704e238a860fcc1de46c58c4a) (ReplayFast.packedGroup 6 0x31145158bbd071a01046928c830846076c61c820306922922225c10500ee13cc0b68e470816117466785d103ce16d410485bb0cfa19bc22b85ef16b638ac2998ae50896086c28183490a4607140e382fd106633322e8c2b90ffe34fa299c4f3081604140b6881708b9112e279840b020a01dc0b68ccf0b76117433e866f08ae17bc5e78e4716b63114572821b0692187c13ec4250ba5086e0d5807703ee30e41508d490472038410d416d89e6041413e816c88572874493427d8c0e10aa0b6c15b09e6102c2d38c45020a09f460a85b50b76333c0b68609089619bc33e86630356047435888291876306c299882b10661744362803711b220c45f48c3115b9236601b808f0d2e1a8c67789448d8b04cc1f9ca6d071625e453886c507e60fd44a645d18ba22c1a415c04111b114ce08280771b2e32645a685330fff00fc10145d1806e0e5404381050356047422580df087211242e8851f046e20cc3ff808f0d2e2f1c381804f150225641d38b450b1220aa666c20b1b2623fa61dc3d51999306e5c488fc9063150c54146c580fe11a45288a610d8a29e2414c10509e6102c0b688178cfa1dfe0a381aa8d6313cc0b68609188a36e4269cc3918b112e650e8927125905b666784f3081616ec06f8c45020a01dc515827d177a061c1fe806908be103c276840518b60efc1ec8449007a2f1c250816d1b7212e40ed8c3903ee2fac0838685028e0c8411c8b8f0c1620c426987ff0c8a0d041a2882889a71df43bf86b10e6a039c2698816856f0ad415b8c1a86930d241a98c3a83030a9c0c0449b89ca126a75ec1dd19c93aee01b8c9093770fbc4dd4dc789de371a75cc5311b2d34e669c8ca8976f32445db8d509d6f1a8c2a186e100122daa75ac00715c93ace6488b5f16d5387e2988e1e9d630acc15781829c8f0b6416d845c8c57391c06145118a2231222afc62b0c62307a1ddc3bb0abd0c6609f82270631077e0ec8589168d035e06b81de83ab075413081ee96d30ce469141cb871a14845b4401783fa005c03b80b703953abe10b81090e8e1d3435186a116d600046484ead827a11cc6038cbf03053aae25a823b0c821682678c21103da33c26d7cd3f0305349e2da84ea8a6b019c29a83ac99e316ac6d74c27843a30022d8c5b1184d062616381891a4d180e0c78d2281a3176c30180d08def064424286f706c933961ab8ce4851f178c182828e97f301040ed8bf88eb311dc25d40e182221d6206dc0e101b503ae06780ea86430c8467843a1882e0e820acc0c3018e0a740ac4ea98a860fec38444e188c6131c2704ea796be30125fdc4dd17f5394e08f815d0fc512ce26484b296bb30045ae810899f308f41fd8cf8996712143144bb1871a0e4c2924775806e1dd41cc4b97871a0efc2ba8526942f295c1078a1692bf049c4af49179ca6245a524c61f0a3925ae0228090924f2e5c10888e491d732cc4b5482d9492249c10888ea905720b41cb882a943b28745cb4b9f973e2ec4469812d12d12ec65d88b9e9ca7394c4f84bb182462ec2752c4ab068e372a399c73309a53a8e0e1820298a32a846288ae49d3f024c11b47778bfe125e3bb8340879b0f141e684969afb0f0425f49e98146094221ec0670879258e095812512c525864b08ade81a312bc0684999933235f4469499993d22664095896893d3049408f89e895eb21e474f8af515dd3a862b4851e9d3f21e444e4e9d8aea147a64fc6250ac9259603080a285e3185c17841df875a11220edc1df03b51ca65e784ba8b2b01dc5158965193d094e2ca8252886b10d43944e9b88c636926a6c07d0d461b8404e84611a99328e01b8ca3196d066e684812d033512361f7815d0d76027400786a50d461c2c2464db782ca2e4206ac057014a01c40398e7501aa36da721c1c306d5076e0ed802c8b07176430045398b060d1430087770c8d10465c2841100ce14e41d44d678862359a6b5c50b1c8509660ee8258830313542388441170a2eec6b58065030115862b0808c9d33194c1ab84be9a270f0c6894e9789e210126a0c5c11a813a560b2815d137935fe1ec8d7e8c3711e4685841502f2140430d4ceb88f21d3c2e687709893151c6244c1388720fe40968cea84f3301c609813d016609e2749c11f0e6e1a5c6b14e9188f22eea747c3d31afd10261eb84089c87087437f4e1b9ce6049c6b74dcf8372386a1b5c2cf1b9d0d9e16782ba85470dac15183668e2732dc3898d869c6f07b450d4a69947e2b5a083c4f5020d20ce4198a6886370f6c18d4d75842e38da519c42d146521e672188788b1f0fec2c74cbf815e32fa149c5e9052511d61ea8d74837f11d40df4a4582922912145c0850515305613e8c149b77102c2c884ba97af13c45eb4d1b89ca36ea675cceb0e621a5c68d4e8d882e3352743c3e91d0e1daa0bbc47902ee3032736c3f900fa1a8c3708009196d327e03b8a2b193e070c0604c95814a093c64a41078702041a712c54307ee37ca704c38b1c49374609383fb02ba319c34b8d070002000c35d4a69949e29a2240c70d090236026a7c5431a9d368e0258dd099d30f4c6d14b9187f633a2059c06501660eac06f8b90990701040384a2b802a320a50ec2171439287e50f8a2a802f007c00b80729493083c10b8a4884fb3824279810500ee102c13e81dd1cda094237fc0370dfe023a380c0370e02)))) (q (q (ReplayFast.packedGroup 6 0x1cac39d86910eba1dcc14785830f221eac2f881c30ba61e343058306854b0f2403883bf0ade0f8c17f81dd00e60e341528df500762aac5858ddb15ed0a960d987ad00e21e8438c85df0af20f242ce87a30cce14343d587390e560a943ae8604874b077401083a485b3008403882ff05b2028c0ee807304a214ec12a43e380e2101a1d2c2d913d10d3e3d085570f510ce61f18d5a85ff01c41e482ff0b4207843d687af0f1e1ea43d18bd90efa1d0c3af8dd90f4214943d58d5b0f22071c2fd8bb085ff01c417f834f0ca60e9433287ad06721e521d2c2ff07260e441a7864d0ba619443d684050f1d0bfe03887ad074a19b4333802100560064014878f0f521e6c3d585d7089e078417f87a30942192c2ff875b0eca1d0439a8dd90f420ffc1c98391099e174c24185f8889f0f241c9838f0b110bfe2eb838d0cb20d543c981e10f4617fc3ad87410dca37643d082ff0f1a07142e541e187260e3c0f043a58f5a01c403983c90056006401080290f2a1e3c3d48263074a113c19c87190cca167c3d18be10f36160455e84cb15950ce63c787a904c60ce41e48393071e1eac25785899786167a257c2c70bae0d543e08792889f0e4c1c8844e874b1e3c3d6839307220e94227c64f0c96174c26e84058f2a01c43d4826300e60f1c1df802b00320084014868b0f361c642f787a3092a1e5c2c0848315890e963c7879500e21ea4131802100e60f241e383bf0056006401483a5106213d43cd87190b3e1e8c1aa85810f262af456582f9098e2a8431c8ac4874b01c42038073071a27641c789db07622772038c7ad00e213c41d2437186e208da1d2c3bf080a01c2182c2c10d190b961c8838f01be1122129c5e30bae1f32088c1dd16f501c60888393071e2f0c32083c9071a0064010838f0f461ac4038825305b216943c785890fb5094e3d18641072200841c78789089e035c3cc83a5095e2c62088c7df04a601cc18287af0cc619a438e88610f2a061c1c6802b00320084014838f0f561e6c3c782c70bae06340c88339178a18043c4878706c21d6c1ad80d30dca05ec085811105ca1e4a430c02b003200840148860860b094c3d7871d0cc6006401086b100e21eac3ca878f16d20c241828787016e1e42129c07300422dec0ee82530f5d21863ca879b03261e123efc66b0f5d1f763d58793058e180419b82f9172a1d6a3e2c391071e037c22484dd18e514961e483bf07260e3429285ed038a3a723e0c2f91a2115762ae87c50fbe1f022aec55d0ab615643ee483189ee2f8213ac30b175501ce0398281080e01cc1c7839317861eb414087a907920efc1c6883104ea1e342ba855b1ada2c1a418c7a30f520f241c6838f0f1e167c2c087db90622c22140c3bf071a00641c785bd0b820a04358878d012a07f443087da80e701cc35885c1080d01ce00c802100e507ce3c5825d07260e3c2db85c10a6e1ac43d1806903e506de20380730d6106d60d981b5036e1e446fe87a08a4b0e4c1c6852484a70d641294639829e371a0eac2c303a910661148638867f0f5c20c42ff85fe0cfa26bc3d509ad23660218b26906716a4596446d87ee11b2418ce49166920ae1c58e228e330e4c1c78bc2872f1e841cb87968db7059c4b4441b88361c6436d41d983b21e3a414c31d0edd1ffe1c9838d0ffd205e2fd85268fff17b428f46dd805600642f986dc8ff70d2c3fd47df8aae1ef23edca39160d101e1df84068abb1f6c2ae87de8f6f0e4c1c78593169d07ce0eb81f282db250c0b68a508a770f241c9838f0a750af63098c1e851f0af4147420d945e2424481820d11d114962f685248ec7056c656475799921682394c0fd018d1bfe09389928de3059465645f98bf21e5a227c3c7089d14fe02a8ca283c3078429f457f8f4615fc3d746dd8bee073a362c2f705ea1eda358c38d071e2bd2356cb5f1801123e10f8625011e2dbc24740cf819e0b2c3b186008c3f192434445218786148229ec3d70b76306229dc2b50a761b72288c51107ba0e7227fc53b0a7a13fc32b85a08ba3031c3158dc28b2b16ac10b8cf9047a00045b942d985b23af22b6c5d70c1a32ca1c2c34d033a0e12243c60d090d14ce13481ef05520da2281c2cb0d9d107630b863e85570c0c14886db17461a3c37882ab01d11036066833b0dbd03ae20680eb0d5a1072249c56d13cd0d4e2498b8e864304441a98320865b0cb472140e1863a0382269c03d0b29112e16a827f07090c8e1668323070910ae16383691766160a211c42909310fce0f482ba869316740f485a085fb0f741cd41e583ca14ec1c9802c856f04f4722427d87aa1d5a10dcc7f047a0fec66d420986c204ac5b8416d847a29e209ac4f3020a04d403b8b7f056e134a09ac4f3081631140828077182a05b40f384571c8e117420b85ef0cde19f42da85bb199e06ac08e87290ba2108c225820904060ad402d81851a9204dc09a842b0436243c3628a690dfd08260b6810500ee13cc723840b08ba333c2e88c4503ce16d4104866f08ae17bc5e78b5b1c5607dc1a4861f05fa140c13e42fd89e60414205807702da391c22e8ccf0ba207dc1a4816b0846112c622867d035604742dd85b50cde115c20b81e7182a14140e381c51b260ccc29982fd121e1bfc5ba83f28a673144419821511e1108e08284f300ee102c667845d0cde2f3c723845716b6) (ReplayFast.packedGroup 6 0xe44317810900e20e4c1c8814b0c2e174a0a5c14b00e205fc33787aa82ff05fc0748189033b1e3413387a883132a843c682f70f2505fe038855f046d052e4ea80bb00e6218405c80b70f3e1e5403882c7031a1e5c3c88bb90f12176c3ae832117461e4c17a82908213042408cc0710bee1e42084c0710bd61eac03886310c6a17cc2ea80731ab60c14160875d03662e8c11c829102121ef418087d2821306ec3c640bb803200a405d85fd00e602ec0d580710f0e0e4c1c8862f021103a60398794817702ec0388393072218ba05dc071078e00a467380fd118a1e1a039c07300e200ac00c802100521e5c08c818701d202ec33087850f5e19cc3d586770cf20b2c3d4879b01460ffc399860481d303a408c801900522d5a08cc07100e61e5c2fa80e90f0e0efc00c809302320c943c882f30ce61b643d5411987260e44084c5d3078e00a430b862d02322312074c0e900e219e43cf40e9821203a4038814b017e19cc0bf87ab0f0a1e443c9878d05960bec367417f80e20ca46ff410980e60422074c07301d2042605c879681d301c433b818900e619cc07482770f2e1e143d480a30f561e3c05f82cb0a7217743c840e980e20ca4074817f033e06241c98391033a0c8c2af82390dba174c30b8108833f0ca413f844b033b157c1b8418980e219843d7417f80e20ca41df8b87029602fc33082f10f5e04263c880a30f26125c084414b80e61e5a074c19d033e061c03987970f0a1e2405f80cd0f220afc07486b50ece04260388d5b0ce61eaa012c393071e009429b407380e601c40158019004200a433b86610cf219cc3d487af0f361eac16485db014614e43bb878f0f260d2c18b40a383ba052a039c07107260e340158019004200a43c580730cc2078408487a90afe19e4339879b0f56176c2ff875b0e821de405187a10be6157c28f40a383c21e8c03886610f5e00840ef8b470f1e0aa413d834b04b2191c0ee80a2821319dc038407380e219dc012866100e301c400c80211732094c119817f00e201cc0158019004200a43c587ad054a1e3c3db87a3021219ec331867d0ffe1e6c3d787950f42099416185df0f1a09a43be874317be15e40c4830905f20b643c3418984d21dec3978ba30c1a1bdc0c4878684d33a9413a8dc483132d643cb80bf1ba61e42084c17f046601c43c587ad054a1e3c129802b0032008401487ab0592175c300875d0eca1d9c3978735174a09a43ca81090f0e0c240c4878906ae0b343cd8be70d0a0644242862909a2182c2508658859b0c242eb86010eba1cbc33487af067a121c301879708a21e12084c0710f1608cc129817f0f5a0a943c782690f2a09943c687ab0bae0b24300875b0ef201cc01082cd0f3e19a43d7860d067a190c2bc810905f20b663c980e101460952084c79f0cd21ebc152878f0f6e1e8c2eb82c90c021d6c3bc860d067a190c2c28dc5023a09943c6875d0e5e1e0c1c683870c52189c23183510e8e1c8c084848b0a0a373c20b879106560e5c56b42cd80e21e2c11982530f5a09a43ca82650f1a1eac2eb82c90c021d7439784c50d0a0b3441484c50f2a1eac3c9860f066e2d64691879701722182166c2f305f21dbc3c942698f561eb42eb80710f160b24300875b0ef205fc039802b00320084014866b0cfe1ebc3cd8ea50f1207741a0879304d21e3416c830d05e60c2c3c38385059a1e4216cc60d0bae0b24300875d0e5e2eb45ac856d0f221e5c05f878684d30efc00c8268854b00ac00c8021005209843ca866b0cfe19f43d7879b0f560d1416485d70c021d6c3bc8ea51b9609d60ee878884d30c540708e9e84a705fc2dd86b0846701cc1c6838f15622aa40f2c3b31121077625084a705ca1e620e4c1c904e906de2ee830482ff01c400c8021036d052e2558788804b0f2400c8025004200a41c7834903ca1672067c78b0f5209a43ca407180e21eb4067814b02fe033c3d6807104a505fe0e2834e8297052c06785510f5a01c4039817f0472094a0bfc14b019e154403983bf003208cc04a414b82960bfc0ee80731949052e06787ad00e2052c292834e82970a9415982d902fe0ccc17f80710d060d6434580cf0aa20774039802104a2028c25b814a85b301c43d680cf0aa201cc183825384a61ea2152c2ff03ba01cc10142538ab61e320bfc071019e05fc129427587260e3440b425387920e4c2ae81c70bf62e5a0bfc2cf05fe07740398ea2819f01c41e483bf02fe15bc2ba8275019e0b3c67640cf877e01c41e4817f054a15bc292868304ea1dbc03987ad00e20f241df817f0ade149412982a505fe1a0c1ac857503ba00844f483a50f8a313c03487dd019d09d617f8071054a0f241df817f0ade1494341835900e60bcc619864904ea0e943d587910a061e1213ac39307223952067c7b10faa033c3e7417f854a09d417f81dd00e201cc01082d9063a0acc15782db059e1a0c34589e9096e0f8c0a5c073060e08d419a813f029605fa1f1c071054a0f8c0398795071a0e3c3d4878d04ce2acc55583b115750c7617f81dd00e609d41014307877e006418e809304690b6613a807304660efc00c8095051e1e32152c2ff03ba01cc13a8ca4851f2b9450f88ef105d09d63d6807103660a3c29281c5038e1eac3c682750f210a3e3d682d9054a1c640d9839307221e143ca87a10f460b142ef850d0e7e)) (q (ReplayFast.packedGroup 6 0x23f44ea823104ae032c5a2895b1d0e379c566423184620ec4583426387fa2bd212cc3b114f1095e1188b3c84a70ff472741e18c4a0eec0f042338c82168a0e5c8fd1706072a0f7ca7503c7314c44241dd820202bc09d8bf08397077447e89d503b62a4454d821b046607bc12983df14b60c6453381e303962a5a129c055099a0fa474385af049b3544389870b0d4633bc0ad8a9d1c262a5a0f7c9d503de260a119c1db045703dc4a2421b876229d20f9c625099a36b43868c110e9231c20f7c4cd1ca22a7c66e8bfe83c7225466e8d7883c3189460441b7815e32fc0db41df802a30720eec3b111fa076c1f28c8f14e9076e1da888480ff01fc67e41d38082074a0bfc17f17f9076603d84e107e2154c6c441d3886204045ee80771456071c06341d1820228ac5f840d982b608ec63c4019803203620e6c01917f1072600c81e281b7006406d41c18032186a0ddc01903b506de00c828a836b006466241ab80320f42016c0190059067e2a185a900f600d410e8d1d17ea1a5c34c84811c1106765c7845e82af089c0ab419191c2237a0c4c63b084505fe1e58c0c829711c468741198262093208ac133119104260b383f9024e32b2074c1531a1a020423980c081af00cc1cc40d3882e2f72060c019015e010c20a8115197e060c75880d301ba17f40e080c081a3150c2d5821a819f01541fa86bb000632ba05fc2cf038e37f205dc2c5081a1a4a05cc11f016f325c54f40a38146047c5e640a391ae25a204ac37d0d1501ce095821f011901c609686f080df39344fa402b95822cfc2d58b3c805308f4012c037194d008602a82171945006600c807107260e4433a865f01d20084295802b058e01bc2fb80290f521ebc2bf833d004a0d8c2af85d30c16185c32187930efa0bdc3af878d0b060622012c6f30ebe03a4012802a805301bc0748071003219d4039802880df0064038865f0f5e00ac010852b01d20064038865f0cea0cf4037819d023218443d487910afe0ce2037c02b00de1e4473d80e9067a00ac16380210a560064038865f0cea1ea42bf87930c86356c67085c70eb60c043a0878d0a5a0c7c0ec406f81d20cf40158791058e0bd4670402b803201c433887aa8053033c196819c804b0b1c3024021803201c432f8675004a1e8a00cc071003218b43198c1e803301c400c83bf014602540498331078e00ac1c8802100520e3c3cd80b900de15ac33787ab0cba02dc3c881ab1ab6185c190875b06a61e2425f82570f2e12a45a58798816f028c05c806f00e20efc00c8093012a19743d780730f2a0cc433787ab0ad600ac01480210f3617dc05b80bf0c7e1e143cb860b02963752037c02b00520064010879b077e0254049807117c202ec3c880b7065a01bc35840bb80e61e543d4807100320efc04a80930662035c06885eb0175035e0388019077e0254049833102320bd40848ade817701cc3ca807107260e4455085d305ea185c3c940b980e61e540388019077e028c04a80930662097437c822b01ae370c32d85eb0cde1e443d7841d0c7e2f843d4833d0f26182c05d40a380e601c41c98391017209743ca80d70bd619bc32d8be10f521ebc19e85d30abe18bc30586170f2602ec3c882d3054205fc051418983921e820bfc1fd0d61028e1c8807101ae17ac1c9825d0cde2f84317855f0cb61ebc03987950f52174c305833d0c2e1e4c05d879105a60a840d9802b00520064010879b014619143c08ba50efa1b343c5828705862d441b481ef0f1221840e98ce481af00ac014801900421e6c039825d00e20e4c1c687ab01a21e442fb82bd0d1216f428f87a1050217640f940d180e61e543d582c700e2356c3b38ba516a21bb43c4879306421e1c0c88303054502ee17a86ed15be2b9437785a91b9102e6039879501722f8405d807101a20cc406b8aa115be1ea4084c5af0abe2b9206bc0710176034405c8109030e035c2af811900e20cc43c986170642107424987890bd61e8419d842b0f55046603887930f520c7c131878e81af01c417a81190abe02e403880bb01a20cc431f86130f5201c405d80d1066208e40d982f50212061c0158019004200a43cd87af01461e441a080b7065a1df43c087850f161b345d282c50a65034605c807107260e440ce862f0abe03442fb841d0311034605c819d072201c41c9862f1542157c0848187017600ac00c86c501a217ac3ff841d03a205fc3dc40d1833a0e440398071072618bc55086c50abe00ac00c8689057a17cc0e880d102fe1ef406b833b085505fe180828f0f9615643e440d78f720c843d940d18f9a0c043e140b9821202ec0388393071e19bc32e80e902fe2f0c0cf807300e20f1c1c8802103560c840d484bf0172035c3d587af0f121e5c0688798835700ac00c802100521e6c3d587af0f26028c73e8790833f01cc038832f016e0dac0d481c7064200ac00c802100521e6c3d587af0f26028c3d085d90eed05fe0bf80e900e20e4c1c6802b0032067c2fb81ab1d4207320d5c0710bee19743378393072206ac2af85d30972182c3e187b50f8e1eec3de814b1bad067e05d810902fe067c0da40d1858e03420dac109003200a4394419f80e219bc03980b9028e0b7c0cf41ab87260e342b48526833f1eac3c687910f1606d40db417f80e202ec1988bae82970cf43ad877901461912084c0710726) (q (ReplayFast.packedGroup 6 0xafe2168aa2856b01f475b415980920562152c2a508210aae15f82aa81cb03943464209842608220e6c2b509fd016e02d81cc85ff01f475441c1810a0702101c203161e0fe44a7418580320612094c2ff026204a446541bd884a06f217fc90b132a049c56d40d381a6355a17ec41301b7036c22442fb92d2059c4e942518ff6094217bc05d0d65057e0af894913e605744d1415f84ea24e40af893485eb0bbc32b84c285e3018c15e8e6e85cb32e4172426784ce0c0440342cb8a6a0b2a0d6c433018903ee0248085015e06b407d4251869209442d042ef86b60d5c2d042e78bea2e72172cccb07550b6627a8db0859b132c43642cb9bf632e41d542c98c3a0bba163c1750cae130205dc18b01750b0e0a38de884ff09fc54442c18996275213fc2c104fe2212160c3b7198e29d215ec59316f50aa64618de111c50a965c2801100361442151c3ef0d461c1475580a085430144038429b824605741fc84c9185e0a4636086bf0d721a8c3b4427f84fe0a3e02e8bc6822f11e46be876f022d0a3614089d48517049c143cd6f1a650a0662d827f844229fa13dc4c708c630dc6c44277991231a429a8b6484070fac1f7895081e3012414e814701e235520ddc1bb040509d60b286da84d310cc14d80c684c739cc683896884b3083c50a4221802e2a220edc8a91c6e2ae20bbc0fd02ed06be04281ae8313139c0c441af815e0134110829d03b606bc28a8d2c84a7049c431424d8a961082125c21314c1005e1da80168467141473b4017802e221210dc0fd11d9005e10d81d3002d08ae14e81471aad08a608e810103be08a456a8cb5132508a60808e3d11da245a0f7c1011c7629140a486730349077e2188bf103de2f740e381de83df10c408080c483b70bac2178e0a83b3084c53541d1842629920cfc42f0caa1d620bbc4311c5d04be2348e2c81a70054488409f9182314c45f405789ea340a022c989111232d45524017802e0ec450d805707d200d40f78a7503a2011410e8219152204b42668d071c061a742d38727025e076a022c1ef14ea074402283b501a622140bb803501160fa46f285a7025a015c34e8727013e04be02084cd15360f7417e84170922188453382290a9215d204fc03501160fa46f286970d462254096803501161a5c3518cef16c20d0c03d8d9d195e1a7c375809f025e2a720bbc03501161a5c351889500ae0ed40bb8259116105de01a808b033e154434b86a316c208ec44a80570a422a5c5fe8a9c81a707bc5484045806a022c0e8805707fa01141da81d901a605dc1158e4f10ad08ae07b825312b6251c2a483dd083105de1f483b5025a1a5c02b819f0456215c45888b7049605dc5fe817f10c615040ad8c6681a7015c0e8804503b20ed4069824d0862094a069c03501160ed4266869d0e4e067c0698625116e215c4588e1102ee218a0ecc03501161a6438683e91bca169c1da84cd025a1a74393869700f6324c231876d07e2076420b86210a8208cc12988b5112e0f746df425381ee010417e895a8467221407b8041046501161da804483a3015c01a89d503b608ac12981d10111096601a808b0d2e1a8c677815b16c208ec0cf817f116d094e34b86a319de056c63e41d1823a0742126ccc7116908ce09881190916256c20b82fc825f1c0c02a838b047e15f42c086e1074e119c232843b0e3e1c8437386e305ce0d7c146830e81a704b4312812f01a615920ffc4bd0b3d015e1d8805683c7351c702405794b629d400b8a1b076a015c0f1820f07d216b465486970d461dac1da8885046607fc4ea42339bca2a4202bc05715390366266812d1c0503563128e6717d9015e53a801701b207bc52d8a1b19521a74393805703b6010411989d5049a010406a424d92b6255417e84cd025a105c2458bff08c224dc0428c4884672efc663895a80af286c01a83e90aa22edc26281db0a4208cc4ea84cd0996255459c80570862359c65e8bdd18d634bc745423383fe076a06cc0d903df0ed40f740d99522296c00b81db046629d41f48a1b19521a5c04fc6a300aa027c11d8a9701b2151c2d840d98a42137432780d88467005c0ed805507d2118c2638a1b195200d4107869713761a8c38187050b4e027c44a823b13aa08cc21c8a75020a13d42188456802f005c47e40d980aa1a8c381809f01b233ba069c50501a508ce1d384b10a5608ca118c463098e30d46c4405f981e017a0ffcbbf128901160228954802f2e0c00b414594662f4c2cd4017810e0e8c0218017028a08c407c8c590122134c03b8a2b00b634dc6c781ff040508c61fe83a31cca2bd20e5cd9101f5032e31284891805011607b8880802f072c12988fd008a032c11181db002e322a065ca9113aa032c1188a5b00aa1234266857907d216bc1268982846308c41158de704c508c64ea8a91019608c41ef83e914b638746d58a668463032c2a88a7507fa00ec4a240cb819608c212bc47902e106ae23b854f0355032e0658a9a84a7072c129825711fa275412c83df04ea015454884cd091a09dc2d48d810e1a30443a489830a0209a4533427787be0fa44e1850115ce38746f38ace84eb0f7c1f4838b12ba25542d48833099a36b449b870d0a0230443a4894704d307841d0812e84b3251403e80551522133424682591b021c34385882b0d461184677815b1a16260a12bc1cb04a6) (ReplayFast.packedGroup 6 0x4c437f414d9cbe02320a0c00314b504be0a3804b01fa05dc2188bf3073e117c00e8c6b075904a607e877e805f118c26381188007000c0178a74815b378c62e40538daa1d4c3518052812b050c239812e80e7236c4b189e4807f11bc0b3830c807735a434b8d58805f2a6c5448a0300e62a2401f802f152e00ec04a84cb09ce16bc4074095829a24ea039ca97005e00ec54485af007e05340a08072807f2a2401d803f0b5e00bc54b8095015a22e42658df8815b0fac01b8bb7099624ea04aca89007e2a5c01780950b5e0a4a04ac5af042e00dc16089ba807f00bc04a803f151202b41db8852815b16bc60b403f825200bc71e8129005e1cf447e803701161a7c3a584ef007e0524522886f085a32c431080ad03de344c0fb8d4f05de2a72097cc0701e732fc6fb88ec81cf32fc6d740cb98ca32fc0798182805f2a6c017800314e900be5488a89152e16bc094838907d600bc06587a503c6039c116812f14cd039e3fe80e712d504be2d7821503e62752073c11d0aaa08c2065ca89005e2a5c2d78d890e161c1406582f308c6131c1f580fd076e039a065c5af1b121c343a48c11098e299c09780fd0b5e032c20b88d9130504a65448003061d036e22f80db08b904161c4830b18fd03e61c4830b1b6d036e20780da805f000c54b8105151200bc09480f907d6005c5758899098e072a017ca89020a000c54b8129005e03e600b8912805f16bc1f58217002e2bac26384631b12379469c8bb702321c344ea8a35005e2b4c34c80f9053a32840468127133904a65448a97020a02841f58037002e070c5db4105851e2a242d78a97020a00ec09488f91b121c2c35181890552214a0c4c4c709ea203a094c3eb006e0edc5db84c71159041600188f5152e2a240018afd07d6131c5db803110f5010602082b481db0fe404f40e7830e13d41be8841103603b407382c5096a1a3c37a8364813f00c4150400380062a6a039c27502fa1fba020c58f095a2e42001ce651512000c050812900822f8c0398003124901ce001809f02522a242d78a9708fe01040c883228007027c0948a890b5e2a5c1f58217002e01cc08289d50996361c6f28d39176e1c3451e80030d7215ec18d896e820b085c54481290b5e01740828c8880e72a2410b809f025216bc54b83eb13aa132c6c38de5176e1c3400186990d7215ec0468073072a08a2082c44d04ed027e54b8a890252027c0e280a1802e23da04fc1891a76071403485af07d6041404f8d510e161a8c0c78211042a239c05088ba831f16bc11a84f51075027e02082f7020a314c0c481c50b5e0fac26284c7105a027c15783811c8e182421f845f0d161a2430c8eb905cd06260e28d3b00d20fac08281891aa21c2c351818f042a16bc39e88bd01430df427a88411036097c07680a0831f314c47c804107d6354438886d505ee07ac2d7826d04e6041469d835d117a13d411e818f120208c43108db08313314c176409f9a760e5404f807d18a6010417b81eb031224a42a18cf9047a00241368cfb0da612941de41c5802e085c2d783eb177e326c0e28d391aa22edc386870b00021a64351808d023a077c49e851b086237b44b741c59936314c00b81c3898e29ea0c7c83b103607140e18843107e179c0c74189898a01746298eb90756361421f83750ca20c846d8890d046e185441e82ef09562082094ca89152e04a40c4801711ee16bc3d287a707d6090c42484cb1b0e203c386870b09ce1c144288463062e351c6d288550a8221140b282a2848716bc121829389ce203c26588e284870fac0c88d510e161a8c38288e31bc2249474d88c28323132c0c84189951204a40c48a96839700c45db4189842e005c2d783eb031227542658de5176e203c01884e7114106262d782170ffa072c11c82430526315427381890c761414407811d064e36c4265856110e10a4e1f582931a72219c6f2887684870fac0188bb7098e132c62b8a068397085c1f58ba703960a4c6a8870d0d32023442c82cd10da397412142cd842e16bc1f58de510d10a4e26382cc83972e9c1f58031176e131c2658a06829f32fc0e5412995122a5c194814f040a13d42d78017025210a46ae823911ce30b441241298b5e0a4c10b804b01fa10c418f845718da0054094832b828e2fca194ca971512053c27a83290852357411c88e70ff10ca62d784f50526085c02580fd0862117c1cf8c6b075a00742e887fc85270814149882705db131c49242939c6e214a094c5af002e2c5c00b84c71b1204a43eb87d90e1a08c40f186990aaa1894046890a838f005c53f414f836613d40c385af072a203c26380fd08621f84176880d01de1c6c34886b50526039c403806b038e1fda04ac4ef029e0df404a84531ab90c9610287f0864734a440743218c5e36c208cc1310a32046204ac4ef0c76025218fc2350f7d0036090800c863b0594392427780820e7c63487fd1d0a071413b43198a86396a18bc5ab0a861e9c1a84015804e005218ac54d1c3d0c3e2d78a3f10250ab62738a4a80a7085c2d58543047a0fec757859516d6163c3b58b911b6616340eb852f00a60d1c156430d97220c2e35582fe86130fec66c4307824a318a17ec21312ce357a155cea718010a6e234829a8147021c051418f831e0aaa072c5dd01c9005600a82fc83bf04040ef43058b6e3082180c4f1067d))))) (q (q (q (ReplayFast.packedGroup 6 0x6ea037c249039a0c1200bc1c7051e005a026c37706d9010673b84fb1b19007e3518040802f22145018017009a2bbc501801f015202840e48c5d0d2e1a8c0188217009a16bc4a58051137639ac11e849f098a2c240ad853501aa2c0c03781a30a362bf44d281370166069a06aca03003e02840e48c5d0d2e1a8c054804d1296127c0ad8e6b047a0a8458440a983c20284501801f04ba15441fe82a705e20502026c1c70386280c00f80a10aa2078c548804d03920284501801f18ba1a6438680d90b5e3624054404d87fa280c00f80a10aa216bc0728b530392038402681e11522358421f8443054e14d46c180a11406007c62e86990e1a39bc06c85af04ba15441fe80d51b12050457184f517d6164c08b8b5483c30284501801f04ba15441fe85c3054e05020e4c1c311f903860e18a03003e02842d7855107fa0974737806303920af42e140d983ee01345f181f70366070c501801f014216bc2a883fd01c2070c06c803111f903664a28a9113aa0fbc0e18a03003e02842d780d911f9039612e85c304aa0782070c25d00c61d546958d611cde39d40f480df1bf6369c11d825d01c21fdc1b38b8b17b60b5440387e1102a202c5d580e50606099c65588e281c301ac3f082d705ba0b444058815100e09945d583030ffa202407087e483ef070c501801f0142154406d40a981522a5a0e1ce650385078e5d380da83c3200c0efc945047a2a720e4c25d097208d471b82051049036e12e84b9046a38dc19240a5814a0f0423b80da8387280c53a41a39802381c581418589d205245c9842d01fa33440248bc10186068c5a48027069a06120dfc36105f906de6b1815d03bd0656621819483431c140d041af88e604f40db418789b2052c60585b70c9e111c222817b1a3e061a0d0c46308020d420cfc13317a9061e1a686868123010c0408139170e02441e080c08147028c2bb41778b7a18dc2b884e70aea36f424a84fd0499007e53a801f1522315c0e3417589aa3682097c2751809049e09980fd09ea068a08bc5910c12362a06dc8370a3a10dc18a842e813b170c0a0401f803e296a049c2ef0309011e34c86b91c1e341a00fc01f110900be12d81c8803f29d400f802f038e15e46958e6f009610c45bc839e805f02745c081c7013a00bc2d483ed008e1d4428289d5099a36b43868c110e92078453340478b52011c1ef85790126047408b8d71082e09ec54b409d813a049c47e803107da036c2d4823101b22722093c09d038e036c47e8127006208c44a04127806208c42d483ed0af2014408b8ae3098e0424701811d17de25da052c427037d027604e80db11fa0fb42d4803101b2275204ec0db11fa15e40e38117013a255c01885a907da131c6c48e030e1a049c34c8d1d035e029208bcb850882137c1d4801100ce2ddc1ce83c1177605d46a98c0f17ed027654b8051006201ec2d4854306f6061c1f684c703c636244dd8e030e161c3c10e811d0d461a545be809d047e09040ad84f503421f440718ba100d9029649f84c71c06049c052893281b7331c54d40a5815e0caa017c6af1535007e53a802f01b6045c097801f141e34241538b430d2e1c14052412f925e39bc031808307be011c6f38d71012606c40fb41178386036e0178d9f038d007e00f8a9c814b0fac2638e9a803f318400f80111796367c12780a50106325460784f50c12036a017ca75033e2a7401780a187fa09fc54d402f822e097c05081c707fa286c10e80a904fe13d454b802f025e299a08bc25f014200c41fe827f002e09dc58f801707fa09fc1498b41098e05dc5728835026226ec08b84e0852702a458f427784ee2a5c2638463023205dc5334277802e02a453f425f9cca23f20cfca75014239940cf895c8233087c08c41af835e24da0cfc0171186254c01880a912ae0fac263804b01fa10c46368937024e138470181178b4e18841c182d8815314d426f844107520b1c2988c0f033e334a050ce650142097c14980a907de005c08b809f04ee331c5914277968a0f7413b4117998e24c2054c3fd04fe133402883ef002e02a4018809f025a32b4701815b02ba169c58f827f0a6a0a7c5a08c8d08f2012c218874f016211041d483c305ea0e7c261853119862e6c2f6845a81530ff413f892c814339944a280a1141e01441f7801708fe3984054891d135e00c404f812d163a32b4025843108f2056c1cd85cd09ba045a054ce6100a20fbc4978031013e04b4656815b138602a45a1417f8882137422a40a1928a01441f78e65002e05fc4ea8e61014200c404f812d195a056c4d68e13163105fe732894511fa2754018805107de133404f8d09025a380c34b8cad0b4e1a8c5be823b054a286c10e815b025a13340bf8e950096323421883c1073e17342828c9f05450a960ad817f1d2a32340d780af07820f0c3ab42a395c60a862208544853f09fc4e0429387fa09fc5064277968a0a945a1425f87fa09fc4ad424388c639b211bc27f160d08c62d48c3c845b335c5e88b9081e703cc2e642118b563a0411e874d0dae30fa0fbc0b5005903560988213011a1a7c34e874b0e4e04c471a8d1501a907ce1098c4c83df085c029808a83bf2d7c5c841cb8a0a1c020e2c21312ce02320e1c017164106b66718ab283230de41b782ba80a71a7c0298696831f0a7c0d6418983122b5409289a08313) (ReplayFast.packedGroup 6 0x29c2026c191001a013424e8323064e016416082d705aa0b3410f834a80b30c9c06980371ada087c04781a50d3a27540f08e3903910136080803d0322003404c81af1846039c6cd8bc71456080402c8245009a0a14105862b082e02cc089818f0132057c0a640b3810e286c5cf8d6b01660dda0d7c1af05820b5416682d1019e33541528417166506be06981cd034b00dc02a8241046201c41264191801a0ab40c8838715e9064604384eb196a0c8c0fa832b03220b5c16a821f029906460fa80371ada0cbc34b86a319de27540f08e9304c9063e0438917069a257a0abc217043a288a0a8c0371d7634744b68a27021228a2051c0371922028a0a7ca0b06d62cea09bc9ed15da2bac0768898822727b45768cd515d503c617482ef022503a6216847f009206cc04c82f3053a02540aa817d03ea03243f587e9002a17a43f6841b0529037e058813b031e06d206ecd3d1525034e04c83f50405030622e84330e8a0b0c6a982db0e29024e0a4842d09ad024602484f301fa052421681af148a21bc68983cd004e16d412880930349020607e822b003a03c414e88ed028e063c2798135075a14d43a2819101a606945e98206801b003460d8234801b003453a401991da382c060845106750036006801900f335fc11a4039947e0892019c4db029d006607085b5001a07ec07040178766246a006c0c313aa23f401c800d00f201a404c809103ea05f400b8e1904820c8c04c8091170637843528c1100320a8417e829b05e100660408322802f081400b87e6801b15e46a08019064600cc1208d41060a37843528c111a820034040cd79049900ce6a0809901d209046f086a5060a0a4412640199a82010c179815102ae089c04b83c1003209046f086a70e5a1a9435c83f9049a0a8c2648d9505c6388200cc1510086020403480990182173465f818301be037400c81b1075e21e2006cde10d4a35040218033085a054c686820b044604dc285800d05450a466088d7914cd076e1c48c74837b04ec1e585cd197e060c6fb80df031e06f42a640398072030e13f83d717ad00e611a803900f30f645eb4039846a0e341c7884b11aa24ac01c81db11f2118c26483f9118e2ed439b82910e4606642da84f10eda0d7403c862100aa36c448d403991fe24ac01c892506da05941fc8aa11af21c8c3518705096610e40f38cef120900e60578101007a23b409d82eb0bfa030c20b842511f6059447285d300723ae437d8cf511ed0e3e11a85b90b8906ee16781ba871b349c5c180e087170ecc58f414f8882053a1c0c5b9081506762da84f30a6a303c6c283810c1206746d843878b7213aa03cc7310a2e01e466f4385949e328a1bdc5b50b8907fe26d8c4b07820f0c0ff4377826a28321a4c60908bd07fe02a83f50d461c0c6778b6102b608ec0ff42e782b6303213dca291d2625b2112c523002e08143fa41f584f60b9a0a7c3a9188a36ea017c0af026602142df822500920d240a78d9103ea00ba128c66104a105062d381408587004400e82c319710dd614081a685bb0a0416e409b813630a21b8c2610fe506be1ea81ae86df394c431436d91f60c74479436b937e033c58d40e7827600f451880e70b990da64dc8e931671061e05c82a282f7047c13b4075987206ec03a414b99de0992037c14b1816037c0bd82ef00de0f3c1e1818686cf00c46574365975202321b1c05d1bd50d5e0ad8cef14a50d4e383801e86a32e0c0e14123824604b418a427b82ba09ea1a7caff1cfe2b521a6c087025a245a1a5c16502990a261518e9304810a0e5af8d1c805f0a0c144834b005d0d2623d847d0a2615ca1a3c4790ee21d3a03fc07f0d4a34021a2c23d14b10cce0f78aa68007169c00140f386660c6a06cc5431be5033626480d8803f0fec00f40c1827603ca05dc1390181008e06680ba800709740014015804600521a1c40904fd0d062d9827e81830214060414f8266053a19fca4f18010cf610b830486770f04201433984aa200219bc9f703de276219ac15b180e09d2173c27505cd0cce187800705b10cc6124800706090cbe10f808e84f7059413d432d8b7613aa0edc16502ba234200bc01703b5096600b82588657005c4b04329802e3732193c0171c290c9600b8b368647005c56f4321802e248a18fc01714090c6e00b884e862f005c46e4315802e2332187c01711550c3600b8a468617005c5894305802e2a2a181c017165d0bf600b8aba85ef005c55a42f5802e247a178c01716510bb600b8b2485cf005c50042dd802e229a16cc01711350b5e00b8af685ab005c57442d1802e2bc2166c01715e50b0600b89ee857b005c57c42b5802e2cc2157c01716550aa600b8ab6854f005c4ff42a5802e267a151c01712f90a8600b89b4853f005c4db4293802e25c213dc017136509de00b89b084cf005c42f4265802e26aa12fc0171315096e00b887e849f005c52a424d802e2a12124c01714dd090600b8a86846b005c5444231802e273a0fbc0171519078e00b8b1483c3005c58741cd802e2c420e4c0171619071e00b8aae8387005c45241a7802e222a0d1c0171485068600b8a2482ef005c43a4137802e285208bc0171481039600b891481c3005c49040d9871201ec69e81a10d2d03561f0817681672d0401e81011d26270465a813b015e2cf474680c28153040465d40a181fe)) (q (ReplayFast.packedGroup 6 0x346d18010803304fc6b9401184620904019808704fe003404c81650022012c0be80650032047408f832b06de0a8413b8de118ae1a9407486991a3a0a4a00cc3f90fc6013400c406581da096a026c27f02aa0c8c18283f900763214133404b8862012c04c80af009a019408e8327025a032419181c305e20a746f08283022d0196057816507f210c400c80ed08c613241878119064604ec7058bf102ee038c10e8364803332140e140118066021c0068c53010a0064008812302f500660068c5304fe0a8417880cf00ca0c2a008c00d18a601a40b283950022132466a806501221a5c35f872304c6065c0cc876d00020b14311801881231a8c720814a8023059413b846f0e6e004434b81c91a86347443982f703fa045a042c00d191e0f042188bdd020200cc025827f013202bc0ee80cb018e0c8c08e80bf197a013c65b86a50d32023410f83048103047c64240659826079a01cc00d18a60932019c00d1cca038200cc0eb0e61004667786a50d7232bc08f810c801b0064006803300c9003601c80110032003404c806509e60d0c1c0809101020144018809b010a2c1457f840307f204241e089a718f602540ad8ae50262321204dc0391606026c00680810062014404c801100ca13cc1c080910072027c08489a4813f2a9405689a081370204008806509e600641c0800d007203f404a8def067e1a5c3518b03180a056c08a82c918f50206008801918b600e443d4065849200e600c8065006609fc182800d00320044032827f09be1104163843d19c6021c00380390882137c07e8e79075203045c24065801a004400c809900ca13cc1a183810122026c04f80810162014401b89c102122d02058c09909e60d0c1c080911679020654b800d0136020400c801100ca026427983810122027c02880370212260a040c00d00320044032809909e60e04048809b013e020475d86970d462ce4483897e8103003400c801100ca026427983430702024404d809f00a2263455f890700761a9455086990102054204fc4f307020d0c62d80fd010e04cc6f780951b0a0acc07d8239143e330420b8775147e2cf4572820514362b3409881ed103d026e04c801100ca006427983430702024462d800d0136027c45988af10ca094c143409f801a00640088065013e316c458409f8136316c279838101320244058809f1d761a5c720885a8163316c440409f911e2174145888c8137026427983430702024429a80fd1bde361415980950b6a2fac0ce86090c3d025627980fd1bde04cc6c282b301f60e0429a8c5b05860de414b80c5040a351416f4065801a00dc0088019013209fc0328051012a061404d830305fa0bc408482a1024e056c0b58169055603ec107830c813709040068065012a004404c827f030a006404d809f00a200dc08482a2813f0bb417b80ad04ed026e093815b02d605a404d8c0105561a7c34b82a90e961a8c07d814118be068c1dc85988137085c10e8a4f0436068204ac00d04fe0cc4008406584fe004400c800d010e0264032837505ba0a0418781851d76070c34b8e4104ce049c0b5816901f600e2032cc5b01e5004600c801100ca00cc1244065801a004404d809506f6019204ac37b05b1019604c82c1059a08dc0b283f91bc2321404f86a50256047c168869906460a9460080950651006e3b682c50bc203aa008c37b001a021c13f801900ca0f9c00880b107522e14298801b0356174c219860702fd0046008800d051208c2032c231001a004400c81810511004613f800d010e026400c80b307ce14d40618479088235941d48b850b2e004403284c302f202c405781b50576330c13440c38462003404c80190166093469e86971bba0902059c13d08e632fc603842d0a6a09e41658cc302ea11641698e6881370a3c00c408586822c1a037c0af010a00f4037409386d2281a00cca7f003216d4110408f9322278c7498ac8809b2d2407a8eac8033030c00c40219a7a275200cca75009a003400c802115ea023c54d409189e610b404983d5012235dc1568144812303f404988390121023e53f84f303ca3aec34b86a303fe33bc0ad83b3080622c41e0816718f6218a010c00d15ea13ac0108b1f001a07ec02a83f5006e028a010c02113f6228c558805118ba085c5eb869719460f041e186a31632026c6064021804207fc34b8ebb14b501d656389e1013e224200cc01900b304d41404019801a013402c823500ea2c7c03a81fb0132023c00c89fb16322c5c56e831d1561023e4fd8b191d2626b203ac03707ea015403a808f13d615dc34b81ff01472cf45a080711419023e03a808f03fe1a5c050c0dd1419023e03a805507ea00dc04c8019029e23ac13a8cac80eb01d452780211abe07fc34b4021806e00844ea805507ea01c454b4075820201d40ff869701463aec68e88ed142101d602a83f5006e021c04c8019173e32b474a82fa8033040401e8085015e006409d81bd01fe03c403a402195822ce40108a0680df04ec47680a080b313ac00681cd196a01ba026c04d0dd20cc4006404d80b201340fd824880b338fc04c800d009a016404381fb07ce35b40478323043e0734193806f029a11e4173408f83f6040406f81cd00df00dc1188caf054501661c38af5196a01ba026c191009a38fc006813713ea2c0c02a800d196e1a9434c887b1a12) (q (ReplayFast.packedGroup 6 0x8d46d1809900b6031400380d2818b01940138975046a0194062805b80b6019452c80fd046a13cc442804b00af0fec02b405b81fa08d427980a300ca221402583fb01aa015e1c1805b00ad03562a18da307f601f406a833f0d42076c55440d581fa13cc6d18a510a860fec03e81db0d56317c0ad8d4a814700bc0328a5d046a333c01780271382221401782350062014402583fb056e028a065c13b0b9a32fc758818305720b92017c2351b4600ba049c989056e2a92017c02f0125031615b8a568127019452d4073846a0adc0328885158e271c0768ac0805f08d41588885152e27540768235005e01cc15b8a9080e708d4013888500960fec03980930b7e0ac44c0808704ea321446284e51a41024e032802712e901ce032802700e625d2045c96901da03144c64073804e260411a82b1004e22144b480ed046a16fc24d8092805f009c4bc88850062012c1fd802f01161a5c3518c5f02b608d415b888501ba030a017c065046a2214018804b07f615e404c80730112321434b86a316fa032c0b68235056e221402585790132392c01780c2819729cc5288165190e272a039c07300ca08d415b80cb190e2942065c885018729cc53880ed139501ce7258235056e01cc0988a7080e708d415b8065110a012c2bc809915c62a8456a802f01da2792032c027046a22140258c7f0d4a1a6403280730142368c15b8c01195229c407689d501fa092c057822b142502866d189a480e722140258c7f0d4a1a6402880311d66097411a80871802084c03982b701022b9425c821b01410206180823480e7009c4c14065910a012c63f86a50d32009c11a806515c601cc4c082b719522a3c50c821b004101ce11a8da314e501961098c6f1abe04c46d189a3056e2bea013c8850062012c013806515c601cc63f8b5f1ce101ce013806515c604940408235110a012c1fd8da3154e15dc34b86a3068a2df2032c04b110a08d401380810196241c35286990062386c06a80c300e62e9c125806480e7221448386a50d3200c411a80270102032c70d80d50216021c04c8da3041a31bc0a2811f00e5030e55080c301ae368c51040d7974e294206ac03101aa39c452b40d59b462b52065c9070d4a1a6419f8d630aee0494572853d13a90206013810b046a221402580870196241c23786a50d561a6404083890aee0bfc0928ae505622662040c8850196241c35286990062386c0b382351b46009c085804b07f6026406a80d7030a036c04089e481b7368c01d8a7681af062456a832f15fd035644280cb0062386c11a8da30132035c5388da313ea241c3528699023e31bc10580d481af368c069c18515f9032e11a8da301962c0c11a800705622d02065c8850096009c06586970d460c244e940cb860e2b8a013c0cb110a012c01386970d460c244838235190e274a065c8850096009c34b86a3120e31fc52c4027855a009c44280311ce608d40658d63190e2742065c2351b4622140188e7315f9009e0258885006239cc15680db0d4a1bf40658235004e368c57e402781fa221460080d3041638c41158417004e08cc06b40db98fe241c55f40d3910a285c60040cb855a22140188e73046a368c4ea8d6314e103162728a4a818708640928c6e816722d40f7889080970044061804b14f1025631e82be809700440258b3f002207dc0088b4300220adc04c8185130e3a4c4eb407182b60cd40a48760809700440fb8011018a261c02580110186031404a80cb016600c406d807101fa13cc06985770262037c0038d1d192228b206fca4d15ca32a47068ad081bb04cc3b0407180a20fe4018807113ad036e02580110186031404a80cb016601441fc803100e2275c10d80d3180215dc0f981311d6a2a82069c13301a502ce02883f9006201c423180b3161626a407e80db1476012410d8c6d15b2105c098848e81b704cc61380d38d2e1a8c6f88c048197012c04a801100a20fe401880710a7a283a064c3b3161103160258011006201440848b42818700446d181f68183368c14f40b79a0e029434b40b3801a27e2058c74b1cb1029638286a307f60292056c543043e2d9a055c03903990296264846302ca090c2c38cf6813f00441928c7f047a0c3c67b8b610606338c185409b80222a7204ac011168502461c482fe810b0044584406580a21ab45b5405b83520474042404d802207da025c011116d00e6731876a80670c8c182821f01c1004e2d5826f1b8a3092008c00d002233a411a4011801a00447478231002200e40258033010e193c009827f001a073412d8bfb014a036a025c039009600440068095038d00e613f83050072004c0258033009a085c0c3404d84be0d9c0d340398072004412b8441039900e6118827f060a00cc01c812d002211e404f809a80730044006824d009a0192009c033009609fc008800d19c6314c01c809113aa07240e3830b04ca085c0ae84dd179202ac08081d30026359c02d8c9d00ed02461188039001a314c025803304fe004404880cf0545024617882f704ee024410b80b68073004467181cd046209fc182809b007200cc096801108f2027e10b82e70299026e025824e806700440068e8f006502562208c8d078205c2048c11d023e09dc1ed8be4810b056c6424065801a0f6c21481f8809b11e426a81431719012e0068011046a0f4c2dc8c4a8023) (ReplayFast.packedGroup 6 0xdc5b5889f0d4a1aa402987490daa1d4c0094023800e007400680b2803f003400388908037003412d40079522003400d825b003a007c2a1800d0046001c6e8885a800f007c6d1800d0052001c44e4029803a007c2a180231b460fec00689691d0621aa011c0231b460e8c0068e3f10f5008e0068027005e008c7198028805f368c01b800d10f5008e011800d004e136c00e83fb170a3a440278762805304b44344023801a21f200fc00d1169006e00d8305003600741fd800d004e136c6d1801f01fa3414643899b190a056c0d4837f06e62c1c6a9838a803f006c018801d003e098c34b86a313820c24506401b803603f4006802709be015c00e401b803a150c018800d004e006c26d8da3003e098c34b8023139637444bc4023803a150c02883fb001a009c1c48e8307663534220897a803f003401384791b46136c00e83fb19d6056c642812d13960ecc00f89cc803700742a1803100a20fec0068027010e08c40968d091ba2321434f86970d360a8c0ad816102c61bac351869508f21d3c5be85cd05c208fc191803300361894188831306be008c36f806d0d9206e40ea401d80220074590800d009a009c012c4db0882311462384bb06b6354c304810308b9007e5c280670882136c62384bb06b6354c6618bf6803b01346d180c9001a22da00dc21f1b5202b2006c235093a007c00d801d051e07341ca800d049e07dc12c8028803b0a3c0808059003a006c1ca800d010e366c012804700de2e7c2bb86970d4600bc5b08a7e805f02640ef8a5a804b0a3c012805514fd0096147801f00360e54006809916da357c34b86a314b62dac0ef8b611641007e00f805d0151007e00e802f07ae007c02c801b007600d411e80250426357c0148697139a1a8c0df8db70b4e312c53e4025847a272453181b7007200944bb812d196a074201ac395001a07646af86970d460e540068a8313ae14fc05c8cef153200d44c3403b805e007c00d8395001a00ec52f403582b600d201dcaa100b2006c01b83fb138e294c657812b00aa25d4656815b02ca296401ac4db068d00be00f805900360c8c127802f02562752017c395001a02ac0fb401f8202016400e801b010e08bc476829d1072007c20b8a2b02b1007e65d8a2b1a5a355c08e81ca803b006c1ca800d0202016401d820b007a0074527801f005e20e401a89c714ae25d40678a52806b365c6cc8040805f00ec00e801f043a00f402c801b006e25b44e28caf04f6338c0ab401f949e04044768d74803b00f401d802f00b2007400d803713c6011465a8ac3016e34f4564869719c611e43518ab319de00d40ad801f143d011602c803d13c6006c01b8991011e32bc0d6403d8076016400e81010036021c10b81f313aa06dc4c288ed097100ee0178059003a040400d8395001a026452d823d0052357c34f86970daa1a8c5b58b91009e32f40f5859504d600ec4fe818b031a13c412a8818807732f40f58595072a0034671836304ea26fc0db8a0a806b0d5c2e6402f80b2007400d89d5005e093c6af86970d46014c04f402f867a093a00fc10109b623b41a3401d80360e540068a9c8037007c6d18aa9003e00bc65e804f003a006c0348b6b0d4a1aa434c87490daa1d4c01a8013083e29da009c23d07f6165410b85ab1a3a353c06c81d71b6607c46e08012806b006c539402f803e00bc53b832d005e29dc01a85a7155207ac080801f003629cc6718a71007608245368a61019e01bc4bc4035803e0f5c00d8c4b14e500be0f5801d0b2a294200ec0110036011415a8281057a338c18f8bc7007a0404629843103c6007403b82af17ba031c06780bf03ba030200dc01b003f0924080803d03a6323c5e38431078a007403b81bb018d006e0088069026a00bc01a81651b462ab400f812d19aa132405b80a500021afc39187310a2e006c0cc401f8942007c6d18aab065a2a92017c02f007704d401d402f826a01146db802f0d49011e2728094805f1a646d18ca9005e1a646548da30496368c0808165142638f44768a71008e25e2017c087011a36d408f812b0452284a00fc3f9004e01a401782170076059469a874b0daa1d4c022823d0b5616547578d4f003e03646d985df0d2e075c27c8d1d03e21b2c28740459b46021201dcda3139500be01780359b462762017c01100d2368c0178aad08de00ec2a18e6d1542374434b8aa51a3a38f4510402f8022368c0228989155a118c05b8cd5099200d420b81191442382c5504027809622140188235004e01940178da30146016c038807306660cdc076809280e701c402d80a300ca009c11a888500a201d4039896901160e12039c07100b601ca03ac05b00e2012c0328027046a0fec4c782b700ea2afa038c05b0096028c2a18027046a22141fd80af056e02841c489bd056e01f4038812f190a1a9408e83bd08c209f2050c027046a02bc15b80a0815f02bc02d8885152203b44ea40af846a016c4428da30186032c057804b07f6221405180c515c6087c60086970d46317c0ad869f0dd608d42e084f10a8600bc2bc807d07121b842308c6502360474170835501a6181c20e8b390d0e189471440d38d12310434040cb80960fec44280a3018a2b8c10f8c010d2e1a8c62f805b004e3a544b440c5804e260411a85c109e2016c4428da3013229cc1d98a7d08060f04065405b8146)))) (q (q (ReplayFast.packedGroup 6 0x318c34f874b0d2e1adc539800913422b54237810f05f2353c0138b00801300dc4ea82351b4600041ae84f7033e006408e8147006a318c34f874b0012264c74080271351002601b89d5002208d46d180010a7a0d7427b80190036056c08e8147006a07cc631869714e62f240048b09004f08d44ea85b50dd1006e07e81a88033275411a8b890031002e00d8029004e012c02284f700a20dec0f483f3181e1824083845f017a02d40054019846a275401b80010031019e01b8b3e80cb00dc5034063806e2a4202dcae3004a2b7202acda3046900f602f892c806f31dc11a400f807a0006548803909e600dc0088063004e2e2402280510056102c221804b11fa14f411d83f30b4e016c02a8d310b9e1824007800118561a1202ac35d06f20154572406380b200dc29e838a806f017447e8a91006e0dec54e403780b200e462e869709e600dc03d8011071216ac61e8e2715c60df4094403380ba23f2011c0230065018647e805f846a01761ec8e96808708d402e820b00861b1a02ec8fd1536085c01c405b808a164c028403380d200ca016c0690059016602c888480af0fdc066405582620712023ccff046900f62768234806b00f46d18034802b011c442400b804e014429480148003002c000405384e20002028ce6f000101360ca800080573584000401f803e00aa025ce750001011e07b8000808b34ac0004041919e000201fc01f14b900f600f8aa88077007c5604039803e296a01ac01f049d00ce00f8206805b007c1024015802a00b2017cb7b000100a60b78000804f018c000402380020184088401f893a08d200ecb4109922cf200dc755000100160188004802b020c0004013842e2d72008c001046a138c7008011188a3a62008c4e302e6259402f400f86f22822006c21700f613246da879d0631002e68c865906b2029a004c00f0016389a002c43519250006000894480070ecc58b4001804e00141268013004e00040028d7f16710006008800500362a5400d8001002a2e241ec8003001a01442508023000a02642a1801d071204146798461001226e200ec00d000631fc35486d5004633c411e801b002a368c0008b8907b2154400289f1146e36ac1a7401b800200545c48003001a097425080230022001404c81531a1a10b415b84e5003e0cd4105812f02fa126423086a50c421d2404d85ab047a33c406881050ace13e412a882301de17946ef87168003003401c8003001a008c00d80110002007415b892f0066234a00dc01b002b00e4006c001002a038400a800d0037000400ccda311e9003600a8011000224bc0118389000601442a18cf3002a00140008925001a005400082b711a500360068015846a368c6a08a51046a2e2400a833500063014355801f08c23504008803b159d005611a8d411b462e241ec800300a20fe425080230022001403e8099158a2a944ef8543071237843528cf3077a263423080088007006c009800307f2008c008807d07b2368c6a0801502a63434272842d1ae6082c44988890a860e241238d16802b004c6a08003000a2b02001c0050002000c6d1801505ea314c18d40158862368c0028d7b06a1000e01180110002000c00c801d056e00544268855108e0e2401f401580220004480801d0202346c09a83350942008c11e8b910d521d4c712852b1b2e005457080348033000c0118011000a000419082f50636039465a8059062a00bc18b4003800a00f41a8800500b209240018165066a0a9a001c003196a0062001c28d0052054c15680028053008c0088005055e00bc13b40038132128412e805902fa008c2a8801100060c8c014829f0242170c40e403d800a00f457e81531ae6227201ec03d002200140208b3f007a010400881531ae6221a020c02307120f641fc807d0a8616ac02081531a1a1394216820b1a2d01065c48005140e008c5c4827507b2001407c8029045a11bc4b98dab132d00f61ec8b8680770244011402980460d84014403980460044250855104ba027201ac00111c6008c2d5823d000236dc35486d5187e243a019c46f020900be23780f88053085401185ab1d120d4c36840279706004a011ca9b0602006a00fc15304f90076002800111f1005e00b8918803700340028b83049900661268005846a004c6a08081000a2a6a004c043027202ec04b40058012296c00d809b000a006400e89bd0136296c00482110036006400e8ae319e208d400983d90a02286a00ec09b19e2007411a801307b2070450d401d8012026c00289828033006403c80128033002404d8a5b000a084400d823500262b8c4c080191105006e00484c90136004411a809914b608f427883388013004c11a8b8913a90016002800907f6006c002c4690a860fec03f82ff000a1af4640401b801e1aea009c00111f9003600080e0800f08d46d18a74800300040068027083e08d2000c007060a004c00040078002001c009c00d08ea009a003c00d04b60074003800d004e00042a1803104921354216847107b631545c68b630a0a04740aa862101120c8c058869e800f0034013800110f21354216847108822e145dd817508ae019c1ad8cc28003007400080510062001c7598b3d001a009c00e8001000e00c40288eb318fe1a9434c8d091ce6283468289c0800f001c52d40018036007400680270942368c00f80230002) (ReplayFast.packedGroup 4 0xc026401f806e007a010c5c50469007601282348037000c70b4019806e2ce200bc03700aa2bf2008c0370075003e0018272801b00dc58b4009806e2492002c00507660022002cb1f046a00dc0018009001e00f40068b3d141a16d401284f117ae2d0400e83c3000a066c00c841701c60d22006c011001a2d12008c235004a2d02006c235006e000c0158439004a00f4004800f07ee00fc59e8a0d003a00840cd80570d3e1a5c03586d50e0a014c259400980aa2c1a001c2350b8a16ec54d80030476002400a85c50b6a00e41b085a709e200cc031801115ce00340134011802a085c62e869f0daa09b471b804903d60a7454e8da3002614140118d99039d000e00a85c50b7600e42788da3002200bc022804f00ba00a400d8017006e0114004803118ba1a6c34a806d04c22004264800315f900a654b8025002a368c01140279b46016c1d98ad68047395c53f401b87162c1a008c0110012064c00a84f11002008c1b840118012038c2e285bb002a368c1ae860900360b7c14b829900720d84008401b8c120b3c01c8009032613c41b088110db2201200cc0411b0900465728039005a148c71b8a690fe900264ea805913aa0d74023803713aa08d46d180010a7a2c1c01b89d5002208d46d1800106ba13dc0cf80190036056c08e8147006a)) (q (ReplayFast.packedGroup 2 0x2462e8217001a1a7c34b869d0d42014400e874b0ea61b0c29580190026142428380230002019403d83890aa2007c03385630a860fdc23687090b1611ac25684a300361722009c011000a0024009802300cd002602f8008804b0ecc00b400581020012005c00b0469000601b80010469008e1bd82348007) (q (ReplayFast.packedGroup 1 0x600280010d821a6462e80608003000400285510085000603080090002001462e812d0d3e1b54007806b000500262d380208003001401280170022) (ReplayFast.packedGroup 0 0x5400383b314fe00e4000800b13a9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19026 : (runProg 6 (evenMask 217) (s19026,get4 s19026 0) p19026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h52 h72 h74 h85 h103 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6433 u21 21) u52 52) u85 85) u116 116)
  have u89 := (R (R (R (R Z6434 u21 21) u52 52) u85 85) u116 116)
  have u59 := (R (R (R (R Z6435 u21 21) u52 52) u85 85) u116 116)
  have u123 := (R (R (R (R Z6436 u21 21) u52 52) u85 85) u116 116)
  have good : Claims4 f s19026 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4819 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1032,Z7463,Z1032,Z1032⟩,(R (R Z2035 u8 8) u38 38),(R (R (R Z3074 u52 52) u59 59) u64 64)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z6812 u21 21) u85 85),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1240,(R (R Z7602 u21 21) u85 85),Z1240,Z1240⟩,Z2332,(R u128 Z3311 128)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R (R Z6969 u21 21) u85 85),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1511,Z7757,Z1511,Z1511⟩,(R u121 Z2529 121),Z3641⟩,⟨⟨Z774,(R (R Z7327 u21 21) u85 85),Z774,Z774⟩,(R u128 Z1651 128),Z2813,Z3886⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5218,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1132,Z7502,Z1132,Z1132⟩,(R u108 Z2144 108),Z3158⟩,⟨⟨(R Z324 u8 8),Z6850,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1355 u89 89),(R (R Z7639 u52 52) u116 116),(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2382,Z3380⟩,⟨⟨Z674,(R (R Z7012 u52 52) u116 116),Z674,Z674⟩,⟨Z1536,(R (R Z7792 u52 52) u116 116),Z1536,Z1536⟩,(R Z2589 u116 116),Z3724⟩,⟨⟨(R Z824 u72 72),Z7356,(R Z824 u72 72),(R Z824 u72 72)⟩,Z1763,(R Z2856 u103 103),(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5734,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1168,Z7540,Z1168,Z1168⟩,(R u108 Z2201 108),Z3211⟩,⟨⟨(R u74 Z506 74),Z6895,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u27 Z1398 27),(R (R Z7674 u52 52) u116 116),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2433 u103 103),Z3470⟩,⟨⟨Z706,(R (R Z7096 u21 21) u85 85),Z706,Z706⟩,⟨(R u27 Z1566 27),(R (R Z7843 u52 52) u116 116),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2700,Z3784⟩,⟨⟨Z914,(R (R Z7392 u52 52) u116 116),Z914,Z914⟩,(R u101 Z1891 101),(R u128 Z2905 128),Z4356⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6773,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1206,(R (R Z7578 u21 21) u85 85),Z1206,Z1206⟩,Z2276,(R u128 Z3294 128)⟩,⟨⟨(R u91 Z558 91),Z6941,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1447,Z7720,Z1447,Z1447⟩,(R u128 Z2469 128),Z3577⟩,⟨⟨Z729,Z7296,Z729,Z729⟩,Z1620,(R Z2776 u38 38),Z3861⟩,⟨⟨(R u91 Z971 91),(R (R Z7430 u52 52) u116 116),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1939 101),(R u57 Z2952 57),(R (R Z4747 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4845 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1041 u116 116),Z7476,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R (R Z2061 u72 72) u103 103),(R u128 (R u108 Z3097 108) 128)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z6819,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1253 u72 72),(R (R (R (R Z7608 u21 21) u52 52) u85 85) u116 116),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R Z2350 u38 38),(R u128 Z3315 128)⟩,⟨⟨(R u108 Z611 108),Z6982,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1516,(R (R Z7764 u52 52) u116 116),Z1516,Z1516⟩,Z2558,Z3670⟩,⟨⟨Z780,Z7333,Z780,Z780⟩,(R u37 (R u1 Z1666 1) 37),Z2824,(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5419,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1136,Z7507,Z1136,Z1136⟩,(R u108 Z2154 108),(R Z3181 u64 64)⟩,⟨⟨(R Z352 u103 103),(R (R Z6859 u52 52) u116 116),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u27 Z1371 27),(R (R Z7648 u52 52) u116 116),(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2389,Z3388⟩,⟨⟨Z681,Z7025,Z681,Z681⟩,⟨Z1542,Z7805,Z1542,Z1542⟩,(R Z2593 u116 116),Z3749⟩,⟨⟨(R Z828 u72 72),Z7360,(R Z828 u72 72),(R Z828 u72 72)⟩,(R (R Z1812 u100 100) u103 103),Z2862,(R (R Z4036 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z6716,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1183,Z7554,Z1183,Z1183⟩,(R Z2222 u123 123),(R u128 Z3239 128)⟩,⟨⟨(R u74 Z510 74),Z6921,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u27 Z1403 27),Z7679,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2439,Z3508⟩,⟨⟨(R u74 Z710 74),Z7132,(R u74 Z710 74),(R u74 Z710 74)⟩,(R u91 Z1580 91),(R u101 Z2732 101),Z3811⟩,⟨⟨Z927,(R (R Z7412 u21 21) u85 85),Z927,Z927⟩,(R u101 Z1899 101),(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4448⟩⟩,⟨⟨⟨Z141,(R (R Z6780 u21 21) u85 85),Z141,Z141⟩,⟨Z1219,(R (R Z7585 u21 21) u85 85),Z1219,Z1219⟩,(R u37 Z2285 37),(R u128 Z3298 128)⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z6949,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1476,Z7733,Z1476,Z1476⟩,(R u108 Z2474 108),Z3596⟩,⟨⟨Z751,(R (R Z7303 u52 52) u116 116),Z751,Z751⟩,(R Z1631 u64 64),Z2790,Z3866⟩,⟨⟨(R u91 Z980 91),(R (R Z7440 u52 52) u116 116),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u37 Z1959 37),(R u57 Z2956 57),(R (R Z4771 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4886 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,(R (R Z7489 u21 21) u85 85),Z1108,Z1108⟩,(R u121 Z2096 121),(R u57 Z3118 57)⟩,⟨⟨(R Z294 u72 72),(R (R Z6825 u52 52) u116 116),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R (R (R Z7619 u21 21) u52 52) u85 85) u116 116),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,(R Z2355 u38 38),Z3339⟩,⟨⟨Z647,Z6989,Z647,Z647⟩,⟨Z1524,(R (R Z7772 u52 52) u116 116),Z1524,Z1524⟩,Z2573,Z3694⟩,⟨⟨Z793,Z7340,Z793,Z793⟩,(R u101 (R u65 Z1703 65) 101),Z2837,(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5432,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,(R (R Z7518 u52 52) u116 116),Z1140,Z1140⟩,(R u108 (R u74 Z2158 74) 108),(R u128 Z3195 128)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z6874 u52 52) u116 116),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1380 91),(R (R Z7656 u52 52) u116 116),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2403,Z3434⟩,⟨⟨Z691,Z7034,Z691,Z691⟩,⟨Z1546,Z7810,Z1546,Z1546⟩,Z2632,Z3757⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z7371,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,(R u36 Z1819 36),(R u128 Z2887 128),Z4080⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6725,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1195 u85 85),(R (R Z7568 u21 21) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u108 Z2262 108),(R u128 Z3246 128)⟩,⟨⟨(R u27 Z531 27),Z6927,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1423 91),Z7685,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R (R Z2458 u44 44) u64 64),Z3545⟩,⟨⟨(R u74 Z714 74),Z7140,(R u74 Z714 74),(R u74 Z714 74)⟩,(R u91 Z1590 91),Z2753,Z3823⟩,⟨⟨Z934,(R (R Z7417 u21 21) u85 85),Z934,Z934⟩,(R (R u101 Z1904 101) u103 103),(R u121 Z2942 121),Z4527⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z6791,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1226 u8 8),(R (R Z7591 u21 21) u85 85),(R Z1226 u8 8),(R Z1226 u8 8)⟩,(R u101 Z2304 101),(R u128 Z3302 128)⟩,⟨⟨(R u74 Z592 74),(R (R Z6959 u21 21) u85 85),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1496 u89 89),Z7742,(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R u128 (R u108 Z2478 108) 128),Z3615⟩,⟨⟨Z758,Z7312,Z758,Z758⟩,(R u128 Z1636 128),Z2801,Z3875⟩,⟨⟨(R Z1013 u52 52),Z7447,(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u37 Z1969 37),(R u121 Z2976 121),(R (R Z4784 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4972,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1112,(R (R Z7496 u21 21) u85 85),Z1112,Z1112⟩,(R (R Z2139 u10 10) u44 44),(R u121 Z3144 121)⟩,⟨⟨Z300,Z6839,Z300,Z300⟩,⟨(R u74 Z1347 74),(R (R Z7625 u21 21) u85 85),(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2378,Z3373⟩,⟨⟨Z669,(R (R Z6997 u52 52) u116 116),Z669,Z669⟩,⟨Z1531,(R (R Z7787 u52 52) u116 116),Z1531,Z1531⟩,Z2585,Z3713⟩,⟨⟨(R Z801 u8 8),(R (R Z7349 u52 52) u116 116),(R Z801 u8 8),(R Z801 u8 8)⟩,(R Z1737 u38 38),Z2845,(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5462,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1147,(R (R Z7527 u52 52) u116 116),Z1147,Z1147⟩,Z2170,(R u128 Z3199 128)⟩,⟨⟨(R u74 Z498 74),Z6886,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1390 91),(R (R Z7663 u52 52) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2427,Z3443⟩,⟨⟨(R u74 Z702 74),Z7072,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1558 27),(R (R Z7833 u52 52) u116 116),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R (R Z2642 u116 116) u123 123),Z3775⟩,⟨⟨Z898,(R (R Z7384 u52 52) u116 116),Z898,Z898⟩,(R u37 Z1880 37),Z2895,Z4324⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6764,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1199,(R (R Z7573 u21 21) u85 85),Z1199,Z1199⟩,(R u108 Z2272 108),(R Z3263 u123 123)⟩,⟨⟨(R u91 Z550 91),Z6935,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1428 91),Z7695,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u128 Z2464 128),Z3564⟩,⟨⟨Z721,Z7164,Z721,Z721⟩,(R u91 Z1597 91),Z2766,Z3854⟩,⟨⟨(R u27 Z954 27),Z7424,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z1935 101),(R u57 Z2948 57),Z4659⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z6802 u52 52) u116 116),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1231,(R (R Z7595 u21 21) u85 85),Z1231,Z1231⟩,(R u101 Z2317 101),(R u128 Z3306 128)⟩,⟨⟨(R u74 Z602 74),(R (R Z6965 u21 21) u85 85),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1504,Z7746,Z1504,Z1504⟩,(R u57 Z2490 57),Z3620⟩,⟨⟨Z766,(R (R Z7322 u21 21) u85 85),Z766,Z766⟩,Z1644,Z2806,Z3881⟩,⟨⟨Z1021,Z7451,Z1021,Z1021⟩,(R u37 Z1973 37),(R u121 Z2980 121),(R (R Z4806 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4822 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1037 u116 116),(R (R Z7464 u52 52) u116 116),(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R (R Z2058 u100 100) u103 103),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z6813 u21 21) u85 85),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1250 u72 72),(R (R Z7603 u21 21) u85 85),(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2341,(R u128 Z3312 128)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z6972,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1512,(R (R Z7759 u52 52) u116 116),Z1512,Z1512⟩,Z2537,Z3642⟩,⟨⟨Z775,(R (R (R (R Z7328 u21 21) u52 52) u85 85) u116 116),Z775,Z775⟩,(R u128 Z1652 128),Z2815,(R (R Z3894 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5226,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1133,Z7503,Z1133,Z1133⟩,(R u108 Z2145 108),Z3175⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z6852 u52 52) u116 116),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u27 Z1363 27),Z7640,(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2385,Z3382⟩,⟨⟨Z675,Z7014,Z675,Z675⟩,⟨Z1537,Z7794,Z1537,Z1537⟩,(R Z2590 u116 116),Z3742⟩,⟨⟨(R Z825 u72 72),Z7357,(R Z825 u72 72),(R Z825 u72 72)⟩,Z1765,(R Z2857 u103 103),(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5839,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1180,Z7541,Z1180,Z1180⟩,(R u108 Z2205 108),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u74 Z507 74),(R (R Z6897 u52 52) u116 116),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1399 27),Z7675,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2434 u103 103),Z3472⟩,⟨⟨Z707,(R (R Z7097 u21 21) u85 85),Z707,Z707⟩,⟨(R u27 Z1570 27),(R (R Z7844 u52 52) u116 116),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u37 Z2703 37),Z3787⟩,⟨⟨Z920,(R (R Z7393 u52 52) u116 116),Z920,Z920⟩,(R u101 Z1892 101),(R Z2908 u116 116),Z4360⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6775 u52 52) u116 116),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1210,(R (R Z7579 u21 21) u85 85),Z1210,Z1210⟩,(R u37 Z2278 37),(R u128 Z3295 128)⟩,⟨⟨Z565,(R (R Z6942 u52 52) u116 116),Z565,Z565⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z7723 u52 52) u116 116),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,(R u128 Z2471 128),Z3579⟩,⟨⟨Z732,Z7297,Z732,Z732⟩,(R Z1628 u64 64),(R Z2777 u38 38),Z3862⟩,⟨⟨(R u91 Z973 91),Z7431,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 Z1940 101),(R u57 Z2953 57),(R (R Z4751 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4855 u8 8) u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1095,Z7480,Z1095,Z1095⟩,(R (R (R Z2062 u72 72) u100 100) u103 103),Z3105⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z6821,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1307,(R (R Z7609 u21 21) u85 85),Z1307,Z1307⟩,(R Z2351 u38 38),(R u128 Z3316 128)⟩,⟨⟨Z618,Z6983,Z618,Z618⟩,⟨Z1518,Z7766,Z1518,Z1518⟩,Z2560,Z3689⟩,⟨⟨Z783,Z7335,Z783,Z783⟩,(R u37 (R u1 Z1672 1) 37),Z2827,(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5422,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1137,Z7509,Z1137,Z1137⟩,(R u108 Z2155 108),(R u128 Z3186 128)⟩,⟨⟨Z406,Z6860,Z406,Z406⟩,⟨(R u27 Z1372 27),Z7649,(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2392,Z3390⟩,⟨⟨Z685,(R (R Z7027 u52 52) u116 116),Z685,Z685⟩,⟨Z1543,Z7806,Z1543,Z1543⟩,Z2594,Z3750⟩,⟨⟨(R Z829 u72 72),Z7362,(R Z829 u72 72),(R Z829 u72 72)⟩,(R (R Z1813 u100 100) u103 103),Z2863,(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z6718 u21 21) u85 85),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1184,(R (R Z7561 u52 52) u116 116),Z1184,Z1184⟩,(R u108 Z2252 108),(R u128 Z3240 128)⟩,⟨⟨(R u74 Z511 74),Z6923,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u27 Z1404 27),Z7680,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2444,Z3509⟩,⟨⟨Z711,(R (R Z7133 u52 52) u116 116),Z711,Z711⟩,(R u91 Z1584 91),(R u101 Z2734 101),Z3816⟩,⟨⟨Z930,(R (R Z7413 u21 21) u85 85),Z930,Z930⟩,(R u101 Z1901 101),(R u121 Z2931 121),Z4456⟩⟩,⟨⟨⟨(R u36 Z161 36),Z6783,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1222 u8 8),(R (R Z7586 u21 21) u85 85),(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u37 Z2287 37),(R u128 Z3299 128)⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z6953,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1483,Z7735,Z1483,Z1483⟩,(R u128 Z2475 128),Z3603⟩,⟨⟨Z753,Z7304,Z753,Z753⟩,(R Z1632 u64 64),Z2794,Z3868⟩,⟨⟨Z989,Z7441,Z989,Z989⟩,(R u37 Z1960 37),(R u121 Z2973 121),(R (R Z4775 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4890 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1109,(R (R Z7491 u21 21) u85 85),Z1109,Z1109⟩,(R u121 Z2106 121),(R u121 Z3132 121)⟩,⟨⟨(R Z295 u72 72),Z6827,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1331 u10 10) u25 25),(R (R Z7620 u21 21) u85 85),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,Z2374,Z3341⟩,⟨⟨Z665,Z6992,Z665,Z665⟩,⟨Z1525,Z7773,Z1525,Z1525⟩,Z2574,Z3696⟩,⟨⟨Z796,Z7343,Z796,Z796⟩,(R u101 (R u65 Z1704 65) 101),Z2839,(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5441,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1143 u85 85),Z7519,(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u108 (R u74 Z2159 74) 108),(R u128 Z3196 128)⟩,⟨⟨(R u65 Z443 65),Z6875,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1381 91),Z7657,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2404,Z3437⟩,⟨⟨(R u74 Z698 74),Z7054,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1548,(R (R Z7812 u52 52) u116 116),Z1548,Z1548⟩,Z2636,Z3760⟩,⟨⟨Z883,Z7372,Z883,Z883⟩,(R u36 Z1822 36),Z2888,Z4196⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6727 u52 52) u116 116),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1196 u85 85),(R (R Z7569 u21 21) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u108 Z2265 108),(R u128 Z3247 128)⟩,⟨⟨(R u91 Z544 91),(R (R Z6928 u52 52) u116 116),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1424 91),Z7688,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R (R Z2460 u44 44) u64 64),Z3546⟩,⟨⟨(R u74 Z715 74),(R (R Z7141 u52 52) u116 116),(R u74 Z715 74),(R u74 Z715 74)⟩,(R u91 Z1591 91),Z2755,Z3824⟩,⟨⟨Z936,(R (R Z7418 u21 21) u85 85),Z936,Z936⟩,(R u101 Z1932 101),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4532⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z6793 u21 21) u85 85),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1227 u8 8),(R (R Z7592 u21 21) u85 85),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u101 Z2311 101),(R u128 Z3303 128)⟩,⟨⟨(R u74 Z593 74),(R (R Z6960 u21 21) u85 85),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1500,Z7743,Z1500,Z1500⟩,(R u108 Z2479 108),Z3616⟩,⟨⟨Z759,Z7314,Z759,Z759⟩,Z1640,Z2802,Z3877⟩,⟨⟨(R Z1014 u52 52),Z7448,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u37 Z1970 37),(R u121 Z2977 121),(R (R Z4792 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5038,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1113,(R (R (R (R Z7497 u21 21) u52 52) u85 85) u116 116),Z1113,Z1113⟩,(R (R Z2140 u10 10) u44 44),(R u121 Z3149 121)⟩,⟨⟨(R Z321 u8 8),Z6840,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u74 Z1349 74),(R (R (R (R Z7627 u21 21) u52 52) u85 85) u116 116),(R u74 Z1349 74),(R u74 Z1349 74)⟩,Z2379,Z3375⟩,⟨⟨Z670,(R (R Z7005 u52 52) u116 116),Z670,Z670⟩,⟨Z1533,Z7788,Z1533,Z1533⟩,Z2586,Z3715⟩,⟨⟨(R Z803 u8 8),Z7350,(R Z803 u8 8),(R Z803 u8 8)⟩,(R Z1760 u100 100),Z2850,(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5490,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,Z7529,Z1148,Z1148⟩,(R (R Z2193 u44 44) u59 59),(R u128 Z3200 128)⟩,⟨⟨(R u74 Z501 74),Z6887,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z7664,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R Z2429 u103 103),Z3446⟩,⟨⟨(R u74 Z703 74),(R (R Z7078 u52 52) u116 116),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1559 27),Z7834,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R (R Z2644 u116 116) u123 123),Z3776⟩,⟨⟨Z901,Z7385,Z901,Z901⟩,(R u37 Z1885 37),(R u128 Z2899 128),Z4344⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6766 u21 21) u85 85),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1200 u85 85),(R (R (R (R Z7574 u21 21) u52 52) u85 85) u116 116),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u108 (R Z2273 u100 100) 108),(R u128 Z3291 128)⟩,⟨⟨(R u91 Z554 91),Z6936,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1429 91),Z7699,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u108 Z2466 108),Z3569⟩,⟨⟨Z724,(R (R Z7167 u52 52) u116 116),Z724,Z724⟩,(R u91 Z1598 91),Z2768,Z3858⟩,⟨⟨(R u91 Z964 91),Z7425,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u101 Z1936 101),(R u57 Z2949 57),Z4680⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z6808 u21 21) u85 85),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1232,(R (R Z7599 u21 21) u85 85),Z1232,Z1232⟩,(R u101 Z2320 101),(R u128 Z3307 128)⟩,⟨⟨(R u74 Z603 74),(R (R Z6966 u21 21) u85 85),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1505,Z7754,Z1505,Z1505⟩,(R u121 Z2516 121),Z3632⟩,⟨⟨Z771,(R (R Z7323 u21 21) u85 85),Z771,Z771⟩,Z1646,Z2808,Z3882⟩,⟨⟨Z1026,(R (R Z7457 u52 52) u116 116),Z1026,Z1026⟩,(R u37 Z1974 37),(R u121 Z2981 121),(R (R Z4807 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4831 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1038 u116 116),Z7466,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R (R (R Z2059 u72 72) u100 100) u103 103),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R (R (R Z6814 u21 21) u52 52) u85 85) u116 116),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1251 u72 72),(R (R Z7606 u21 21) u85 85),(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2345,(R u128 Z3313 128)⟩,⟨⟨(R u108 Z609 108),Z6973,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1513,Z7760,Z1513,Z1513⟩,Z2541,Z3661⟩,⟨⟨Z776,(R (R Z7329 u21 21) u85 85),Z776,Z776⟩,Z1653,Z2817,(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5323,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1134,Z7504,Z1134,Z1134⟩,(R u108 (R u74 Z2147 74) 108),Z3178⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z6857,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u27 Z1364 27),Z7646,(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2386,Z3384⟩,⟨⟨Z679,(R (R Z7023 u52 52) u116 116),Z679,Z679⟩,⟨Z1539,Z7803,Z1539,Z1539⟩,(R Z2591 u116 116),Z3743⟩,⟨⟨Z826,(R (R Z7358 u52 52) u116 116),Z826,Z826⟩,(R u36 Z1773 36),(R Z2858 u103 103),(R (R Z4033 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6713,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1181,(R (R Z7542 u52 52) u116 116),Z1181,Z1181⟩,Z2207,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u74 Z508 74),Z6917,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1400 27),Z7676,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2435,Z3489⟩,⟨⟨(R u74 Z708 74),(R (R (R (R Z7103 u21 21) u52 52) u85 85) u116 116),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u27 Z1571 27),(R (R Z7849 u52 52) u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u37 Z2714 37),Z3789⟩,⟨⟨Z922,Z7399,Z922,Z922⟩,(R u101 Z1893 101),(R u57 Z2917 57),Z4364⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6776,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1212,(R (R Z7582 u21 21) u85 85),Z1212,Z1212⟩,(R u37 Z2281 37),(R u128 Z3296 128)⟩,⟨⟨Z582,(R (R Z6946 u21 21) u85 85),Z582,Z582⟩,⟨(R Z1470 u25 25),(R (R Z7727 u52 52) u116 116),(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R u108 Z2472 108),Z3589⟩,⟨⟨Z733,Z7299,Z733,Z733⟩,(R Z1629 u64 64),(R Z2778 u38 38),Z3863⟩,⟨⟨(R u91 Z977 91),Z7434,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z1941 101),(R u57 Z2954 57),(R (R Z4764 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4872 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1106,(R (R Z7483 u52 52) u116 116),Z1106,Z1106⟩,(R u57 Z2067 57),(R u57 Z3106 57)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z6823,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1318,(R (R Z7610 u21 21) u85 85),Z1318,Z1318⟩,(R Z2353 u38 38),Z3331⟩,⟨⟨Z640,Z6986,Z640,Z640⟩,⟨Z1520,Z7770,Z1520,Z1520⟩,(R Z2563 u52 52),Z3690⟩,⟨⟨Z787,Z7337,Z787,Z787⟩,(R u101 (R u65 Z1692 65) 101),Z2829,(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5425,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1138,Z7510,Z1138,Z1138⟩,(R u108 (R u74 Z2156 74) 108),(R u128 Z3187 128)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z6870 u52 52) u116 116),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7650,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2398,Z3432⟩,⟨⟨Z686,(R (R Z7031 u52 52) u116 116),Z686,Z686⟩,⟨Z1544,(R (R Z7808 u52 52) u116 116),Z1544,Z1544⟩,(R (R Z2616 u52 52) u59 59),Z3754⟩,⟨⟨(R u65 Z859 65),(R (R Z7366 u52 52) u116 116),(R u65 Z859 65),(R u65 Z859 65)⟩,(R (R Z1814 u100 100) u103 103),Z2869,(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6721,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,Z7564,Z1193,Z1193⟩,(R u108 Z2253 108),(R u128 Z3241 128)⟩,⟨⟨(R u27 Z518 27),Z6924,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1421 91),(R (R Z7682 u52 52) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2450,Z3510⟩,⟨⟨Z712,Z7135,Z712,Z712⟩,(R u91 Z1585 91),(R u101 Z2738 101),Z3817⟩,⟨⟨Z932,(R (R Z7414 u21 21) u85 85),Z932,Z932⟩,(R u101 Z1902 101),(R u121 Z2932 121),Z4460⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6787,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1224 u8 8),(R (R Z7588 u21 21) u85 85),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u37 Z2290 37),(R u128 Z3300 128)⟩,⟨⟨(R Z590 u44 44),(R (R Z6955 u52 52) u116 116),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1494 u85 85) u89 89),Z7736,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2476,Z3613⟩,⟨⟨Z754,Z7308,Z754,Z754⟩,Z1634,Z2797,Z3873⟩,⟨⟨Z1001,Z7444,Z1001,Z1001⟩,(R u37 Z1961 37),(R u121 Z2974 121),(R (R Z4776 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4898 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1110,(R (R Z7493 u21 21) u85 85),Z1110,Z1110⟩,Z2112,(R u121 Z3136 121)⟩,⟨⟨(R Z296 u72 72),Z6833,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1332 u10 10) u25 25),(R (R Z7621 u21 21) u85 85),(R (R Z1332 u10 10) u25 25),(R (R Z1332 u10 10) u25 25)⟩,Z2376,Z3353⟩,⟨⟨Z666,Z6993,Z666,Z666⟩,⟨Z1528,Z7774,Z1528,Z1528⟩,Z2577,Z3708⟩,⟨⟨(R Z798 u8 8),Z7344,(R Z798 u8 8),(R Z798 u8 8)⟩,Z1712,Z2841,(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5443,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1144 u85 85),Z7522,(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u74 Z2161 74),(R u128 Z3197 128)⟩,⟨⟨(R u74 Z492 74),(R (R Z6878 u52 52) u116 116),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1387 91),Z7661,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2406,Z3439⟩,⟨⟨Z700,Z7058,Z700,Z700⟩,⟨Z1549,(R (R Z7813 u52 52) u116 116),Z1549,Z1549⟩,Z2639,Z3762⟩,⟨⟨Z894,Z7374,Z894,Z894⟩,(R u36 Z1825 36),(R u128 Z2893 128),Z4256⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6729,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1197 u85 85),(R (R Z7570 u21 21) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u108 (R Z2270 u100 100) 108),Z3251⟩,⟨⟨(R u91 Z546 91),(R (R Z6933 u21 21) u85 85),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1425 91),Z7691,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u108 Z2462 108),Z3550⟩,⟨⟨(R u74 Z716 74),(R (R Z7159 u52 52) u116 116),(R u74 Z716 74),(R u74 Z716 74)⟩,(R u91 Z1592 91),Z2762,Z3830⟩,⟨⟨(R u27 Z941 27),(R (R (R (R Z7419 u21 21) u52 52) u85 85) u116 116),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z1933 101),Z2946,Z4544⟩⟩,⟨⟨⟨(R Z191 u100 100),Z6798,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1228,(R (R (R (R Z7593 u21 21) u52 52) u85 85) u116 116),Z1228,Z1228⟩,(R u101 Z2313 101),(R u128 Z3304 128)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R (R Z6961 u21 21) u85 85),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1501,(R (R Z7744 u52 52) u116 116),Z1501,Z1501⟩,(R u128 (R u108 Z2480 108) 128),Z3618⟩,⟨⟨Z760,(R (R Z7320 u21 21) u85 85),Z760,Z760⟩,(R u128 Z1642 128),Z2803,Z3879⟩,⟨⟨Z1016,(R (R Z7449 u52 52) u116 116),Z1016,Z1016⟩,(R u37 Z1971 37),(R u121 Z2978 121),(R (R Z4793 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5069,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,(R (R Z7498 u21 21) u85 85),Z1114,Z1114⟩,(R (R Z2141 u10 10) u44 44),(R u121 Z3150 121)⟩,⟨⟨(R Z322 u8 8),(R (R Z6844 u52 52) u116 116),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u74 Z1350 74),(R (R (R (R Z7628 u21 21) u52 52) u85 85) u116 116),(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2380,Z3376⟩,⟨⟨Z671,Z7007,Z671,Z671⟩,⟨Z1534,Z7789,Z1534,Z1534⟩,Z2587,Z3716⟩,⟨⟨Z806,Z7353,Z806,Z806⟩,(R Z1761 u100 100),(R Z2853 u103 103),(R (R Z4023 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5505,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1158,Z7533,Z1158,Z1158⟩,(R u108 Z2197 108),Z3204⟩,⟨⟨(R u74 Z503 74),(R (R Z6888 u21 21) u85 85),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u27 Z1395 27),Z7665,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2430 u103 103),Z3449⟩,⟨⟨(R u74 Z704 74),Z7086,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1560 27),(R (R Z7837 u52 52) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R Z2645 u116 116) u123 123),Z3780⟩,⟨⟨Z906,(R (R Z7388 u52 52) u116 116),Z906,Z906⟩,(R (R u37 Z1888 37) u38 38),(R u128 Z2900 128),Z4348⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6767,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1201,(R (R Z7575 u21 21) u85 85),Z1201,Z1201⟩,(R u108 (R Z2274 u100 100) 108),(R u128 Z3292 128)⟩,⟨⟨(R u91 Z555 91),Z6938,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1430 91),(R (R Z7701 u52 52) u116 116),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u128 (R u108 Z2467 108) 128),Z3570⟩,⟨⟨Z726,(R (R Z7168 u52 52) u116 116),Z726,Z726⟩,Z1606,Z2771,Z3859⟩,⟨⟨(R u91 Z967 91),Z7426,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1937 101),(R u57 Z2950 57),Z4688⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z6809 u21 21) u85 85),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1234,(R (R Z7600 u21 21) u85 85),Z1234,Z1234⟩,(R u101 Z2322 101),(R u128 Z3308 128)⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R (R (R (R Z6967 u21 21) u52 52) u85 85) u116 116),(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨Z1507,(R (R Z7755 u52 52) u116 116),Z1507,Z1507⟩,(R u121 Z2519 121),Z3633⟩,⟨⟨Z772,(R (R Z7324 u21 21) u85 85),Z772,Z772⟩,(R u128 Z1648 128),Z2810,Z3883⟩,⟨⟨Z1027,Z7458,Z1027,Z1027⟩,Z2011,(R u121 Z2982 121),(R (R Z4809 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4834 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1040 u116 116),(R (R Z7475 u52 52) u116 116),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R (R (R Z2060 u72 72) u100 100) u103 103),(R u128 (R u108 Z3090 108) 128)⟩,⟨⟨Z247,(R (R Z6816 u21 21) u85 85),Z247,Z247⟩,⟨(R Z1252 u72 72),(R (R Z7607 u21 21) u85 85),(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2348,(R u128 Z3314 128)⟩,⟨⟨(R u108 Z610 108),Z6979,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1515,(R (R Z7763 u52 52) u116 116),Z1515,Z1515⟩,Z2547,Z3663⟩,⟨⟨Z777,(R (R Z7330 u21 21) u85 85),Z777,Z777⟩,Z1659,Z2821,(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5399,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1135,Z7506,Z1135,Z1135⟩,(R u74 Z2152 74),(R Z3180 u64 64)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z6858,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u27 Z1365 27),Z7647,(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2388,Z3386⟩,⟨⟨Z680,Z7024,Z680,Z680⟩,⟨Z1540,(R (R Z7804 u52 52) u116 116),Z1540,Z1540⟩,Z2592,Z3746⟩,⟨⟨(R Z827 u72 72),Z7359,(R Z827 u72 72),(R Z827 u72 72)⟩,Z1791,Z2859,(R (R Z4035 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6715,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,Z7543,Z1182,Z1182⟩,Z2214,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u74 Z509 74),(R (R Z6919 u21 21) u85 85),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u27 Z1401 27),(R (R Z7678 u52 52) u116 116),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2437,Z3491⟩,⟨⟨(R u74 Z709 74),(R (R Z7124 u52 52) u116 116),(R u74 Z709 74),(R u74 Z709 74)⟩,(R u27 Z1572 27),(R u101 Z2729 101),Z3810⟩,⟨⟨Z924,(R (R Z7411 u21 21) u85 85),Z924,Z924⟩,(R u101 Z1898 101),(R u57 Z2923 57),Z4368⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6779,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1216,(R (R (R (R Z7584 u21 21) u52 52) u85 85) u116 116),Z1216,Z1216⟩,(R u37 Z2284 37),(R u128 Z3297 128)⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z6948,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R (R Z1473 u21 21) u25 25),(R (R Z7728 u52 52) u116 116),(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,(R u128 (R u108 Z2473 108) 128),Z3591⟩,⟨⟨Z739,Z7301,Z739,Z739⟩,(R Z1630 u64 64),(R Z2779 u38 38),Z3864⟩,⟨⟨(R u91 Z979 91),Z7438,(R u91 Z979 91),(R u91 Z979 91)⟩,Z1957,(R u57 Z2955 57),(R (R Z4768 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4885 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1107,(R (R Z7484 u52 52) u116 116),Z1107,Z1107⟩,(R u121 Z2093 121),(R u57 Z3112 57)⟩,⟨⟨(R Z272 u38 38),Z6824,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1329 u25 25),(R (R Z7618 u21 21) u85 85),(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R Z2354 u38 38),Z3337⟩,⟨⟨Z642,(R (R Z6988 u52 52) u116 116),Z642,Z642⟩,⟨Z1521,Z7771,Z1521,Z1521⟩,(R Z2565 u52 52),Z3691⟩,⟨⟨Z789,Z7338,Z789,Z789⟩,(R u101 (R u65 Z1698 65) 101),Z2830,(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨Z35,Z5431,Z35,Z35⟩,⟨Z1139,Z7512,Z1139,Z1139⟩,(R u108 Z2157 108),(R u128 Z3188 128)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z6871,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1379 91),Z7652,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2401,Z3433⟩,⟨⟨Z687,(R (R Z7032 u52 52) u116 116),Z687,Z687⟩,⟨Z1545,Z7809,Z1545,Z1545⟩,(R (R Z2618 u52 52) u59 59),Z3756⟩,⟨⟨(R u65 Z866 65),Z7368,(R u65 Z866 65),(R u65 Z866 65)⟩,(R Z1817 u103 103),Z2875,(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z6723,Z88,Z88⟩,⟨Z1194,(R (R Z7567 u21 21) u85 85),Z1194,Z1194⟩,(R u108 Z2256 108),(R u128 Z3245 128)⟩,⟨⟨(R u27 Z522 27),Z6926,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1422 91),(R (R Z7683 u52 52) u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R (R Z2456 u44 44) u64 64),Z3512⟩,⟨⟨Z713,Z7137,Z713,Z713⟩,(R u91 Z1586 91),(R u101 Z2740 101),Z3818⟩,⟨⟨Z933,(R (R Z7415 u21 21) u85 85),Z933,Z933⟩,(R u101 Z1903 101),(R u121 Z2939 121),Z4524⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z6789 u52 52) u116 116),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1225 u8 8),(R (R Z7589 u21 21) u85 85),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u37 Z2291 37),(R u128 Z3301 128)⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z6956,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7737 u52 52) u116 116),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R u128 Z2477 128),Z3614⟩,⟨⟨Z755,Z7311,Z755,Z755⟩,Z1635,Z2800,Z3874⟩,⟨⟨(R Z1011 u52 52),Z7445,(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u37 Z1962 37),(R u121 Z2975 121),(R (R Z4780 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4959,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1111,(R (R Z7495 u21 21) u85 85),Z1111,Z1111⟩,Z2117,(R u121 Z3138 121)⟩,⟨⟨Z298,(R (R Z6835 u52 52) u116 116),Z298,Z298⟩,⟨(R u74 Z1345 74),(R (R (R (R Z7623 u21 21) u52 52) u85 85) u116 116),(R u74 Z1345 74),(R u74 Z1345 74)⟩,Z2377,Z3372⟩,⟨⟨Z668,Z6995,Z668,Z668⟩,⟨Z1530,(R (R Z7783 u52 52) u116 116),Z1530,Z1530⟩,Z2584,Z3712⟩,⟨⟨(R Z799 u8 8),Z7347,(R Z799 u8 8),(R Z799 u8 8)⟩,(R u36 Z1726 36),Z2843,(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5452,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1145 u85 85),Z7525,(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u74 Z2163 74),(R u128 Z3198 128)⟩,⟨⟨(R u74 Z497 74),(R (R Z6879 u52 52) u116 116),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1388 91),Z7662,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2418,Z3441⟩,⟨⟨Z701,(R (R Z7064 u52 52) u116 116),Z701,Z701⟩,⟨(R u27 Z1554 27),Z7815,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R Z2641 u116 116) u123 123),Z3763⟩,⟨⟨Z896,Z7375,Z896,Z896⟩,(R u36 Z1831 36),(R u128 Z2894 128),Z4320⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6744 u52 52) u116 116),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1198 u85 85),(R (R Z7572 u21 21) u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u108 (R Z2271 u100 100) 108),Z3257⟩,⟨⟨(R u91 Z548 91),Z6934,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1426 91),(R (R Z7693 u52 52) u116 116),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2463,Z3551⟩,⟨⟨Z717,(R (R Z7163 u52 52) u116 116),Z717,Z717⟩,(R u91 Z1596 91),Z2764,Z3833⟩,⟨⟨(R u27 Z945 27),(R (R Z7421 u21 21) u85 85),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z1934 101),(R u57 Z2947 57),Z4657⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z6800,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1229,(R (R Z7594 u21 21) u85 85),Z1229,Z1229⟩,(R u101 Z2316 101),(R u128 Z3305 128)⟩,⟨⟨(R u108 Z600 108),(R (R Z6962 u21 21) u85 85),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1502,Z7745,Z1502,Z1502⟩,(R u128 Z2481 128),Z3619⟩,⟨⟨Z765,(R (R Z7321 u21 21) u85 85),Z765,Z765⟩,Z1643,Z2805,Z3880⟩,⟨⟨Z1018,Z7450,Z1018,Z1018⟩,(R u37 Z1972 37),(R u121 Z2979 121),(R (R Z4795 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5073,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1115,Z7501,Z1115,Z1115⟩,(R (R Z2143 u10 10) u44 44),Z3155⟩,⟨⟨(R Z323 u8 8),Z6845,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u74 Z1352 74),Z7633,(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2381,Z3378⟩,⟨⟨Z673,Z7010,Z673,Z673⟩,⟨Z1535,(R (R Z7791 u52 52) u116 116),Z1535,Z1535⟩,(R Z2588 u116 116),Z3718⟩,⟨⟨Z815,Z7354,Z815,Z815⟩,(R Z1762 u100 100),(R Z2855 u103 103),(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5634,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1167,(R (R Z7535 u52 52) u116 116),Z1167,Z1167⟩,(R u108 Z2198 108),Z3209⟩,⟨⟨(R u74 Z504 74),Z6891,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1397 27),Z7673,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2432 u103 103),Z3469⟩,⟨⟨Z705,Z7090,Z705,Z705⟩,⟨(R u27 Z1564 27),(R (R Z7838 u52 52) u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2646 u123 123),Z3783⟩,⟨⟨Z908,Z7389,Z908,Z908⟩,(R u101 Z1890 101),Z2901,Z4354⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6771,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1203,(R (R Z7576 u21 21) u85 85),Z1203,Z1203⟩,(R u108 (R Z2275 u100 100) 108),(R u128 Z3293 128)⟩,⟨⟨(R u91 Z557 91),Z6940,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1446,(R (R Z7708 u52 52) u116 116),Z1446,Z1446⟩,(R u108 Z2468 108),Z3572⟩,⟨⟨Z728,(R (R Z7294 u21 21) u85 85),Z728,Z728⟩,Z1618,(R Z2774 u38 38),Z3860⟩,⟨⟨(R u91 Z970 91),Z7428,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u101 Z1938 101),(R u57 Z2951 57),Z4716⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z6810 u21 21) u85 85),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1238,(R (R (R (R Z7601 u21 21) u52 52) u85 85) u116 116),Z1238,Z1238⟩,Z2329,(R u128 Z3310 128)⟩,⟨⟨(R u74 Z605 74),(R (R Z6968 u21 21) u85 85),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1509,Z7756,Z1509,Z1509⟩,(R u121 Z2525 121),Z3635⟩,⟨⟨Z773,(R (R Z7326 u21 21) u85 85),Z773,Z773⟩,Z1649,Z2811,Z3885⟩,⟨⟨Z1029,Z7462,Z1029,Z1029⟩,(R u36 Z2028 36),(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64),(R (R Z4812 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19026 ok19026)
