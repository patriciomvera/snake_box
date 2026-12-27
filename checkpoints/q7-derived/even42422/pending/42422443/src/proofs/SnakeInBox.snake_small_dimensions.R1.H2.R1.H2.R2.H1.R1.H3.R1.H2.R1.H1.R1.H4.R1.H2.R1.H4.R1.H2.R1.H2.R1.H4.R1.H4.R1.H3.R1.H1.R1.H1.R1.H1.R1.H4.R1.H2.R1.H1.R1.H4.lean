import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s22981 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026927927893983260) (lf 57349) (lf 57349)) (node (lf 1532083) (lf 6641602571436743295004) (lf 1532083) (lf 1532083)) (node (lf 14967070875) (lf 1044919782924828680) (lf 14967070875) (lf 14967070875)) (lf 1153058410315186360)) (node (node (lf 46732801155093) (lf 1135014320024813612) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227824150620029082) (lf 9150422822457658785832) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13134604257418583777378) (lf 990873288056143886) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 70927023743041)) (node (node (lf 52231030431771) (lf 1008922874092453972) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819226783) (lf 9298023806540972556346) (lf 12819226783) (lf 12819226783)) (node (lf 1080992019110461608) (lf 10335109146) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3522857)) (node (node (lf 89464347826477860678582308) (lf 9150287705672744402968) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14966972615) (lf 974862) (lf 14966972615) (lf 14966972615)) (node (lf 62129722695729) (lf 127555966140476) (lf 62129722695729) (lf 62129722695729)) (lf 3539315))) (node (node (node (lf 1204363) (lf 810734803673841694) (lf 1204363) (lf 1204363)) (node (lf 9002857885867424759972) (lf 9150422815860589019164) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709890928797) (lf 15972810760) (lf 123709890928797) (lf 123709890928797)) (lf 2072701)) (node (node (lf 10671562903) (lf 1080971124630487086) (lf 10671562903) (lf 10671562903)) (node (lf 68723839311925) (lf 9371729710346070769708) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892455) (lf 130849266073614) (lf 1892455) (lf 1892455)) (lf 141304359002337)) (node (node (lf 1286297) (lf 1117010368419266646) (lf 1286297) (lf 1286297)) (node (lf 1597507) (lf 9150548947436481200212) (lf 1597507) (lf 1597507)) (node (lf 68727060930605) (lf 130852219371546) (lf 68727060930605) (lf 68727060930605)) (lf 3408183)) (node (node (lf 59926672416811) (lf 6862972505321892069400) (lf 59926672416811) (lf 59926672416811)) (node (lf 134705007206549) (lf 1466410) (lf 134705007206549) (lf 134705007206549)) (node (lf 111830139851395718072385586) (lf 127558247841886) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3539327))) (node (node (node (lf 1006706695) (lf 1144021518340046878) (lf 1006706695) (lf 1006706695)) (node (lf 1368215) (lf 9150620974244193681436) (lf 1368215) (lf 1368215)) (node (lf 140202833862871) (lf 1044919782924828684) (lf 140202833862871) (lf 140202833862871)) (lf 141304224522429)) (node (node (lf 85232590957989897410068490) (lf 1135006071473012788) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115557138605) (lf 9372026947921477763116) (lf 106115557138605) (lf 106115557138605)) (node (lf 62129454243941) (lf 8117261028144852451348) (lf 62129454243941) (lf 62129454243941)) (lf 9482770504547611443392)) (node (node (lf 55528894275619) (lf 1035953267949748324) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047012361) (lf 9372026979807314968678) (lf 7047012361) (lf 7047012361)) (node (lf 9298240007368016167116) (lf 129753378816036) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3162443)) (node (node (lf 12617883812) (lf 8265096191712208519192) (lf 12617883812) (lf 12617883812)) (node (lf 9076798001593970114710) (lf 15570108467) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8121131061) (lf 963853892469833752))) (node (node (node (lf 9887652997285959254020) (lf 1144021519011135528) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16711622837) (lf 9150422816960100646942) (lf 16711622837) (lf 16711622837)) (node (lf 17248821471) (lf 130849266073612) (lf 17248821471) (lf 17248821471)) (lf 141304358756543)) (node (node (lf 51131384569869) (lf 954870336271843392) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362592315) (lf 8486529190285791756334) (lf 4362592315) (lf 4362592315)) (node (lf 8121098345) (lf 8707709960891962720276) (lf 8121098345) (lf 8121098345)) (lf 3211535)) (node (node (lf 8412526037914533249156) (lf 1135039056821846128) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925315) (lf 130853897093128) (lf 1925315) (lf 1925315)) (node (lf 132507192058031) (lf 12616958000) (lf 132507192058031) (lf 132507192058031)) (lf 3359079)) (node (node (lf 35737416622125) (lf 6641539521041959993372) (lf 35737416622125) (lf 35737416622125)) (node (lf 8120868889) (lf 1071986465699643500) (lf 8120868889) (lf 8120868889)) (lf 9298276040562678857908) (lf 878296495806578716)))) (node (node (node (node (lf 286727) (lf 1080971123422527516) (lf 286727) (lf 286727)) (node (lf 33538661720085) (lf 7084333436405832597532) (lf 33538661720085) (lf 33538661720085)) (node (lf 1810525) (lf 11006148616) (lf 1810525) (lf 1810525)) (lf 8523833403)) (node (node (lf 117110136316053) (lf 878300895061114926) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738222026805) (lf 8855464068462118993960) (lf 35738222026805) (lf 35738222026805)) (node (lf 13134604257418583777316) (lf 10334978062) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 70926889590849)) (node (node (lf 10671579287) (lf 1035944475614822484) (lf 10671579287) (lf 10671579287)) (node (lf 70922862583857) (lf 8486511182484352008250) (lf 70922862583857) (lf 70922862583857)) (node (lf 7449976939) (lf 10335158298) (lf 7449976939) (lf 7449976939)) (lf 3178801)) (node (node (lf 101166412513444) (lf 7822131139562495524888) (lf 101166412513444) (lf 101166412513444)) (node (lf 1843405) (lf 693635714461679636) (lf 1843405) (lf 1843405)) (node (lf 132507192107241) (lf 8560280145480326545468) (lf 132507192107241) (lf 132507192107241)) (lf 3424633))) (node (node (node (lf 1597587) (lf 878307491057238046) (lf 1597587) (lf 1597587)) (node (lf 93696104730989123072213014) (lf 8855301932278463594524) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811344076) (lf 114700) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926889361469)) (node (node (lf 1253401) (lf 1135014320159031342) (lf 1253401) (lf 1253401)) (node (lf 33538661785629) (lf 7084387488397454164012) (lf 33538661785629) (lf 33538661785629)) (node (lf 131407277777123) (lf 13288128526) (lf 131407277777123) (lf 131407277777123)) (lf 141304358969537)) (node (node (lf 15101075613) (lf 1026943873429831776) (lf 15101075613) (lf 15101075613)) (node (lf 1630403) (lf 8855446079352376918102) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314358828) (lf 8781695098869074690074) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3522871)) (node (node (lf 59927477723179) (lf 8264952076524132401176) (lf 59927477723179) (lf 59927477723179)) (node (lf 134154714497172) (lf 130853897093162) (lf 134154714497172) (lf 134154714497172)) (node (lf 2007219) (lf 130857453863016) (lf 2007219) (lf 2007219)) (lf 702645114081869848))) (node (node (node (lf 13356032135) (lf 878304193193394216) (lf 13356032135) (lf 13356032135)) (node (lf 1515577) (lf 9298275991627431346204) (lf 1515577) (lf 1515577)) (node (lf 140202699579599) (lf 846766893925957644) (lf 140202699579599) (lf 140202699579599)) (lf 139104127525053)) (node (node (lf 8043618171440365453450) (lf 878307492936286266) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472877) (lf 8264952088618760306734) (lf 139101174472877) (lf 139101174472877)) (node (lf 66528037642343) (lf 90169885884436) (lf 66528037642343) (lf 66528037642343)) (lf 3547567)) (node (node (lf 55528894341157) (lf 1117018061242564708) (lf 55528894341157) (lf 55528894341157)) (node (lf 876635) (lf 9372081028500401651824) (lf 876635) (lf 876635)) (node (lf 9298226494919463764140) (lf 120952453464106) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3227993)) (node (node (lf 1433647) (lf 8265105198911463276568) (lf 1433647) (lf 1433647)) (node (lf 5839167513) (lf 15839158380) (lf 5839167513) (lf 5839167513)) (lf 7852564533) (lf 1026927927625547800))) (node (node (node (lf 9961593105864873598986) (lf 837764098019508268) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416524441) (lf 8486511167091189219358) (lf 12416524441) (lf 12416524441)) (node (lf 1843421) (lf 1062952873400696844) (lf 1843421) (lf 1843421)) (lf 9445881521099733975230)) (node (node (lf 10537361557) (lf 1026926277485690944) (lf 10537361557) (lf 10537361557)) (node (lf 4228341791) (lf 7084387492795500675124) (lf 4228341791) (lf 4228341791)) (node (lf 132506789404901) (lf 127553281785876) (lf 132506789404901) (lf 132506789404901)) (lf 3326223)) (node (node (lf 6912548903) (lf 1135043458626453624) (lf 6912548903) (lf 6912548903)) (node (lf 8634058124478226382986) (lf 7986348044) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9372026984762366017742) (lf 13288128560) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3178861)) (node (node (lf 62126769446959) (lf 8412426952121298173980) (lf 62126769446959) (lf 62126769446959)) (node (lf 991257) (lf 84664140283912) (lf 991257) (lf 991257)) (lf 2040055) (lf 878300893853155356)))) (node (node (node (node (lf 1106053) (lf 1135014318951071772) (lf 1106053) (lf 1106053)) (node (lf 93091568007182266614972436) (lf 7084360458003596869660) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 68725718556701) (lf 120952453464072) (lf 68725718556701) (lf 68725718556701)) (lf 16980599003)) (node (node (lf 7822230220957885309074) (lf 878307492130979886) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 33539064504365) (lf 9150620980841263448104) (lf 33539064504365) (lf 33539064504365)) (node (lf 134706081112293) (lf 3221569550) (lf 134706081112293) (lf 134706081112293)) (lf 70926621089889)) (node (node (lf 14966841503) (lf 1135023667417153620) (lf 14966841503) (lf 14966841503)) (node (lf 11806492703664705601592) (lf 9298276008120105762874) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906726115) (lf 1071941381091885082) (lf 15906726115) (lf 15906726115)) (lf 3326257)) (node (node (lf 127555698237604) (lf 8486213926217247342616) (lf 127555698237604) (lf 127555698237604)) (node (lf 14430150867) (lf 12013748250) (lf 14430150867) (lf 14430150867)) (node (lf 17248952559) (lf 129755660517446) (lf 17248952559) (lf 17248952559)) (lf 3391869))) (node (node (node (lf 872488965) (lf 1026907585788018718) (lf 872488965) (lf 872488965)) (node (lf 1515671) (lf 8412679153700431380508) (lf 1515671) (lf 1515671)) (node (lf 9298154428528259072156) (lf 9932275724) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 114852565098911132447113276)) (node (node (lf 101165338640532) (lf 878307492533633076) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115557187757) (lf 8855301941074556616748) (lf 106115557187757) (lf 106115557187757)) (node (lf 131407143526599) (lf 15838576654) (lf 131407143526599) (lf 131407143526599)) (lf 141304224751841)) (node (node (lf 1843393) (lf 1117015862219309152) (lf 1843393) (lf 1843393)) (node (lf 6912860231) (lf 9150666047623862812768) (lf 6912860231) (lf 6912860231)) (node (lf 139104127639725) (lf 11006246948) (lf 139104127639725) (lf 139104127639725)) (lf 3506491)) (node (node (lf 59926672416805) (lf 7822257240352062128152) (lf 59926672416805) (lf 59926672416805)) (node (lf 52232641470535) (lf 120952453488688) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056403) (lf 140753461313646) (lf 2056403) (lf 2056403)) (lf 878294296514854936))) (node (node (node (lf 106507) (lf 1008913530189774888) (lf 106507) (lf 106507)) (node (lf 8120639541) (lf 6862999530218191224862) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918371161129118) (lf 103358119886860) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445872513899808129212)) (node (node (lf 33537051025429) (lf 1026922978950807610) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100905971869) (lf 8412553062806469427246) (lf 139100905971869) (lf 139100905971869)) (node (lf 66527500754985) (lf 846758097833033748) (lf 66527500754985) (lf 66527500754985)) (lf 3227913)) (node (node (lf 125905692598437) (lf 1144039659006836836) (lf 125905692598437) (lf 125905692598437)) (node (lf 1794253) (lf 135800021008392) (lf 1794253) (lf 1794253)) (node (lf 62129856897071) (lf 1062952873400696874) (lf 62129856897071) (lf 62129856897071)) (lf 3277151)) (node (node (lf 25841409253391) (lf 9150593950447406153752) (lf 25841409253391) (lf 25841409253391)) (node (lf 991319) (lf 1062958375723958342) (lf 991319) (lf 991319)) (lf 16712114389) (lf 1116999920173121560))) (node (node (node (lf 10134659219) (lf 1008900883859898412) (lf 10134659219) (lf 10134659219)) (node (lf 33539064422427) (lf 9150620975343705309214) (lf 33539064422427) (lf 33539064422427)) (node (lf 15504023779) (lf 15570108428) (lf 15504023779) (lf 15504023779)) (lf 70927023841401)) (node (node (lf 121508719730843) (lf 1080971125838446656) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523341855) (lf 9297996781644673400884) (lf 8523341855) (lf 8523341855)) (node (lf 132506789404841) (lf 9445723839029763080212) (lf 132506789404841) (lf 132506789404841)) (lf 3277083)) (node (node (lf 15503515811) (lf 1144052856904466556) (lf 15503515811) (lf 15503515811)) (node (lf 7449731143) (lf 127555362160652) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 15838576688) (lf 1974385) (lf 1974385)) (lf 3342701)) (node (node (lf 62126769446953) (lf 6641584557038233780252) (lf 62126769446953) (lf 62126769446953)) (node (lf 6241869851) (lf 9932275720) (lf 6241869851) (lf 6241869851)) (lf 2039929) (lf 878307490923020316)))) (node (node (node (node (lf 1597573) (lf 878294296917508126) (lf 1597573) (lf 1597573)) (node (lf 101716973625493) (lf 9297969746852769595420) (lf 101716973625493) (lf 101716973625493)) (node (lf 12839492372788973043740) (lf 14764703752) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 17114816699)) (node (node (lf 1237015) (lf 1008913530592428078) (lf 1237015) (lf 1237015)) (node (lf 68723570860077) (lf 8264925065921484406828) (lf 68723570860077) (lf 68723570860077)) (node (lf 1062977070778040484) (lf 140746078633998) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 116061638510497148659695680)) (node (node (lf 1302681) (lf 1026938375871692886) (lf 1302681) (lf 1302681)) (node (lf 12953575613) (lf 9298276011418640646208) (lf 12953575613) (lf 12953575613)) (node (lf 1941613) (lf 108861986488346) (lf 1941613) (lf 1941613)) (lf 3473717)) (node (node (lf 1417261) (lf 6862945483724127797272) (lf 1417261) (lf 1417261)) (node (lf 8043744303020015894674) (lf 12013830180) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248952553) (lf 127558113624156) (lf 17248952553) (lf 17248952553)) (lf 3359103))) (node (node (node (lf 2483134469) (lf 1116999920575774750) (lf 2483134469) (lf 2483134469)) (node (lf 1466519) (lf 9150593952646429409308) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424664186958) (lf 84665616777228) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 139105067180221)) (node (node (lf 32437673615379) (lf 1026927929504596020) (lf 32437673615379) (lf 32437673615379)) (node (lf 103916399665309) (lf 8855446056262632734764) (lf 103916399665309) (lf 103916399665309)) (node (lf 9076870068535266394278) (lf 693635709294297108) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 141303956250817)) (node (node (lf 2886000675) (lf 1135030259721961539) (lf 2886000675) (lf 2886000675)) (node (lf 963883583311200390) (lf 8855473108646722584676) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 139104396091565) (lf 8707709969688055742500) (lf 139104396091565) (lf 139104396091565)) (lf 3408193)) (node (node (lf 33538124849165) (lf 8486340027006813945880) (lf 33538124849165) (lf 33538124849165)) (node (lf 1108007568553951430) (lf 16577429564) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1728691) (lf 878300893584719896))) (node (node (node (lf 1269899) (lf 1035935127954047016) (lf 1269899) (lf 1269899)) (node (lf 8120639513) (lf 9297969747952281223198) (lf 8120639513) (lf 8120639513)) (node (lf 8657838175) (lf 393228) (lf 8657838175) (lf 8657838175)) (lf 115457138711704186634747966)) (node (node (lf 51131384569883) (lf 1116999922454822970) (lf 51131384569883) (lf 51131384569883)) (node (lf 9298023808194401697948) (lf 8265096203806836424750) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 62129454227497) (lf 103364025614356) (lf 62129454227497) (lf 62129454227497)) (lf 3260685)) (node (node (lf 125906229436549) (lf 1135033563021803622) (lf 125906229436549) (lf 125906229436549)) (node (lf 1794255) (lf 2023432) (lf 1794255) (lf 1794255)) (node (lf 110621361578709332567638062) (lf 14898937898) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3375461)) (node (node (lf 15973343398) (lf 9298185917435860516888) (lf 15973343398) (lf 15973343398)) (node (lf 8120967253) (lf 1071978769118249054) (lf 8120967253) (lf 8120967253)) (lf 16980549813) (lf 711654512359882780))) (node (node (node (lf 14161240211) (lf 1035935128222482476) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559963) (lf 9150368779262130241576) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876069) (lf 1044956066809085964) (lf 1876069) (lf 1876069)) (lf 70927023808625)) (node (node (lf 121508719730837) (lf 1135014321366990912) (lf 121508719730837) (lf 121508719730837)) (node (lf 17114341567) (lf 9150593965840568942644) (lf 17114341567) (lf 17114341567)) (node (lf 136904835899561) (lf 90170288537626) (lf 136904835899561) (lf 136904835899561)) (lf 3359007)) (node (node (lf 26940786647049) (lf 8264843990133075312664) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731087) (lf 12012830734) (lf 7449731087) (lf 7449731087)) (node (lf 70926084202601) (lf 1044956066809086000) (lf 70926084202601) (lf 70926084202601)) (lf 3457393)) (node (node (lf 11216124835161333661736) (lf 8855193845887406506012) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16846135515) (lf 846761396367736840) (lf 16846135515) (lf 16846135515)) (lf 1153058410315284712) (lf 963877533110681628))))) (node (node (node (node (node (lf 155653) (lf 1035913685531148316) (lf 155653) (lf 155653)) (node (lf 1466531) (lf 6862963500321660567580) (lf 1466531) (lf 1466531)) (node (lf 14698569883) (lf 1062934181702746120) (lf 14698569883) (lf 14698569883)) (lf 2056315)) (node (node (lf 46732801187861) (lf 1144008872681259052) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126003273486450842) (lf 8486511172588747358248) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 107598678076773038304280612) (lf 1153002877057400846) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 70927023611969)) (node (node (lf 10551816850382935736334) (lf 1008922877850550356) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325167) (lf 8412670162993851039802) (lf 17114325167) (lf 17114325167)) (node (lf 1117020816129425576) (lf 990876586591207450) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3162411)) (node (node (lf 89464347826474012186542088) (lf 6198817661073102192664) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 16040714439) (lf 127555362160654) (lf 16040714439) (lf 16040714439)) (node (lf 70926084186161) (lf 129754989428796) (lf 70926084186161) (lf 70926084186161)) (lf 3252619))) (node (node (node (lf 1335435) (lf 878300893987373086) (lf 1335435) (lf 1335435)) (node (lf 9002857885867424759956) (lf 9297996768450533867548) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139103322218701) (lf 17180917768) (lf 139103322218701) (lf 139103322218701)) (lf 70926889607277)) (node (node (lf 14429659287) (lf 1116988374428614702) (lf 14429659287) (lf 14429659287)) (node (lf 35738221912093) (lf 6862999537914772619308) (lf 35738221912093) (lf 35738221912093)) (node (lf 61029942616135) (lf 12616957966) (lf 61029942616135) (lf 61029942616135)) (lf 141304359002305)) (node (node (lf 15100780697) (lf 1135024766928781398) (lf 15100780697) (lf 15100780697)) (node (lf 581699) (lf 8855446078252865290324) (lf 581699) (lf 581699)) (node (lf 68726792429613) (lf 9445624763136495632410) (lf 68726792429613) (lf 68726792429613)) (lf 3424567)) (node (node (lf 24741897609229) (lf 7822203197156533583896) (lf 24741897609229) (lf 24741897609229)) (node (lf 134155184283858) (lf 2023466) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056437) (lf 129757271130206) (lf 2056437) (lf 2056437)) (lf 3277185))) (node (node (node (lf 1543626759) (lf 878296496611885096) (lf 1543626759) (lf 1543626759)) (node (lf 2023591) (lf 9298194926834138529820) (lf 2023591) (lf 2023591)) (node (lf 140202833862863) (lf 1062934181702746124) (lf 140202833862863) (lf 140202833862863)) (lf 139104664527069)) (node (node (lf 6862900449933387776138) (lf 1135014320561684532) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557138589) (lf 9298276000423524368428) (lf 106115557138589) (lf 106115557138589)) (node (lf 66527500755045) (lf 8559982885914686996500) (lf 66527500755045) (lf 66527500755045)) (lf 9482761497348356702400)) (node (node (lf 29140078370853) (lf 1035953271707844708) (lf 29140078370853) (lf 29140078370853)) (node (lf 860169) (lf 9298276032309361573990) (lf 860169) (lf 860169)) (node (lf 9298240007368016167084) (lf 130852890460196) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3195211)) (node (node (lf 15839109284) (lf 8855392002071987912728) (lf 15839109284) (lf 15839109284)) (node (lf 6510272597) (lf 15570722920) (lf 6510272597) (lf 6510272597)) (lf 8389566565) (lf 1008889888743620632))) (node (node (node (lf 9961448981879698046982) (lf 783720902490964012) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12953526441) (lf 8265096195010743402526) (lf 12953526441) (lf 12953526441)) (node (lf 1843423) (lf 12616957964) (lf 1843423) (lf 1843423)) (lf 140204578824415)) (node (node (lf 10478020865789331144716) (lf 963877535526600768) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592303) (lf 9150620984139798331438) (lf 4362592303) (lf 4362592303)) (node (lf 66528037642281) (lf 108861583835156) (lf 66528037642281) (lf 66528037642281)) (lf 3244303)) (node (node (lf 8412526040113556504708) (lf 1135039060579942512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925339) (lf 140749501890568) (lf 1925339) (lf 1925339)) (node (lf 140203907735759) (lf 990895278289027120) (lf 140203907735759) (lf 140203907735759)) (lf 3408231)) (node (node (lf 62125695688749) (lf 6862900449926877265948) (lf 62125695688749) (lf 62125695688749)) (node (lf 991329) (lf 1112519965682810988) (lf 991329) (lf 991329)) (lf 991351) (lf 783712106397941788)))) (node (node (node (node (lf 286739) (lf 1116978478823964700) (lf 286739) (lf 286739)) (node (lf 93089501971846011145191444) (lf 8264925057125391384604) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 68725987057749) (lf 990882084149297160) (lf 68725987057749) (lf 68725987057749)) (lf 8255266875)) (node (node (lf 117110136348821) (lf 837765197531136046) (lf 117110136348821) (lf 117110136348821)) (node (lf 35738222026797) (lf 9150611973642008690728) (lf 35738222026797) (lf 35738222026797)) (node (lf 130307766132963) (lf 990876586591076366) (lf 130307766132963) (lf 130307766132963)) (lf 70926889525345)) (node (node (lf 12819095707) (lf 1080980471888609364) (lf 12819095707) (lf 12819095707)) (node (lf 70922862567473) (lf 9150593969139103825978) (lf 70922862567473) (lf 70922862567473)) (node (lf 7315742763) (lf 990876586591256602) (lf 7315742763) (lf 7315742763)) (lf 3211569)) (node (node (lf 1044936279962468516) (lf 7895918115857467949080) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1974477) (lf 12013699092) (lf 1974477) (lf 1974477)) (node (lf 16175194349) (lf 120959567364166) (lf 16175194349) (lf 16175194349)) (lf 3449251))) (node (node (node (lf 1597603) (lf 954870333990141982) (lf 1597603) (lf 1597603)) (node (lf 1515699) (lf 9298023790048298139676) (lf 1515699) (lf 1515699)) (node (lf 8265136760400524181660) (lf 693635708220506124) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 68726792364093)) (node (node (lf 1677893641) (lf 1144009972192886830) (lf 1677893641) (lf 1677893641)) (node (lf 68723570810925) (lf 8264979109117012951084) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108608643271) (lf 14764703758) (lf 128108608643271) (lf 128108608643271)) (lf 141304358904033)) (node (node (lf 1581209) (lf 1035951072684589152) (lf 1581209) (lf 1581209)) (node (lf 1728707) (lf 9150593984532266614870) (lf 1728707) (lf 1728707)) (node (lf 139104396091627) (lf 90163175047204) (lf 139104396091627) (lf 139104396091627)) (lf 3359035)) (node (node (lf 59926403964941) (lf 8412526029114077249560) (lf 59926403964941) (lf 59926403964941)) (node (lf 1098999269653364884) (lf 135802302988336) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056439) (lf 140753058660456) (lf 2056439) (lf 2056439)) (lf 878287699444989976))) (node (node (node (lf 108862792450183) (lf 878307491728326696) (lf 108862792450183) (lf 108862792450183)) (node (lf 4362543157) (lf 8264898036627138740254) (lf 4362543157) (lf 4362543157)) (node (lf 140202699579551) (lf 11006148620) (lf 140202699579551) (lf 140202699579551)) (lf 9445872513900345131228)) (node (node (lf 8043618172539877081226) (lf 954870335869190202) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472861) (lf 8486313017503677579310) (lf 139101174472861) (lf 139101174472861)) (node (lf 7584161895) (lf 846758097832984596) (lf 7584161895) (lf 7584161895)) (lf 3383707)) (node (node (lf 55528894275589) (lf 1117018065000661092) (lf 55528894275589) (lf 55528894275589)) (node (lf 12175328519692063621130) (lf 9372081032898448162936) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9298240007367613317292) (lf 122052099309610) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3277149)) (node (node (lf 26941189349391) (lf 9150548914451132366872) (lf 26941189349391) (lf 26941189349391)) (node (lf 794711) (lf 16577822828) (lf 794711) (lf 794711)) (lf 7852433461) (lf 1035935126880305176))) (node (node (node (lf 81605370723245044522893318) (lf 878304193461829676) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16711622825) (lf 9150593953745941037086) (lf 16711622825) (lf 16711622825)) (node (lf 17248821469) (lf 13288128524) (lf 17248821469) (lf 17248821469)) (lf 9445881518900173848766)) (node (node (lf 12684861595) (lf 1026927930309902400) (lf 12684861595) (lf 12684861595)) (node (lf 8523341883) (lf 7822257255745224917044) (lf 8523341883) (lf 8523341883)) (node (lf 136904835916005) (lf 129752305074196) (lf 136904835916005) (lf 136904835916005)) (lf 3227925)) (node (node (lf 6912598055) (lf 1144050654123114616) (lf 6912598055) (lf 6912598055)) (node (lf 1810637) (lf 16576282636) (lf 1810637) (lf 1810637)) (node (lf 8855513644349823500462) (lf 14764703792) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3195245)) (node (node (lf 35737416605737) (lf 9150296715071022415900) (lf 35737416605737) (lf 35737416605737)) (node (lf 12691900407449786155032) (lf 114696) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 2089207) (lf 837755301926486044)))) (node (node (node (node (lf 1138821) (lf 1144000076588236828) (lf 1138821) (lf 1138821)) (node (lf 93091568025196665124454420) (lf 7896017197248293535772) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12839492374438441861204) (lf 12616957960) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16980598971)) (node (node (lf 7822230218758660702340) (lf 954870335063883822) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33539064504349) (lf 9150666016837537234984) (lf 33539064504349) (lf 33539064504349)) (node (lf 130307766132901) (lf 103358119886862) (lf 130307766132901) (lf 130307766132901)) (lf 70926621089857)) (node (node (lf 999903581552459926) (lf 1144030866671910996) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806492703664705601584) (lf 9150666030031676768320) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 16846266603) (lf 103364428267546) (lf 16846266603) (lf 16846266603)) (lf 3375413)) (node (node (lf 90067113590792198824411146) (lf 9150296712871999160344) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698586323) (lf 16577151002) (lf 14698586323) (lf 14698586323)) (node (lf 141303419347177) (lf 130855172161606) (lf 141303419347177) (lf 141303419347177)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 1080950781316562974) (lf 1409359877) (lf 1409359877)) (node (lf 2023609) (lf 8412724189696705167388) (lf 2023609) (lf 2023609)) (node (lf 9298167940976408625308) (lf 990873288056143884) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 114852675792886373586534460)) (node (node (lf 1269787) (lf 954870335466537012) (lf 1269787) (lf 1269787)) (node (lf 106115557187741) (lf 9150449846254446313516) (lf 106115557187741) (lf 106115557187741)) (node (lf 127008828350631) (lf 15972810766) (lf 127008828350631) (lf 127008828350631)) (lf 141304224751809)) (node (node (lf 1008911880251736216) (lf 1117015865977405536) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 6912925767) (lf 9298240000213807661152) (lf 6912925767) (lf 6912925767)) (node (lf 139104396091621) (lf 990882084149395492) (lf 139104396091621) (lf 139104396091621)) (lf 3522875)) (node (node (lf 33538393350157) (lf 7896044216647034552344) (lf 33538393350157) (lf 33538393350157)) (node (lf 47834326425623) (lf 120954265763888) (lf 47834326425623) (lf 47834326425623)) (lf 2056371) (lf 774702708119928856))) (node (node (node (lf 122891) (lf 1026913083346157608) (lf 122891) (lf 122891)) (node (lf 4362543145) (lf 8264952079822667284510) (lf 4362543145) (lf 4362543145)) (node (lf 1843297) (lf 344076) (lf 1843297) (lf 1843297)) (lf 9445872510601273245884)) (node (node (lf 51129237069845) (lf 1080966174479351866) (lf 51129237069845) (lf 51129237069845)) (node (lf 139100905906333) (lf 9150422825756193669166) (lf 139100905906333) (lf 139100905906333)) (node (lf 7047274537) (lf 9932505108) (lf 7047274537) (lf 7047274537)) (lf 3178765)) (node (node (lf 125905424130181) (lf 1144039662764933220) (lf 125905424130181) (lf 125905424130181)) (node (lf 1925325) (lf 417800) (lf 1925325) (lf 1925325)) (node (lf 69826572574767) (lf 1071960072789655594) (lf 69826572574767) (lf 69826572574767)) (lf 3318163)) (node (node (lf 61026049810447) (lf 9298167903037351002136) (lf 61026049810447) (lf 61026049810447)) (node (lf 712729) (lf 1044956071842349148) (lf 712729) (lf 712729)) (lf 16712114357) (lf 1134990678310223896))) (node (node (node (lf 10403094675) (lf 1008913530458210348) (lf 10403094675) (lf 10403094675)) (node (lf 94902964506261946789871642) (lf 9298194927933650157598) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15772459235) (lf 15838576652) (lf 15772459235) (lf 15772459235)) (lf 70927023841393)) (node (node (lf 12684861589) (lf 1116998270033264704) (lf 12684861589) (lf 12684861589)) (node (lf 12953575611) (lf 9298023803242437673012) (lf 12953575611) (lf 12953575611)) (node (lf 136904835915945) (lf 738675004102967322) (lf 136904835915945) (lf 136904835915945)) (lf 3375389)) (node (node (lf 15503581351) (lf 5829873772398985314328) (lf 15503581351) (lf 15503581351)) (node (lf 5302181903) (lf 129754385448972) (lf 5302181903) (lf 5302181903)) (node (lf 62129856946281) (lf 15972810800) (lf 62129856946281) (lf 62129856946281)) (lf 3162479)) (node (node (lf 91882494649641645491191848) (lf 7084306414808068325404) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 6376087579) (lf 990873288056143880) (lf 6376087579) (lf 6376087579)) (lf 8658034793) (lf 954848892238331932)))) (node (node (node (node (lf 1138823) (lf 774706006654812190) (lf 1138823) (lf 1138823)) (node (lf 103915996881045) (lf 7084387479601361141788) (lf 103915996881045) (lf 103915996881045)) (node (lf 12839492374438441811996) (lf 14898937864) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16846250171)) (node (node (lf 2080579607) (lf 1026916381881040942) (lf 2080579607) (lf 2080579607)) (node (lf 68723570860061) (lf 8855220876281263800364) (lf 68723570860061) (lf 68723570860061)) (node (lf 1099005867797004452) (lf 103358119936014) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 116061638510497148122693696)) (node (node (lf 15100797081) (lf 1035945575126450262) (lf 15100797081) (lf 15100797081)) (node (lf 12953559225) (lf 9372062987713613070400) (lf 12953559225) (lf 12953559225)) (node (lf 68726792478821) (lf 120956614574106) (lf 68726792478821) (lf 68726792478821)) (lf 3506485)) (node (node (lf 26941055131685) (lf 8264898033328603856920) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 11006828580) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837160) (lf 129757136912476) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3383707))) (node (node (node (lf 11074183301) (lf 1134993976845107230) (lf 11074183301) (lf 11074183301)) (node (lf 1564839) (lf 9298167905236374257692) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424664121374) (lf 846761396367736844) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 139105067049149)) (node (node (lf 50031738740763) (lf 1035935128759353396) (lf 50031738740763) (lf 50031738740763)) (node (lf 139100906021045) (lf 9150593961442522431532) (lf 139100906021045) (lf 139100906021045)) (node (lf 9076843046387410583718) (lf 693635709696950292) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 141303956119745)) (node (node (lf 11208532131) (lf 1135030264486920288) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 9150621013826612281444) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507057627309) (lf 108862657576996) (lf 132507057627309) (lf 132507057627309)) (lf 3440961)) (node (node (lf 59926403915789) (lf 9150422813661565763608) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108007568553951382) (lf 1044938479656304700) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9224480056518695862450) (lf 878304192119652376))) (node (node (node (lf 1206980094170578948) (lf 1080971124227833896) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12953526453) (lf 7822257243650597011486) (lf 12953526453) (lf 12953526453)) (node (lf 8657838173) (lf 120952453464076) (lf 8657838173) (lf 8657838173)) (lf 115457138711704186634616894)) (node (node (lf 33537050976269) (lf 1135009370007896122) (lf 33537050976269) (lf 33537050976269)) (node (lf 9298023808194401632412) (lf 8486511175887282241582) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8121032805) (lf 7305757411287486660628) (lf 8121032805) (lf 8121032805)) (lf 3293453)) (node (node (lf 6641602578041397330052) (lf 1144040762276560998) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1925327) (lf 127555362160648) (lf 1925327) (lf 1925327)) (node (lf 110621361578709332299202606) (lf 15570108458) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3391845)) (node (node (lf 15973466287) (lf 9150620972045170425880) (lf 15973466287) (lf 15973466287)) (node (lf 6510256153) (lf 1062977067421630568) (lf 6510256153) (lf 6510256153)) (lf 16443547861) (lf 756690508633669660))) (node (node (node (lf 1220629) (lf 1080958477897957420) (lf 1220629) (lf 1220629)) (node (lf 138001394393243) (lf 8486313014205142695976) (lf 138001394393243) (lf 138001394393243)) (node (lf 59930430972003) (lf 1153042459476590604) (lf 59930430972003) (lf 59930430972003)) (lf 70927023808609)) (node (node (lf 990895282651873428) (lf 1144019867797536832) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819325103) (lf 9298167918430513791028) (lf 12819325103) (lf 12819325103)) (node (lf 136905372803241) (lf 8707601877799440515098) (lf 136905372803241) (lf 136905372803241)) (lf 3440927)) (node (node (lf 57727649128485) (lf 8412417942723020161048) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695943) (lf 12012879886) (lf 1695943) (lf 1695943)) (node (lf 62129856913457) (lf 108864268189756) (lf 62129856913457) (lf 62129856913457)) (lf 3482023)) (node (node (lf 434227) (lf 9150341751067296202780) (lf 434227) (lf 434227)) (node (lf 14832853147) (lf 10334978056) (lf 14832853147) (lf 14832853147)) (lf 9445854497302812360888) (lf 1008892087766876188))))) (node (node (node (node (node (lf 286725) (lf 1035935127148740636) (lf 286725) (lf 286725)) (node (lf 1466515) (lf 7084324429206577840156) (lf 1466515) (lf 1466515)) (node (lf 16846119067) (lf 1071941381091704840) (lf 16846119067) (lf 16846119067)) (lf 8523849851)) (node (node (lf 83418980732527781374738436) (lf 1144021519279570988) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1126004372998078618) (lf 8855446054063609479208) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13134568226422340206628) (lf 84665214124046) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 70926889590897)) (node (node (lf 10551960982613777399830) (lf 1026937272601968724) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325151) (lf 8486457139288823463994) (lf 17114325151) (lf 17114325151)) (node (lf 1117024664621449384) (lf 1044919782924959770) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3195179)) (node (node (lf 128104447402149) (lf 6641539518842936737816) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040845519) (lf 129754385448974) (lf 16040845519) (lf 16040845519)) (node (lf 70926084153393) (lf 130854501072956) (lf 70926084153393) (lf 70926084153393)) (lf 3375481))) (node (node (node (lf 1597579) (lf 837756401438113822) (lf 1597579) (lf 1597579)) (node (lf 9002839869819446395028) (lf 9371783744745506291740) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103322218653) (lf 1044956066809085960) (lf 139103322218653) (lf 139103322218653)) (lf 70926889492573)) (node (node (lf 14429642899) (lf 1116999921649516590) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311917) (lf 7084360466799689891884) (lf 68723839311917) (lf 68723839311917)) (node (lf 108203214782563847118798886) (lf 1044938474622779406) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141304358969585)) (node (node (lf 1581213) (lf 1144031966183538774) (lf 1581213) (lf 1581213)) (node (lf 680003) (lf 9150593983432754987092) (lf 680003) (lf 680003)) (node (lf 13429734148749317144620) (lf 8560280126788628873242) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3473719)) (node (node (lf 59926403964965) (lf 6862999526919656341528) (lf 59926403964965) (lf 59926403964965)) (node (lf 120960574963860) (lf 127555362160682) (lf 120960574963860) (lf 120960574963860)) (node (lf 2007267) (lf 130856782774366) (lf 2007267) (lf 2007267)) (lf 3342721))) (node (node (node (lf 4764852231) (lf 878297596123529256) (lf 4764852231) (lf 4764852231)) (node (lf 2023575) (lf 9150666010240467468316) (lf 2023575) (lf 2023575)) (node (lf 140202833862815) (lf 1153006175592333324) (lf 140202833862815) (lf 140202833862815)) (lf 139104664527037)) (node (node (lf 8043492070650799079562) (lf 1144021519816441908) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472885) (lf 9372062976718496792620) (lf 139101174472885) (lf 139101174472885)) (node (lf 7047274597) (lf 8707556838504631844884) (lf 7047274597) (lf 7047274597)) (lf 3318163)) (node (node (lf 55528357437477) (lf 1080989264223535204) (lf 55528357437477) (lf 55528357437477)) (node (lf 745551) (lf 9298276037806919712880) (lf 745551) (lf 745551)) (node (lf 8855504637150434525356) (lf 103358119936042) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3260747)) (node (node (lf 15839232173) (lf 9150539907251877609496) (lf 15839232173) (lf 15839232173)) (node (lf 712789) (lf 15570231400) (lf 712789) (lf 712789)) (lf 8389566549) (lf 1008913529116033048))) (node (node (node (lf 9961593097067773902854) (lf 878297596391964716) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12953526425) (lf 9150539910550412492830) (lf 12953526425) (lf 12953526425)) (node (lf 17248821471) (lf 990895278289027084) (lf 17248821471) (lf 17248821471)) (lf 9445881521099734106334)) (node (node (lf 10478164998020038606868) (lf 1008911878976176192) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523358271) (lf 9298194936729743179822) (lf 8523358271) (lf 8523358271)) (node (lf 7584161833) (lf 120956211920916) (lf 7584161833) (lf 7584161833)) (lf 3260687)) (node (node (lf 8412526040113757855876) (lf 1144046259834699888) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794187) (lf 12012601356) (lf 1794187) (lf 1794187)) (node (lf 140203907735727) (lf 999902477677985840) (lf 140203907735727) (lf 140203907735727)) (lf 3457383)) (node (node (lf 35737416622121) (lf 7822131141761518780444) (lf 35737416622121) (lf 35737416622121)) (node (lf 794649) (lf 1153052358504087662) (lf 794649) (lf 794649)) (lf 1040503) (lf 878297595318222876)))) (node (node (node (node (lf 548899) (lf 1116999920441557020) (lf 548899) (lf 548899)) (node (lf 93091568025198314593337380) (lf 8855220867485170778140) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332555767837) (lf 344072) (lf 53332555767837) (lf 53332555767837)) (lf 17114833147)) (node (node (lf 6641530511650192507012) (lf 878304193596047406) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35738222026781) (lf 9298185926231953539112) (lf 35738222026781) (lf 35738222026781)) (node (lf 128108474425509) (lf 1071941381091704846) (lf 128108474425509) (lf 128108474425509)) (lf 70926889525313)) (node (node (lf 14966579355) (lf 1117009268907638868) (lf 14966579355) (lf 14966579355)) (node (lf 11806208975238779568176) (lf 9150611983537613340730) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449960491) (lf 999883785980215322) (lf 7449960491) (lf 7449960491)) (lf 3260721)) (node (node (lf 127554691580068) (lf 8264852997332330070040) (lf 127554691580068) (lf 127554691580068)) (node (lf 1974497) (lf 16577101844) (lf 1974497) (lf 1974497)) (node (lf 141303419363561) (lf 122059079008326) (lf 141303419363561) (lf 141303419363561)) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 1008893187278503966) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1564857) (lf 8265096193911231774748) (lf 1564857) (lf 1564857)) (node (lf 9298167940976811344028) (lf 81367081844748) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 114852675792889672658419772)) (node (node (lf 10268893333) (lf 1144021519413788718) (lf 10268893333) (lf 10268893333)) (node (lf 68723570810909) (lf 8855274919476792344620) (lf 68723570810909) (lf 68723570810909)) (node (lf 131407277777095) (lf 14898937870) (lf 131407277777095) (lf 131407277777095)) (lf 141304358904001)) (node (node (lf 1843353) (lf 1080987063388209219) (lf 1843353) (lf 1843353)) (node (lf 1859779) (lf 9298185957018279116896) (lf 1859779) (lf 1859779)) (node (lf 132507057873069) (lf 11006197796) (lf 132507057873069) (lf 132507057873069)) (lf 3391803)) (node (node (lf 33538393350181) (lf 8486313005409049673752) (lf 33538393350181) (lf 33538393350181)) (node (lf 134155184283796) (lf 1466416) (lf 134155184283796) (lf 134155184283796)) (node (lf 2023603) (lf 130857722298476) (lf 2023603) (lf 2023603)) (lf 711652313336627224))) (node (node (node (lf 2751668233) (lf 954870334661230632) (lf 2751668233) (lf 2751668233)) (node (lf 3825639465) (lf 9150341752166807830558) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918371161194702) (lf 1062939679260966924) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445872513900345131196)) (node (node (lf 1286173) (lf 1008908580441292858) (lf 1286173) (lf 1286173)) (node (lf 103915996946589) (lf 7822257252446690033710) (lf 103915996946589) (lf 103915996946589)) (node (lf 62129454243881) (lf 9932455956) (lf 62129454243881) (lf 62129454243881)) (lf 3178761)) (node (node (lf 99517413531813) (lf 1135032459752079460) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695949) (lf 12012601352) (lf 1695949) (lf 1695949)) (node (lf 1957999) (lf 129749620228138) (lf 1957999) (lf 1957999)) (lf 3293533)) (node (node (lf 61026184060971) (lf 8412724187497681911832) (lf 61026184060971) (lf 61026184060971)) (node (lf 8120967255) (lf 15973376110) (lf 8120967255) (lf 8120967255)) (lf 16980582645) (lf 1080971123154092056))) (node (node (node (lf 1204243) (lf 864785695783780396) (lf 1204243) (lf 1204243)) (node (lf 16711622809) (lf 9298167906335885885470) (lf 16711622809) (lf 16711622809)) (node (lf 2105569) (lf 14764703756) (lf 2105569) (lf 2105569)) (lf 9408965512754617893054)) (node (node (lf 14832345243) (lf 1035935129564659776) (lf 14832345243) (lf 14832345243)) (node (lf 4228243487) (lf 8264979113515059462196) (lf 4228243487) (lf 4228243487)) (node (lf 128108608659625) (lf 130851816718356) (lf 128108608659625) (lf 128108608659625)) (lf 3162395)) (node (node (lf 11745435815) (lf 1144050657881211000) (lf 11745435815) (lf 11745435815)) (node (lf 1941709) (lf 1466380) (lf 1941709) (lf 1941709)) (node (lf 9372026984762365821102) (lf 14898937904) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3260781)) (node (node (lf 62125695672361) (lf 9297870667660967264284) (lf 62125695672361) (lf 62125695672361)) (node (lf 1794139) (lf 693635708220506120) (lf 1794139) (lf 1794139)) (lf 2023655) (lf 878304192388087836)))) (node (node (node (node (lf 1204357) (lf 1144021518205829148) (lf 1204357) (lf 1204357)) (node (lf 103916265447589) (lf 8264952078723155656732) (lf 103916265447589) (lf 103916265447589)) (node (lf 12839366271999406669852) (lf 990895278289027080) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 17114816747)) (node (node (lf 7822230220957683957892) (lf 963877534318641198) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 68723570860085) (lf 9372026945722454507560) (lf 68723570860085) (lf 68723570860085)) (node (lf 134706081079461) (lf 344078) (lf 134706081079461) (lf 134706081079461)) (lf 70926620958785)) (node (node (lf 1302685) (lf 1008923977362178134) (lf 1302685) (lf 1302685)) (node (lf 11806492703664705568816) (lf 9298239982621621616704) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16040943843) (lf 8117414153830718210074) (lf 16040943843) (lf 16040943843)) (lf 3391797)) (node (node (lf 90068884478223274941366282) (lf 9297870665461944008728) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698602707) (lf 1044933530176258074) (lf 14698602707) (lf 14698602707)) (node (lf 16175177961) (lf 140750776959046) (lf 16175177961) (lf 16175177961)) (lf 3473789))) (node (node (node (lf 2483101701) (lf 1080971123556745246) (lf 2483101701) (lf 2483101701)) (node (lf 1564851) (lf 8486511165991677591580) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 1044916484389896204) (lf 1826911) (lf 1826911)) (lf 141304224768237)) (node (node (lf 32437673631771) (lf 1008913530995081268) (lf 32437673631771) (lf 32437673631771)) (node (lf 139101174472891) (lf 9298023798844391161900) (lf 139101174472891) (lf 139101174472891)) (node (lf 131407143297191) (lf 17180917774) (lf 131407143297191) (lf 131407143297191)) (lf 141304224555201)) (node (node (lf 1335331) (lf 1135030259721961483) (lf 1335331) (lf 1335331)) (node (lf 6912794631) (lf 9298276029010826690656) (lf 6912794631) (lf 6912794631)) (node (lf 132507057823917) (lf 1062939679261065252) (lf 132507057823917) (lf 132507057823917)) (lf 3350935)) (node (node (lf 59927477755949) (lf 8264979098121896673304) (lf 59927477755949) (lf 59927477755949)) (node (lf 122609976631495) (lf 130853897093168) (lf 122609976631495) (lf 122609976631495)) (lf 1859795) (lf 878296495538143256))) (node (node (node (lf 221195) (lf 1026927928699289640) (lf 221195) (lf 221195)) (node (lf 4362543129) (lf 8412526032412612132894) (lf 4362543129) (lf 4362543129)) (node (lf 6510338141) (lf 129749620178956) (lf 6510338141) (lf 6510338141)) (lf 2089087)) (node (node (lf 33537051025421) (lf 1080971125435793466) (lf 33537051025421) (lf 33537051025421)) (node (lf 7084401006900703232156) (lf 8855301942174068244526) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 66528037642341) (lf 990873288056373268) (lf 66528037642341) (lf 66528037642341)) (lf 3195149)) (node (node (lf 125906229502117) (lf 1080990367493259366) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679499) (lf 1466376) (lf 1679499) (lf 1679499)) (node (lf 69826438291503) (lf 13288128554) (lf 69826438291503) (lf 69826438291503)) (lf 3342687)) (node (node (lf 12752117926) (lf 8486529178191163850776) (lf 12752117926) (lf 12752117926)) (node (lf 8120885273) (lf 1071977669606621276) (lf 8120885273) (lf 8120885273)) (lf 16980549861) (lf 1135014318682636312))) (node (node (node (lf 14161191059) (lf 1026915282369413164) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665770) (lf 6641611585233067819048) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15504007331) (lf 15972810764) (lf 15504007331) (lf 15504007331)) (lf 70927023841377)) (node (node (lf 14832345237) (lf 1116999922857476160) (lf 14832345237) (lf 14832345237)) (node (lf 12953575599) (lf 8265096207105371308084) (lf 12953575599) (lf 12953575599)) (node (lf 136905372803301) (lf 738675004505620506) (lf 136905372803301) (lf 136905372803301)) (lf 3440925)) (node (node (lf 8486285992611741450374) (lf 6198808653873847435288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449862223) (lf 130853897093132) (lf 7449862223) (lf 7449862223)) (node (lf 70926084202605) (lf 17180917808) (lf 70926084202605) (lf 70926084202605)) (lf 3285391)) (node (node (lf 11216124826914795126824) (lf 8264898035527627112476) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14967087323) (lf 84665214124040) (lf 14967087323) (lf 14967087323)) (lf 113643749955258445950943288) (lf 954870333855924252)))) (node (node (node (node (lf 1335431) (lf 783713205909569566) (lf 1335431) (lf 1335431)) (node (lf 134702859460773) (lf 7822257242551085383708) (lf 134702859460773) (lf 134702859460773)) (node (lf 139103322218715) (lf 15570108424) (lf 139103322218715) (lf 139103322218715)) (lf 16846119099)) (node (node (lf 5838725143) (lf 1026927929101942830) (lf 5838725143) (lf 5838725143)) (node (lf 35738221977645) (lf 9150368781461153497132) (lf 35738221977645) (lf 35738221977645)) (node (lf 1099008066820260004) (lf 393230) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304359002361)) (node (node (lf 1581215) (lf 1080981571400237142) (lf 1581215) (lf 1581215)) (node (lf 17248559293) (lf 9372081002112122585152) (lf 17248559293) (lf 17248559293)) (node (lf 68727060930661) (lf 127553684439066) (lf 68727060930661) (lf 68727060930661)) (lf 3522869)) (node (node (lf 33538393350187) (lf 8486258962213521129496) (lf 33538393350187) (lf 33538393350187)) (node (lf 6241820693) (lf 16577232932) (lf 6241820693) (lf 6241820693)) (node (lf 1007733) (lf 130856648556636) (lf 1007733) (lf 1007733)) (lf 3408255))) (node (node (node (lf 11007066245) (lf 1135014319085289502) (lf 11007066245) (lf 11007066245)) (node (lf 1564823) (lf 8486529180390187106332) (lf 1564823) (lf 1564823)) (node (lf 123710025195735) (lf 10334978060) (lf 123710025195735) (lf 123710025195735)) (lf 141304224653533)) (node (node (lf 85232590831888008332066826) (lf 1080971125033140276) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103916399599773) (lf 9371954890327439704108) (lf 103916399599773) (lf 103916399599773)) (node (lf 9076870067985174806694) (lf 6936669407425293664276) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9482770506747171569856)) (node (node (lf 15235063971) (lf 1144037459983581280) (lf 15235063971) (lf 15235063971)) (node (lf 860231) (lf 9150666049822886068324) (lf 860231) (lf 860231)) (node (lf 139104127590605) (lf 120957285662756) (lf 139104127590605) (lf 139104127590605)) (lf 3522881)) (node (node (lf 59927477723149) (lf 9297996766251510611992) (lf 59927477723149) (lf 59927477723149)) (node (lf 1108003719927611542) (lf 16577511494) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2007157) (lf 878307490654584856))) (node (node (node (lf 1206988890263601156) (lf 1116999921246863400) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12416622761) (lf 8264979101420431556638) (lf 12416622761) (lf 12416622761)) (node (lf 15101321437) (lf 122052099309580) (lf 15101321437) (lf 15101321437)) (lf 141304358887647)) (node (node (lf 51129237020685) (lf 1135014320964337722) (lf 51129237020685) (lf 51129237020685)) (node (lf 9298010295745849426076) (lf 9150593962542034059310) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 66527500738601) (lf 8117414150532183326740) (lf 66527500738601) (lf 66527500738601)) (lf 3326221)) (node (node (lf 8412526040113757855906) (lf 1117024658312331376) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1695883) (lf 135805256138760) (lf 1695883) (lf 1695883)) (node (lf 140203907735787) (lf 15838576682) (lf 140203907735787) (lf 140203907735787)) (lf 3457381)) (node (node (lf 130854635823270) (lf 9298194924635115274264) (lf 130854635823270) (lf 130854635823270)) (node (lf 991317) (lf 1071984266676387944) (lf 991317) (lf 991317)) (lf 16443547829) (lf 878294296783290396))) (node (node (node (lf 29139004497941) (lf 1080971124496269356) (lf 29139004497941) (lf 29139004497941)) (node (lf 855787295844221082) (lf 9150395800859894513704) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 64328745951333) (lf 693635708220506126) (lf 64328745951333) (lf 64328745951333)) (lf 70927023808577)) (node (node (lf 1302559) (lf 1144021520621748288) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 9150620987438333214772) (lf 12819325087) (lf 12819325087)) (node (lf 1117024664621465828) (lf 8781388854094412939290) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490079)) (node (node (lf 57727112224777) (lf 8486204919017992585240) (lf 57727112224777) (lf 57727112224777)) (node (lf 1827023) (lf 417806) (lf 1827023) (lf 1827023)) (node (lf 70926084202545) (lf 120958896275516) (lf 70926084202545) (lf 70926084202545)) (lf 3359091)) (node (node (lf 483379) (lf 9297915703657241051164) (lf 483379) (lf 483379)) (node (lf 14967070931) (lf 990876586591076360) (lf 14967070931) (lf 14967070931)) (lf 1153058410315284664) (lf 1008913529384468508))))) (node (node (node (node (node (lf 155655) (lf 1080949681804935196) (lf 155655) (lf 155655)) (node (lf 1482805) (lf 6862972507520915324956) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675162) (lf 1153006175592333320) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8389615675)) (node (node (lf 99516339658901) (lf 810743599766863918) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548349) (lf 9150593959243499175976) (lf 1548349) (lf 1548349)) (node (lf 13134604255219359170596) (lf 84665616777230) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 70926889590881)) (node (node (lf 10551960982613777367054) (lf 1026937276360065108) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1581121) (lf 8412724206189379584058) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 846761396367917082) (lf 1925227) (lf 1925227)) (lf 3309867)) (node (node (lf 128105521160357) (lf 6862900447727854010392) (lf 128105521160357) (lf 128105521160357)) (node (lf 1974479) (lf 130853897093134) (lf 1974479) (lf 1974479)) (node (lf 13577380161132323209264) (lf 140750105870396) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3408249))) (node (node (node (lf 1335443) (lf 864777999202385950) (lf 1335443) (lf 1335443)) (node (lf 9002857884217955877012) (lf 8265006121918684200988) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 139103053717661) (lf 3221340172) (lf 139103053717661) (lf 139103053717661)) (lf 70926889492541)) (node (node (lf 14429708439) (lf 1135002772938129454) (lf 14429708439) (lf 14429708439)) (node (lf 68723839311901) (lf 9297969755648862617644) (lf 68723839311901) (lf 68723839311901)) (node (lf 108203214755541699262988326) (lf 1071960072789655566) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 141304358969569)) (node (node (lf 1843357) (lf 1026943869671735392) (lf 1843357) (lf 1843357)) (node (lf 811075) (lf 9298167936022699835476) (lf 811075) (lf 811075)) (node (lf 13429788193594314407980) (lf 9445723842328297963546) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3506487)) (node (node (lf 33538124898317) (lf 7896017195049270280216) (lf 33538124898317) (lf 33538124898317)) (node (lf 1098999269653364884) (lf 129754385449002) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007251) (lf 129757942218856) (lf 2007251) (lf 2007251)) (lf 107215269134347))) (node (node (node (lf 13355901063) (lf 878300894658461736) (lf 13355901063) (lf 13355901063)) (node (lf 9076653869361316282518) (lf 9298239962830412316700) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699612375) (lf 90163174998028) (lf 140202699612375) (lf 140202699612375)) (lf 139104664395965)) (node (node (lf 8043618172539944263818) (lf 864793392365174842) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557073053) (lf 9372080991117006307372) (lf 106115557073053) (lf 106115557073053)) (node (lf 57731273498665) (lf 9445426601454356086804) (lf 57731273498665) (lf 57731273498665)) (lf 3326211)) (node (node (lf 55528894308389) (lf 1080989267981631588) (lf 55528894308389) (lf 55528894308389)) (node (lf 876623) (lf 9372063014101892137072) (lf 876623) (lf 876623)) (node (lf 9298240007368015970476) (lf 393258) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3342667)) (node (node (lf 129754989961380) (lf 9298113859841822457880) (lf 129754989961380) (lf 129754989961380)) (node (lf 8120885333) (lf 16577790056) (lf 8120885333) (lf 8120885333)) (lf 8389566517) (lf 1026904287253135384))) (node (node (node (lf 9961593105863866925062) (lf 878300894926897196) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16711688377) (lf 8412724190796216795166) (lf 16711688377) (lf 16711688377)) (node (lf 17248821469) (lf 1044938474622779404) (lf 17248821469) (lf 17248821469)) (lf 9445881521099734106302)) (node (node (lf 10478164998020038606860) (lf 1008913531800387648) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228341807) (lf 9298239972726016966702) (lf 4228341807) (lf 4228341807)) (node (lf 8121032745) (lf 122055723565076) (lf 8121032745) (lf 8121032745)) (lf 3293455)) (node (node (lf 3154452519) (lf 1135043454868357240) (lf 3154452519) (lf 3154452519)) (node (lf 1925259) (lf 3422945292) (lf 1925259) (lf 1925259)) (node (lf 140203773452463) (lf 1062952873400696880) (lf 140203773452463) (lf 140203773452463)) (lf 3539303)) (node (node (lf 62125695688745) (lf 8264852999531353325596) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120967193) (lf 98312) (lf 8120967193) (lf 8120967193)) (lf 974951) (lf 810733704162213916)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1134992877333479452) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93091568025198314593337364) (lf 6862999529118679597084) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725987057693) (lf 393224) (lf 68725987057693) (lf 68725987057693)) (lf 16980599019)) (node (node (lf 7822122132367603810436) (lf 864786795295408174) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 68723839311931) (lf 8855473075661373751336) (lf 68723839311931) (lf 68723839311931)) (node (lf 130307497681061) (lf 1153006175592333326) (lf 130307497681061) (lf 130307497681061)) (lf 70926889394241)) (node (node (lf 14966579351) (lf 1135023663659057236) (lf 14966579351) (lf 14966579351)) (node (lf 96718788228421268288241712) (lf 9150620990736868098106) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040960235) (lf 1044919782925008922) (lf 16040960235) (lf 16040960235)) (lf 3309873)) (node (node (lf 127555698237606) (lf 8412426949922274918424) (lf 127555698237606) (lf 127555698237606)) (node (lf 131956429406412) (lf 846761400327438362) (lf 131956429406412) (lf 131956429406412)) (node (lf 16175194345) (lf 127556637229126) (lf 16175194345) (lf 16175194345)) (lf 3219847))) (node (node (node (lf 1089541) (lf 1008913529518686238) (lf 1089541) (lf 1089541)) (node (lf 1515687) (lf 8855392004271011168284) (lf 1515687) (lf 1515687)) (node (lf 9298167940976811278492) (lf 846758097832804364) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 114852675792889672658288700)) (node (node (lf 12416393365) (lf 878304193998700596) (lf 12416393365) (lf 12416393365)) (node (lf 106115557187765) (lf 9297996777246626889772) (lf 106115557187765) (lf 106115557187765)) (node (lf 128108608413863) (lf 15570108430) (lf 128108608413863) (lf 128108608413863)) (lf 141304224751857)) (node (node (lf 15101075609) (lf 1080987068958376032) (lf 15101075609) (lf 15101075609)) (node (lf 1630279) (lf 9150621011627589025888) (lf 1630279) (lf 1630279)) (node (lf 139104127639781) (lf 1062939679261016100) (lf 139104127639781) (lf 139104127639781)) (lf 3440955)) (node (node (lf 26941055082509) (lf 9297969744653746339864) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 2023472) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 140753327095916) (lf 2056419) (lf 2056419)) (lf 878288798956634136))) (node (node (node (lf 9740061028098481635332) (lf 963877533915988008) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3825639449) (lf 8264925058224903012382) (lf 3825639449) (lf 3825639449)) (node (lf 8265145767599913156766) (lf 3221569548) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445872513900345000124)) (node (node (lf 15944730714125) (lf 1008913531397734458) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100905971885) (lf 8264979110216524578862) (lf 139100905971885) (lf 139100905971885)) (node (lf 8121032807) (lf 990873288056324116) (lf 8121032807) (lf 8121032807)) (lf 3211529)) (node (node (lf 95119098552453) (lf 1135032463510175844) (lf 95119098552453) (lf 95119098552453)) (node (lf 1679555) (lf 98416625664008) (lf 1679555) (lf 1679555)) (node (lf 69826572574823) (lf 12616957994) (lf 69826572574823) (lf 69826572574823)) (lf 3342685)) (node (node (lf 61026184060943) (lf 8855446045267516456984) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510272537) (lf 16577839214) (lf 6510272537) (lf 6510272537)) (lf 16712114405) (lf 1116976279800709144))) (node (node (node (lf 1812111379) (lf 878307491996762156) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 9150611968144450551838) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 14898937868) (lf 6913040483) (lf 6913040483)) (lf 2105473)) (node (node (lf 103914386186389) (lf 1080969473014235200) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523341871) (lf 9150422829054728552500) (lf 8523341871) (lf 8523341871)) (node (lf 136905372803303) (lf 8560280123490093989908) (lf 136905372803303) (lf 136905372803303)) (lf 3195163)) (node (node (lf 15503532199) (lf 1144052853146370172) (lf 15503532199) (lf 15503532199)) (node (lf 15906611405) (lf 2023436) (lf 15906611405) (lf 15906611405)) (node (lf 9372022478413690945710) (lf 15570108464) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3309933)) (node (node (lf 62126769446957) (lf 6420223628153316507676) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376104027) (lf 846758097832804360) (lf 6376104027) (lf 6376104027)) (lf 2023639) (lf 864776899690758172)))) (node (node (node (node (lf 1335429) (lf 756691608145297438) (lf 1335429) (lf 1335429)) (node (lf 103916265447573) (lf 8486313007608072929308) (lf 103916265447573) (lf 103916265447573)) (node (lf 12839492374438441861148) (lf 13288128520) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17114816731)) (node (node (lf 7822230220957885309060) (lf 1008901983371526190) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 33539064438813) (lf 7084333445201925619756) (lf 33539064438813) (lf 33539064438813)) (node (lf 1099008067021611234) (lf 130849266024462) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 70926084087873)) (node (node (lf 12953313437) (lf 1026938372113596502) (lf 12953313437) (lf 12953313437)) (node (lf 11806492703664571351088) (lf 9372026958916594040896) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1126030764565946594) (lf 8560136011600552755226) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3424565)) (node (node (lf 90068884532267570048622602) (lf 6641584554839210524696) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14430134419) (lf 11006271524) (lf 14430134419) (lf 14430134419)) (node (lf 17248952557) (lf 122060555403356) (lf 17248952557) (lf 17248952557)) (lf 3539325))) (node (node (node (lf 1409392645) (lf 1116979578335592478) (lf 1409392645) (lf 1409392645)) (node (lf 1466535) (lf 8855446047466539712540) (lf 1466535) (lf 1466535)) (node (lf 69825498701855) (lf 1153002877057400844) (lf 69825498701855) (lf 69825498701855)) (lf 139105067180253)) (node (node (lf 50031738724379) (lf 1026919680415924276) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399665325) (lf 9371810775139363586092) (lf 103916399665325) (lf 103916399665325)) (node (lf 9076870068535266394310) (lf 1153052355081388046) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 141303956250849)) (node (node (lf 2885984291) (lf 1135030260728823904) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575865442498) (lf 9372063005305799114848) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 139104396091597) (lf 103365099356196) (lf 139104396091597) (lf 139104396091597)) (lf 3375425)) (node (node (lf 59926672416781) (lf 8412553050711841521688) (lf 59926672416781) (lf 59926672416781)) (node (lf 122609976533143) (lf 12617932860) (lf 122609976533143) (lf 122609976533143)) (lf 1859763) (lf 878297595049787416))) (node (node (node (lf 352267) (lf 1035920282600914984) (lf 352267) (lf 352267)) (node (lf 8120705081) (lf 9150395795362336374814) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329693) (lf 103358119936012) (lf 70925010329693) (lf 70925010329693)) (lf 70927023726687)) (node (node (lf 51129237069837) (lf 1116994971498381370) (lf 51129237069837) (lf 51129237069837)) (node (lf 9298023808194401697964) (lf 9150449847353957941294) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7584161893) (lf 999880487445331988) (lf 7584161893) (lf 7584161893)) (lf 3244301)) (node (node (lf 125905692565637) (lf 1117019164512288870) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695939) (lf 974856) (lf 1695939) (lf 1695939)) (node (lf 110620845065368920025317422) (lf 14764703786) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3514795)) (node (node (lf 130854635823270) (lf 9150611964845915668504) (lf 130854635823270) (lf 130854635823270)) (node (lf 794709) (lf 1044957171353976926) (lf 794709) (lf 794709)) (lf 16980549845) (lf 1144021517937393688))) (node (node (node (lf 10403111059) (lf 1026927928967725100) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550665754) (lf 8264925063722461151272) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8634112179769926238370) (lf 17180917772) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023841345)) (node (node (lf 14832607389) (lf 1135012668542779456) (lf 14832607389) (lf 14832607389)) (node (lf 12953575583) (lf 8486511179185817124916) (lf 12953575583) (lf 12953575583)) (node (lf 132506789388457) (lf 6936714446720102334490) (lf 132506789388457) (lf 132506789388457)) (lf 3490077)) (node (node (lf 1384489) (lf 6862891440528599253016) (lf 1384489) (lf 1384489)) (node (lf 6375989263) (lf 140749501890572) (lf 6375989263) (lf 6375989263)) (node (lf 62129856946225) (lf 999920069864292400) (lf 62129856946225) (lf 62129856946225)) (lf 3309935)) (node (node (lf 11216124835161333678124) (lf 8412471988117571960860) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14832853203) (lf 84665616777224) (lf 14832853203) (lf 14832853203)) (lf 141303956185273) (lf 963856091493089308)))) (node (node (node (node (lf 1597575) (lf 878297595452440606) (lf 1597575) (lf 1597575)) (node (lf 134702859460757) (lf 8264979100320919928860) (lf 134702859460757) (lf 134702859460757)) (node (lf 139103322218709) (lf 15838576648) (lf 139103322218709) (lf 139103322218709)) (lf 9372081034554964132026)) (node (node (lf 10268893331) (lf 1080959577409585198) (lf 10268893331) (lf 10268893331)) (node (lf 35738221977629) (lf 9297942734051098345516) (lf 35738221977629) (lf 35738221977629)) (node (lf 1099008067021611172) (lf 120952453464078) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 141304359002353)) (node (node (lf 1843359) (lf 1117010364661170262) (lf 1843359) (lf 1843359)) (node (lf 1153027620231151800) (lf 8265105231896812109908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 62129722662957) (lf 129752707727386) (lf 62129722662957) (lf 62129722662957)) (lf 3359031)) (node (node (lf 26941055131661) (lf 9150341748868272947224) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330785941) (lf 12012879914) (lf 121510330785941) (lf 121510330785941)) (node (lf 958563) (lf 140752253354076) (lf 958563) (lf 958563)) (lf 3473791))) (node (node (node (lf 1105927) (lf 1144001176099864606) (lf 1105927) (lf 1105927)) (node (lf 2023615) (lf 9298185919634883772444) (lf 2023615) (lf 2023615)) (node (lf 140202833862875) (lf 990876586591076364) (lf 140202833862875) (lf 140202833862875)) (lf 141304224653501)) (node (node (lf 85232590957988797898440714) (lf 1116999922052169780) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 139100906021037) (lf 9150666019036560490540) (lf 139100906021037) (lf 139100906021037)) (node (lf 1908841) (lf 84672327663636) (lf 1908841) (lf 1908841)) (lf 9482770506746634698944)) (node (node (lf 1351717) (lf 1144037463741677664) (lf 1351717) (lf 1351717)) (node (lf 581641) (lf 9150666050922397696102) (lf 581641) (lf 581641)) (node (lf 139104127590573) (lf 127554355527716) (lf 139104127590573) (lf 139104127590573)) (lf 3547567)) (node (node (lf 130304812884133) (lf 7896161310237346398232) (lf 130304812884133) (lf 130304812884133)) (node (lf 1108007568553853078) (lf 14765416540) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8389599349) (lf 954870333587488792))) (node (node (node (lf 1206988891270258698) (lf 1135014319756378152) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12416622745) (lf 8412553054010376405022) (lf 12416622745) (lf 12416622745)) (node (lf 15101321437) (lf 129749620228108) (lf 15101321437) (lf 15101321437)) (lf 141304358887615)) (node (node (lf 51131384569877) (lf 1144021520219095098) (lf 51131384569877) (lf 51131384569877)) (node (lf 9298023808193998979228) (lf 9298167915131978907694) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7047258153) (lf 8560136008302017871892) (lf 7047258153) (lf 7047258153)) (lf 3162383)) (node (node (lf 8412490009117514285188) (lf 1117024662070427760) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1794243) (lf 129754385448968) (lf 1794243) (lf 1794243)) (node (lf 140203907735783) (lf 15972810794) (lf 140203907735783) (lf 140203907735783)) (lf 3539301)) (node (node (lf 26941189365801) (lf 9298275989428408090648) (lf 26941189365801) (lf 26941189365801)) (node (lf 696345) (lf 1153049059969204328) (lf 696345) (lf 696345)) (lf 16443416757) (lf 774704907143184412))) (node (node (node (lf 46731190542357) (lf 1116999921515298860) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126004373065261234) (lf 8264979106917989695528) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 59930430971941) (lf 9932275726) (lf 59930430971941) (lf 59930430971941)) (lf 70927023743073)) (node (node (lf 52228882915343) (lf 963886881576763476) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325179) (lf 9298276004821570879540) (lf 17114325179) (lf 17114325179)) (node (lf 9150666052579048063144) (lf 84665616908314) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457321)) (node (node (lf 57727649128457) (lf 8855139800492854706200) (lf 57727649128457) (lf 57727649128457)) (node (lf 1958095) (lf 1466382) (lf 1958095) (lf 1958095)) (node (lf 70926084186217) (lf 122058407919676) (lf 70926084186217) (lf 70926084186217)) (lf 3391859)) (node (node (lf 1482931) (lf 6420241642551826022428) (lf 1482931) (lf 1482931)) (node (lf 16846151899) (lf 999883785980035080) (lf 16846151899) (lf 16846151899)) (lf 1121531563521933496) (lf 1026906486276390940))))))
set_option maxRecDepth 524288 in
private def p22981 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x47c5d5c82710761a2441b48c18f12033c669481388be10ba3a3c74706950e8602c83a11a1109f617e827c874330e41aa80cd06ca10bc22f8e910b56047c1d080d5184e317407f8827054e20ea1d0c35506ca10bc096811f08d635d422f84310b56004c0108c9b1756359466880ff011a0e84413883b0d1220dc13085fc8b570d941aa8131024a10bc2d58813118230e661c80d901ae315a61ccc5b01aa358a460c0591a0d204e2d58e35023a04ac09281310ff61ea43f588c11aea204c35483e71015204e3ec87fb06ca01641ae8451102610dc6b28d0d04e2352a460c80f0cde3a3c742826711c916ae1aa813106ca0494217812b0026008418e831b1aea16ac3fd880f1c861ea440587d30ba2174c04787f30fce102c0408cd48fa717a42fe45ab8b560c746ba835502620d94092842f023a04ac3e9845b00b2004c0108c5b1a1635240678cd5011a086c1608d33034621a405a881a8fa701640098021105a233405a8cff1872342c06e8cbb011a086c1608cf5034621c22d5c31d1aea0c6418d835502620d94092842f023a04ac02c801306ba0084100871d050a0abc2288e3b0b56168c0468e951d2e24dc40787d31182115c03e8cd69d2f35d4742840f0bfa24c274ac059193e316c6858d7719aa03fc06787d89d2709c406a87ea9d23033c0688c569c8b39143d646d18f061b42747ce4310153a360ec881c8c0317a43004d079a0e30e40708d0a9d1707540b985688ed71e3c3b54dd78bd2375a744c26d1bad3a1e352838e9d0b1fec33a8812902f13ec73e409f804a008c009801b06ba028c04f478980b2342213bc1fd016a09da355c1fd04ed0c3e741866f0e3a1aac3538825106620dc303828f0bc6095c2df830f0e761cf43c5873f0f121e5c2fa862d09c6135428c8521102e20c440d815103853a0e17082e5104a1c7441f4e818f361e6273fce2711e539f62f4826b0bf502f61f980ff01790e962fe83a49cf702f437686d29cf30e441de4e7786aa0d741c74e758e7a1cfc3cb4e738f161c5a738c081041d1cae3cd872a85c70b84171888a9cdf05b40ea822d03150c0618081d49cdb035c65f4e2589ee3892735c4f11ccd39a602c82bb1c01399e0b784ba9ccb1ce41864e6385ea3952730c48b0b75397e0408ce89c2f17a41358e169cbb17ac2208669047a0f0272dc5e909f217ea72cc5e91c2d24f60fe82e9016a178c12c809b1279395e2ea85330c9539560b681d49ca717a413585cd09f617ea728c5b10c9d393e181856a9c5717547154e4d84c6239617c831e874b23941d249c18bb2089249ec1050452270437d48e591ca24f2725c0e119bd392606f8c3e9c871fec343880e8e3b0bfc72146c98d921c72107c1fb041d391e2f5860d0cc9391603e882092c32584344868511dd25864b0869311ed1bfe3bd86fe9c8701641008619050939060e28023002614d40b081c09c7f020c20680b5198124f647d8695127938f63c587889c7738ec49e8671126d38ee343867b12dd38e62ea864e844f07fc11348e58cf619f44724e378aca076271ac0591c3f080470f4e338c1a1932718c1c10a7e0582717c1ff04b6088a716c539038938ae299864c9c531c543c34e279c4e24dc34488e49c4f1a1c34a88f69c4b1754299849719bb16bc3254cbd997a035c66e4e238bb2193a710c6c90e79387e179827c8ecb1dec3b24e1d8bd2173c70d822f0bf51df62f485d304c217ea365c6cb0efa168270dc47109751c563c987149c331864334471f8d961c7c11447618f361d8270bc5cd0bf51de63bd87789c2b18342dd4e139c261a3433988fa9c2723dc340896e9a5708046954e11840217ac30c85ba844307fc110422583fe0892707c023002605840af82cf038938366b886251ad5311e6238e0b1a9a06ec6274e0b8346069462f496b92ce25ac33b88f29a8b06f46a24dbf8c0e09d60fe82749a5718646df4c479a6a311c0d58d2a9c131a3c4b34e0783860b040b04e058356142c29341db8c1a199a0ecc1d90476076a0bac13b02e9380e1c883a88ca70fec06246518ca6168c3284e018402184c1414dff840209f25a2c5e91689373e17183150452373c39b449f8b4616c41d344998932169424f4b4584d617442ff4b1396262d1433b8b469bfb176c24b4dfb84d2063a6fcc263031e37de11d831e938b099c30049c18f161c8a19dc32906750eb62f4826b0c010e964b589310d0623ca0c8c3a50b4e0eb20c6c5a30b620e8a050c18d045e064204fc0a1013e113c1b2802c878727044e289cb078627426fac26d0c0127064df89c9078e27024dfc3cd07b226fa42bc4cf09ce215a6f9c5cf0bf137c601c81af1bdf01746f6c1f51bd71b543c7870a832b015c0ca4de98f1a1c0a3a5c6d90e0f1dd43a546c58d8a1c1a6f3c36d0056008c1bf850f06d137961fe85ba9bc7162c28785448e0b1e3c3824de1839e019a6e2cdc50e09377e200836880bb014402e4ddd86fe15aa6edc5950a89376628681cd0329375e2e685fc80cf014c0334dd58aee14926e9c50b0a49374611487131b9f1e6c38f4dcd8e061e343694dcb808a019a6e0c3050c1a37026e4c78d0dbd1bb63c686ec9b8f1bbc6e2c78f0dc1370e3b787530db537062f584450d4219a26dfc2ff050936f617f8619050136ee2f585671b7305cc25e4db781460eea6dac24b05120c3a6d9c46f0949) (ReplayFast.packedGroup 6 0x3e39a800e8dd31cd437447278f1e1c9a37bc7570ded1d763bd875c8ee71e4c3bf475b8f261e423a4c7930eb51cb63c9872c8df31e6c37c47458eea1e8a3a1c7830e911c963c687248e831e343b945a18f0216821a5c74506951c9e3a1834a8e4b1d041a542298e4e08a2391c72504511c8639182288d8f1c84114400f8d8e003a6dbc37300a6372a6bbc5e91d1135962f68e66872f17b473540a5872e02920edc5eb03b5358e1358e5a9a9713ac70e4d498bda386a686c6ad1c99194e02c86529a0f17a46fa4cd78bd237ca4e2c5e91389031e02c80c68187016406140c980b20322065c05901950cde19483368ccb17ac332428584020a12141c201050519b62f5866c8ccf17ac33340c580b203121ccc32b073117fe2f485fe8bf717a42fd45f98bd217e2335c5eb0cd5088e0ff8222897717b425d4cd18bda36e225ec5ed097912de2f684b6897317b425c433986520ce223bc32d08ed16de2f78db6877317bc1dc43c18bde0f021ddc5ef07750efe2f783be8b5b16b42db4ccb8d5e394a3a8c7750ea1086602880cf00de39ec03040af848e02bc10c808c98bb0e0c1b4477787f231723a9c7530eed327e32b8558993700ec0af4c618a1215620c3c1ab19950596315841682bb061c123401782ca005c0ae4c5d87ee16ea394c2290e7e1ca2377c78f0ddd316e1b5838e976706dc5d946cf8d9e1b563c786d498a305440504c3986560da2613cd7d0c4a361a5d9c1a118a12ec61008dbc9757239c47e867b11e92096313882496d7185c10f4b698c56149a5b3c03102fe01746f581f88503080417e828092df210c43781e510c925ae0ce81b318a9259e2fb86c08e231cd43884961872216ea3bfc77f0b411bf63ab86fc92bb16441c748fb8b1e0e3a375c7830dd523de0b681d684ff080413f481387ea204a479c5ef1cf1230601483688edf11943b748838b2221ee32e856c907f184c13f4837865a16ea36ec7350db91c0e381878d0e110ef62f783bc90670fd422848278bae1932412c0310f31206e018805c8f330d1c35e47898bde17ac22645b7846e16dc25c4215842a0582378c7750de11dbe32e84508e7b05ec6f84717827e070a387c353069a163425685688d7b18cc02e46b78c5606f407085271b86017a334c205040600b2319cdc30a4d17f63a9876f0a4d164e018817f1bdd0e96256833a87431d4c387431782d236ca189c7530edd0c3e1ad8363089d09f62b1855d06d1029605283ba848b17ac17f8e18843f17ac334408783fe021c12f8222842f0164100827c8227004c01080cd074223040898217015e0232089c3a1050e16ac089821f0cde091418b882710763a0c41b83130e6e1e6c3cc83a50d6e0c3c419883f0bca181432c854d0aa63a321d2c21f02260c5c41d80cd06ca0d541ae842f105a103c6088343071e16646bc4317848a087c0898789019a0d941aa835d016a164c217831708a20e9218bc35506ba1c7474388d6848b087c08987890b5617c42fe8245104e02d42c98317118d17f610f81130f1216ac41d80b50b26236c18bc71d0d79091610f866f07420a1c12b83170e7a1cfc3cb873b0f161c5c2f88113118201ec3c485ab0b7e083c122871d0d7a164c410883f04360adc302881b0c5a1464623459388ca11ac1d2c3a501ae327c07f8d76874b309c07f8c5c848b087c337811311821e241d08287019a16ac16d82d90436070c28c86330c5a035c2078607184e233441280ff08ca317210fc1130f1216ac6ba821f175602d4122871d118e236c34488d6848b25ac43d88f70ce223ea10fc8c10742033400980210bd217f410f85d10129044e46083a1019a16ac64d8cd1043e044c11f83a50b2609146ba4593874a044c1828882874b0e8446085ab019a326c668821b02260bf416d81c3060a08fc10f83a50b2617fc2d5811f0d790e962d583a1019a044c4608c9b19a20c1411f821f01fa0e9243dc67d0d1225ba089c3a1118216ac0668c9b19a2087c07e81131aea1f4c62d42458bfa09064b088f312ce1a344ae4113874223042d580cd1936334410d887b05b6070c02c81130482075410f836706aa0d742cb8541048a15ac238849b09d6047c3614245918203345b58c9b00b2044c0568b670042004c0478245031a19b25b3c3a1118216ac0668c9b19a2086c43d82db0386165c441c5ab023e1afa43dcc9b00b2044c12081d50f122dac46080ad01320e842d580cd19a2086c1b3835506ba1c7415b8b670ada151c623888310f6218c2a98e13176231825b3c5ab019a0e844608c9b19a2016438e8113048a087c07e8b67074b35d43e98c3907492d9e2d580cd074223043c48b6b1936334402c82b7022602b412081d50132086c3378bb116d22d9c6138c4f19ae165c6234bb181ae327c5d98d49176234cc0d18cd790da1ecc431825503a2373a668c0590026008416c808d05fa02b40894c9b91820e8406685ab00b2044464d85a90b46087c14282d8993723041d080cd0b56004c0108119023e023410d8c9b126235d436186bd0e3a0b6c2cb81c2993717a42fe85e90bfe0d541ae86df8b320e3a366c6df0f1a1b3262dcc39126339fc7138e0912612dae1aa8365019a047c21748c18f1203342d5836506aa23045b58c27185a034c62d842f0862117c2358c5d1aea03fc61c80590ba217f4118822d04c2044c1368e449873)) (q (ReplayFast.packedGroup 6 0x163c781483f86ee20fa75fcebf03e915be1b0856e9dc314347704f0b9ae215c40fc81f702fe07346d38f098b1e36b22acc55900cd3c1e2d885a30751194e0398dcb0806194c74b83a3011d156637387530ab12cde32b8b369e0b11c425b4f038686369a780cc730213067c6ae407780ee04240624eff81e60c7416f4efd882e1d2e3a5805e9df7072c0334ef9892a123c2dd4ec986a23b2275ec25104213a860fe82e90e51097e12f808901613a7e0b48e1a827700ec10d8161004e080c09d80ae9c3711bc25348c180b2101413d88c08eef0db4324846901ee15242178495091e1dda6fac19f00b935360db805c8e9f105c70d874e882b105403043a78bae0e9a023c0471d3d34e61c18df499c3028c1de48c191820322634c0111d4120fe07f883e954719243238496940b107c2eb864a8e431114182866a85530ef475e83ba84b3178c12c809b0e410a8e1dd83c2852f0a8c154829715d128065518aa514020a245024aa595460a341498aa4830f061c67046f180de00dc37880be9547280c551829f1551317e0d381b31a8a3532624cc5f1a72312262fcc5f1a8a315c0d48c4e98bf31a462f4aa79df22ad45538289155d3be677c8aa9052a2a9277cc28f05422a8a6a2c1ab1a8934d60448d349def0cfc6c74d39836e31a2003c6ed1b920ddc00346f18de21b640304d358bbe0892634cc691ace06e469a4c69836606bc69c4c49989231a40d68c4c9deb01040314b2b8eb61e724e5cef5165627241f189ca96570fa41f28b2a9deb0f2c1e883d313a101ae022837300d531260db81b1036a312275ac5c11d693bce26584e109ca2a426dbc5ed0bd615a2592c04706752c8601d808c80e301c40464b1f86be0d9411c804b0cd12a2e4f689e1052a278a3bac1f71d7e36da05ecdc701790f0e1e1877515160f3c1e48b2495172c841ed8b2a8eeb0f843ba83d5163d2a265448ef309ca135c5454ef395122a4c26f8b3c9513138427384db151125761bf895c9de30e747764eef836e15dc2934eed81ba3ba420ac74b082910ce1f88416885b10b41a884329c2706840e581f70e161c243828dc91c263ae221dc657087518ce31980609dd718ac20c4df3873a37ca774c03701ba016a2a5c15b02be13d43be45438a860d4c2a54ee78802031a307c60f0c220da2772c2ef0cb13b8e26187569dc307340cb4edf8c1a1a843254edd8c121aaa76dc6050cb117162e28255054239c276cc69f060615940ed4ed78abe19aa76ac27d0ccd021e2ec80869da7143c2a34ed18c1a087a767c5951d9b0db41c7466d87ea0e141b4435b860a19b2187c35b061e113418286669d971bfc38c4eb19d6226fa764c3630a893b1e07683fb08553b1606b83f108290d2e1a5870708253b0e074810d137d3b062f484fe88d718f4235842f06c6150275fcdc90e113af61c0833a9d77143c2b64069839e01a275cc50b0342065275bc50b03293a760648e9d018937861bc8de09d6b09442fa4eb3885e10ac2eb860f0b750bfe30c82ff0ccd3ac617e80c89d5f1d6c3164ead87220e9a755c5570ea61b9a6eac5091ba93aa612f82229d4f0fd42144ea58e260832751c7330b413a8600e816098bb0ca462e4e9f8092091a6efc0591bbd3a7617e873498bb143c62e4e9b835e017264dc5d319353a661bb80ff00d13a5e04685df011d3a56235842e9d2301bc06780bc9b87068c28681371b853a36010808e8e8f01440cf850d10361b743a34e898eee16ec28983689d0f0ddc3c948838a1e0e0c2c488828d9b373c366804e9cf30ddc73c44ab827a12ac23b4c9b84c21f4a04bcc9b0445024604b801501213a1620185ba9d071d8c3a484829cff0dbc2a08c398c8618dc3bb8c390b7539ee17d87348d9f1b3c40d4e7981fe019271dc6d31b9238ea735c6d500c11e0e36d86d30d8a37243c140098012019a6e6cdcd0cb5399e71d86e10daa017a730c395088e0eea72dc6d300c1394e36186c10c1a19b2726c2ff0c3219b2722c4911cc1390e2bd85929c77072c6db4e27868e06523b2c37903a61e4a391c7650e45373e1bc8dce9c3b143c2c485449be70fbc6f94e1b8dba016a70cc5d70c9d384e00480628e1f19743874e0b800a0652704c06b1b8a06526fac4ad066d37ce22a84149bbf0e146ef4def8c4a160c2934dd98396376437080669bb31c14029850b03961c9c0068194801f003c3a34dcf808237823cdc13d0f35372e07489be9b87074c0ca4dbd827600b26dcc0dd006e01826dac4010edd36ce32e86be815f00ec05749bf80e60312441c4ad0ad508661f98218907f010403247a3836e206a3cdc48d095211da3c9c04100cd1e4630c82ff04fd1e3e0e78db6800f03fc05e800700c91e3628481cf0ab11e2e02086d31b92019a3c1c0670012065210cc03704311e060da8bb28eff0e14441476f870a1dba05ec05501790c5e2f383168ef7066c705477587ce26fa0c9c05703251d5e2f38db2894f179c25344a58bce12920cbc057032d196e02b8dd884e707f413945f58bc617d22f2c5e50cb519662f286588183015406040bf80aa02fa034c05300d1084e0fd8212841707ec105420d83f60832108c1fb0421018e029806280d7014c035406580a6019239fc2e11b69016e028805a80bf014402f406180a2018239ac201107d0e961c183a48e671cfc39947018e7e1c02390c78b0e41) (q (ReplayFast.packedGroup 6 0x44e0f886931ae9021e33785e5010e234408981978e3a2544790894d038a070c14382b1056e04fc47488b705ca092c2e381968227021c46885e500b221d40898e351c023c3c474894d11360a940f08c571a8a359a089c08711a2179443a80230026044c0b18f2f04e6214c0f581df11d2082c44d42738046004c43a811302c63cbc139831d11d109ce0f781e1128a226c0ec858d1cdd044e734890f057223a43ff811303d60784429889b02da061e17d81d4810f021c474831d030d08761c68926830f179404388e9030e3c7443a8023002608746244187810e23a42f28187063a07120c3c08711d21794011801310ea058c0c3420b9cc60764429859103da25120c3c31d1891021e137866f00b20c1c170808710ea0a2c35a88b70496061c13987c7024e047c18887ff05aa20c403e80b5041630ea139c12d030f1ad445b824b0046004c043816310ea0a2c170830704de1794337805906221cdc395818710621e7409087ff05aa02d41398c3b034633da3cecd35124d082e39b872b0e7639cc107820b0b3a068c13a4187916e21d40098021023204543e387ff05aa023403e8187185d1ad604388750bca1ad43ce885303d6311a69ac3e50f8d25061f389488f3b1ad4043830704de1e7449389410f8e0fa41ef83d31292241448b85d30d623c4c1c88e0305b603e41d149418f3a04b4493479d84ba0f5c1f289051a6a1f1a35ac0870046004c10ec15f043a11b42cc82279e6e249a10ec46d1ced021e17085e50cde021c4a281c503860a1c10e873b0622092c1298f44843b17940e1813f038a0a1c3378e731c7a08744a482571e7e22dc167814d129a214c79485bf03ca17d444d84d103b215844a0421d8bca070c09f81c5050e1abc4a6821d10a605343ce421d8bca070c0e28023002605dc794816103ca087444d8f150b1a0762043c5e5038a179411380870d6a1cec739826f1c42070a38bc71704191cfe0b38180810f0a1c1478289051a253445b87ff0d421a7404389271e86252235ac57104de19bc0118013038a070c35a872d059a22dc0b0873f03d2226c1818e549c4304fc3d082cf0d3a22dc4a4824b1e7d1e8609f894d0e5a0b343cec8b70496171c106472d860e1ffc08982d903e2053442946b586aa0d74350838e886f171c10742278cde254418a87a11c421e743968571060e10dc3ff8127124e1afc1698226886f0b8414684368bcb19bc1b3835500b2165c4a285410a8a18fc70088d10d6a252479d869d0d6223a44a8892705c2089c3ff828d062a1e743d0872d1c4210de76e8311016a095441881190f8d0c5630482e11dca196444d854d03b1089e02c8e0111a218241708121022a1f1c4188255086e17943d08e21062a0c440f88289044e3d16429814d116d1ad602c836706aa165c2a0863f1c02234431e8545128a19bc35a88e91e921ffc09381211e893d26170825700b20a34188873b0e6e39cc71e872b1e92345461d86ab01ba167410785f5116e138c71788529e9302d4418811f02323d1235ac36706aa165c2a086b51ced3d1e098812b1e8b249c7a1c3e70f8d39d612b85bf051e181c1888e750c593d0627d83ac9e7f17041064f3d84b608862ec82209e771acc1338dd6844f0a2445b85d91e262524144828d116e1ffc113808701161f1c1f089049e730a844688f2112993cde1f183d712922d144824f358b9a17e2772c5530d0218247724f339ce6083a787c0591e1d3cc6181866a9e5f311c0e188749e5b17040cbc19704193cae17d856c9e53070c0e280230026058470782cd02261ffa793c02300263c9664d83ad02c13c8e0e281629e43016415f8e008ddb0b940cbc7150e720c4205fcde90dda065c0c98349001602fa3adc75b0f0d15661bc85588fb71f6c271880a9e3f177c7014f1d8582071278dc127071d3c6637080311cd53c5e44781250fc53c5613085fe9e2709842e982209c5f05340e049378bbe022c717490f855e38d2480c90f126e10444804f1186ca0d54234842a9e1f0bec6ff4e67833e399a487cf0f081a103c4874f0f8fe6102c4074f0b86520cac67046a984ce1aa44724135826a307a6f5c1f71bd601823aac66102221142374c6e90ea93c0e0fa825303ed25ae4b58d829d3704dc32d4adf80723a6a0bac185095e05d209acd711e2635c409a8da702fe3c446398571021207d209dc6470b7504d609a836b1e2235c463985711796163c2cc8dad1b5e32c40208dcf039e0de437087051e060c2c6c1846901ee35740ec819f0a1a370c0fa85591a8205dc32a86570cfa19dc3418da315be2b741fa837d1e1e1134087864709ea10ac088813b1c053c261fa837d1e1d3c0e6ae8f111ae231cc0cf8f0a826b35c463981351b0606cc40d86d31b923c0c6d68dcf19613c0e6b88c73026a360c0d985710b1e16446d38daf06162d9a09acc731b3635c409a8ceb1dd21b4c6e48cb11b9e3c0c6d6413598e635c409a819910361b4c6e48f1502fe369c6ae8cb10eca3c2278acd7103323c442b881f51e273c4c6ae413598e63c446b885711aba067c78a8d41043600ec09a8f1303e904d663980311ae237d436d86c5033e05dc0bf815b1b4e04d432d8f089e2b31cc6b8857102f237c4789c1cb19613c4638586d51ae231cc0188df51ab90e7e217842b06d2191c31d839f106d3c3e22e84509e1b373c0e78ebe9e07) (ReplayFast.packedGroup 6 0x2f8e0678d1497c32f845f18246997b169c7284bf9997a03540708cc08dbf032c06280eb04fd18ee32486de827718ec09d4b1f963e2fe40678bee9e1f176c1d185b50935042e07a810a9def0b34049407980f20322772c0d7000d3b762e6864e88770de41f980ff087526fe17c856c81df03bc4df4edb83fe080c0ad4ec39bae1f4c2e88430862b0df418a4ec18d62326a057c0e9015d3af607b8ea69a7312b469c8b250ad21e741dd85b1043d270616d89c105a93ade383841896bb195c2ac4b5b96ba2d6c1234ea788d20dac2174e4b81b63622677ce4b19dd3a7e06e841a9d17036c0708cf088270d2420940af80e602ba744c5750a1218ca742cc9b02c118ce31380db0c65315e2ba8c5682170fec03b80f5007601641fd8dcb00e6042a360c5e90bd61b02741c1d30f071e0c02e4e819292032a004c05d0db61b4c3628dc900123ada0e4c7350f221afa05fc27101aa02fc72d4063839203f403146df87f603c4217446786d6119c36f445d86d611747534e0f9c1e0eea02ac0cf00aa396a73dc271017d20ce22f883292a303b44a84e77863a03ac0994e7581ba189431946f187e61bc2734c2c9026539962ea849c9c9f37b46a64e2f81ee10b2697c1af033e34ba714c62118bd01561ba80549c4f02ac06980849c4301d41d14e0f8722023a6e9c62b01b2105a6dec6a303b536d617a831e9ac7176c1d14d358a120dc43924cf785f219aa141c61b0505327e09e847698bf142c0d0852698af142429344a588de3a0c2524c49859a058260ac50d18292da60da8b68985b06846e9415d830a05724a8c3fb018d015602a8950982b07342ab47418e821da25f6c3f101ae105a595c39107452c7e06a80db17d92a961b78e8892a30fcc392494d840a08040644949880a3a12085c10b04e709cc0574945803200ac0ad49418b4616bc24d49378bda3b02493c36f0c92245e07b8812921f0dd464f49058baa126a329c0e90ca51bb633a86ec92031a2473a4297852e2a92378c0cf0de111ae1b7846a8f1b15dc3c646b780a21ada142c251050923ee06689008eab11943aa48e986863bda468c28718bd22de0db8d44913708dc58f487584a23cfa42bc4c71d3d214e2e08ebc906f0bac76e4831821a36d218bc4c7062d0b0e16189368fff0b1479e47c78d6235da051c0a311e51e6e28a879a814b17bc05240978b9e358a00bc097002d1e861fd80ed085d1e7672785688f0b0fd422f842a8e77119c1c7473781d609e408580c28e5b043420080eb01891ad6249815e8c5f09b43e9441d883a0da2316c3690bcb0cac41b45c586fe23ea2b9c5d10bf10d762008ec280cb0ddc03243558396389c77d431588ba0e3a188c39107710b8e28485730a490b7615f8e7a85730e041c284b6850b3cfc7148eb484e70ca40248dbc844f037406d8c14843b181c317420b8b92083a0f1c36706ba3a2c0ec4197999e072c64041138e561c4a043c113010e0d9c1aa81970a8a15240f189490b9a16542fc41e386aa0d9c08981970a8a0e341f18926832f078c4a481971e8e23a20f1c19711d2044c43a80870046004c79d8267193616ac3e981630b46312410e889b03be078c105421d80b20bd4092828505b9065e0898875010e008c00981971292326c0b18f2f03d607bc105c8531e8225120cbc1970d261a5410e8944832f044c43a808700360d746ba81eb03de07844298945113605b40ec81d50ac20f441ee823d0676245c47989048227082c13988e90572252412b8113129a1a24113819711a20b84171873b06210b8e105827311d20ae44a48113129a1a240438d75044e07140e1819711a20b84171889b03b204fc2df82571ce638f43d08f3f0bea251445b8561029a215a171c13f04ae0794429814d1e5a22da113c0870572252413988e9022625343448d750b7e082c1b383550a321504171889b03ca214c1c68595044d0b8e0ec8e370a9a254417286051db62cac316411384e623a415c894904ae021c79088d102260b8c0e181c10a720b3c4a288b70d2617046ba81e9113605b473781d5097e0c0c2fa89510f0a3a0418a42e384160ae44a4827311d2095c09f80870226053445b8f3f0e2a1ce479088d105c20b8c4a2869306210b8e043827311d20ae44a48113029a082c12b813f116e3cfc38a87391e42234417083110d2a0872089c8530226251429c8e0f03850ae613988e9010e016401180130042326c45b82b905c6375c6bb82d3045e08b413587c70ffe02340ea885302c201f444d81c303ca192466a8cbb01ae30b2171c27311d2021c64d88b70496082c02c8023002625342f28f4110a605840e185950bf2341c30085a30ba21f1c117822d120a0a140ea85c505c6226c38a81e51cc917964a68087057209cc474836706aa0d744a285410d1a070c0cb8f1b0e590ae664d836706aa008c00981c503820584793826b09f6375c2a04273810e0d9c1aa8023002609cc7a389491e76099c4e287d30ba20ae40e281c10a8213ec0b042b9920a253445b836506aa0164009802105620b1c46887ff012a10c420880831982047405a883084e7021c64d8f471291082e0438287041623a40928e35026204ac3ff88d1124e1f1c14988b719362502105c287010e09cc45b8c9b1c5e2524105885284e70a2479c420b850e071408989450a722534147868911a235d478781e51135)))) (q (q (ReplayFast.packedGroup 6 0x3c45d48b5501e215c45e1859500ce07dc5e683479b9e1b8437386d50ed61d4c40d8b730f1a2ddc33b8c5680cf010411a85b30cce08dc11582390e161c243b58dc91b9e3bd40338be117ca03f41a383771bde2f647848bd4840705a40c141f597522ed45cf8b7a829f053c1158237031d053e07881770ae2053c5b08bb516ea206c36d83a1175207d20a7cbad0ae203c42788595029e0dec19d803f02ee07745c28b4d16ca2ea46f687a283bb073c1bc8ebe829f15c40bb859501e213dc27d8599172a2eb4225838d0a1208dc11a81dd0472012c2d98667175205dc0fa870b0daa1dac2938203029e2a7455088ab115a19a2550c6710cea2b7254ecb7710362d8a101c20303fe058c54e8aa1005e19c402e8b76972b08dc115818888972e142258bd089e313c42d64b5f8a7219c447c474988de1d8c3a48486922f2d540bc8b988e071c0c0f9444b808a0dcc0e78ebe81e316442c5858f0ae22eb40788b7317b62d7c5c28ba70b2503c65bf8b5508962dc43d186db0da60c4c078850b174903c66e485270c42112c5ef8def0c4e2f4c5dd836b01e22e5441f891717ad112e5b6844b0b2534be267894a96bf162c5af444b83962e821e0c44b060a029c10f85b10781349e176809b0e3d29ae2238b6a89cb2c2c05a8a6a89c313844fd84e51489138627384e113f134966928d4703563162692c1a1036e314a678c32b069e10bc1d54a4785f2087a205ca2f146e102c5234cdf8c2e3792661cc3d18da034c6184c479e7e311a620cd2f188d2f8e5f18cc301ba31142f98c409987331c2f98cc298cf319c06b80d3186d319e63d80cf19e130ce1a783610a9130ae0e68df084ef0ba413b421d85360872612c7f50ffa0f64406456f86ae15ba59fcb3f1eb52ece6b08bb31b052fe614d860897c734942f98d26967f0d341a88450817f069c05f46098d0e361a06cc0d90c122fe406e8be28c1303643044b3d86f214247a64b3999be319c06e8d88951f34746c080d518e128965128c271b05289631486271b3525ae4b58ef3099e139c547496b9de62cfc2698a9289af11e4612896a835306a462940d989ae289461580d9186528960688e4889af036c5fc44cb89ae132c59c84e11675132e26784cb1679135e26284d709b62cfa50fca1f144219ec5124c2589ba135442d496b90ba257c26c894a8f03104420789028aa31e044b544a58aa21292019c033073a389a608c45b0c4a2fb22fcc5f919ae17342a0414d829a0882605c29300fa082a468c6150cc91e1e1338ec282fb170475a8eaf0f0d05ee0bd8d3311a2302a0bdc17b1af205e4612417b82f605f46084f6388fe36627b0cd5b04e234727afcd3719f209c46964f5d8b4616bc24e4cd186520dec1b4479f89e635923bcc54d19a119664748c1c8aa7154c2c3c6590b0e1de43cf464389be18de0a38d3e8c5b08ec11681888a5718dc29586430c593a462b6856902e612ea6e3ce911b8e20fa7adc37d071d3d662eb8e029d6701bc06880848b6b176c1d585b51bf9088612e82209d630ba46df4b17829a3c4a574c6a51e890a66155829915d12c4e234838e923f0fa41e9891e95e30a2c152829d15e1270658a8b1313822c5a74dc17911a305fc69f48b791a222da58ac65516293a561b78e9492030b84480478d86f21e326ecc19b1d3504f6247813c98cb099c632444380e63ac2175c2eb08852cae2e88b2a873f03e41cf4777837e1dda6b3c3631d6535460d08dd89a6b18541b44323864634d245bc8b71aa2067c6b34f5786ba344a552c48b154904f609e84b108ed3d563ce81d49ea715a43ce8b6a9ea311b44ae4f4f831a3862777c5091ddd1cf62bd81cf0e7901a61bc80689e9b06ac7414f4b845a0752697c1b71a5d3d267a48da71b5e16146b84f499e9235bc2bf8d749e93160c2c08daa9e8f34246b680ff19393126624815e9e8b1594181866699bb175466e849c837306e409a4b4b98da0e746184b4993822c4c58cc9c116912c5658c8b1313822c5258cc6790d0219cc58c4b498d1a2d2a4e0c6930cfa270258ac6790ce22c524e0c68916910bee1318db4837708b418c82fb138106e60dd81b89e8704d462c8f3f8362312a75fcebf00cd37ce77480dd1be53a5631e8e94801306dc0e580089e7b162c7664f39852a0a126d9c4651b6511d6018806082e305c423a84ba9d5b17447564f37841e039437b871a98cb1ae427a85fa90a701f44294183841a3b2c0c14c3b89de17e430085a5045e12e250dc4f519ad28064bc89b5052626a214bca01052e286c507828b1421286e14e8291143530be01d821b02c518266328c2f01a630ea23bc51108ed110e3048274887f110c21f83689e5f035c02d406580820192796c5d10fa5253619f8c1e8b7316a42dc81ff040a0e8c04a465b800a196a43dc38510f503b6076894c8cdb143c1b7866c974f072c5d34ba9975207340e78b7897532e1c0e58ba89e532eb40cf8ba09e4f0d2420c4a2b94560a5450d4b9f83a62e7a078c0f1129b0fec4a64aa589222a9235fc6c30d7e17dc33082469e4306ac02e463b86de18ea78ec32f11d20cf460e4f1b81ba36e46f9cdf30db12cde2f98b36834b069478ac1b9189506960dd81a49ca3219c0a38876834b069462941b9835634b20d1c1a30372069c69641a39a6e068c6a74df38e0e37ca482c32d069e0d842a389050a89) (q (ReplayFast.packedGroup 6 0x204c1768529165e2bf452089db14e22d0c20783cf0b8e02d403e8f368a5314a42cf829b052a285a2cfcd871b0618943438d1514d202d451a4529948629cc5728b3713b90f3e149829514850bb65418a7b15221c2c294422985f21ab458f8d0d024a3904095811d0f223d14333870d043e0c7c12481310d5208a41768e2b079e26ec1f28b0a879f0f3c1f489a4879f0fa44da897712ea26f2176c54d079e0bb45288a6114be278c4c38317028e1d8c38a885285db05a42f3854d0b3e2c3457789bb15a60c5c0fd809b05d9167e2cf8aed07ce26922cfc1690bce15340fd859f01360f9c5838acf062e0bb617687228b3f05a42f3854d136e26843dd831705da09f43b384470e5202744d943cf933229fc1f38a8084530be43568b1f1a1a0494720812b023a1e447a286670e1a157c2a6821f1dce10d418f8249046204c435485eb0caa019c18386090b3e071429c8535079e179413e844704510f3e10f87910cce1c3429c85350a9a182421a85e10a9a08a45358980845305a434c82e903fa179c3a2897b013608a437e8105016a28c41e78a3293033174479497b93b225ec4e689d712eb1a1c1568d868e8b26ac17481fd0bce026c11486fd020a02d450983cf14291a660b485e7062e1d9c750809b013a1a644d3470d8a76071234cc3170ec61c540a385c9041a0a4c50083e31301167e17481fd0bce1a642cf870d13f629e44cf816b01363744605470d88f2130c386897507ce27d2386c293016a140c68b469993e2265c53e898314e9167e0cc85710e16361c6b081f90e1a26143a289fb150e267c34c80b5081e167a4c2c52913ea266c53b898382d624f2385c293052a27f471589f68a5306642b88d871ac21a1c0fc870b0ed614a46c185390a6a2a32304c609149a292c1f389828c1326144c88609131e29ba304c60914ce263e29a81c48c13263c4f48e2b13da2a2c304498f8526361c34383e7131e38ac4ca499194ae294c52a89e11c562fe452c4985862e1d8c38a8991130a295c1f38a52932317240a3820d0526279c4f583e712e525f6333855f043e3b9c21a8f45137225f4538899107ce29a24bec97d15062a441f3899c92fb26b44be8b3b13aa2b8459b8a3c92fb0ba40fe897d15c629044ed8167052602d4605809b171e37424bec4dd159625f414980b50b1e345a565cacb07ce28d2565c93d02ce0f9c56d49ad95962bf450b89ad166f059c49e49b993722c3c1f38b08963f096c160831e8b3f01f42e382ad1e6d091e2f68173048d05c62b481730ad900b60b884bb065a00b2244c50f0b1215a20cacd9b1ec634f2004cdcf039e0de47554005836e072c004850b000a00040ca8dc51df51216242859f09112ade6b781cb1ab522de0e581cf1abd1dee55b8c4118aa1dec62641a9976622dc0d44ab79882311a559cd6b1aae399c655479995662ada367c63f043606fc77f4543837e150a332c395067119062c48ed286cb03741b280cf0d9e2ff21b2c365019e1b3c03d80cd163e2fa41b580370c82204c5ff83770cca2fda320c6210c82301c5fb81b70b061e64332c00917e90d961b280cf08d21b3c03d80cd163e30046018649124e3a9c7178bff06b20fe476685970b16301c2b98665180a116459b436586d61b3c067807b019a2d3c58f8b51180619242ca8ea706be0d8c1b28540970f18844094765839637c2367cb77019e036c0668b870eca02ac01b8343172a0dac234837b0d9e3b3c79e8d3f1a0a053c69446cf98821b3c6798cf51a7e33ec00485c506f233f2367c0410d9e013c0bc8d0f19fe17140a78d108ecb0dac234803717222e4c6898d01174a347c79083430da634746e485c50eca34825d2c6490eee0d8c7534b9f8bde17b419b4b95867e34625c3c0cf19112e163108eee970716541bd8ecc96f715f40ee4b77819e037468d4ac786da376a561c083081a3cda55ac52f0a7a0da2559cac3156a19c45594ac38cfa19dc5614ab7958e2adc3448ac4954b3bdc047436587ee0d941ac8aa48e4b096c1318160816f02dc3924b759d3a38025b9cb65037e30ca5b8c5d707452d9631c86450bc92d8e2c585468447176411148278c1e209a5b0c23b045a063a5adc2e90d56041437e87308ee3059c0f281808dbb143c1b6858b0bf1196e0db8dd50ed21dc46e486dd1bc200046a641b1836205e432d4b4d8c0e09da5a4c37d07160da25a3c37d07fa0da25a0c3951df12c762bd817f1e19156e1bb81cf0cae156a56ec36d1bc512d602484b506752a862c5856c8cb715dc7864423833e196c6fa441d8846107254ec2670bf52a5617c8b6a84c3171c150820c802f09842e980171e2524b62e8862e91a30b4471148ab8d460b1418f478b8ba60984112472791a2391c2a345a9833a3b822c9c4bf0a9a19bc2bc86571c8e2d0426784d3168e39f454a452586f60e3a037c41f074500ce037803289e324b4393444b962a2d2458e431586d60c52033c0671e522db21a3cb6d03562e820a7cdc31b8a1d92078c78b1035019e5d68067029e03c42b88b7f16aa05fc02081dd16ea2ea42c9406796fe2d5407885ad0b3216542b880671799053e0788237046a08ac11c814f0b322f745c18b5b1b9e1b8436a881b16e1019e0e78067068e07da0a7c14f01e215c42d4822b08962e1c5c18b4d0b2a2e142848b650062017436d83130a4a11e43e985028897) (ReplayFast.packedGroup 6 0xb240fd811d079e041c2b2855f0262055c5238603010e0f8c08e81fb03fa0be4356812b04520b241638287163e0c1c3d487e71e2e1f6440181c3049e044c09f86091d49021e2af86ad0a3214d429d858904fa2a743f3880f1006202c7478087098605f20abc2f90d5a2c7c114828705620b1c16481fb023a0f3c08385630aba157c098812b0bd6019c331844f03f20e442dd81570a6a14ec23b802304f9055e0e1879b193e055c7538b490b6a008404641f9823a041c2ae810305f21ab458f8229050e0ac416382c903f60f3c09581f884271e6c0e141f996921ea41ed87f2820f0be43568b1f04520a1c15882c7059207ec08e83cf025633dc3338615020e07463d48b48822717242e385c1147e3194524410785f21ab4333861519ee040c58f8229050e0ac416382c903f604741e7812b16920084009808d07b63c1c3f9410385f21ab458f8229050e0b1c16481fb023a0c6c098812b02061fec4bc89e7147628540fc8a0b020e02040898a2c82cf1824389871682273cb41f48a38820f093c174809b03fa059c38987150e561be43048eb1146a157c76b8c3b086a28e408385e303a21b1a081c229063604c408e81fb05f21ab409582c9058e0ac41438b1f022601ec0488103105a26345298a6d03f2059c3038a4f0e260b9c39586ab1e5a0fa4272410385f21ab40958b1f04520b1c0898091073601ec09881fb05920a1c17480b50426274c57d8939126a026c12c86f50df61cbc0728103020a09dc1bb83ef0c160d2a12cc24f1ce6083c60585c1165a286c59a421383f602d417c86ad02562c7c11482c70226024403d8131050e2d343978e7304b226a42e38437042609442cf89d084b339cc0fd860705d20be43568b1f045201ec143831b026207f404d8b5b086a291c76b8cf70b4615940b38af7159205ac12c87d315f1059e1278436822704c40fd822905920a1c17c86ad163e059c2168449093e2bd4593824f00fa171c5a68113041d11260fd842d016a0be43568b1f04520a1c15882c7059204741e780c7026204ac4e98607169a1cc437b84490a761a6c1b28cc701ca1894662469b81ce1a6c37944498f861ab417c827d1daa33dc30a843506d22d6c224809d13911bce29d8c428b3f17446328817139a051c4cd449f83f610b405a82f90d5a2c7c114828705620b1c164811d079e031c098809b093e32ec1c5859f19ee199c21a860316b5167e2b2855d0ac60da444b8cb9039631f224fc6ad05f22c7c1148287058e0b240fd8131023a0ac4063842d0b3e026c05a807d15f6181c5ad8435093e291a34dc6251889167e05a8409197e0d9403e80e715f61bcc3958b4c885b059c11482c7059204740988a631d4e06420fcc2f90d5a2c7c114828705620b1c16481fb023a0f3c2cf416783320be43568b1f04520a1c15882c7059207ec08e83cf018e04c409586550ae20c1c1cd842d02ce20b44c68a5314da01fc12785cb0c0e104466a84370e261b2439587970c6207e4527859f9e8a185438641f98ae20b9c6df8e131901059e0fe80b502ce26a44e98083082233020b3c07f198232ec6638b8908222bec34d824f0b961e9410787110e2607e40b381f6879f031c09882f90d5a04ac0148019069e0234217859f19ee199c2d1860319e20f3c3e2882f0ffa24ec481807f016a1e0466043cf886a0d3c21780190052023406385b1079e1a641ed87ae8d33103471f80b50f7201fc66043cf90561efc05a83ce8b631eac1ed87f48b3f0d3c217801900520234063854d0abe15942d8859f0d320f6c3d54699881a1a64041807f0f711a666608c81199e335405a81cb103d167e2d88019005202342cf87af105633c41f385d11071167e00c8029011a1a6440287ab0fd21f943fa85e702d6093c678859f0ba2176c3b3880d1dc6200234cc34f085e0064014808d016a1a6437e87d50f6e103c6458d030396342a37ec07d116633c41f385d1117d1a666608cbb197231f420781cb115116c60fe87c5125620bc45a87fd1276226404d85e702d60ba4127807d1ba210da294c7dd0fd2051c40041fb823a07ea1f1c38b04f907ee11482c9058e0ac414382f90d5a2c7c1f186990b622bbc46c8a6114422c4446b81fb049e01f421b87130dfa185c30a870d15a618242948b0e8e1b1ab42b28b4919ed1bf67a2866715a6157c58786098bce18222d8c69905f21ab411482b1163e04c437e870d0b7a168c2e885cf1e8a199c2a687290b622bb41ed8aea8b6304c411482c705620a1c2d887450f761c4c3b0875702d62b3c1ed8acc8f77093c1078e7100fa28723a2c6ad097e27122d8c24f03f6179c5818ad11ce205ac2d847298ba229741ed8a5a8e1b1ab4385c2670fa51bf613386ad05f21f4c2d185d10cce157c58483db16091a663568229056204ac1f189bb04ce04c44da83d70fa617444d843e3825608a4158813107d20f8c4da460982d6349a0b3c1671a4d16c669387128a532d2476b43cf81362d6a114c2f90d5a343458f8e41063e08a430b86150b620494095811d046204c435483cf19ee0e2c1c385288b3f026c7504529889e0da419483bc879f183430a86170b4616c42b1870d0cc60da40148019011a33c415142ed8b160712114c2f90d5a2c7c6868125025604743c8831f049204c43548307043e3d1433384351dce157c3868229137225f423c85351c56))) (q (ReplayFast.packedGroup 6 0xd3c72c85fb0b9e15022dac361069e0cb401283571872183471c459f8b3e25622d6c87f099e21e22d5c84b0d1221722cfc9570d1223b22cec3e31c463c4c2c9c60d093d158e1b0834f0656151425c860d1c8914f623b896312be1a24478452f8a5e24cc49d8685125d14ee093893a8a5f14bc4b1869112d114be345868712bd149630684e5893e259433e895e89c722d434188c48973221443e867910fd127e24f86810d2625b2253c4a70d021a344b844a792ca19dc4b144a5809a1f3224fc8fd0cf223d2241c04d0fa911de23b88f90d0a23d223bc6930d1a25a222bc6931265112622486850d1a203409488f4889320444b481290d2623e2223c35f005203342238e9d1afa035c689444786be00a406680e101aa3a7468d442d920a183477c43e387c610b21b9c373000910fe1b0834f16ca2d8a174c35f05d110f626484cd10b910de2718858885b0ca46ca441d91921fc414d8293029a22c2209c35f00521fc41568b7511f11006200886f052222c2200c28b0512219a1fec7b50fc201f443343e3867e308a1dfc903121a0cac19483e7079a1efc67088fe87330d7c19581910752175c753429b8fe2232414d88f8868328ac14482a114450ba601480c5057a032a15cc49318e10a5e075810d1dcd0726287837f1541022e214808b085d05660488e210119054e5bb8e6d19c900560a980190026004424784930a5e14f42998015077e056423281c9045608dc72c896b057235241b4843d067107262998153002a0efc0ac8465092614bc29e82e907f9056600a846d02b20efc01d8bf117160d0414b8ce282b30efc0ac8be716da0d0414b8c6a82b30efc0ac848f092614bc2ea853303920f8c25b83990682308c60d859318410e662008d8c8393005422981c9005e004c297853d0c420a5c6688bbf07da0e62200c5d507c612dc6ca85931b250ff62fc896a87c70dfc1e7c1711a9215a21dfc01508c600540e4803b005e124c31083bf1b310a5e00980110a5e14f4668837b052d0efe2298c711b4233a41f7839981ba1d3a00ac1c90076124c29e8533002a31c41c7837b06fe36646748da9195e363c77486d31b921e3c6b7434b8d662a7200ac1c90076124c297853d0baa14cc0c8834b0bd217fc2fc8231045618d477c8019002600541c78b4706b20dec1df83988697054c249853d0a660f3a174c5ed0032004c24784930a5e14f415c83690c1e0ff477c429785d20ce20e4c153092614f4299834b03920a5c1e7c96b071e0dec1bf8f04852f0d2c29e85330a4a124c32c427d84fa0a5c55e867915750e4e6b9835b916e32ca1a5c019002614bc20e863d02a6124c299837b06fe3c1466b896b0cb10a5e33f8691158909f655f8ac10cf62ae20e4c63d092614bc29e85330bf1056630685eb02b200ec0a98015091e124c29f85d50a6607241a5863f0c7a1a84351869d0726394c1ad8e4d046a09f4740896b01f60a5c6c0439386961a8429e895c8697072430685eb091e124c297853d0a7e14cc10f823506963be20e4c019002614bc29e843f03920e1479e41c98a5e14f400c80130c1a17ac0a9848f092617542998393079e25ac0e481db046a2d1c77c43cf8d3a396411681da872717ac00c80130b5a0ae466f836883931984351863d0c7e14bc29e8019002610fc30684930a6636040e481590076005429f829701f6100408686de870f08ec25d879c86970c0c11d801900262d1c393834b097637721a5c01300220e0c19c839518b90ba62f7861116810b9e0498aa51e2509f611d865f097109661bb83ef1aa109462bb81b703ba073c0008e4e8453104c6f7421d8c1a173434e864c8427173c24b420f91521a2445241fb8d3e076a0fcc1ab1c163c820e8c393074505f62e38143041a3b2c0be41978b9205ac252417d83be1cfa0abc5cf18c9044e129846f02d2051c2e4820d0e261c643b0875d0dfe0c5c253848303021dc4284837103d631843a0852682070fd4217409b85f21ab404d86170cce2a5422381310256163c4e289ca813738dc356822905f22c7c14382b1058e0b240fd811d079e021c081812b07160e1c0898ea70b56041404d8821107620743d6807d081e065a089cd351da9041601080130119026e04381fb016a040c17c86ad163e08a414382b1058e0b2408e83cf018e0c6c098812b02ae1034207817d020a044c301810701363cb44e34113843e199c2ae8563089e3ab447d8b48820b1ab408e8229058e0ac40638103010e07ec05a815702fa103c17482f902560b241438b1f0226277c57f809b049e01f408381050b3a3ccc37d41138206021c08e8229058e0ac406381fb016a055c207813105f21ab409582c9050e2c7c1f389af03a2044c2d1858f0ccd074605a8be282fb115c0b3ccc706ca31120abccc106ca30fa073c0b5081e2d3479b873106ca1bdc0734113897e09442e083e7022626542078687043a1d6c2fa4113897e09441f385c10bd6019c05a8ac302262d3413b89c70c06087c33385630b12084c4b0844e82271704128872f0e6239cc71e86f7041e3ad41b2845b01cd0396072836501cd041e05a8b5a810f0be43568b1f04520a1c15882c7059207ec08e83cf02560c1c083855d010e168c10f811303a215942de855d0abe07f4127858b16923c5c3ec81671005044e2ae87e71691021e17c86ad163e08a414382b1058e) (q (ReplayFast.packedGroup 6 0x9b4216885e84d30f8c29e871110b6212c346885e82e709740b6817302ae35bc5e18bc707c60d841a7832d003200941ab802918722d946c0830b04da15f46d485690c1a388c70c82ab109622c4470826904f61ef2155c0190052098c1328847109a1ec413dc0931cbd09b642d826311e109760ab8d6f17862f1c1f1827b04ba2d9429c8d8109a20c2c437425d84f609b4619825d012e18d212ec3e302ae35bc0b682ad18660cb4195869d04ba0b7c47a88b110de19c434382ab11fa239c6c082d7048a384422085db05650b7e18582fb1b02049c16f42ad90be23e4135825d061625a46c086950a760b7a136c27b02da0924118817302ae35bc28c83e3065214d4136826b04ba09a42cf82ad12d223e44a788c30faa1704185846f09021d7c3648e7112220f544798922855b05b413d853504da09ac1f182ad05f623d42b0c68711cd0bee344868f12650ab61f1827b02da14d4136826b04ba055c6b782fb065a0cac185862911ea22c46cc8671055a0a5447e87f1119210842f08e1085f709ec29a826d02ae36040df80a084db05b4124817302ae35bc28c83e310b21a74425885f10aa1df4136830b08de170c42387b1090215cc3af884d0d9239c213dc16d07c6099c131885d04f6217c3388861013605b4131825b02ae35bc01580191086056c69f819b1ab509ee29c84d1108505b60b981571ade2f0c5e383e302da2d946c0830b04f614e4268884310de21e437a82fb1a1a36a44328555110913460ab8bc3178e2d946c08d6f070f06746ad427b87c6055c6b78bc3178e2d946c0830b06ae0d3c1968361004a30e472c827b11e223d42be849f0d2236a430688e7070e087c70c8441056723841e388e284f7055c6c08d6f07c60d841af8357005236d418f856b05ee0bcc6d480cb0afa3d8446a416d87c605b42de852f026214f20b6c16d0b16055c6b78bc3178e0f8c26880a104f615841858d81037e2dcc63885f50f32067c6ad427b82ae35bc6fc8bc3178e0d841af832b037e2dcc3bb8c711df2366430f827b0566356c68e819f01ae1f822b0c3e311fa23e4338860111e9134626d81571b5235bc26881571ade0ca46c780291a1a33dc493872d18e2366468e8caf01ae399c6ad44db860623da268c4d1039e32ba268c3e30c021a7a0b6c15707c6217c268869d109617ec1a585a315d205b2268c15707c613440b6856510c219d426bc13110a105b60b6884489a3055c6b7817306b60f8c26888610cce33dc2d184630bf61aca268c3e30ce2180442e435b90b20bd417c884510c215bc2aa835a885b1a1442e4173865a0ca46b284bb02e621140ab816d956e32ba0abc4bf02da10b40ab84d10a7214cc2b084db09ad1586196802b00320ca44ab894b10fe12dc6b2856110ba057c452814503be34c231fc55f096d182619683290bda12ec5b285ff845e37da2bcc32d065223b46b2884a89af14cc03383e3065a0ca44a185ed096e12ec2af8b65045e08ec4a9831f0cfa23aa268c42d065212fc196816d02ae134431f858b096d13460ab842d02da12fc1f184d112ae167c4ac8687026224aa268c32d0652134425b44d5865a0ca44a18d6510a9134619683291aca157c42e885f0ce221820abc4bf065a0ca40ab84bb045e18021a5c85f0cee21820abc4bf0efa17a4216806702da00ac00c88bb02ae14e42998e170b9a2d940af887910b20d2c0a186c711d9055e25f816d07c625640ab895b0cee2714476415782da256421684bf06c20d3c26888ed02ae026c2a444d187c60cac194868f1256341c2b987cb12120f2448d843788820ee2216c4bf06c20d3c2fc83e30bfe16145d684bf09a205b41968329086e14f424f8b650b6a11246b284d7085a23aa224c95709aa250a21bc4bf07c617fc2c285791ae60e1c268816d065a0ca4224822f04c612ec21b8956870f0d84196835706520e1a224cbad07c60d7c00c8029063e2d9421f8c590a5e2c7c15882c7089204bc23480c9011a054a2ffc3e3097e13440b6832d065225546b284bb046e08bc11d85bd09ae10b4478831f16ca1336098852e82db182438b84cd0e1a0f8c25f860909a21c5c266843d09420d841ab85ff0b0a13245d684a311ea252c3ce856b04c60c7c0b6843f02a2062a2ffc3e30c121c5c26685f312bd13461b083571b6e17fa21ec43d09a2257a266c4bf0b7a1c4413388f1099a212a38bc609097e0d841a785f90e2d131e26084c710b51c5e304842d0e1b130c260895e885b0c1c1f1870d08591c4613585bc885b12fc195895f0a7a252c2c2849f0a7e2eb45d7842c8e1b17cc1f146fd8bd61bee30685e48df323d426188ea84c3092c13046f585f634342b7469b898a253a304c69b0c121bce2628d2e8c133d0434d86088d8f0a7469b469b8a6a1a6c25f863509a61b1a36fc08119911b1e1f185f310b91ace42e868710a11ab66b48d55033e31aa34dc58b0d35068e0d18c6318b206b4625469b812e14d425085ad09461a6c0cf865e8d5707341c9469f841e2242251c3291ae6128c6b4469d8b56217a34dc32918d6128c63a4661865235ec2518d848cbf0ca46aa84a31abd18fe27389568c6b0cb401580190a96185e2e7849a8c17136c4ab4609898a134c42a45ff86520cb425b8bbd178e2f3c251857912a917d601580190efa025c0ad44d189a2216a2f7c8a1114a1a1445445bd86c2) (ReplayFast.packedGroup 6 0x7d61ce82091165065e48b8bac82db358460981791a6d01be015801909260582035cbad06162eda00bc06b002e17342f4806f06c20d3c1968019065600941ab80291bae326c6bb822b04d61ec45b28c39108e07d41d18849109a024c14480578102336200bc06b002e05b41968329032e015c76c8dbb09f9015e1f1816d00de065c02b849f0b2a0d841a7854503b6257a0cbc06f00d6015c1f1853309ca01ac0b68017065617ac181860d1c8a08dc0ea406f80ae05b4425806f04ba23d4195832907d21ef4670826c80df015c425806b07c614e4478806f030a127a037c05700d6212c29c88f1002e0f8c1818ed100de061447a406f86561a44473844111c60f1c47085d700dd01ae00b805702da0f8c03581fb032e14f42c4822111ea078447c8f310d0e239c220826d87a2238a110c3e300ae05b4035819708ee07ec11081db04d325b433b89688443005c035816d07c6015c0cb853d0b12136a035c01700ae05b41f1884b10be1a741a5868d0d1e216c42885891e8a3cc42d184410c5e213c1e987b0802f015c0b683e300d6212c422801710be1a34110401787c605b402b806b109609a42f488450b9a005c42d868103d221845d686fa802f0f8c0b6805700d6212c13485e90056006403385390a66152c5b28843002e053414e884684d32114425885d0d26088642d8589031107d62f48361069e0cb401283570c2630e476e41e191ea127c47e8b5f11e1076e344867d12e214e44b2406b80ae05b41f1806b03c222440ed81970d3d076e1f181f5115a17ac1b0835716ca08d403381db114215ac34984f3114907d6340867d114213ec45241e180d6015c0b683e306c20d5c110826903c217a427d8b650ada07d2134c5eb16ca2eb45d081cb16fd07861968329093e078447888fd00ce16241cb8b6511da15545e741e1893e09a433e895f00ce14e45b281e110fd09a64b280670a722d9444281e183c22eba131c30503b508860b6826d031107ce1f182fb0d1219dc390896c83370f8c47c88f50ce21a1c47e872111cd065e1b0834f09f613e42a041898726062445b81d31a8d062664a81cd193904de6b58d57039632aa035c3e302da015c0358136830b09ac6eb414d9ac2353c0cd8d36826f0d7c01481c1034609740fd886f10fe088434a867d0d2621cc44287911b8221ac06584011ebe35846a78ca30eca318a035c05702da055c28c83e306c20d7c1a7832d065204fc249818500d61e442ca8ac7039215040cc814d097a1cd4700818905fa065c1858dcb1ad2351c62c8c9d1ae6334c1b8850d006e3a0a035c16d00ae055c1f18137092604fc28c8361069e0d5c2ca8545029a01ac45888eb03121214279875f11ea3b3c3648127083a21d2035c36109260d3c2a2814d03320d7c00c8357005201ac06581f30ad613cc7678b13024e04b404680d9101a1a4c40441f3832e0c2c0b9cd47193a35cc68481d304e22232035c36109260d3c2a28199030a0cb40128357065203f40b9856b032e0c2c5d68d69175e351c62c8c9d181e35cc61c844703a63c6403541979ac236146098ca30afa3c320c4c8f111622244475819711d905ce1968357065212f475d8dc11d9d04de2498361069e02da02bc16d06c20d7c1a7832b02e6098c0c48057063e08fc11a82f905e6187c72280b78b2a150202bc16d02e606240fd8199060e0f8c1af832100520ca40df82c70562032409b8d311a7634b467c8e6300ae09b46a1857d039a14341b881f3111a1f9405b8708826f00a40b68173031207ec158835f058e03240cc832904d235a46a38d09026e398c1368d73193a0dc4286804503a6382444680b50fc909a60b6817303120f8c13483191caa0ca46aa81fb03323254022826d16f6357a136c361069e0d5c2c4856b09da1502134c16d02e606241f18361069e09a42c4854109f21332134c31903f606641838361069e23dc35582690ae2150427c85ee84d309a463a8765196509a66ec81cd0e0507ee1b0834f0a8e13dc619418982e6098c0b683e3005600640fd831f058a0b240c4857100ce16242998b6502c62ebc5e78b9d16de30ac5d1418984ba0d841a78545092609a45b28237031109a62f58baf173a2e8c0cd84b884bb0d841a784fb09f215120fdc26306c20d3c196802506ae08fc11a823b05f20bdc1798c3916ca16540fd814d1e7600a41af80cb003209740958125011a03641cc8c2484bb0f8c00c8029025e04a404680d91012205433c880c83f70d841a78545092606220b9c16d065a00ac00c832902e607ec12e80670b1214e4299884310aa057c3ff8847029234c45ce8b65063e08ec25e835a84bb0974430817307c6216c33c8f3b10b909760fd8173003217ac17c831f16ca0b245d68ba11db62e640cd884283f705cc0b683e3046608ac116826716ca21740fd885b0cf221842da850483f716240fd88610cf6135a0b9c16d07c6217c0b9858904ba2174338868710c2214417c86670cd61c843018619086a110440c8849109e0274134826507aa1ec2134c2f9063e04a414381070fb909760b683e302e6162442f81570a320d841a784ef09ea099c42c854910aa11bc2e184810eba1e5412e831f1b6a1aa41ad884510c215546b9425d84ce0a1c16382b10fba2124303863108223cb4426417390be216c34584d682db0f8c0b6825d02e609a4183826704c6))))) (q (q (q (ReplayFast.packedGroup 6 0x641f18029011a0b143be821b0a5e01ec3bd859b0abe16b204ec34f003200a41af832b085610bc2eb82c500df02341d4406b802e0f8c1b0835f069e00941ab80291b4e2f1c5e18125023a04ac0988d6f018a34740358c71036e1f8406780d719d20e7c6cc406b86be0d3c00c802905820b24046842f19d2366406986251021005e035819705ea05cc0ab806f013a005c0d185ff03a9068e5e18bc7087e06fc74d8c1c832f055c00b806b00de05cc5e1809d06c20d3c19683570652162c2b58c1d0c1212ec74d8547037e17fa0b9c06f00d6027400b81571b52076465781cf025607ec3db407b80f605cc49f8671127505ce33d868712e101ee4b4896d0cea24ca037c59500d60d841a7806f0a821244385807a822716c43fe407b80de01ac26683e280df005c0bb83e300de0784089807b046608ac5b281a30ac501ee03587ff013a005c0b9887d117a077c0a188a117322e7403d417387c607b443f8691029b04c4439411380de005c0bb81e100d60274133811303da079c43281971b69044e03582670bd21ffc04e801710fa22f40ef814311422e6403dcb651b6901be0358f3b00d60b242ff801702ee14fc49b81570a320f8c1b0834f065a00ac00c802506ae0ca427f806f097a3aec17a8db5163e08ac12487251872053403d8953128e19e44a5407b8656051c2e484851a7a1d7c364821100f60e741d38112829b22f445f86791189044e486890b0cf2244a037c01702ee14fc49b806b059202741b0834f065a0064012835700520ca417c860d1b762c7c18f806f0456099461c8e19012605340f38947117a1f34089890a829b00640148093113a22243db88930227051c36f406b82e61654089814d037e005c0cb806b022605340df809d002e0d841a783290a8202dc69d8179182d05ce089814d037e01ac00b815707c62f1c5e18d3f16ca05cc458814711d614d4104853c82e701ac0ab8bc302262f1c5b288f9029a0f8c1af80290efa0adc16688f511921fc406486871a3a239c05a811f10510536089809d00d6005c0bb815707c621bc0f688f100ce05345e38b65186623e431a8220829b21bc0f6859511e1044e04e806b002e05dc089886f02e607840a681ad033a34b20f0c02b00321ad20b9c06b013a044c4378157070e3602089c1c100d6044c47c81e107c60d841a781550a8205cc110c8f503e71a1c1c688e682e70d84089834f03c205542a0877d09de07840aa801702ee326c281411383c20274035801702ae14641f1832d065214fc29c88eb11e2079c2be8173112204fc24287590ec20c5c4768dbb0225078600b817700560064718801702ee0f8c1b0834f005600640e0816100de14d42fc853c83af1ef405b804d182d05ce1f18361065a00941ab81ff1e2614f424f853f0b3a17ac73f416d816a344a089cc9b03c1041e7288143028a22e2065cd6106c20d7c1ab8029063e36d417b856d019605ca05bc8f907c60cac194853d11e2352c345867311da239c47e8333086e238a04ec329013335a419f8c0e80d702640ab8d6f00d60d841a780b70132055c6b7859502ae02646b7849100d6005c1f1809d181e120c34684a4813b0f8c03583070c5e14f204cc1d700d60f8c04c8595094d02660eb801703e201ac1f1836106be0d3c196832b005202642a0896309221a3c708892f11aa049c08f812d1012031441a87cd016a01345fd40998caa075c00b81f107c60c2c03581570b12027427784f501321a3c4ac894f0226326c461409980d6075c00b8589013a0f8c1858307013224ec08f81068133075c00b806b0b12027427a84ef07c60c240f2825302ae1464195832902da226449589291e8a179c0b485c308de180c30c8481119e1d640fe87610e3e1b2c42b809907660ef448a416d80d6075c00b8589013a0f8c18583070e42041e64d817700de0d7c0148127018a05b469582d8813b0f8c18581e5060e0cb4194869f1b763d14798859f0c06186421a816903b6088417d868903e6110446c88391242049c04e8107101908864b488dd1276049c08f812d102220f449e87d483b71a3c34a896883af0f8c00b81e500d60c1c0ed81d70d3e14f418185650cd6118c0fac2fb12d21a5449d41d787c6055c1858d81002e07ac035877d0412075c34781f484130d841a7832d0a8e15040df861683eb1df468381f5071a22d20fac77d0ae607d20fdc04d183907d60ab80190052024c674838d120602043e241db82ae0f8c1858d81002e07c40f5806b003200a425381db04d21df40eb8677118a15cc68380931226397c3eb41d79102230c29a81bf0c6e253a035c15707c601ac5e38bc31ade2d941858d8080d7005c1f181fb00d607fc2ec81d703ea17943068613041207ac6b0828b11b219f446f4209860e127c0ed887f0a72257a0edc67d03b622120facbaf06162ee20ebc1ff060e05dc1ab82cf16ca17b411f82430bd62ebc24481eb03ae25ba035c01702ee01bc0358197832e2d945d78b5902f22e72035c01702ee01bc1f1806b02da005c0bb806f03f60f8c1b0834f065a00941ab830b175e34c461c8d6b0656116c0fa8b7100320cac014832901260254670812312660efc1e3891483eb35ac0c881f519a507ee00b817707c60d841a7832d00320cac0128357005217a42e68dd7193635dc115806f16ca30e41d1809302da0c2c6b58cd31a62) (q (ReplayFast.packedGroup 6 0x1a3434781e1024e24ba0f0c3e3002e01ec0d481350c4a2acc63641db9a82189469e41a9865236443128d8a829b0cac194843680f701bc035801707c600ac00c807b029a194416882d30352076c0b185d51c4a149432541db802e194416983e30ef621fc34a869310e60e3443e41a9829a01bc00b865105a600ac168828700f60f8c00c815b19ba06a40ed802b0032056c42380e710a9076e0f581071a6106a643f8867108621dc12b867d0d26170408384dd110a21f41068ed90e32219437f8770829b01ec1f1806b0a7a076c1c6893a8287005c0e1407b80de01ec0a18123029a055e1668f12829b048c0a6826b02ae1f4a040c0810666338a0abc5d11222055c0d2c5d112220cac19481a4829b230c00b812f129e0cac194885f028e05344968911034b33840afc3c512450536195814d0ba20e8a0a6c7d5003200a448882e70dbd04be196812e8247005c1968123012e173c42f849709ea258c0f8862f0906303a091c02b0032326c0b0826b029a24ec79689110246055e1ef87d4829b0f8c34b8f4112c5050e03d8017005600644408143029a253c0b1815f0efa13ec4b181ef0a3e35c20a6c02b0032025c64d815a828701ec44080170ef504be2e7849c81cf05240a68d4080f701bc00b83e30056006432885cd0c96184c16882d300f604bc0b180e702861dec43b41438d020b440a188b5071a22f20a1c68105a20b4c01580190b9a04bc0b18287049617240a1814d10fa21ac6658843020e34f4696820d0a161c4c293872b0eda20dc3838432829b052478a4143826a35040a4887c81cf01bc00b865105a20b4c01580190b9a04bc0b1864b0c1a221446280e712a6147c0ab412f865a125c24e84f91289039e2e680170c961834037865105a62214015801912ca04d4665854b034901ee2e680170c9600ac32882d305a218341f1801908a61a5c34184e3110a2594665854b10c207ac0a18d3080df01ac00b83e30fe201bc03d880d01ce1a3c3418811102a1734306864a81cf01ec40680e719361fa2073c7fd00f62034037806b0fe2005c1f18361069e006419583570052081c12580e70f56023409788110ca2173414383ab0c963b7c3fa88c10c2620542e580811ce20b543f6868119d6339465f871303320fc4395841705d61d3428585fc825f081c03d880d00de01ac3f8801707c60cb419586210d1a19dc5128809102a0b6409a8e110c4a174467280810fe9039e03d880d00de01ac3f8801707c600ac00c8d070f8e18bc40885cf0d1a202409a84fb0c4a05842948d3c80f701ac3f883e30d2a1a4c3fe838d101101be03587f107c601bc03d880d0d2a1ff420f87f507c204b43d5407b80d61fc4037801707c60cb419585e900f61ff434b868310122054065c0670276087203dc06b0fe201bc3e387ab083e1fd41af834f06560ca47618231077a0f243fc406f87c60d7c1a78019065600a440884310d1220344968c9b0ba201ba035c131024a01ec073835f023a372c00c80290256023412d8e1f11ca096c64d807b00d6005c1f181c50196154413e40e780f6005c1af834f0656039c328842b0227175c1d440e787c601ac29781a90256039c497890b07b61f32073c02906be0474062814d07c501ee035801707c60d7c1a7802901ce01ec16082c705620b24064812f023a04ac098852f085e06a408981e111ba24ec41e86991221078670687810b06366a0d4c35f0ba233c20a6c35f069e10bc0a988110d161ff203dc12500f60064014814d025602320a6c07b01ce005c1f1835f069e0cb41958029029a0ad406481b90fc2054c098842b035224b42f483fd03bf2e2c09d414d81ce005c1f181b911021a2c0a6407b80d6005c162807b037334947808d7080f70f8c64d807a81cf01ac00b835f0052039c43e812503be0b1415780c90ef6086c0dc41df82560064014808d101221f41af832d065600a40ef82b5019234940a98bc9179604ea0efc35f005206e408e80c481cf0a1c035835f00520b0416382b1059222f440480c911aa258c2e3811d025604c441a87cd125e093c07341b990120d7c1a78153035b04c4217412f87c60064014808d012a04bc496852e835321cc348887e82e70bd44df41578292350204dc51d10ed01ee440887f0d0a21f2035c09b002e01ec0e2802b00d613d400c84fb1c0d026e00b8157025604c43da83e510e501ee00b813500ce0f8c03d809b0352055c09883190636005c1f1832d00320cac014887f10e61f8433d8687110a22042f58ed10c1a22ac09d872d0c96054c2eb8094813701ec00b817310fe04ac09887b507ce21ca03dc017038a0f8c09882c9013601ea0d4c2c7059604a4692887f11021a1c43941a3888a09120cbc1b91e85034e19683290c7d01ae196832900d6034c2ff84bb002e3d240cb8955024a2024014835f023a03146fc8a8f098e10f44a385cf1539065e176859a81a701ac00b835f065a00a419480d3032e04d42ff8125023a12ec06281a910861f8443c84d3151d065e03580171e9221f40b9c55118b235146b840d380d637e204ec85f129e190c4614087928e148c4b1406b80d6005c1f1835f069e00640148125023a04ac0988f49018a027416082c9011a10bc0a9835f10121ff440880870cea205204ec0171e92034c04e87e11012055e6928134813b00a41af80c5013a054e0a98cc281a7) (ReplayFast.packedGroup 6 0x11e4097806f001e0f8c02b81f5084217840358017065a0cac344867d118625c470888dd051205140a182d6828b34dc0a481c7110104be0498057001e01bc1f18425025e050422b892e82831a5c34a895e825f0f8c02b809300de003c212809d0bd6109c0408017065a0cac033813b025e1a5445f81410292071c43f4141813a0d3c69b828911b23b1c5d8412f920624cc1f083c70f8a3c2c48a409d813a24fc33e8932813b1a54341896c8127015c007806f002e0f8c04984250b9a027405d821d0196205c428868310c1032e037800f084a015c1f181850195041e4b28683125d032e42d869710a102ee2f4800f065a0cac09d822b1bad027604985cd00de003c212808108f2015c00b83e3013a16cc5cc864d05a6041a04ec5cd0bd20cb4195813b0bca087430984e3028e34dc14488cf0d06237a049c08108f2015c1f180931186092c2e480bb10be02740a384df019613bc4ac816908de121c3af86c90e02083418581808197217c0a3896303e234c205dc057001e01bc1f180bb084224447a084a7029a057a05dc3e306be0d3c49d84290d2e174440b89628127020402b800f00de0f8c04980cb07c6005c09a86270102148c007806f0176070c43340cb8d1a22f415080bb828e03dc69b409380ae0f8c347868d001e01bc04984a7017324bc0a68421012f24741e2890a8127015c1f1868f001e01bc7a08851069610840a6884d078a213a040c057001e01bc035801707c60cb400c8029065202e404b80bb025e253c45c88550d1a1a3c33b89471252254c1cb84fb084205344a18d07120e24643e48093010102ee29e869d0176253c344894a817713dc24c40b9865a109405c8e6512521a544a540b9865a0cac2f4812f12521a5c34189470196254a04bc057001e01bc1f18097129e1a3c33b892912a610840a68907078a246204bc05704a601ac00b83e31eba126409784bf0a7a04d404b896904d222fc3138f45041e05f405bc1c310fd025e1f1801700ae0cb424e85db0d120f74488405780d6005c1968057012e127409785db0295025e007806f00d623ac04b80b911f2109421388e711c202ec4258ccb016d02ee03588eb017223e400b8097026a019c02b800f00de0cb4195814105a602ec09d810717390506035806f001e02e447c842711c2109447380b700ae01ac05c88f900de003c21288e7028222c40a38d37002e173432686131192071c200414180d6005c1f185d91e26193447a860d0cf623f205cc017012e04d4035852310de015c0a1409780ae003c037806b002e0f8c19488f1012e23e429e851d1b22350405c884b028e0514458815710dd02e603583e301720eb204bc32d06561094473867f0d2223f447a85eb043a04ec1698bc9068e21ba02bc06f0056006404b80570352050416882d302c506a6037802b012e006402b8c49050e01ac4758017026a02ec45885c9032a23d4073c1ed075902ee16882cd11f2148c437405780d6003c03783e301ce23e402b80ba832b23ac09f832d0056006419488b102c221d41cb871911da1d74261846f090d015e0738141012e003c1af834f0056006402b84290ba2326c40b816080af0ca41f1806b01ce23e400b8141026a189c6bd8097001e01bc00c8029084223840ca877d1a0e22c43de809300ad06561f1802b003202e4742414180d6025c47588f9002e0f8c19488f10a7a1a2c339851d11ce23f46c8814d11c6050464d81e0828300ac00c8f2481cf003c037806b084a109c47383d711c102de1ec88f4812f003c037806b002e0f8c19680b7012e10942ea864d11ce125c30688fd0cfe19ec47884f511e9025e03583e30652039c29e80970b9e18bc0eb884a81cf01ac47c801707c60cac19481350c4e35ec07384f509d223d447686710d0e0ccc47e81ef11cd039e47c81350c4e0cb46c084970b9e17cc47a40b7827e003c204806f00d6005c1f1832d050e050416982cd057a054447c88b11192212c2e38607049a083436487970c6202dc07384971bfa173c0a5c8e107ba23d2073c0e711f102de03583e3065223c42c180b71ad105060358017037221ba073c1ed017723d434388e7084201ee1ee88e0801f01bc035801707c600ac00c807b001e23e432882d105a602ec0ad81630baa389404b864b0b2623c205dc06b001e23e400b865105a621bc16888b119ba039c475400f80d6005c1f181eb001e126447581950c4a04d46d388f1098213642bc400f87c6005c0f581db03522894035800f025e23ac05c884b028e05140fd40b989f613cc47888ed0d1619cc19988e711fa0534471400f87c6005c0f581db03522894310806b0f4e0cb4190832911ea14f4338813511fa18940f9839709ee23b4475833306620cd4291851b11c621bc1e082cd057a0ba441488b11192346c0a58141017202ec00741f380d60f8c47a868711ce19c447e80170c4214f409a85ab040e23ac27481f311d9081e291814703f721bc16688b083e701ac00b832b06521284199850311c63d7472e41eb87c6188403581eb11ea07cc29e41ef91c611042db83e90f7907ae1f18017144a0cb40f581ed04260f8c00b81eb144a00ac00c8f41189107b6015801909ea13ec62441eb87c6005c0d4862100d623c4345867311ce23f40a688e3193601ac47880171e9207860158019016e0ccc0b084f311d901ee03783e300f6))) (q (ReplayFast.packedGroup 6 0x32402b806b002e0f8c196832911ea23242f181fd00f614f447c829b026a034c2df86230c4a1a1c2cf88e7016a20a40cd8305078211142a6856511c6087c34f85a302d6125c47586f908de1d5c6c78da10ec60ec43b9407b80d623d4037801707c6044c37e85d900f501be1f1806b013a127c09183e300d6127c007802b00ae033c037867d11be2594146806700fe02042f98d8081030cb4195813b154617b45e389530986256a03fc07f028a03e203fc029001e03341af802b0192046c0a9406f87c6033c035809d093e00a400780cd06be00ac064801711b2257c1468067010201fc037809302a501be1958b7100dd01fe00780cd065a0064195802900fe107c09d88bf012a24340418b8c8103003c0668017003200a4328807f083e22fc04a890d01063362015c00f019a01ac00b83e3003200a4072849f013a0204067861301ce281404a80f9121a22fc4af8083053e00ac05b8cd881030f8c03580e5013a127c00780cd002e006401488f511e223f433888f90c26039c50288b1012a23842e081070106194472b8287057e0654475808110dd027604e8baa81cb01ac1f1832d0656384412280e5028e07d447a856111f1051e00780cd002e0d7c1a780190052039c2eb809508561944396815281cb003c06680c51a55015e00780cd00d60f8c02b814711ea23e4338868711fa239c0628d2b001e03340358057028e23e41f188f50ce223f400b853d026a189c31186250d0e239c06280b51052163c0cd40b5919202d413b87310dee03920a3c3e300d604be02b812e818b0d7c01480c903460312067c2690d1219f44b84057801e033400b83e306be00a402b807b03fe176407380c90dfa046c0a3867d013a054c067841f0fae0f84489414780d60f8c0ff85d90dfa23f433d88e70052003c066835f002e039c064832b0652054c067841f08be1ef447083b90792238a08dc01701ce003c03583e302361944167821b028e1dec33e886e823707fc2ec86fd093e046c47e867b11ce048e1c688f0823707fc2ec86fd005203341af80c9003219f404e88df083e023c0a38123023621020a3c1ff0bb21bf4167821b0ef6221203dc00f019a01ac1f1801900520ca403d8095011a175c0518145083e051c34a8693013a24bc2f5860d00ce17920a3c8e3079a239a0a2c00f019a006401480950287175c19583a280f701ac07c88b1020e064403d410787c6005c035800f0226033408388fd0cf6239c20f88e1010602dc66c829308262322089c067179223c42c18bac820f18342f580cd06be0d3c196832b005204ec2f285d711c210ac0418dc119b203141498bb1119103e61f1832b0cfa1a4c089800f002e03e432881070172050600780cd06be00a40a980c90e5a0912083c00f02a6005c6758651001e03341af8029019209e415f8ccd18621cb40d58ed1110903e600780cd06be0d3c21580f9020e336414f828d118a22bc22f8244820f03341af8029017237040628bb1020e048c45780831195048e146816c820f208c041882a81f30d7c1a780cd08560cb419580290c8e02dc05c85eb1b82384409d80c500ce2e4441a80b511a902e64898083118902de196832b171a077a02bc00f019a01ac1f1832d00320cac01488f500ae02dc20f890d00fe22fc04a829f01062e345c580f880ff0f8c007806b11ea015c20f890d019a005c1af832d065600a40ff80e70192236414680b9019e1f4403f8b8d01f304ec66c40cf8bb207fc196832b1d5204ec5c98b8d019e2dba05cc0cd003200a405c808e81cf176430982bb0c9902e602b80cd06be00a406488d9051a024c68980b5023620e205bc32b16e202da049c2cf0436024a05bc01707c6003c03588f500ae03341af8019005202dc4af849f1dbe37042ec80c5012a054a05bc0170ca20f8c007806b11ea015c09a802b0c2601bc1678d2510fd01be48680cd003200a445f8095010601ba015c90d002e19441f1800f00d623d402b80cd00560064014864b1cae17644a588bf012a020c03782bf02c621fc040c149199101be066835f0052032446c8cbf016a047c41c4057819a0d7c1a780190052027449985eb0c1a050403385e50bae17642158095121a22fc206804d81063392007c06b002e0f8c196802b00320cac037800f00ae020402680b7025e109404e85eb0c1a02e4499814100ce04ec7158f2281730f8c035806f001e015c026812f084a109c34a83dd120502de05b804d8102005c01580190172013474280bb865a173c27a8496809b02ec02b800f00de005c1f1804d084a0874065c1070d2e1a0449f404d8172020409f805700de005c1f1832d005600641948c9b02c2048c2e78d4b0d1a125c3178955117a1f3442d84bf02d2092c15085c7009a060a05cc3e31e82015c0bb80cb094e0204007806f02461a3434780b88177015c1f180bb01f2039c7a084a681f3015c1f1806f0176020464d81230d1a0a1c09f8017065a00ac00c83291892173c6a584970c5e12fc0f687cd117a216c4aa804d04aa171c10140e7810201bc073805707c601bc05d808102461a3c34680b9001d0206007806f0102050c78980f90f15050e04080b780ae003c037806b002e0f8c05b812f8a7a0e340fa40b787c6109416885d91c660272049c77b10fd0206035801707c60204049812f0a7a04d40a189690a4602da0a1c0930102) (q (ReplayFast.packedGroup 6 0x63c76d413b847635243ce412f97de03845f94123837e387208dc0d717f5044e0028c0c8217086c0798b20811302240b041078daa1c1421140ff86ba347207eccef01ba392a076c0e101ba035c6bf8f5719b1039e0d9819f1aa50396324854281a70fc46e940cf8a26033a068c3950771025e07e8dca808b011404b40af87da029a03bc077015d033e1ff80a68197073475c400f801e2ad2064c00f104d0316007866c8183003c33440bd801e183a05dc00f1bbd029e0078368812f02f473c4087839609c41f980ff1d321b8437787050182002c0c9404d85f21a8c768402d81c20592015c5a7080d00a66b5839d19a5002628485770011009600782ff0cda091200fc00f16d634d410f4017951235244b5400f801e0cb41948017003e12fc2cb8591026a12dc012802902ee032401585ad005a128c0d0865e805b005c0078597003e12fc012832d0652164425b802902ee03246fe838d1256255c1ec8908804b007c25f832d0652005c0078591096e165c05d802509be134c4a14025802e003c2cb80bb026a164400f8025012e00b426284a3009a215414381b5162e21da016c00f002e1abc1b0835f005a019c2f48025012e174c2f2861f014e165c05d801f097e0cb41948591096e04d442c89430a4621e415b8b16809b003c00b86af06c20d7c01680670bd2174c2f2861f0b2e02ec2c8801f098a198415b81b910ed009600f8017001e1ae42cb80bb010e029c150824b009a13140128854814f005c007859701761abc00f84bf065a0ca42c884b70d36256204bc017001e165c05d801f097e0cb41948591096e22e426288ba810f12fc2bc84c511d5013600b800f0d7200b400f84bf065a0ca42c884b7071a165c05d80e5026a24ac2bc89430dda11fc1304025802e00b400f84bf071a029c5a280248053007c01484e709a6255a014c85d099e216200fc017001e0ca42cc8658802f005c1958329003e00a4670804d019e2432026c3dd01a500a601483dd078a2482014c90d07a223fa00fc087002e003c35d86a70d62032c04b80d11222238448988ff05ca1814014804d003e213425f81f1001e19bc1968329018a161c3bc88928053244c1b08357065215a4014890881a30d841ab8329078a248c49288e30c0a03442b4891b0a9e038e6c9833f1841034649282e5001e19bc1968329009a007c42784bf03e203142c387791129032e007808706560ca423083b8810f0d3c1ab838e804b00941eb83cb11fd009648a83c51205005e012801680530ccc2a78d92804b003c1a783570e75005e1b0834f06560ca40a180d10746064401285410ba2005c00cc94d1b21005e07180e7010e03b409f8019065600a41948e9719c2005c06580f99b160cfc60c40e3810e0d3c1b0854101c6003c09386c281db0d3c1b085410385039e1948a890a0a1962072c953098a256a071c2c70389005e00b8968819718ac06540d387be1f42068c32b1ac5033e1f487be805b1a94007401f865a0ca400f84b6804b0cac2ef83a2803f0d8400c8025003e0d5c014832902e200b42b440cb801e19bc1968329019e14744a588b9050a12fc6b280ca819f0cb419488bd12be0a1425f8d650196255426189468197112426084c91295029e1af832b06ae0ca41dc83bd014e1142064c6f30c16135204dc60705c20a3c13a4087810e220404d887c810f021c290851f129d0316177855281730d8c187407f837a01fa05bc2a5053101be340806e80af00dc02b40b5891a12aa059c37f1e7902761b58784809301240ba4095870612d2049c2f91b79020e36086be81030e0c69c4055806e015203fc0370c6501f601b8e7480f70d4c6b3406f8ae22c62035c0ed0215015e0de8e88809b0cb4194879e805713dc29a81510931005e1e88922801f0f8c00b800f019a00ac026805700de01ec03f806b094e04d403e89710c4a33940c880b880fb005c01583e3009a01ec03584a7017604d400780cd00de01fc02b83290cee0b94461894f04960a7c04087d500fa338c105871b0e2a1bdc39c8153061a02cc0718c7f06e63332040c02b00f60694317406b801e0334015807b00de01fc02b804d00d6005c1f188fd11f222c433988f1026a1894672807d01061ef449688e080f701bc026802b0bd2003c066806b002e0f8c1af832d065600a42e6807b010202542f2813b0c260324049409580ce032c089409381260d9463180d11879024e66c8cbf01aa30c2040c46900f700ac2e6806f001e033400b8361069e0d5c328864b1182054a037c0570056003c0668019005201ba026c0570056003c066801900520134037c095125a0232026c06b00f601bc45888f90056003c066801707c60cb4195807f144a0b6470885d111c21044026407b8056003c066801706be0d3c2e6860d0dfa192c1158ec280df00ac00780cd002e0f8c1af834f003200a402b806f125a10c404a80810d1a01ec09a8d9b0822242a040c00f019a006402b8029005601bc4968095069e0d7c21888c31222020c672840d127603140a9406f80de003c066802b00ae0064014808d00fe005c1f1868d00f604d467588bd00fa1f3203fc35f069e0cac21885d1075101ee00782a70282309a037c00f019a015c00c8029011a01ac1a787d5118601f414f8cd905b20914396881302a5015e64d802b80d60f8c097806f0052003c066835f0056) (ReplayFast.packedGroup 6 0x6e42a68053006a062407a8061067e0d0c5e18bc71b1e041c0358dab03c23472030c0f50a9a014c01a818916aa2d6460e8107067a308c60b81e10415010e004803500a61534089818900c2165424980db183235ac672804100623a1c055833f0dce1b8c6c587530da22e0c027846d02ee367c021850081b700d402984930b2a15340c4846901ca2e0c04c80db1d0e1b8436a833f03de35ec0d9847481b72fc460b8c13006e1e3c0d9815e80c315340298009006a044c0c4836d047206e423481d901b60dec0308343178e33a46e38d1d03ae3b32030cc0d17e230740cf857b00c2304c0df80f70c760d944ff411380a600e46cb8c1b08d20d0c6d0833f17063632029c05318e635c40008d5c819311a462d405380a60de40648031167a351c0e781b701e103261bc8113181d014e0bc850900720de4029800918de2f9c62c83ef08aa01046e7857701921b84236859909e105e611981db006205e459e8d4683b7088460741b998320d0c6cc40db9e3a23a460b403988c60df406d8ecf0072076c0e78379044206e407840db8072076c00082210686356a030c1b3006e036c0fd806106161b4c6118e7b0c7a1e845fd417980620d0c5e2817883b7118c1be82391d9e00e41bc854d181e35c4692818901e1075e1b7822e836b0d8c0ed4079880601e2091c36d024506c61bf8eba835f0db4320415d86fe12220a7c36d1da501de0748076827314dc0eb4039806a3164119823708c62e0c19784bf027e0de45f38c731b9e15dc37081390dcd00d601c814f006a00040e783791a5a06bc0788c0c808712840da403582ba312c004837917ce31bc6e7803503620fbc22a86e507a608dc639875106f63b3c21c846d0cae31da01cc46306fa05740a78243039e0de40ee8039035e2b7c07886d3008637245c1878f182d077660480311d9e0772121cc4b17ce06c47678c72829f31640a78c0e82bb08e4119815d035e073c1bc873d01e2307211ccc0f04630d0c6b742158082013c1ef83e50835034e31580d28087303c5a98b570086307a0eecb9b172e34c40218d4082bf057c37041799782010c6d34035806a01040bc86cc832f0d0c5f5415d9a7e0d0c60440c998b231cc637823918ed0026636823308d230a40048ecf06f608da004c23308d20dac11b837b071e019c2b88467173e065c5f3804118e631dc62c8509039e00242ac84a10caa195c592833b066e31bc008801b003a0ed47848231022a044403d809d102605740238473042a03220cbc57117ce010462c8c4b032e077211bc23717cd07ce0e781f2847f0c2c2be81f6844f089c2274239839e14245ae4237867e31aa083c597020d08ce638834317cd078622c81e084630e041fa80a6845f01641fd81d70f4108ae17f82811065089e131844c827304e462941dd82f2077209cc76b0e0a1d4c6168c5f0b86032c60a81390e92386a110c001181908766558d571b2e35f40438d1a84230e1410842138a622ac2106c3810419084632e858d0ad1053e698814f1a8d083e07b8784841b380c19c420b80d62fea0e9c50d03a506f60de8824841304344a84207845a07c20fac46503e9074e0e9890e82cb09fc30d8164840706f401641fd864a3a8a016c6b7069200b202ec62b0db61b6418987071e4e2da2021c1b7008601720f0c1e11d31010e36d80430da507ee0d9803701b637aa03ec0dd0c4a36e403e86d906923ada0fcc45b00fa0d2477841f5821a39da0f9c1d3189d077e1ef89ce81070edc257808281a70fc406941078c7a077c74a4001839e0de4286819f020e1e0c370800083e30b6416d81bf044907be6bd80db19c5010e1d087531b92010a060c0051aa9012e11c8237009603020f6cdf319d500060008de080d30cdc592806882af12b40ab41eb939e0fa45984077888601da016c0e10e9600b20b4c04104b102961bb80048007035c0014069814a383a021c1b70aee14240e783790cb609446f0878d0f1e01a4781855702d2215c02182f10e45034e06981e987ae10620f0c6e9087503ae4bf8a4507c228ba03cc0eb00f1077e1b7836307f20fdc77c8540825310a4094843082cb05946ff8059014d063e141818e83b70d647a9412f844e04ba00bc4bf002d06062f581808247124c09140258e3a00920ebc0670a55071e28581f8836b15f42ad41ad948e060a0d4c5a50b5e193a0d2c0fb0309068e09281ac834308bc0a1408b8852022c78f418382e6060a0cdcc690671059e6338166832b202c3f983e10f5105ae0b58d8681fb06146b040df967203f461a80df18f1064e0c98a2913f207945064193832607a40f389f2832727bc0f88a08831f1e447958dfe830b0d045078a19051e28420c1c17103aa15b20c0c5d71c2905f63ed880682eb25cc4f283e113d505b640587f707aa1ea20b5ce8b186e037c63d40b782d62a9c05b8af305222c02037cb15089627040378685163505ae1838af1154d021e0ce808682cb187413f41638962126a0b0c3051da1057e06d8e6a82af02540a1414d8b120e0c28784ad0f3a220c04a81d4815b0d745f840718076086c07980ad00e101164a0813b043e0f3a003c3f101ae1052001c045000e000c72d414b9bae08b476841499c7637d2085c493004f06fc0858027185d051e1698e6880eb01d40398406828b1834350864e82873d542b5402b8056193a0a0c22b046e)))) (q (q (ReplayFast.packedGroup 6 0x143c1bf8db70ad2044c29f801502820024310817103921b74031405380a608ca031c4090602075411e822d16c202c402fc13308a6054c204819106da065427080a705720fb4029c74f1de200c45f84029800a162c287837f0ad212c401686dd003210240a7802900a6070202dc1270165014e002858b06da143c2a0837f0ad212c400c8409005a1b74014849b0bba169c0b881c90322061c0c181d505b2010e11e822d077602c409383c28053162c1b6850f0a82053c1bf8171039236dc09f849502aa05440df803f030e060c0ea80a700de08d44a4816b034a361a00cc029005a0014287858b008600b400c8029000a162c36e80a11b3205ec6b58d9f0be61614549402d805a001200cc029000a162c287802d0032010e04080f880330014014802d008606442c5850f06fe36dc1b686dd1b32014c0598127025a016c54484cb16c205bc768801880b714fc71c85b3017a002406c810a80a700140148191005a1b74021837f0b16143c0df8add002a36dc0a08009016604b4093815301d635ac2c28d9e808704fc2c5850f06fe36dc1b6814f0a8206fc2498495091e05540a88cd7007e029c0598131024e047c0298949040a010a029c18f01b206142708d888087252410080c2807f016407d818f01b2203c40387eb10161f9c0be86851e7100b61b68f50805300141bf858b019100660ea81c8801f035c1f881e917d9002e28581ab0d790016038800b08c6001460f80310032366c0148daf08b600b46b88d5d001e05246c8402d9b5e35c409a8da71e9217cc0bf81d6805300c4020813508c620c468f80531e5d0066002813503a50016038800b003215c42c8858f000a00fc2c88c0f184606dc1c580290db61b6418987071bde304428380bb17f500a602f8ee9015a046a002c029014a1b6c1898231068636646d58d5b07ea001462f81bd0c423af46c04029981e30641b583f5181a072c01486db062601fc0214029836e017c0e380cd1bd2204c3b48e28803301c4005846300b60064031802d014a1b6c36c83130e0e00a4231802d00d20cfc6ca85830c4a38146aa406988c6003a014c4091aea116c3128c111a120d740148e9f19a500b66078c23036e160c22d8625157200b45998c1305a60afc51b82970235018e23181a100d2010402980a48033016c038800b08c6018c7a48019007f029436c8707047206dc1a18dab03f200fa052cd251035018e02d80710016018c418846300820294029c6d31b92014c7ad40a580623cbc3d18d0880c720c460e8c0f023606dc2c0805f0db60c4c1d08c0d0396317c0fb8621060e36ca02dc00b08c601c402d81d3001e018a03fcc5f01ea2e1a034cc0f182e0dcc606405b83a606e2021cc0f184630345f8850b18be01fc3108ebd1825006660e8019184500fe6d58ce9182203fa00cc45b0085002e038800b0032016c6d14019803200fc19f81ce80c7018c6b5405b9ada016c6c6403f86ee03046b4400b80e20dfc052858f01920044034837f0b1e032400881db00620e9401f813703c202ac1ce80dd1be63ba46b686db0da61b5c0db86c51b921bac042800b06aa3562052c0a51b4e0d0c60f40a5814a073c02083431b4236640ee8d6e814b0dfc0648135039e0d0c0528d6e80d3368c0f68d9a8023003c1d28011095a0dfc096812700d107866698ce704b2333209bcd6b1b2e06dc1bb813701e1077612c8d5a839f073c60741db983630646f98bf0808718942f98042814b356c0528da0839f306c0528c0c80e308dc62c8c7306fe073c636807108c608cc2c784ad0b8a0d4c387856918ee198c2c1845b0c4a2ccc32585cd0baa13f20ebca85075a2cc2038cc73039e31b40388c58839f11a40e741d386fe03220e7c36b0b8a08ca0d8c62508b608a2007c5c50b1e0d4c00741a18e1e17120abc58f06fe12b419b8569164a3982007c37f02ad002602c8009001d06763e783d10f81012602483df07d229920bcc1e3036105de1b6858b0a1e2b74169854082d30dfc2c5850f01ca01140df814e82bf0754316850482271754238849a82171fcc1ef87a8820f12446a581a10fa503961e7813b1da1036e0008c208133064c1c68a27141607944fa4087873a367203bc00118e901ce6c6833f183501c65f38c6f02d2314a035cd23067e301a031cd8b06e6355a030c36b013a3d64409405b86e63562029c3530b22118432e877f00c62cfa024c99313120f1c4c540438afe2cc479a8b3280730d0c6d44035867e364a004c403080a3be47644001807200d4004840900a60de42a6818900c200c4078879303321b8436a8ee900b63cbc06680e1008600ec2dc81d9067e1ab403580010686356c5d18d010b2a124c0248ec900ed01ae01d8baf1a12358402c807300e21cdc139406183b600e2021ccd30002333201cc05317ce00d401c804318b2373c62986e70ea60cfc635806118c61b3c63b857d03a501866e786e10e0a021c0ce85a9187a2c7413780e900e631c4061811f1705010e004803908aa2f9c204854d169606440ec81f315b230c4055812d134500e601c8c6e8013002401a80530072010c01d811300c201ac60c8d6b067e362c5c1811f025a042c329821c80d700d402984930b2a15340c4846901ea03945c1846b013201ac74386e707420cfc6bd8d95036608fa035cc13182e308c0d9830b0afa1dd2030c1130086) (q (ReplayFast.packedGroup 6 0x35cc6a686d30dae3724375883f1b4a040c22e80f701ea0e6c6c28ced01563aca00ec0010006038c004800300020dec00b8bcf179a36b46108031002a36746b98d4d06861b4c36c8da90e0e0e3c1a8801d003e36941ae8d2101ae30440698db11b0a1d5418e86c30bee011c19c80830675007e6e4800300023b9403280971a4100760188d4d0db21c1c36b86eb0da21b4c6e481b70002000c6ce8041032233b406e80ab010e3c6c019801d010a013c6d28d2103ce01b43c9872d068a3bac6c2401d9646102c1f281211385005e0018076802b0dec0644009871a000c000846d08d207646b98d9d1b5a36c40c486250b062b9a002c0db000700140048003002a0084009801d0b9a005a00ec015002600840018009000a0db42c5850f0a82173c00bc0b308da18bc64d8127011900560018009000a0dfc1b6850f014e005405e80b30b9a11a4231846d0c5e3b040e8801d012100561b6850f06fe029c2c5854101660db42c5850f08c611b42fc84eb0369000e002858b06da005400280b3002e000c00d83a5002600840048127025a023c188891f0339000e00280b3000a0dfc1b68003017a188428780a7002e055c1f680090b1636dc229846908da009c03a81b5095200740968091011e07fc2ec802f129208dc07c80290e9d007607480f30055000e002836d0a1e0dfc053801702ae0344059800506da143c1bf80a7003a005c002858b06da143c2a0849109160dfc6db80a708da06d4093846903a20024096809103fe252409884ed08a6055c001801f0606026411b80f90053035c5ca811a803b005c002858b06da143c2a0849109160dfc6db812708d20744004812d012207fc4a4811f1e8e0122001c00508da162c0a7819900de007411b806b00e6000c6ca401d88d203e200bc0050b160db400a8016803337ec0444017800a02cc093800508da11a4004837f06da162c287801715ba15040968019003a041404880a7004f175c0e8401d859e070200cc03b004e3d3c048808f1c46008405e401788da11a41bf858b0a1e04b400b80451e1e025404881430bba058a00bc37f06da162c01d849502b2086c0aa814f1c72063474680bc801300141b6858b001200562318f5a801300141b6858b0a1e00b40048015002e00640a585408033143c2c5808106fe041a00bc37f06da162c28781c902ba05c427585411e96375a00ac00506da0024016850f0b16020400c840906fe0054059813108a6049c096811f002e2b742a0850503321884768862d037e00fc20481910039005e05982450a1e162c040837f1b6e0db428c84930922122c01e8017005214fc7688145045a089416a4029848a00a45b5889b045a25240f880d88053029c063824102cd005e0c88db70216005c0ba80a70096159c276894903263d1a00bc245036a1e740538ed1101e1fac40589010fdd0056002805b005a0014287858b001202041b680150a82006420481c906fe05c400b862115ba06640c880b308a604b4014803f846e038406e812f067e336a014c00506fe0db4287801d8216029c1f68efd046d005e2c5812302bd00560048005005a143c2c58081003210241bf836d092602cc08f8127025a00540e081af197a38e41dc8611017a184c06380d902d9005600280090166049c09884910926162c287837f02e2072400a81bb03a9005629f8187040e0752004c02d00321024002837f06da162c28786dd0012005456e8541003a3b4411d822d0f3a12ec0d481bf0316005a00ec0050b160db42878019081200b436e8009002a150456e837f039205c474881a9037e39bc00bc0170cb100561bf836d0b16143c0228169079e04ec072813f003e053c0aa8151007d0026002802d0dba0064204819106da162c287802900121504768823d045a02c400a8177197a01fa00ac0050a1e162c1bf8029005a0db400485411da21e74258823d045a02c45b08235009a05843068621048a1b7400c84091b6e04cc2298a8900a6037c32285bb00f2054a004c029000a162c01686dd00321024287837f1b6e010c0a786210c1a3b440b0804d0baa08f411a822d0f3a2d8405884b1022616ec00a800900be234400e405f8812017a021c029000a0db401686dd003210240c8837f0a1e31440388063014203ec02c80a7003e100c02140a1800a0064204802d0052162c62886dd00e2018c0c8837f0a1e06fc4a0821f047a08b43ce80b10962126c2d3807f824e0a8a038c53f06fe0db42c5850f148e05cc4a0801f163e04fc0df803e80c71b7403181c10a7e09142c5850f06fe36dc1b6813f027a12540aa803f014e007c11a83030166252422980d9013203f2031c53f048a06fc16c89410bba0894116821e805300b40148019081201c465e800500c62b742c5850f06fe05c40e481c103aa08f41168b610776088c0cd4071805200140e4806315ba0b74310858b0a1e0dfc2b484b102e20db401686dd003210246db81770c8a18e418081d5047a08d411685bb016201e40a3845302a6014e2048191032a02bc029406380521884002858b0a1e0dfc2b48171039200b436e8019081236dc29f8113002a0504004807101f6060c031407180520014016801906fe162c287863900fe06b4038407f800a162c287837f1b6e00a42b481130a7e00540a086391df205c40e482d103aa2d8400ec15b003a19946f340718b16) (ReplayFast.packedGroup 6 0x2c029802700821e8c36c870718220114000803b000f166423180071eb5002e0208343003a002c1be84670075002e00e8053001600441fa845f06d6005c0e281c301ee083c7538013002a0dac1be83f5044e171401689ca8027175c22f837d06d60e3c03383670046004c00d83f50232027c784844f0722028c0c082a9041a02d425984710031005e01a80330016004422f83f5002e046404f812102563c247538f110e3a18342eb825f05aa193200bc45f10e20f943d940158042070c1678b2100c1002e1b5837d08be0fd4053800b0a2a0e3c033855d1e12113408a802480170dac22f837d07ea005c0538507006a00441c7857100ce005428b85a5006200f4310800b0d7a06dc01f403d86d6204c22e80f51c0500c60188040802b0dac22f837d07ea005c05385af002a01c401240358022009a012c3f506fa1e240254011802200940318048804b00d4493801100be117c01f81b3004a082403480d5007a0c2c1fa857d008e049443688ef0b2a38b40168930808f3a9c40385390fbd00d6493801100be0df422f803f036600f41858035004a0fd43c4836b014e031406780b90a2201242be8047024a012e04e839100f5011e1be836b07ea029c3c4804701160c5429680b6808f04e41094011924e0094104837d06d60044023805d018a033c025804d00da039c032866704e20be402c405d8022249c02e806300d9017649380250412004402e806388be02ca02ec04b009a01941858e9304e2020a023c011124e00941048f090222011c031805d00d9018e2c5817880bb012c026806506163a4c1388117118d011e0088927004a082422f83f506d60314025804d00da039c032827101aa01640928787143d00961b5837d004a059417e8f088023249c1be836b0a9a076402380cf00ba0044012822b021a3c2202ec37d06d60fd402380a7124e117c3c48d611b0e15f40cf81cd00ba2a6c54c81390b2a204c54f802d024a1a1c3478ad680bb14b418a4011841215340ec801100ea35d413880d5039a01740378a068023069c104837d06d60fd42a681d9008e029c008827101aa01640928ea70a62280a02cc3f508be0df43c4805915562aa434b868f155a04e4557405986d60df422f83f5014e14b47ad4011834e0df41b583f5014e153403181cd06160164008852d152d01661be836b07ea029c22f878900b204e404985311e7609f202cc3f506d6068a023c92708be0dac1fa805900ee011c0d3807d0102018c2be81cd061601e444f8863111e38b40948813114e0b0c14a88868103069c1388e9310d223340408083824a231a040c6970d1e234c71688da80fb085c38e8f0880f30734185888b1c6a223a023cd610afa073444f8595005a011c2f988a280ef016403a8d871aea03540e6805d0fc601be07a806e80e30454784405d806e073405f402d8ae63cd422e400780a60dac00e836d004e0e2c1c48351069a001c016802b023204ac090801f0082113c3d186db0626017422d80450ede010c2bb8eef0c42103c3618b2b081501761b68027003e014c02087a30db21c1c36b87430db60c4c1a68351005a00ac1c480070232113c1d781b7025602a41b5801d071601dc76283eb036201ac2f8804510621b0c5c28042805b001c1b5801d06da0e2c1c48351005900ce0db801e805b014c6f9804f08aa04640908dcb00fa28dc06b806a800f01c4029836b003a0db4013838b0712007c02081b7000e16042bb85830076010c022802d00563c6c19f804f000a00a2016c35306a20d343aa876f0cba21ec108811d021e259c12340078f461b6438386db062606dc00e807903620114003802b08aa273c0f58b2307a62cac59440078f461b5c37581b7086a001c01680ed00b9001e01881f500d6001c01980d7009e03cc1f2897e80ff0d0c01d407780ee0dac00e839d009e0db403ec027003e01042c085770076010c002833f005101de1b5801d073a013c029836d004e0e2c1c4835100f201f4101802d024201dc06b806b023203ba03ec079081a048403b407987ae077a03bc3d7146d0006000819680eb0004647407380022e02038c00116fd01be0008c8280db0004653406b80023222034c001190901960008c8c80c70004643405f8002324a02dc0011929014e0008c28809f000463f404d80023282025c001196d01260008c96808f00046524045800232d2021c001196501060008bea807f0004648403d8002326201dc001195d00e60008b7c806b00045bc402f80020c8c654402d8002328a015c001195900a60008ca8804f0004658401f8002327200ec0011955005e05380b9089a00561ff8615014d00462be830b15a9003e2848575121d00260cf803106ea0fbc3a38df5001a3732002c0690021000e0db858300f9000600180011ae6005c0028031001206246af819f029203c46c983771b4a118c5c180388013000c00080090c42005c00a8dad184236746b987a30db21c1c00e8ced003e36941ae800f1a41007e0208003000209646af401d8f461b6438386d70da206dc018800300020374043821508320d141a480f103ce1af200ac0030002308401a80170002000c0048c21006236b431080150ae2002c6af40098012007400b81350ae2000c000801f1b3a35cc61087a306861b6c6d483130b3236c43128c5f1abd007e001800106d61e846908c210062))) (q (ReplayFast.packedGroup 3 0xdc234801f007201cc1b581b70032010c2848577001a00ec02087a31c862d9c35e86db039a188418987a105c601ac23e847b0de2015430381fd0135003600f80430aee14240db803700a211a401c807306d601043d186bd0db61b4c31083130d8a1e846ea806b0b860fcc10c86f100aa00bc0808607001a0c9c192837b019616842338733008a015c13a401988d20dac2e28006802f06dc0844015803a0e740274013803a002600580410086014c00f800900b5004619f8040801700ac001c0410006118c19f8029170601fa001c01f0006001e000803a8007014c013800b00220d74027839d0006001c022401180d6) (q (ReplayFast.packedGroup 2 0x4c0008003005200ec2348b828007007c02980010076009c0038003002e010440d86db0ea6002c19f802906f600142338043008a06240074007803a000c0208009067e00a4002807e8007000c003801d005611541f7804f000e00547768052800f11a40068027000e2e0c0088028801b013c001802b00a6) (ReplayFast.packedGroup 0 0x20833f000200ec0148003029a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22981 : (runProg 6 (evenMask 217) (s22981,get4 s22981 0) p22981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h72 h80 h85 h88 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22981 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4168,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5089,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2317 101),(R Z6775 u68 68),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3103 u108 108)⟩,⟨⟨Z475,Z4364,Z475,Z475⟩,⟨Z1496,Z5360,Z1496,Z1496⟩,⟨(R Z2562 u34 34),(R Z7047 u71 71),(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3273⟩,⟨⟨Z740,Z4594,Z740,Z740⟩,⟨(R u91 Z1596 91),Z5661,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2696 u100 100),(R (R (R Z7322 u34 34) u85 85) u98 98),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3515⟩,⟨⟨Z1011,Z4918,Z1011,Z1011⟩,⟨(R u101 Z1995 101),(R (R (R Z6131 u34 34) u71 71) u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2872,(R (R Z7693 u34 34) u98 98),Z2872,Z2872⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4202,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1355,Z5135,Z1355,Z1355⟩,⟨Z2368,(R (R (R Z6846 u34 34) u68 68) u98 98),Z2368,Z2368⟩,Z3158⟩,⟨⟨(R u91 Z544 91),Z4408,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1513,Z5430,Z1513,Z1513⟩,⟨Z2594,(R (R Z7116 u71 71) u88 88),Z2594,Z2594⟩,Z3293⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4640,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1659,Z5793,Z1659,Z1659⟩,⟨Z2768,(R (R Z7360 u34 34) u98 98),Z2768,Z2768⟩,Z3574⟩,⟨⟨Z1099,Z4967,Z1099,Z1099⟩,⟨Z2162,(R (R (R Z6410 u34 34) u85 85) u98 98),Z2162,Z2162⟩,⟨(R u57 Z2929 57),(R (R Z7759 u34 34) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4252,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1390 91),Z5184,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2414,(R Z6928 u70 70),Z2414,Z2414⟩,Z3200⟩,⟨⟨Z644,Z4462,Z644,Z644⟩,⟨Z1537,Z5505,Z1537,Z1537⟩,⟨Z2648,Z7182,Z2648,Z2648⟩,Z3315⟩,⟨⟨Z892,Z4674,Z892,Z892⟩,⟨(R u36 Z1828 36),Z5865,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2800,(R (R Z7528 u34 34) u98 98),Z2800,Z2800⟩,Z3661⟩,⟨⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z5022,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨Z2222,(R (R Z6553 u34 34) u98 98),Z2222,Z2222⟩,(R u57 Z2950 57),Z4090⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4312,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z1424 91),Z5255,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u104 Z2469 104),(R (R Z6980 u70 70) u88 88),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3247⟩,⟨⟨Z691,Z4520,Z691,Z691⟩,⟨(R u27 Z1554 27),Z5572,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u36 Z2664 36),Z7245,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3384⟩,⟨⟨Z933,Z4714,Z933,Z933⟩,⟨(R u101 Z1899 101),(R Z6022 u68 68),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2839,(R (R (R Z7633 u34 34) u88 88) u98 98),Z2839,Z2839⟩,Z3784⟩,⟨⟨Z1203,Z5060,Z1203,Z1203⟩,⟨(R u44 Z2239 44),Z6702,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z2998,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4176,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1324,Z5104,Z1324,Z1324⟩,⟨Z2329,(R (R (R Z6796 u34 34) u68 68) u98 98),Z2329,Z2329⟩,(R u57 Z3118 57)⟩,⟨⟨Z501,Z4372,Z501,Z501⟩,⟨Z1501,Z5404,Z1501,Z1501⟩,⟨(R Z2567 u34 34),(R (R (R Z7058 u34 34) u71 71) u98 98),(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3277⟩,⟨⟨(R u80 Z751 80),Z4604,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1615,Z5688,Z1615,Z1615⟩,⟨(R u37 Z2703 37),(R (R (R Z7333 u34 34) u88 88) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3545⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z4928,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u104 (R u72 Z2052 72) 104),Z6171,(R u104 (R u72 Z2052 72) 104),(R u104 (R u72 Z2052 72) 104)⟩,⟨Z2886,Z7719,Z2886,Z2886⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4212,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z1377 27),Z5144,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2376,(R (R (R (R Z6891 u34 34) u70 70) u71 71) u98 98),Z2376,Z2376⟩,Z3174⟩,⟨⟨Z565,Z4416,Z565,Z565⟩,⟨Z1517,Z5443,Z1517,Z1517⟩,⟨Z2621,(R (R (R Z7128 u34 34) u71 71) u98 98),Z2621,Z2621⟩,Z3297⟩,⟨⟨(R u80 Z819 80),Z4652,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5819,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2779 u38 38),Z7393,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3579⟩,⟨⟨Z1104,Z4984,Z1104,Z1104⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6442 u85 85),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2934 121),(R (R Z7764 u34 34) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4050⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4268,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1394,Z5190,Z1394,Z1394⟩,⟨Z2425,(R Z6948 u70 70),Z2425,Z2425⟩,Z3204⟩,⟨⟨Z669,Z4472,Z669,Z669⟩,⟨Z1541,Z5514,Z1541,Z1541⟩,⟨Z2652,(R (R Z7205 u34 34) u98 98),Z2652,Z2652⟩,Z3339⟩,⟨⟨Z901,Z4682,Z901,Z901⟩,⟨(R u37 Z1885 37),Z5871,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2804,(R (R Z7572 u85 85) u88 88),Z2804,Z2804⟩,Z3727⟩,⟨⟨Z1148,Z5029,Z1148,Z1148⟩,⟨(R u44 Z2227 44),(R (R Z6558 u34 34) u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z2955 57),Z4100⟩⟩,⟨⟨⟨(R Z324 u8 8),Z4322,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1428 91),Z5293,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u104 (R u80 Z2476 80) 104),(R Z6989 u70 70),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,Z3260⟩,⟨⟨(R u80 Z698 80),Z4530,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u27 Z1565 27),Z5587,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2674,(R (R Z7253 u34 34) u98 98),Z2674,Z2674⟩,Z3390⟩,⟨⟨(R u27 Z945 27),Z4724,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1904 101),(R (R Z6055 u70 70) u88 88),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2853,(R (R (R Z7643 u34 34) u88 88) u98 98),Z2853,Z2853⟩,Z3810⟩,⟨⟨Z1210,Z5067,Z1210,Z1210⟩,⟨(R u44 (R u36 Z2243 36) 44),(R (R Z6732 u68 68) u71 71),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,(R u121 (R u91 Z3029 91) 121),Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4184,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1331,Z5116,Z1331,Z1331⟩,⟨Z2348,(R (R Z6823 u68 68) u88 88),Z2348,Z2348⟩,(R u121 Z3137 121)⟩,⟨⟨Z508,Z4380,Z508,Z508⟩,⟨Z1505,Z5409,Z1505,Z1505⟩,⟨Z2578,(R (R (R Z7095 u71 71) u85 85) u88 88),Z2578,Z2578⟩,Z3281⟩,⟨⟨(R u80 Z760 80),Z4616,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1629 u16 16),Z5705,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u101 Z2732 101),(R Z7341 u88 88),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3551⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z4932,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u121 Z2093 121),(R (R Z6254 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u104 Z2893 104),(R (R Z7738 u34 34) u98 98),(R u104 Z2893 104),(R u104 Z2893 104)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4230,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z1381 91),Z5166,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2380,(R (R (R Z6907 u34 34) u70 70) u98 98),Z2380,Z2380⟩,Z3183⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4428,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1528,Z5460,Z1528,Z1528⟩,⟨Z2632,(R (R (R Z7134 u34 34) u71 71) u98 98),Z2632,Z2632⟩,Z3302⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4662,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u36 Z1771 36),Z5847,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2788,(R (R (R Z7502 u34 34) u88 88) u98 98),Z2788,Z2788⟩,Z3595⟩,⟨⟨Z1108,Z4993,Z1108,Z1108⟩,⟨Z2181,(R Z6469 u88 88),Z2181,Z2181⟩,⟨(R u121 Z2940 121),(R (R Z7768 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4060⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4288,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z1398 27),Z5235,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2432,(R (R Z6960 u70 70) u85 85),Z2432,Z2432⟩,Z3208⟩,⟨⟨Z677,Z4490,Z677,Z677⟩,⟨Z1545,Z5526,Z1545,Z1545⟩,⟨Z2656,(R Z7227 u88 88),Z2656,Z2656⟩,Z3353⟩,⟨⟨Z922,Z4690,Z922,Z922⟩,⟨(R u101 Z1891 101),(R Z5968 u68 68),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2813,(R Z7585 u85 85),Z2813,Z2813⟩,Z3754⟩,⟨⟨Z1160,Z5039,Z1160,Z1160⟩,⟨(R u44 (R u36 Z2231 36) 44),Z6590,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,(R u121 Z2975 121),Z4112⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4342,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1455,Z5304,Z1455,Z1455⟩,⟨(R u121 Z2516 121),(R (R (R Z6997 u34 34) u70 70) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3265⟩,⟨⟨Z707,Z4540,Z707,Z707⟩,⟨(R u27 Z1572 27),Z5596,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2680,Z7282,Z2680,Z2680⟩,Z3446⟩,⟨⟨(R u91 Z977 91),Z4732,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1970 37),(R Z6086 u70 70),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2859,(R (R (R Z7649 u34 34) u88 88) u98 98),Z2859,Z2859⟩,Z3817⟩,⟨⟨Z1219,Z5075,Z1219,Z1219⟩,⟨(R u37 Z2285 37),(R (R (R Z6754 u34 34) u68 68) u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3052,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4192,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1347,Z5125,Z1347,Z1347⟩,⟨(R Z2354 u38 38),(R (R (R Z6842 u34 34) u68 68) u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u121 Z3144 121)⟩,⟨⟨Z512,Z4396,Z512,Z512⟩,⟨Z1509,Z5424,Z1509,Z1509⟩,⟨(R Z2590 u98 98),(R (R Z7106 u71 71) u85 85),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3286⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4628,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u80 Z1635 80),Z5750,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2753,(R (R Z7353 u34 34) u98 98),Z2753,Z2753⟩,Z3568⟩,⟨⟨Z1095,Z4940,Z1095,Z1095⟩,⟨Z2112,(R (R Z6362 u34 34) u98 98),Z2112,Z2112⟩,⟨(R u104 Z2902 104),(R (R Z7755 u34 34) u98 98),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4244,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1385 91),Z5175,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2403,(R (R Z6920 u70 70) u88 88),Z2403,Z2403⟩,Z3193⟩,⟨⟨Z630,Z4448,Z630,Z630⟩,⟨Z1532,Z5490,Z1532,Z1532⟩,⟨Z2642,(R Z7175 u85 85),Z2642,Z2642⟩,Z3308⟩,⟨⟨(R u1 Z842 1),Z4667,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R Z1813 u100 100),Z5853,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2794,Z7519,Z2794,Z2794⟩,Z3615⟩,⟨⟨Z1112,Z4997,Z1112,Z1112⟩,⟨(R Z2217 u108 108),(R (R Z6496 u34 34) u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2944 121),Z4072⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4296,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1404 27),Z5245,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2441 44),(R (R (R (R Z6972 u34 34) u70 70) u88 88) u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3233⟩,⟨⟨Z681,Z4504,Z681,Z681⟩,⟨Z1549,Z5552,Z1549,Z1549⟩,⟨Z2660,(R (R Z7238 u34 34) u98 98),Z2660,Z2660⟩,Z3376⟩,⟨⟨Z929,Z4704,Z929,Z929⟩,⟨(R u101 Z1895 101),(R (R (R Z5992 u34 34) u68 68) u98 98),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2830,(R (R (R Z7592 u34 34) u85 85) u98 98),Z2830,Z2830⟩,Z3775⟩,⟨⟨(R (R (R Z1197 u71 71) u85 85) u88 88),Z5045,(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨(R u44 Z2235 44),Z6682,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z2979 121),Z4122⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4352,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1476,Z5337,Z1476,Z1476⟩,⟨Z2541,(R Z7023 u70 70),Z2541,Z2541⟩,Z3269⟩,⟨⟨Z716,Z4548,Z716,Z716⟩,⟨(R u91 Z1586 91),Z5635,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2688,(R (R Z7310 u34 34) u98 98),Z2688,Z2688⟩,Z3460⟩,⟨⟨Z1001,Z4914,Z1001,Z1001⟩,⟨(R u37 Z1974 37),(R (R Z6118 u71 71) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2864,(R Z7674 u88 88),Z2864,Z2864⟩,Z3829⟩,⟨⟨(R Z1227 u8 8),Z5084,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2310 101),(R Z6768 u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3099 u108 108),Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4170,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5090,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2320 101),(R Z6776 u68 68),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3105⟩,⟨⟨Z478,Z4366,Z478,Z478⟩,⟨(R Z1498 u85 85),Z5398,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2563,(R Z7052 u71 71),Z2563,Z2563⟩,Z3274⟩,⟨⟨(R Z745 u16 16),Z4596,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u91 Z1597 91),Z5674,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2697 u100 100),(R Z7326 u85 85),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3517⟩,⟨⟨Z1013,Z4921,Z1013,Z1013⟩,⟨(R u101 Z1996 101),(R Z6154 u71 71),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2874,(R (R Z7694 u34 34) u98 98),Z2874,Z2874⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4204,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1356,Z5136,Z1356,Z1356⟩,⟨Z2369,(R (R (R Z6847 u34 34) u68 68) u98 98),Z2369,Z2369⟩,Z3160⟩,⟨⟨(R u91 Z548 91),Z4410,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1514,Z5431,Z1514,Z1514⟩,⟨Z2600,(R (R (R Z7118 u34 34) u71 71) u98 98),Z2600,Z2600⟩,Z3294⟩,⟨⟨(R u80 Z816 80),Z4644,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5798,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2771,Z7369,Z2771,Z2771⟩,Z3575⟩,⟨⟨Z1101,Z4970,Z1101,Z1101⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R (R Z6412 u34 34) u85 85) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2931 121),(R (R Z7760 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3890⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4256,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1391 91),Z5185,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2416,(R Z6929 u70 70),Z2416,Z2416⟩,Z3201⟩,⟨⟨Z665,Z4464,Z665,Z665⟩,⟨Z1538,Z5506,Z1538,Z1538⟩,⟨Z2649,Z7184,Z2649,Z2649⟩,Z3316⟩,⟨⟨Z894,Z4676,Z894,Z894⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5866,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2801,(R (R Z7529 u34 34) u98 98),Z2801,Z2801⟩,Z3663⟩,⟨⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z5025,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u44 Z2224 44),(R (R Z6554 u34 34) u98 98),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 Z2951 57),Z4094⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4314,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z1425 91),Z5278,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u104 (R u80 Z2470 80) 104),(R (R (R Z6982 u34 34) u70 70) u98 98),(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,Z3251⟩,⟨⟨(R Z692 u16 16),Z4524,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u27 Z1558 27),Z5578,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2665,(R (R Z7248 u34 34) u98 98),Z2665,Z2665⟩,Z3385⟩,⟨⟨Z934,Z4716,Z934,Z934⟩,⟨(R u101 Z1901 101),(R Z6026 u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2840,(R Z7637 u88 88),Z2840,Z2840⟩,Z3786⟩,⟨⟨Z1205,Z5061,Z1205,Z1205⟩,⟨(R u44 (R u36 Z2240 36) 44),Z6704,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,(R u57 (R u27 Z3003 27) 57),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4178,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1328,Z5108,Z1328,Z1328⟩,⟨Z2341,(R Z6800 u68 68),Z2341,Z2341⟩,(R u57 Z3123 57)⟩,⟨⟨Z504,Z4374,Z504,Z504⟩,⟨Z1502,Z5405,Z1502,Z1502⟩,⟨Z2568,(R Z7062 u71 71),Z2568,Z2568⟩,Z3278⟩,⟨⟨(R u80 Z753 80),Z4608,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1621,Z5690,Z1621,Z1621⟩,⟨(R u37 Z2710 37),(R Z7337 u88 88),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3546⟩,⟨⟨(R Z1037 u88 88),Z4929,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 (R u72 Z2053 72) 104),(R (R Z6194 u34 34) u98 98),(R u104 (R u72 Z2053 72) 104),(R u104 (R u72 Z2053 72) 104)⟩,⟨(R u104 Z2888 104),(R (R Z7735 u34 34) u98 98),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4220,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1378 91),Z5146,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2377,(R Z6901 u70 70),Z2377,Z2377⟩,Z3178⟩,⟨⟨(R u44 Z580 44),Z4418,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1518,Z5447,Z1518,Z1518⟩,⟨Z2623,(R (R (R Z7131 u34 34) u71 71) u98 98),Z2623,Z2623⟩,Z3298⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4656,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5820,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2781,(R (R Z7489 u85 85) u88 88),Z2781,Z2781⟩,Z3589⟩,⟨⟨Z1105,Z4985,Z1105,Z1105⟩,⟨(R Z2168 u98 98),(R Z6452 u88 88),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2935 121),(R (R Z7765 u34 34) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4052⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4272,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u27 Z1395 27),Z5201,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2427,(R (R (R Z6949 u34 34) u70 70) u98 98),Z2427,Z2427⟩,Z3205⟩,⟨⟨Z670,Z4480,Z670,Z670⟩,⟨Z1542,Z5516,Z1542,Z1542⟩,⟨(R u36 Z2653 36),(R Z7216 u85 85),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3341⟩,⟨⟨Z903,Z4684,Z903,Z903⟩,⟨(R (R u37 Z1888 37) u38 38),Z5872,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2805,(R (R Z7573 u85 85) u88 88),Z2805,Z2805⟩,Z3746⟩,⟨⟨Z1151,Z5033,Z1151,Z1151⟩,⟨(R u44 (R u36 Z2228 36) 44),(R (R Z6560 u34 34) u98 98),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,(R u57 Z2956 57),Z4104⟩⟩,⟨⟨⟨Z326,Z4324,Z326,Z326⟩,⟨(R u91 Z1429 91),Z5295,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u80 Z2477 80),(R (R (R Z6992 u34 34) u70 70) u98 98),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3262⟩,⟨⟨(R u80 Z700 80),Z4532,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u27 Z1566 27),Z5589,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2675,(R (R Z7254 u34 34) u98 98),Z2675,Z2675⟩,Z3415⟩,⟨⟨(R u27 Z954 27),Z4726,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u104 (R u101 Z1933 101) 104),(R (R Z6056 u70 70) u88 88),(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨Z2855,(R (R (R Z7646 u34 34) u88 88) u98 98),Z2855,Z2855⟩,Z3811⟩,⟨⟨Z1212,Z5070,Z1212,Z1212⟩,⟨(R u44 Z2246 44),(R (R (R (R Z6738 u34 34) u68 68) u71 71) u98 98),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u121 (R u91 Z3038 91) 121),Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4186,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1332,Z5119,Z1332,Z1332⟩,⟨(R Z2350 u38 38),(R (R (R Z6829 u34 34) u68 68) u98 98),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3138 121)⟩,⟨⟨Z509,Z4388,Z509,Z509⟩,⟨Z1506,Z5412,Z1506,Z1506⟩,⟨Z2580,(R (R Z7096 u71 71) u85 85),Z2580,Z2580⟩,Z3282⟩,⟨⟨(R Z776 u71 71),Z4620,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R Z1630 u16 16),Z5747,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u101 Z2734 101),(R (R Z7343 u34 34) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3563⟩,⟨⟨Z1063,Z4934,Z1063,Z1063⟩,⟨(R u121 Z2096 121),(R (R Z6256 u34 34) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2896,(R (R Z7739 u34 34) u98 98),Z2896,Z2896⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4238,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z1382 91),Z5172,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2381,(R Z6911 u70 70),Z2381,Z2381⟩,Z3184⟩,⟨⟨Z618,Z4436,Z618,Z618⟩,⟨Z1529,Z5461,Z1529,Z1529⟩,⟨Z2636,(R (R (R Z7135 u34 34) u71 71) u98 98),Z2636,Z2636⟩,Z3303⟩,⟨⟨(R u80 Z826 80),Z4664,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u36 Z1773 36),Z5848,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2790,(R Z7506 u88 88),Z2790,Z2790⟩,Z3596⟩,⟨⟨Z1109,Z4994,Z1109,Z1109⟩,⟨Z2185,(R Z6471 u88 88),Z2185,Z2185⟩,(R u121 Z2941 121),Z4062⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4290,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1399 27),Z5240,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2435,(R (R (R (R Z6961 u34 34) u70 70) u85 85) u98 98),Z2435,Z2435⟩,Z3210⟩,⟨⟨Z678,Z4498,Z678,Z678⟩,⟨Z1546,Z5529,Z1546,Z1546⟩,⟨(R u36 Z2657 36),(R (R (R Z7228 u34 34) u88 88) u98 98),(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3372⟩,⟨⟨Z925,Z4692,Z925,Z925⟩,⟨(R u101 Z1892 101),(R (R (R Z5989 u34 34) u68 68) u98 98),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2815,(R Z7586 u85 85),Z2815,Z2815⟩,Z3756⟩,⟨⟨Z1164,Z5040,Z1164,Z1164⟩,⟨(R u44 (R u36 Z2232 36) 44),Z6658,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,(R u121 Z2976 121),Z4114⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4344,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1468,Z5305,Z1468,Z1468⟩,⟨(R u121 Z2519 121),(R (R (R Z6998 u34 34) u70 70) u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3266⟩,⟨⟨(R u80 Z709 80),Z4542,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u91 Z1580 91),Z5606,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2682,(R Z7307 u85 85),Z2682,Z2682⟩,Z3451⟩,⟨⟨(R u91 Z980 91),Z4904,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1971 37),(R Z6090 u70 70),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2860,(R (R (R Z7650 u34 34) u88 88) u98 98),Z2860,Z2860⟩,Z3818⟩,⟨⟨Z1223,Z5077,Z1223,Z1223⟩,⟨(R u37 Z2291 37),(R Z6758 u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u44 Z3069 44),Z4154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4194,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1350,Z5127,Z1350,Z1350⟩,⟨(R Z2355 u38 38),(R (R (R Z6843 u34 34) u68 68) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u27 Z518 27),Z4398,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1510,Z5427,Z1510,Z1510⟩,⟨(R Z2591 u98 98),(R (R Z7107 u71 71) u88 88),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3288⟩,⟨⟨(R u80 Z810 80),Z4632,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u80 Z1644 80),Z5751,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2758,(R (R Z7356 u34 34) u98 98),Z2758,Z2758⟩,Z3569⟩,⟨⟨Z1096,Z4945,Z1096,Z1096⟩,⟨Z2117,(R (R Z6363 u34 34) u98 98),Z2117,Z2117⟩,⟨(R Z2907 u88 88),(R (R Z7756 u34 34) u98 98),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4246,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1387 91),Z5176,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2406,(R Z6921 u70 70),Z2406,Z2406⟩,Z3194⟩,⟨⟨Z634,Z4452,Z634,Z634⟩,⟨Z1533,Z5491,Z1533,Z1533⟩,⟨Z2644,(R Z7176 u88 88),Z2644,Z2644⟩,Z3309⟩,⟨⟨(R u65 Z859 65),Z4668,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1814 u100 100),Z5854,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2795,(R (R Z7522 u34 34) u98 98),Z2795,Z2795⟩,Z3616⟩,⟨⟨Z1114,Z4999,Z1114,Z1114⟩,⟨(R Z2219 u108 108),Z6518,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2945 121),Z4076⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4300,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1421 91),Z5249,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2447 44),(R (R Z6976 u70 70) u88 88),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3234⟩,⟨⟨Z688,Z4506,Z688,Z688⟩,⟨Z1550,Z5567,Z1550,Z1550⟩,⟨(R u36 Z2661 36),Z7239,(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3378⟩,⟨⟨Z930,Z4708,Z930,Z930⟩,⟨(R u101 Z1896 101),(R Z6014 u68 68),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2831,(R (R (R Z7593 u34 34) u85 85) u98 98),Z2831,Z2831⟩,Z3776⟩,⟨⟨(R (R (R Z1198 u71 71) u85 85) u88 88),Z5048,(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨(R u44 Z2236 44),Z6690,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z2980 121),Z4126⟩⟩,⟨⟨⟨Z459,Z4354,Z459,Z459⟩,⟨Z1483,Z5347,Z1483,Z1483⟩,⟨Z2542,(R Z7026 u70 70),Z2542,Z2542⟩,Z3270⟩,⟨⟨(R Z722 u70 70),Z4550,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u91 Z1590 91),Z5636,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2691,Z7317,Z2691,Z2691⟩,Z3463⟩,⟨⟨Z1002,Z4915,Z1002,Z1002⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z6122 u71 71) u88 88),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2866,(R (R Z7688 u34 34) u98 98),Z2866,Z2866⟩,Z3830⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z5085,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2311 101),(R (R (R Z6769 u34 34) u68 68) u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3100,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4172,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5091,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2322 101),(R Z6777 u68 68),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z481,Z4368,Z481,Z481⟩,⟨(R Z1499 u85 85),Z5399,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2564 u34 34),(R (R Z7055 u71 71) u85 85),(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3275⟩,⟨⟨(R Z747 u16 16),Z4598,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1598 91),Z5675,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2699 u100 100),(R Z7328 u85 85),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3519⟩,⟨⟨Z1019,Z4924,Z1019,Z1019⟩,⟨(R u101 Z1998 101),(R Z6158 u71 71),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2877,(R (R Z7695 u34 34) u98 98),Z2877,Z2877⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4206,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1357,Z5137,Z1357,Z1357⟩,⟨Z2371,(R Z6870 u68 68),Z2371,Z2371⟩,Z3172⟩,⟨⟨(R u91 Z554 91),Z4412,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1515,Z5432,Z1515,Z1515⟩,⟨Z2616,(R Z7124 u71 71),Z2616,Z2616⟩,Z3295⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4648,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5799,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2776 u38 38),Z7384,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3577⟩,⟨⟨Z1102,Z4979,Z1102,Z1102⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6434 u85 85),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2932 121),(R (R Z7761 u34 34) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3892⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4260,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1392 91),Z5187,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2418,(R Z6931 u70 70),Z2418,Z2418⟩,Z3202⟩,⟨⟨Z666,Z4468,Z666,Z666⟩,⟨Z1539,Z5507,Z1539,Z1539⟩,⟨(R u36 Z2650 36),Z7185,(R u36 Z2650 36),(R u36 Z2650 36)⟩,Z3326⟩,⟨⟨Z896,Z4678,Z896,Z896⟩,⟨(R u37 Z1879 37),Z5869,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2802,(R (R Z7567 u85 85) u88 88),Z2802,Z2802⟩,Z3666⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z5026,(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u44 (R u36 Z2225 36) 44),(R (R Z6555 u34 34) u98 98),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,(R u57 Z2952 57),Z4096⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4316,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1426 91),Z5282,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u80 Z2471 80),(R Z6986 u70 70),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3258⟩,⟨⟨(R Z694 u16 16),Z4526,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u27 Z1560 27),Z5579,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u36 Z2666 36),(R (R Z7251 u34 34) u98 98),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3386⟩,⟨⟨Z935,Z4720,Z935,Z935⟩,⟨(R u101 Z1902 101),(R (R Z6030 u70 70) u71 71),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2841,(R Z7638 u88 88),Z2841,Z2841⟩,Z3789⟩,⟨⟨Z1206,Z5064,Z1206,Z1206⟩,⟨(R u44 (R u36 Z2241 36) 44),Z6710,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,(R u57 (R u27 Z3012 27) 57),Z4136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4180,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1329,Z5111,Z1329,Z1329⟩,⟨Z2342,(R (R (R (R Z6808 u34 34) u68 68) u85 85) u98 98),Z2342,Z2342⟩,(R u121 Z3132 121)⟩,⟨⟨Z506,Z4376,Z506,Z506⟩,⟨Z1503,Z5406,Z1503,Z1503⟩,⟨Z2571,(R Z7066 u71 71),Z2571,Z2571⟩,Z3279⟩,⟨⟨(R u80 Z754 80),Z4612,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R Z1627 u16 16),Z5695,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u37 Z2716 37),(R Z7338 u88 88),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3548⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4930,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u104 (R u72 Z2057 72) 104),(R (R Z6196 u34 34) u98 98),(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨Z2890,(R (R Z7736 u34 34) u98 98),Z2890,Z2890⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4226,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z1379 91),Z5158,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2378,(R (R Z6905 u70 70) u88 88),Z2378,Z2378⟩,Z3180⟩,⟨⟨(R u80 Z592 80),Z4420,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1519,Z5450,Z1519,Z1519⟩,⟨Z2626,(R (R (R Z7132 u34 34) u71 71) u98 98),Z2626,Z2626⟩,Z3299⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4659,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5841,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2783,(R (R (R Z7491 u34 34) u85 85) u98 98),Z2783,Z2783⟩,Z3591⟩,⟨⟨Z1106,Z4986,Z1106,Z1106⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R (R Z6454 u34 34) u88 88) u98 98),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2938 121),(R (R Z7766 u34 34) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4054⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4280,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u27 Z1396 27),Z5205,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2429,(R Z6956 u70 70),Z2429,Z2429⟩,Z3206⟩,⟨⟨Z671,Z4486,Z671,Z671⟩,⟨Z1543,Z5523,Z1543,Z1543⟩,⟨Z2654,(R (R (R Z7217 u34 34) u85 85) u98 98),Z2654,Z2654⟩,Z3351⟩,⟨⟨Z920,Z4686,Z920,Z920⟩,⟨(R u101 Z1889 101),(R (R Z5958 u68 68) u71 71),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2806,(R (R Z7575 u85 85) u88 88),Z2806,Z2806⟩,Z3747⟩,⟨⟨Z1152,Z5036,Z1152,Z1152⟩,⟨(R u44 Z2229 44),(R (R Z6562 u34 34) u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2973 121),Z4108⟩⟩,⟨⟨⟨Z406,Z4326,Z406,Z406⟩,⟨(R u91 Z1430 91),Z5296,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u104 (R u80 Z2481 80) 104),(R (R (R Z6995 u34 34) u70 70) u98 98),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,Z3263⟩,⟨⟨(R u80 Z701 80),Z4536,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u27 Z1570 27),Z5591,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2677,(R (R Z7255 u34 34) u98 98),Z2677,Z2677⟩,Z3441⟩,⟨⟨(R u91 Z967 91),Z4728,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 (R u101 Z1934 101) 104),(R (R (R Z6062 u34 34) u70 70) u98 98),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2856,(R (R (R Z7647 u34 34) u88 88) u98 98),Z2856,Z2856⟩,Z3814⟩,⟨⟨Z1214,Z5071,Z1214,Z1214⟩,⟨Z2276,(R Z6748 u68 68),Z2276,Z2276⟩,(R u121 (R u91 Z3040 91) 121),Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4188,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1344,Z5120,Z1344,Z1344⟩,⟨(R Z2351 u38 38),(R Z6833 u68 68),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z3142 121)⟩,⟨⟨Z510,Z4392,Z510,Z510⟩,⟨Z1507,Z5414,Z1507,Z1507⟩,⟨Z2585,(R (R (R (R Z7097 u34 34) u71 71) u85 85) u98 98),Z2585,Z2585⟩,Z3283⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4624,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1631 u16 16),Z5748,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u101 Z2738 101),Z7347,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3564⟩,⟨⟨Z1065,Z4935,Z1065,Z1065⟩,⟨(R u121 Z2102 121),Z6278,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u104 Z2897 104),(R (R Z7740 u34 34) u98 98),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4240,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1383 91),Z5173,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2382,(R Z6913 u70 70),Z2382,Z2382⟩,Z3186⟩,⟨⟨Z621,Z4444,Z621,Z621⟩,⟨Z1530,Z5462,Z1530,Z1530⟩,⟨Z2639,(R (R (R Z7136 u34 34) u71 71) u98 98),Z2639,Z2639⟩,Z3306⟩,⟨⟨Z830,Z4665,Z830,Z830⟩,⟨(R u36 Z1775 36),Z5850,(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨Z2792,(R Z7509 u88 88),Z2792,Z2792⟩,Z3613⟩,⟨⟨Z1110,Z4995,Z1110,Z1110⟩,⟨Z2207,(R Z6486 u88 88),Z2207,Z2207⟩,(R u121 Z2942 121),Z4064⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4292,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1400 27),Z5241,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2436 44),(R (R Z6968 u70 70) u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3211⟩,⟨⟨Z679,Z4500,Z679,Z679⟩,⟨Z1547,Z5538,Z1547,Z1547⟩,⟨Z2658,(R Z7232 u88 88),Z2658,Z2658⟩,Z3373⟩,⟨⟨Z927,Z4696,Z927,Z927⟩,⟨(R u101 Z1893 101),(R (R (R Z5990 u34 34) u68 68) u98 98),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2824,(R (R (R Z7588 u34 34) u85 85) u98 98),Z2824,Z2824⟩,Z3757⟩,⟨⟨(R (R (R Z1195 u71 71) u85 85) u88 88),Z5042,(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨(R u44 Z2233 44),Z6666,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2977 121),Z4116⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4346,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1469,Z5327,Z1469,Z1469⟩,⟨(R u121 Z2529 121),(R (R (R Z6999 u34 34) u70 70) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3267⟩,⟨⟨(R u80 Z710 80),Z4544,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u91 Z1584 91),Z5618,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2684,(R Z7308 u88 88),Z2684,Z2684⟩,Z3454⟩,⟨⟨Z985,Z4905,Z985,Z985⟩,⟨(R u37 Z1972 37),(R Z6094 u70 70),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2861,(R (R (R Z7651 u34 34) u88 88) u98 98),Z2861,Z2861⟩,Z3823⟩,⟨⟨(R Z1224 u8 8),Z5081,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2304 101),(R (R Z6766 u68 68) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3074,Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4198,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1351,Z5129,Z1351,Z1351⟩,⟨Z2358,(R (R (R Z6844 u34 34) u68 68) u98 98),Z2358,Z2358⟩,(R u121 Z3150 121)⟩,⟨⟨(R u27 Z531 27),Z4400,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1511,Z5428,Z1511,Z1511⟩,⟨(R Z2592 u98 98),(R (R (R (R Z7108 u34 34) u71 71) u88 88) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3291⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4636,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u80 Z1648 80),Z5752,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2764,(R (R Z7358 u34 34) u98 98),Z2764,Z2764⟩,Z3570⟩,⟨⟨Z1097,Z4947,Z1097,Z1097⟩,⟨(R u44 Z2130 44),(R (R Z6364 u34 34) u98 98),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u57 Z2915 57),(R (R Z7757 u34 34) u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3882⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u98 98),Z4248,(R (R (R Z87 u68 68) u70 70) u98 98),(R (R (R Z87 u68 68) u70 70) u98 98)⟩,⟨(R u91 Z1388 91),Z5178,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2409,(R (R (R Z6922 u34 34) u70 70) u98 98),Z2409,Z2409⟩,Z3198⟩,⟨⟨Z640,Z4456,Z640,Z640⟩,⟨Z1534,Z5493,Z1534,Z1534⟩,⟨Z2646,Z7177,Z2646,Z2646⟩,Z3313⟩,⟨⟨(R u65 Z866 65),Z4670,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5857,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2796,(R (R Z7525 u34 34) u98 98),Z2796,Z2796⟩,Z3619⟩,⟨⟨Z1115,Z5000,Z1115,Z1115⟩,⟨(R Z2220 u108 108),(R (R Z6536 u34 34) u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z2946,Z4080⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4304,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1422 91),Z5251,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u104 Z2463 104),(R (R Z6977 u70 70) u88 88),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3245⟩,⟨⟨Z689,Z4508,Z689,Z689⟩,⟨Z1551,Z5569,Z1551,Z1551⟩,⟨Z2662,Z7242,Z2662,Z2662⟩,Z3380⟩,⟨⟨Z931,Z4710,Z931,Z931⟩,⟨(R u101 Z1897 101),(R Z6016 u68 68),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2834,(R (R (R Z7594 u34 34) u85 85) u98 98),Z2834,Z2834⟩,Z3780⟩,⟨⟨(R (R Z1199 u71 71) u88 88),Z5049,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u44 (R u36 Z2237 36) 44),Z6694,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,(R u121 Z2981 121),Z4128⟩⟩,⟨⟨⟨Z471,Z4356,Z471,Z471⟩,⟨(R Z1494 u85 85),Z5349,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2552,(R Z7037 u71 71),Z2552,Z2552⟩,Z3271⟩,⟨⟨Z724,Z4552,Z724,Z724⟩,⟨(R u91 Z1591 91),Z5644,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2694 u100 100),Z7318,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3465⟩,⟨⟨Z1005,Z4916,Z1005,Z1005⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R (R Z6129 u34 34) u71 71) u98 98),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2868,(R (R Z7691 u34 34) u98 98),Z2868,Z2868⟩,Z3833⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z5086,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2313 101),(R Z6773 u68 68),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3101 u108 108),Z4164⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4174,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1307,Z5103,Z1307,Z1307⟩,⟨Z2325,(R Z6778 u68 68),Z2325,Z2325⟩,(R u57 Z3112 57)⟩,⟨⟨Z497,Z4370,Z497,Z497⟩,⟨Z1500,Z5400,Z1500,Z1500⟩,⟨(R Z2565 u34 34),(R (R Z7056 u71 71) u88 88),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3276⟩,⟨⟨(R Z749 u16 16),Z4600,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1606,Z5687,Z1606,Z1606⟩,⟨Z2700,(R Z7332 u88 88),Z2700,Z2700⟩,Z3524⟩,⟨⟨Z1030,Z4925,Z1030,Z1030⟩,⟨(R u104 (R u72 Z2047 72) 104),(R Z6162 u71 71),(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,⟨(R Z2884 u40 40),(R (R Z7696 u34 34) u98 98),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4210,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1358,Z5141,Z1358,Z1358⟩,⟨Z2374,(R (R (R Z6889 u70 70) u71 71) u88 88),Z2374,Z2374⟩,Z3173⟩,⟨⟨(R u91 Z557 91),Z4414,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1516,Z5441,Z1516,Z1516⟩,⟨Z2618,(R Z7126 u71 71),Z2618,Z2618⟩,Z3296⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4650,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5800,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2777 u38 38),Z7387,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3578⟩,⟨⟨Z1103,Z4983,Z1103,Z1103⟩,⟨(R Z2166 u108 108),(R Z6438 u85 85),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2933 121),(R (R Z7763 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3930⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4264,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1393 91),Z5188,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2420,(R (R Z6947 u70 70) u88 88),Z2420,Z2420⟩,Z3203⟩,⟨⟨Z668,Z4470,Z668,Z668⟩,⟨Z1540,Z5508,Z1540,Z1540⟩,⟨Z2651,Z7187,Z2651,Z2651⟩,Z3327⟩,⟨⟨Z898,Z4680,Z898,Z898⟩,⟨(R u37 Z1880 37),Z5870,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2803,(R (R (R (R Z7568 u34 34) u85 85) u88 88) u98 98),Z2803,Z2803⟩,Z3670⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z5027,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u44 Z2226 44),(R (R Z6556 u34 34) u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z2953 57),Z4098⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4320,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1427 91),Z5292,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u104 Z2475 104),(R Z6988 u70 70),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3259⟩,⟨⟨(R Z695 u16 16),Z4528,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u27 Z1564 27),Z5582,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u36 Z2667 36),(R (R Z7252 u34 34) u98 98),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3388⟩,⟨⟨(R u27 Z941 27),Z4722,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1903 101),(R (R Z6053 u70 70) u88 88),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2850,(R Z7640 u88 88),Z2850,Z2850⟩,Z3792⟩,⟨⟨Z1208,Z5066,Z1208,Z1208⟩,⟨(R u44 Z2242 44),(R (R (R (R Z6721 u34 34) u68 68) u70 70) u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 (R u27 Z3014 27) 57),Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4182,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1330,Z5115,Z1330,Z1330⟩,⟨Z2345,(R (R (R (R Z6819 u34 34) u68 68) u88 88) u98 98),Z2345,Z2345⟩,(R u121 Z3136 121)⟩,⟨⟨Z507,Z4378,Z507,Z507⟩,⟨Z1504,Z5408,Z1504,Z1504⟩,⟨Z2574,(R Z7067 u71 71),Z2574,Z2574⟩,Z3280⟩,⟨⟨(R u80 Z757 80),Z4614,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1628,Z5699,Z1628,Z1628⟩,⟨(R u101 Z2729 101),(R Z7339 u88 88),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3550⟩,⟨⟨(R (R Z1040 u68 68) u88 88),Z4931,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u104 (R Z2058 u100 100) 104),Z6251,(R u104 (R Z2058 u100 100) 104),(R u104 (R Z2058 u100 100) 104)⟩,⟨(R u104 Z2891 104),(R (R Z7737 u34 34) u98 98),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3868⟩⟩,⟨⟨⟨Z35,Z4228,Z35,Z35⟩,⟨(R u91 Z1380 91),Z5161,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2379,(R Z6906 u70 70),Z2379,Z2379⟩,Z3181⟩,⟨⟨(R u80 Z603 80),Z4424,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1527,Z5452,Z1527,Z1527⟩,⟨Z2630,(R (R (R Z7133 u34 34) u71 71) u98 98),Z2630,Z2630⟩,Z3301⟩,⟨⟨(R u80 Z822 80),Z4660,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1765,Z5844,Z1765,Z1765⟩,⟨Z2784,(R Z7498 u85 85),Z2784,Z2784⟩,Z3593⟩,⟨⟨Z1107,Z4989,Z1107,Z1107⟩,⟨Z2170,(R (R (R Z6456 u34 34) u88 88) u98 98),Z2170,Z2170⟩,⟨(R u121 Z2939 121),(R (R Z7767 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4056⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4284,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z1397 27),Z5228,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2430,(R (R (R Z6959 u70 70) u85 85) u88 88),Z2430,Z2430⟩,Z3207⟩,⟨⟨Z676,Z4488,Z676,Z676⟩,⟨Z1544,Z5525,Z1544,Z1544⟩,⟨(R u36 Z2655 36),(R Z7221 u85 85),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3352⟩,⟨⟨Z921,Z4688,Z921,Z921⟩,⟨(R u101 Z1890 101),(R Z5966 u68 68),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2811,(R (R (R Z7578 u34 34) u85 85) u98 98),Z2811,Z2811⟩,Z3749⟩,⟨⟨Z1158,Z5038,Z1158,Z1158⟩,⟨(R u44 Z2230 44),(R (R Z6564 u34 34) u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2974 121),Z4110⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4328,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1447,Z5300,Z1447,Z1447⟩,⟨(R u57 Z2490 57),(R (R (R Z6996 u34 34) u70 70) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3264⟩,⟨⟨Z703,Z4538,Z703,Z703⟩,⟨(R u27 Z1571 27),Z5595,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2678,Z7279,Z2678,Z2678⟩,Z3443⟩,⟨⟨(R u91 Z971 91),Z4730,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1939 101),(R (R (R Z6064 u34 34) u70 70) u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2858,(R (R (R Z7648 u34 34) u88 88) u98 98),Z2858,Z2858⟩,Z3816⟩,⟨⟨Z1216,Z5074,Z1216,Z1216⟩,⟨(R u37 Z2278 37),(R Z6753 u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 (R u91 Z3041 91) 121),Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4190,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1345,Z5122,Z1345,Z1345⟩,⟨(R Z2353 u38 38),(R (R (R Z6839 u34 34) u68 68) u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z3143 121)⟩,⟨⟨Z511,Z4394,Z511,Z511⟩,⟨Z1508,Z5420,Z1508,Z1508⟩,⟨(R Z2588 u98 98),(R (R Z7105 u71 71) u85 85),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3284⟩,⟨⟨(R u80 Z806 80),Z4626,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1632 u16 16),Z5749,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R Z2748 u85 85),Z7349,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3566⟩,⟨⟨Z1066,Z4939,Z1066,Z1066⟩,⟨(R u121 Z2106 121),(R (R Z6361 u34 34) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u104 Z2899 104),(R (R Z7754 u34 34) u98 98),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4242,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z1384 91),Z5174,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2392,(R Z6916 u70 70),Z2392,Z2392⟩,Z3192⟩,⟨⟨Z628,Z4446,Z628,Z628⟩,⟨Z1531,Z5463,Z1531,Z1531⟩,⟨Z2641,(R Z7172 u71 71),Z2641,Z2641⟩,Z3307⟩,⟨⟨(R u1 Z836 1),Z4666,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R Z1812 u100 100),Z5851,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2793,(R (R Z7512 u34 34) u98 98),Z2793,Z2793⟩,Z3614⟩,⟨⟨Z1111,Z4996,Z1111,Z1111⟩,⟨Z2214,(R (R Z6494 u34 34) u98 98),Z2214,Z2214⟩,(R u121 Z2943 121),Z4068⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4294,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u27 Z1401 27),Z5244,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2438,(R (R Z6971 u70 70) u88 88),Z2438,Z2438⟩,Z3219⟩,⟨⟨Z680,Z4502,Z680,Z680⟩,⟨Z1548,Z5539,Z1548,Z1548⟩,⟨(R u36 Z2659 36),(R Z7233 u88 88),(R u36 Z2659 36),(R u36 Z2659 36)⟩,Z3375⟩,⟨⟨Z928,Z4700,Z928,Z928⟩,⟨(R u101 Z1894 101),(R (R (R Z5991 u34 34) u68 68) u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2829,(R (R (R Z7591 u34 34) u85 85) u98 98),Z2829,Z2829⟩,Z3763⟩,⟨⟨(R (R Z1196 u85 85) u88 88),Z5044,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 (R u36 Z2234 36) 44),Z6674,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,(R u121 Z2978 121),Z4120⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4348,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1470,Z5333,Z1470,Z1470⟩,⟨Z2537,(R (R (R Z7000 u34 34) u70 70) u98 98),Z2537,Z2537⟩,Z3268⟩,⟨⟨(R u80 Z713 80),Z4546,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u91 Z1585 91),Z5633,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2686,Z7309,Z2686,Z2686⟩,Z3456⟩,⟨⟨Z989,Z4909,Z989,Z989⟩,⟨(R u37 Z1973 37),(R Z6098 u70 70),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2863,(R Z7673 u88 88),Z2863,Z2863⟩,Z3824⟩,⟨⟨(R Z1225 u8 8),Z5082,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2307 101),(R (R Z6767 u68 68) u88 88),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3096,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4200,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1352,Z5131,Z1352,Z1352⟩,⟨Z2367,(R (R (R Z6845 u34 34) u68 68) u98 98),Z2367,Z2367⟩,Z3155⟩,⟨⟨(R u91 Z541 91),Z4406,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1512,Z5429,Z1512,Z1512⟩,⟨(R Z2593 u98 98),(R (R Z7112 u71 71) u88 88),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3292⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4638,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1654 u88 88),Z5789,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2766,(R (R Z7359 u34 34) u98 98),Z2766,Z2766⟩,Z3572⟩,⟨⟨Z1098,Z4949,Z1098,Z1098⟩,⟨Z2150,(R (R Z6402 u85 85) u88 88),Z2150,Z2150⟩,⟨(R u57 Z2916 57),(R (R Z7758 u34 34) u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3884⟩⟩,⟨⟨⟨Z88,Z4250,Z88,Z88⟩,⟨(R u91 Z1389 91),Z5181,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2411,(R Z6926 u70 70),Z2411,Z2411⟩,Z3199⟩,⟨⟨Z643,Z4460,Z643,Z643⟩,⟨Z1535,Z5503,Z1535,Z1535⟩,⟨Z2647,(R (R Z7178 u34 34) u98 98),Z2647,Z2647⟩,Z3314⟩,⟨⟨Z883,Z4672,Z883,Z883⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5863,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2797,(R (R Z7527 u34 34) u98 98),Z2797,Z2797⟩,Z3620⟩,⟨⟨Z1139,Z5021,Z1139,Z1139⟩,⟨(R Z2221 u108 108),(R (R Z6546 u34 34) u98 98),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z2947 57),Z4088⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4308,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1423 91),Z5252,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u80 Z2465 80),(R (R Z6979 u70 70) u88 88),(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3246⟩,⟨⟨Z690,Z4512,Z690,Z690⟩,⟨Z1552,Z5570,Z1552,Z1552⟩,⟨(R u36 Z2663 36),Z7244,(R u36 Z2663 36),(R u36 Z2663 36)⟩,Z3382⟩,⟨⟨Z932,Z4712,Z932,Z932⟩,⟨(R u101 Z1898 101),(R Z6018 u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2837,(R (R (R Z7595 u34 34) u85 85) u98 98),Z2837,Z2837⟩,Z3783⟩,⟨⟨Z1202,Z5054,Z1202,Z1202⟩,⟨(R u44 (R u36 Z2238 36) 44),Z6698,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,(R u121 Z2982 121),Z4130⟩⟩,⟨⟨⟨Z472,Z4360,Z472,Z472⟩,⟨(R Z1495 u85 85),Z5356,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2554,(R (R (R Z7043 u34 34) u71 71) u98 98),Z2554,Z2554⟩,Z3272⟩,⟨⟨Z739,Z4592,Z739,Z739⟩,⟨(R u91 Z1592 91),Z5650,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2695,(R (R Z7320 u85 85) u88 88),Z2695,Z2695⟩,Z3512⟩,⟨⟨Z1008,Z4917,Z1008,Z1008⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R (R Z6130 u34 34) u71 71) u98 98),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2870,(R (R Z7692 u34 34) u98 98),Z2870,Z2870⟩,Z3835⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z5088,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2316 101),(R Z6774 u68 68),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3102 u108 108),Z4166⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22981 ok22981)
