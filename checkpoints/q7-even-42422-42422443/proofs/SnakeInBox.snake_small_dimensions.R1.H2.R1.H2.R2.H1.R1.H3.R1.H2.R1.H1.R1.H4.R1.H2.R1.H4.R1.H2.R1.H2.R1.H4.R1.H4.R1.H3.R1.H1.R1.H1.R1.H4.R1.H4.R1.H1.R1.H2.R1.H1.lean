import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s43241 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 8117504229121800667168) (lf 57349)) (node (lf 29140078370853) (lf 954870336271843392) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808194401697948) (lf 792710508217499660) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101321437) (lf 8191237149027105013768) (lf 15101321437) (lf 15101321437))) (node (node (lf 756688309946753158) (lf 3244369) (lf 8191291226307494019142) (lf 756688309946753158)) (node (lf 6789194545579406164104) (lf 1144001176435408926) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670172895966150788) (lf 13960110160) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 8191147079233580695564) (lf 15503777959) (lf 15503777959))) (node (node (lf 31338296188937) (lf 3219847) (lf 31338296188937) (lf 31338296188937)) (node (lf 11216124826914795126824) (lf 138548129792112) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 114912791199888) (lf 1062939679999754276) (lf 114912791199888) (lf 114912791199888)) (node (lf 2056403) (lf 990895278289027086) (lf 2056403) (lf 2056403))) (node (node (lf 52228882882575) (lf 878296495940796446) (lf 52228882882575) (lf 52228882882575)) (node (lf 8120639541) (lf 98963563282484) (lf 8120639541) (lf 8120639541)) (node (lf 14967070875) (lf 7305541231908302716936) (lf 14967070875) (lf 14967070875)) (node (lf 16980484317) (lf 122059750096976) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1335443) (lf 3522857) (lf 8707709969688055742500) (lf 1335443)) (node (lf 125906229502117) (lf 138551552344136) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325103) (lf 1112510063635562508) (lf 12819325103) (lf 12819325103)) (node (lf 1843409) (lf 882782497342078988) (lf 1843409) (lf 1843409))) (node (node (lf 918820095555379332) (lf 3244381) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 33538124849165) (lf 1026915282704957484) (lf 33538124849165) (lf 33538124849165)) (node (lf 1477220814650114056) (lf 891797393312735258) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 59930565189677) (lf 8191291194421656813580) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 85231410240267290920763402) (lf 107213659177000) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864788446912544912) (lf 85769423749148) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 64327672045637) (lf 891816085010481203) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852433461) (lf 96767358402586) (lf 7852433461) (lf 7852433461))) (node (node (lf 1318945) (lf 954870334661230632) (lf 1318945) (lf 1318945)) (node (lf 11585104750433446281242) (lf 1026943867859796064) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 12839492374438441811996) (lf 84671522357256) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17114816703) (lf 7305703371390492999706) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 13221798021) (lf 3506487) (lf 8707709976285125509168) (lf 13221798021)) (node (lf 15503532199) (lf 1135032463510175844) (lf 15503532199) (lf 15503532199)) (node (lf 12953575613) (lf 135802974158862) (lf 12953575613) (lf 12953575613)) (node (lf 59930162274341) (lf 129751768203276) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 97317584773257) (lf 3408231) (lf 97317584773257) (lf 97317584773257)) (node (lf 130304007577765) (lf 1026922979286351930) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832771277) (lf 891800691847618592) (lf 14832771277) (lf 14832771277)) (node (lf 138554371768492) (lf 792718200033984526) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 51129237069837) (lf 138551552508028) (lf 51129237069837) (lf 51129237069837)) (node (lf 11363716797751741530148) (lf 7084324435803647606824) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12618104419007622332438) (lf 1112511166905303108) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1693419988264583224) (lf 129753110380576) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 106113677910173) (lf 107213927415852) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570860077) (lf 738665109102297096) (lf 68723570860077) (lf 68723570860077)) (node (lf 9298167940976408625308) (lf 8117261021547782684680) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3326211) (lf 8117504225823265783834) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40134926082057) (lf 3227973) (lf 7305793462074738245692) (lf 40134926082057)) (node (lf 97318121824421) (lf 1026906486611935260) (lf 97318121824421) (lf 97318121824421)) (node (lf 581699) (lf 16577232932) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 7674566187574735667212) (lf 15369543845) (lf 15369543845))) (node (node (lf 1677910035) (lf 3457393) (lf 1677910035) (lf 1677910035)) (node (lf 1450159) (lf 1026937272937513044) (lf 1450159) (lf 1450159)) (node (lf 6375989263) (lf 1112496871106445348) (lf 6375989263) (lf 6375989263)) (node (lf 202317723467824) (lf 792723697592205326) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 121508719730829) (lf 878288799225069596) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564857) (lf 864785691287486508) (lf 1564857) (lf 1564857)) (node (lf 14363033752) (lf 1062963873282097232) (lf 14363033752) (lf 14363033752)) (node (lf 68727732019293) (lf 107764756545596) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8265006124671624773784) (lf 954870335466537012) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 103916399665325) (lf 1112510063367127048) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699579551) (lf 8117306057544056471560) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162383) (lf 7674638256163890004000) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286727) (lf 3211553) (lf 8707854082677108604960) (lf 286727)) (node (lf 88255274414894044227608610) (lf 107215269527616) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592303) (lf 882803942651101196) (lf 4362592303) (lf 4362592303)) (node (lf 15101321425) (lf 8191246156226359771144) (lf 15101321425) (lf 15101321425))) (node (node (lf 221195) (lf 3391829) (lf 8707863110767084290118) (lf 221195)) (node (lf 102266259734690) (lf 837761899331797032) (lf 102266259734690) (lf 102266259734690)) (node (lf 98531217785703672605851654) (lf 14765416540) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15436906664) (lf 8117414146134136815628) (lf 15436906664) (lf 15436906664))) (node (node (lf 88520954929289) (lf 3441021) (lf 88520954929289) (lf 88520954929289)) (node (lf 97318524526761) (lf 810731503863889944) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728595) (lf 891809491229130800) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 999906875724562446) (lf 1728691) (lf 1728691))) (node (node (lf 105014166282395) (lf 954870333990141982) (lf 105014166282395) (lf 105014166282395)) (node (lf 3825541145) (lf 1008911876090298432) (lf 3825541145) (lf 3825541145)) (node (lf 1810525) (lf 8707493781512778776584) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 129757271130206) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1089541) (lf 3178801) (lf 8191237164420267802660) (lf 1089541)) (node (lf 8412526040113757855906) (lf 116561319690324) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325167) (lf 1112518859728715788) (lf 17114325167) (lf 17114325167)) (node (lf 1859683) (lf 999876089398542348) (lf 1859683) (lf 1859683))) (node (node (lf 43433863667727) (lf 3162463) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879686309) (lf 1135001673762045996) (lf 11879686309) (lf 11879686309)) (node (lf 876623) (lf 806234503990509600) (lf 876623) (lf 876623)) (node (lf 68727060930605) (lf 10334978062) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 102815008792731) (lf 107214867136570) (lf 102815008792731) (lf 102815008792731)) (node (lf 434227) (lf 1134992876326813724) (lf 434227) (lf 434227)) (node (lf 1531287651155091524) (lf 990895284127760444) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 16443547861) (lf 114359544709146) (lf 16443547861) (lf 16443547861))) (node (node (lf 35736342749209) (lf 1135014319756378152) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325083) (lf 806221308240166920) (lf 12819325083) (lf 12819325083)) (node (lf 139103053766813) (lf 103363220307976) (lf 139103053766813) (lf 139103053766813)) (node (lf 17114603713) (lf 7231970438291049119770) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 4764803079) (lf 3522875) (lf 8191237171017337569328) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 138551552344184) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557171377) (lf 122057803939854) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134604253569890156580) (lf 6936669403027247153164) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 792721505079361672) (lf 3539303) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 103915460010125) (lf 1135009370343440442) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480325) (lf 936836691409895456) (lf 15906480325) (lf 15906480325)) (node (lf 17114652879) (lf 936833390257324046) (lf 17114652879) (lf 17114652879))) (node (node (lf 51131384602653) (lf 878296495538143256) (lf 51131384602653) (lf 51131384602653)) (node (lf 1098981675520925874) (lf 7084387486198430908456) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14967038151) (lf 1112503470458011718) (lf 14967038151) (lf 14967038151)) (node (lf 8389615723) (lf 108862657576996) (lf 8389615723) (lf 8389615723))) (node (node (lf 123705863954577) (lf 878307492130979886) (lf 123705863954577) (lf 123705863954577)) (node (lf 68723839311925) (lf 846775145363636232) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825498701911) (lf 6493974564656153624584) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178761) (lf 8707854079378573721626) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740205152083657170950) (lf 3162439) (lf 8191246184813662093372) (lf 9740205152083657170950)) (node (lf 11879653543) (lf 1144000076923781148) (lf 11879653543) (lf 11879653543)) (node (lf 1859779) (lf 16577331248) (lf 1859779) (lf 1859779)) (node (lf 9003074083391570215076) (lf 6493992581253686394892) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10268893331) (lf 3359091) (lf 10268893331) (lf 10268893331)) (node (lf 1564847) (lf 1008923973939626070) (lf 1564847) (lf 1564847)) (node (lf 14966972615) (lf 936847139790258212) (lf 14966972615) (lf 14966972615)) (node (lf 1007699) (lf 936838887815544846) (lf 1007699) (lf 1007699))) (node (node (lf 990895282651873420) (lf 878300893853155356) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1466535) (lf 1135001672419442732) (lf 1466535) (lf 1466535)) (node (lf 6376104027) (lf 1062970466325332060) (lf 6376104027) (lf 6376104027)) (node (lf 14020088513050675347516) (lf 122058407919676) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1335331) (lf 107214464221236) (lf 1335331) (lf 1335331)) (node (lf 139100906021021) (lf 98415686041612) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918371161129118) (lf 7305703361494888349704) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293455) (lf 7231970441589584003104) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 7305703376888051138596) (lf 77978150488493595035746308)) (node (lf 88255274414894044227608580) (lf 116561319460936) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523341883) (lf 891811141905858572) (lf 8523341883) (lf 8523341883)) (node (lf 123710025113761) (lf 8707800026287440527368) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1206988891270258698) (lf 3359063) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12483674274) (lf 92368641327144) (lf 12483674274) (lf 12483674274)) (node (lf 963883583311200390) (lf 16577708126) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742819) (lf 8117450174931155845132) (lf 7315742819) (lf 7315742819))) (node (node (lf 10805780617) (lf 3441023) (lf 10805780617) (lf 10805780617)) (node (lf 97318524493969) (lf 756690506821730332) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430150867) (lf 990890336124108848) (lf 14430150867) (lf 14430150867)) (node (lf 8121131109) (lf 999907975236206606) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606218076311) (lf 107212987891742) (lf 122606218076311) (lf 122606218076311)) (node (lf 12416622761) (lf 1135023662652096584) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057749) (lf 792708304429236232) (lf 68725987057749) (lf 68725987057749)) (node (lf 14093884496544902398014) (lf 8117288053041151606810) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483134469) (lf 3326257) (lf 8191246171619522560036) (lf 2483134469)) (node (lf 8412526040113757855876) (lf 117660831383638) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738222010401) (lf 135800423710734) (lf 35738222010401) (lf 35738222010401)) (node (lf 15504023779) (lf 90169349013516) (lf 15504023779) (lf 15504023779))) (node (node (lf 9961593105864873598986) (lf 3342687) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12684992677) (lf 864790094165835828) (lf 12684992677) (lf 12684992677)) (node (lf 1695949) (lf 1112485875721568288) (lf 1695949) (lf 1695949)) (node (lf 13429788193594314407980) (lf 12616957966) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 981886983952629915) (lf 117660831580246) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1482931) (lf 7895981169550786134046) (lf 1482931) (lf 1482931)) (node (lf 14832804037) (lf 891820486345408580) (lf 14832804037) (lf 14832804037)) (node (lf 991351) (lf 90170691190816) (lf 991351) (lf 991351))) (node (node (lf 53328528777241) (lf 878304193461829676) (lf 53328528777241) (lf 53328528777241)) (node (lf 1548349) (lf 9127223304) (lf 1548349) (lf 1548349)) (node (lf 139103053717709) (lf 120955406614536) (lf 139103053717709) (lf 139103053717709)) (node (lf 139654889996480) (lf 7674728324857902694426) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 8191246178216592326704) (lf 4765048839)) (node (lf 31339370061861) (lf 711654512695427100) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953559201) (lf 12013748250) (lf 12953559201) (lf 12953559201)) (node (lf 130307497681093) (lf 8117261023746805940236) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 936845490254913672) (lf 3178861) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 8707709976289488437388) (lf 1135012668878323776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906480269) (lf 1062937480237834272) (lf 15906480269) (lf 15906480269)) (node (lf 17047535822) (lf 792721498568917006) (lf 17047535822) (lf 17047535822))) (node (node (lf 103914654638235) (lf 107212584845336) (lf 103914654638235) (lf 103914654638235)) (node (lf 466983) (lf 1134999473396514856) (lf 466983) (lf 466983)) (node (lf 9076798001593970114710) (lf 1112510067527876678) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114833147) (lf 129753378816036) (lf 17114833147) (lf 17114833147))) (node (node (lf 123705863938193) (lf 1008913530592428078) (lf 123705863938193) (lf 123705863938193)) (node (lf 68723570810925) (lf 891811141637423112) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364418591) (lf 7674566185375712411656) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293449) (lf 7231862355198526914592) (lf 3293449) (lf 3293449)))) (node (node (node (lf 84122371432581) (lf 3375433) (lf 8707755023276515573828) (lf 84122371432581)) (node (lf 11879653541) (lf 810734804009386014) (lf 11879653541) (lf 11879653541)) (node (lf 11953868501719538221060) (lf 16577429564) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13208400238163494748198) (lf 7674584201973245181964) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 10671546515) (lf 3375481) (lf 10671546515) (lf 10671546515)) (node (lf 35737416622121) (lf 123154966970464) (lf 35737416622121) (lf 35737416622121)) (node (lf 62128917192777) (lf 990890335318802468) (lf 62128917192777) (lf 62128917192777)) (node (lf 111830139851395718072385586) (lf 882802288551657486) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18144022454287) (lf 954870333855924252) (lf 18144022454287) (lf 18144022454287)) (node (lf 2023615) (lf 9371909854331165917228) (lf 2023615) (lf 2023615)) (node (lf 8255168603) (lf 630578715562180616) (lf 8255168603) (lf 8255168603)) (node (lf 14020088509751603462204) (lf 120959433146436) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1351843) (lf 107214866546746) (lf 1351843) (lf 1351843)) (node (lf 106115557073053) (lf 806229005090111500) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332690051153) (lf 8707655911099364409352) (lf 53332690051153) (lf 53332690051153)) (node (lf 3408153) (lf 7674728328156437577760) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597573) (lf 3408169) (lf 8707655926492527198244) (lf 1597573)) (node (lf 95119098552453) (lf 126456924258376) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575611) (lf 936847138179645452) (lf 12953575611) (lf 12953575611)) (node (lf 15101304993) (lf 9395355660) (lf 15101304993) (lf 15101304993))) (node (node (lf 112710479126669) (lf 3490135) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926672416805) (lf 864785696119324716) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120453701) (lf 16577822828) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129722712165) (lf 8117459182130410602508) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 1269787) (lf 13086818315) (lf 1269787) (lf 1269787)) (node (lf 106114751766673) (lf 9297933718055750565916) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134419) (lf 1062946276330856496) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 1062970465587003406) (lf 8389566549) (lf 8389566549))) (node (node (lf 8191210140627843104918) (lf 878300894658461736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12416524441) (lf 126451354222664) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441861204) (lf 936823494652575752) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2089183) (lf 7674584209669826576410) (lf 2089183) (lf 2089183)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 8707800041680603316260) (lf 11074084997)) (node (lf 6912598055) (lf 123158389522528) (lf 6912598055) (lf 6912598055)) (node (lf 11806208975238779502624) (lf 103366105989134) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1876069) (lf 108861046964236) (lf 1876069) (lf 1876069))) (node (node (lf 114908697043081) (lf 3391845) (lf 114908697043081) (lf 114908697043081)) (node (lf 15906349229) (lf 864793392700719162) (lf 15906349229) (lf 15906349229)) (node (lf 1794255) (lf 882793492458659872) (lf 1794255) (lf 1794255)) (node (lf 139104127590573) (lf 14764703758) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 18143888236557) (lf 9664593931) (lf 18143888236557) (lf 18143888236557)) (node (lf 1482805) (lf 864777997390446622) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 990899682174271556) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2089207) (lf 108862389141536) (lf 2089207) (lf 2089207))) (node (node (lf 10625756950164884652056) (lf 963877534184423468) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723839311931) (lf 806229004821676040) (lf 68723839311931) (lf 68723839311931)) (node (lf 8265136760400524181660) (lf 6936669400828223897608) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3162371) (lf 7674737332057157451802) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 8707800048277673082928) (lf 13355901063)) (node (lf 10920724719606218145828) (lf 864776900026302492) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12953460897) (lf 10738393120) (lf 12953460897) (lf 12953460897)) (node (lf 15906676933) (lf 6493974566855176880140) (lf 15906676933) (lf 15906676933))) (node (node (lf 10403111059) (lf 3309933) (lf 10403111059) (lf 10403111059)) (node (lf 1360121175547961382) (lf 9664593992) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 6376005711) (lf 792723702357032996) (lf 6376005711) (lf 6376005711)) (node (lf 139653413453998) (lf 936836688792256526) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 121508719730843) (lf 107212585173016) (lf 121508719730843) (lf 121508719730843)) (node (lf 516119) (lf 9297969755648862617644) (lf 516119) (lf 516119)) (node (lf 15101239449) (lf 1062958375723958342) (lf 15101239449) (lf 15101239449)) (node (lf 17114816699) (lf 114361021104176) (lf 17114816699) (lf 17114816699))) (node (node (lf 123708011454617) (lf 1135014320159031342) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557187765) (lf 1112503466297262088) (lf 106115557187765) (lf 106115557187765)) (node (lf 105785658223678075989245982) (lf 6936714436824497684488) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244301) (lf 8191093047033168429088) (lf 3244301) (lf 3244301)))) (node (node (node (lf 6198790635083801870468) (lf 3195211) (lf 8191345268403510935620) (lf 6198790635083801870468)) (node (lf 101716705222793) (lf 1026907586123563038) (lf 101716705222793) (lf 101716705222793)) (node (lf 1026937276964839618) (lf 13289021510) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892551) (lf 7231916387398939181068) (lf 1892551) (lf 1892551))) (node (node (lf 14429642887) (lf 3473785) (lf 14429642887) (lf 14429642887)) (node (lf 62125695672361) (lf 125353990226020) (lf 62125695672361) (lf 62125695672361)) (node (lf 1513271053890756680) (lf 999889285216452644) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2007251) (lf 999895880608120846) (lf 2007251) (lf 2007251))) (node (node (lf 52229017165839) (lf 107212853608476) (lf 52229017165839) (lf 52229017165839)) (node (lf 9076653869361316282518) (lf 94566053969964) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846135515) (lf 6051162634893771505672) (lf 16846135515) (lf 16846135515)) (node (lf 139105067180253) (lf 120959567364166) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1351717) (lf 107214866939962) (lf 1351717) (lf 1351717)) (node (lf 139100905971869) (lf 720652914179440652) (lf 139100905971869) (lf 139100905971869)) (node (lf 1585320401457348688) (lf 8191201120230085984264) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522841) (lf 7674737335355692335136) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 8191291205416773091360) (lf 155653)) (node (lf 55528357437477) (lf 963877535526600768) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808194401632412) (lf 1112485874379390988) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 123710025212113) (lf 8707745983091911983112) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 756688309946753156) (lf 3260753) (lf 8707800060372300988486) (lf 756688309946753156)) (node (lf 11745468579) (lf 774711504548495400) (lf 11745468579) (lf 11745468579)) (node (lf 1630279) (lf 13959618640) (lf 1630279) (lf 1630279)) (node (lf 15504023721) (lf 8707655913298387664908) (lf 15504023721) (lf 15504023721))) (node (node (lf 1261038684137005078) (lf 3375485) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 11216124835161333678124) (lf 139647641436272) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1008921229322190992) (lf 846775148047990832) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056371) (lf 891820483057057806) (lf 2056371) (lf 2056371))) (node (node (lf 52231030431759) (lf 878297595452440606) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362543145) (lf 1008905280094470196) (lf 4362543145) (lf 4362543145)) (node (lf 14698569883) (lf 7674476113383164837896) (lf 14698569883) (lf 14698569883)) (node (lf 16980484285) (lf 129756331606096) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1597587) (lf 3359023) (lf 7305793448880598712356) (lf 1597587)) (node (lf 125905692565637) (lf 139651063988296) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819325087) (lf 999897532962947084) (lf 12819325087) (lf 12819325087)) (node (lf 15101206689) (lf 891789696731037708) (lf 15101206689) (lf 15101206689))) (node (node (lf 918828891648401540) (lf 3277149) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 59927477723173) (lf 1035922481959714860) (lf 59927477723173) (lf 59927477723173)) (node (lf 1477224663142154248) (lf 1112497969947000858) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 68726792478765) (lf 8191345237617185357836) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 85232590831888008332066826) (lf 107213927612460) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864788446912512144) (lf 1134992876326420508) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 12544308438262509879364) (lf 891816092325429308) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980549861) (lf 103364428267546) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022470681) (lf 1008913530189774888) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819341499) (lf 123153356292192) (lf 12819341499) (lf 12819341499)) (node (lf 123709890977949) (lf 87970057289736) (lf 123709890977949) (lf 123709890977949)) (node (lf 17114587327) (lf 7674638252865355120666) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 882795696314450053) (lf 3522871) (lf 7305793455477668479024) (lf 882795696314450053)) (node (lf 15503515811) (lf 1144039662764933220) (lf 15503515811) (lf 15503515811)) (node (lf 106115691323553) (lf 114361222430734) (lf 106115691323553) (lf 106115691323553)) (node (lf 64328208785445) (lf 5903651734897633214476) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 114909770817673) (lf 3424615) (lf 114909770817673) (lf 114909770817673)) (node (lf 103915728511117) (lf 1035930178541109306) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906513101) (lf 891811143248035872) (lf 15906513101) (lf 15906513101)) (node (lf 130307430383788) (lf 846761396367736846) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 51131384569883) (lf 139651064135806) (lf 51131384569883) (lf 51131384569883)) (node (lf 103916265447589) (lf 774711502401011752) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967038163) (lf 1062957276212330564) (lf 14967038163) (lf 14967038163)) (node (lf 206716307161144) (lf 96768029491236) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 88521357598865) (lf 1135014320024813612) (lf 88521357598865) (lf 88521357598865)) (node (lf 68723570860061) (lf 806234502379896840) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 8191047997842755108872) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 8191291202118238208026) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740061028098481635332) (lf 3260741) (lf 8117450201319434911804) (lf 9740061028098481635332)) (node (lf 92919941079177) (lf 85771571560476) (lf 92919941079177) (lf 92919941079177)) (node (lf 1614019) (lf 11811577904) (lf 1614019) (lf 1614019)) (node (lf 134706081079493) (lf 8117288045344570212364) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 2080579607) (lf 3482023) (lf 2080579607) (lf 2080579607)) (node (lf 11879702695) (lf 116557897138260) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 891811143516471332) (lf 14027448519) (lf 14027448519)) (node (lf 1657386792527724592) (lf 846766893925957646) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 846764701413228684) (lf 878294296783290396) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1515671) (lf 864785693971841068) (lf 1515671) (lf 1515671)) (node (lf 15034138776) (lf 999920075568562268) (lf 15034138776) (lf 15034138776)) (node (lf 68727731888189) (lf 108864268189756) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 8265006124671624773776) (lf 1008913530995081268) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139100906021045) (lf 999897532694511624) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161194702) (lf 8191093033839028895752) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3211535) (lf 8117360113933724549152) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548871) (lf 3277089) (lf 8707863089876363362336) (lf 548871)) (node (lf 88255274378863047984037892) (lf 107215269593152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592287) (lf 882782500765073420) (lf 4362592287) (lf 4362592287)) (node (lf 1843423) (lf 8707754990291166740488) (lf 1843423) (lf 1843423))) (node (node (lf 1155085) (lf 3424597) (lf 8191345275000580702288) (lf 1155085)) (node (lf 11678351522) (lf 864783497096069160) (lf 11678351522) (lf 11678351522)) (node (lf 98531217821732469624815622) (lf 14764925020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15436906664) (lf 8707709956493916209164) (lf 15436906664) (lf 15436906664))) (node (node (lf 10805780631) (lf 3539325) (lf 10805780631) (lf 10805780631)) (node (lf 106114751783085) (lf 83570400493592) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 1112497971423395888) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 1062957271447273486) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122606352326811) (lf 1008913529518686238) (lf 122606352326811) (lf 122606352326811)) (node (lf 8120639529) (lf 105561169920064) (lf 8120639529) (lf 8120639529)) (node (lf 53332555817045) (lf 9126920200) (lf 53332555817045) (lf 53332555817045)) (node (lf 2089087) (lf 6936696432321592819738) (lf 2089087) (lf 2089087)))) (node (node (node (lf 872488965) (lf 3211569) (lf 8707745998485074772004) (lf 872488965)) (node (lf 8412490009117514285188) (lf 116561319755860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325151) (lf 417806) (lf 17114325151) (lf 17114325151)) (node (lf 6913040483) (lf 1062926485121253388) (lf 6913040483) (lf 6913040483))) (node (node (lf 9961448981879698046982) (lf 3211615) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12685025453) (lf 837765197866680366) (lf 12685025453) (lf 12685025453)) (node (lf 647179) (lf 1112479278651703328) (lf 647179) (lf 647179)) (node (lf 68726792429613) (lf 10737680398) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 102815008776339) (lf 107215269789760) (lf 102815008776339) (lf 102815008776339)) (node (lf 483379) (lf 7822176178857304195102) (lf 483379) (lf 483379)) (node (lf 14832804051) (lf 1062952878165819452) (lf 14832804051) (lf 14832804051)) (node (lf 16443547829) (lf 120956614574106) (lf 16443547829) (lf 16443547829))) (node (node (lf 53328528793625) (lf 1144021519011135528) (lf 53328528793625) (lf 53328528793625)) (node (lf 16845889723) (lf 630578722608611336) (lf 16845889723) (lf 16845889723)) (node (lf 139103322218709) (lf 107761266884616) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980385985) (lf 7305757414586021543962) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 1543626759) (lf 3195197) (lf 8707746005082144538672) (lf 1543626759)) (node (lf 1384489) (lf 139651063988344) (lf 1384489) (lf 1384489)) (node (lf 12953559225) (lf 135804584968206) (lf 12953559225) (lf 12953559225)) (node (lf 15906676963) (lf 7231817308207136849932) (lf 15906676963) (lf 15906676963))) (node (node (lf 936836693155217544) (lf 3359083) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 130304812884133) (lf 1008911879311720512) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758931085) (lf 1112503467907874848) (lf 13758931085) (lf 13758931085)) (node (lf 17114652847) (lf 999883785980035086) (lf 17114652847) (lf 17114652847))) (node (node (lf 51131384569869) (lf 878297595049787416) (lf 51131384569869) (lf 51131384569869)) (node (lf 1098979476296319140) (lf 7822257249148155150376) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967038103) (lf 990900775847247923) (lf 14967038103) (lf 14967038103)) (node (lf 8389615675) (lf 114360215797796) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521223381137) (lf 107214061240366) (lf 88521223381137) (lf 88521223381137)) (node (lf 68723839311917) (lf 882803942382665736) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332690001951) (lf 6936696422425988169736) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211529) (lf 8707863086577828479002) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205152083657170948) (lf 3211591) (lf 7674737355146901635140) (lf 9740205152083657170948)) (node (lf 11342766217) (lf 756691608480841758) (lf 11342766217) (lf 11342766217)) (node (lf 1613893) (lf 12616958003) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 6936714439023520940044) (lf 1892455) (lf 1892455))) (node (node (lf 10671562903) (lf 3391859) (lf 10671562903) (lf 10671562903)) (node (lf 1450033) (lf 1026938372449140822) (lf 1450033) (lf 1450033)) (node (lf 1695943) (lf 936838890433151012) (lf 1695943) (lf 1695943)) (node (lf 1007667) (lf 990882084149297166) (lf 1007667) (lf 1007667))) (node (node (lf 990895282853224588) (lf 878304192388087836) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1466519) (lf 8265096202707324796972) (lf 1466519) (lf 1466519)) (node (lf 6241869907) (lf 1112518865097424988) (lf 6241869907) (lf 6241869907)) (node (lf 14020088513050675216444) (lf 129754989428796) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2617548835) (lf 107214464286772) (lf 2617548835) (lf 2617548835)) (node (lf 106115557138605) (lf 135799081385996) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918370892693662) (lf 7674638242969750470664) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3326223) (lf 7305757417884556427296) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 7674638258362913259556) (lf 1106053)) (node (lf 99517145063587) (lf 117660831105096) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228243487) (lf 891789700019830796) (lf 4228243487) (lf 4228243487)) (node (lf 15101321377) (lf 8191345235418162102280) (lf 15101321377) (lf 15101321377))) (node (node (lf 9887652997285959254020) (lf 3408215) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1417261) (lf 1134999474738790440) (lf 1417261) (lf 1417261)) (node (lf 1035941177349128326) (lf 15838576691) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8255283307) (lf 8191237151226128269324) (lf 8255283307) (lf 8255283307))) (node (node (lf 12416458905) (lf 3473791) (lf 12416458905) (lf 12416458905)) (node (lf 106114751783057) (lf 7822194192156302082076) (lf 106114751783057) (lf 106114751783057)) (node (lf 14698586323) (lf 990888683031461936) (lf 14698586323) (lf 14698586323)) (node (lf 8121131093) (lf 1062958370958917646) (lf 8121131093) (lf 8121131093))) (node (node (lf 122608365592731) (lf 1135014319085289502) (lf 122608365592731) (lf 122608365592731)) (node (lf 12416622745) (lf 123152819290184) (lf 12416622745) (lf 12416622745)) (node (lf 53332555767837) (lf 846751500762988552) (lf 53332555767837) (lf 53332555767837)) (node (lf 2089211) (lf 6493992588950267789338) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630618117) (lf 3391797) (lf 8707755005684329529380) (lf 4630618117)) (node (lf 1368103) (lf 1135024766928781398) (lf 1368103) (lf 1368103)) (node (lf 35738221944865) (lf 98417296834574) (lf 35738221944865) (lf 35738221944865)) (node (lf 15369789603) (lf 96766418878476) (lf 15369789603) (lf 15369789603))) (node (node (lf 81605370723245044522893318) (lf 3440993) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11611185293) (lf 98965710766132) (lf 11611185293) (lf 11611185293)) (node (lf 1679555) (lf 846764694902824992) (lf 1679555) (lf 1679555)) (node (lf 13429788191944845590572) (lf 13153894414) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 981886983818403986) (lf 123158389719136) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1532083) (lf 8412490003615593103390) (lf 1532083) (lf 1532083)) (node (lf 16443482325) (lf 1112497972765573188) (lf 16443482325) (lf 16443482325)) (node (lf 1040503) (lf 96767761055776) (lf 1040503) (lf 1040503))) (node (node (lf 53330676293661) (lf 878307491996762156) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738222026805) (lf 12013600776) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053717661) (lf 122054918258696) (lf 139103053717661) (lf 139103053717661)) (node (lf 139654889996480) (lf 8117450182627737239578) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 8707755012281399296048) (lf 10134560903)) (node (lf 26940786647049) (lf 774704907478728732) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115288670369) (lf 16577151002) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307497681061) (lf 8191048000041778364428) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 7674638256168252833928) (lf 3195245) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1433647) (lf 116557896908872) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 1062947929088426016) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17047535790) (lf 846764694902669326) (lf 17047535790) (lf 17047535790))) (node (node (lf 121506840682651) (lf 954870333587488792) (lf 121506840682651) (lf 121506840682651)) (node (lf 466967) (lf 6862999537914772619308) (lf 466967) (lf 466967)) (node (lf 15101255893) (lf 999907980940656710) (lf 15101255893) (lf 15101255893)) (node (lf 16980599003) (lf 103365904662576) (lf 16980599003) (lf 16980599003))) (node (node (lf 123708011454621) (lf 1026927929101942830) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570810909) (lf 891787500996575240) (lf 68723570810909) (lf 68723570810909)) (node (lf 105785658228184424664186958) (lf 8117288043145546956808) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3326217) (lf 7305649331493499338784) (lf 3326217) (lf 3326217)))) (node (node (node (lf 92918464454789) (lf 3457353) (lf 8117504248913009967172) (lf 92918464454789)) (node (lf 101716168319113) (lf 864777999537930270) (lf 101716168319113) (lf 101716168319113)) (node (lf 11953940559313576148996) (lf 13154803780) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1612353544697462822) (lf 8117306059743079727116) (lf 1612353544697462822) (lf 1612353544697462822))) (node (node (lf 14429642899) (lf 3408249) (lf 14429642899) (lf 14429642899)) (node (lf 62125695688745) (lf 1135030261064368224) (lf 62125695688745) (lf 62125695688745)) (node (lf 1513262256791076936) (lf 990882085961695268) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2023669) (lf 891809487940616206) (lf 2023669) (lf 2023669))) (node (node (lf 52229017165851) (lf 963877533110681628) (lf 52229017165851) (lf 52229017165851)) (node (lf 1368215) (lf 1008900882047959084) (lf 1368215) (lf 1368215)) (node (lf 6376087579) (lf 76974940848136) (lf 6376087579) (lf 6376087579)) (node (lf 16980599021) (lf 122058944790596) (lf 16980599021) (lf 16980599021))) (node (node (lf 15235063971) (lf 954870335869190202) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472877) (lf 1112473779751305228) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332690051105) (lf 7231970428395444469768) (lf 53332690051105) (lf 53332690051105)) (node (lf 3424537) (lf 8117450185926272122912) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204359) (lf 3424553) (lf 7231970443788607258660) (lf 1204359)) (node (lf 125905692598437) (lf 7516782603) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575599) (lf 936825696293617676) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 720652908340822028) (lf 15101305041) (lf 15101305041))) (node (node (lf 112711552868493) (lf 3539287) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538393350157) (lf 94567664255020) (lf 33538393350157) (lf 33538393350157)) (node (lf 40136939708425) (lf 1112479278249050138) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930667) (lf 8191246158425383026700) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 17044376608787) (lf 107212585435160) (lf 17044376608787) (lf 17044376608787)) (node (lf 106114751733905) (lf 8412580074508629049372) (lf 106114751733905) (lf 106114751733905)) (node (lf 8043744303020015894674) (lf 1062946277069520944) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566517) (lf 1062971565098647566) (lf 8389566517) (lf 8389566517))) (node (node (lf 999903581619609754) (lf 878304193193394216) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1531963) (lf 126451891093576) (lf 1531963) (lf 1531963)) (node (lf 12839366271999406669852) (lf 990866690986328072) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2089151) (lf 8117306067439661121562) (lf 2089151) (lf 2089151)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 8191345250811324891172) (lf 13221568645)) (node (lf 11342766243) (lf 1135030264486920288) (lf 11342766243) (lf 11342766243)) (node (lf 11806208975238511067168) (lf 107764152565774) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 59930162520133) (lf 114358605185036) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 97317584773261) (lf 3457381) (lf 97317584773261) (lf 97317584773261)) (node (lf 15906218125) (lf 102264245649466) (lf 15906218125) (lf 15906218125)) (node (lf 1794243) (lf 882803943993278496) (lf 1794243) (lf 1794243)) (node (lf 130307497500845) (lf 14898937870) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 33537319477275) (lf 9664593987) (lf 33537319477275) (lf 33537319477275)) (node (lf 33538930286629) (lf 86868935376926) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761367) (lf 990899678147739716) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 114359947362336) (lf 2023655) (lf 2023655))) (node (node (lf 10625756967207516225564) (lf 1008913530458210348) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 33539064504365) (lf 1112473779482869768) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298167940976811344028) (lf 7231817306008113594376) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3195139) (lf 8117459189826991996954) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 8191345257408394657840) (lf 13356032135)) (node (lf 10920688686960707141640) (lf 85771571232796) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 7121298999747529801888) (lf 16577200160) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15906676901) (lf 6936696424625011425292) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161240211) (lf 3342701) (lf 14161240211) (lf 14161240211)) (node (lf 1360121175547961358) (lf 9664659528) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 5436465167) (lf 1112485875990003748) (lf 5436465167) (lf 5436465167)) (node (lf 62129722499121) (lf 990879885126008846) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 103914654638221) (lf 107212585238552) (lf 103914654638221) (lf 103914654638221)) (node (lf 974871) (lf 7084387488397454164012) (lf 974871) (lf 974871)) (node (lf 15034138836) (lf 1062958371697426502) (lf 15034138836) (lf 15034138836)) (node (lf 16846119099) (lf 120958090969136) (lf 16846119099) (lf 16846119099))) (node (node (lf 123708011454609) (lf 878304193998700596) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557187757) (lf 990866690986631176) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202833862871) (lf 7231862342004387381256) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260685) (lf 8707601881097975398432) (lf 3260685) (lf 3260685)))) (node (node (node (lf 684626317392527492) (lf 3342667) (lf 8707854102468317904964) (lf 684626317392527492)) (node (lf 12416589993) (lf 86871083188254) (lf 12416589993) (lf 12416589993)) (node (lf 954875284410613892) (lf 13288529990) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892519) (lf 7305703363693911605260) (lf 1892519) (lf 1892519))) (node (node (lf 7895918115861830975622) (lf 3506553) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62126769446957) (lf 1135032460087623780) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085556881) (lf 1112511164757819428) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007219) (lf 1062946276330831886) (lf 2007219) (lf 2007219))) (node (node (lf 17044242358287) (lf 107212853674012) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515577) (lf 1135001672419770412) (lf 1515577) (lf 1515577)) (node (lf 14832853147) (lf 6493884492663606050824) (lf 14832853147) (lf 14832853147)) (node (lf 16980549869) (lf 122059079008326) (lf 16980549869) (lf 16980549869))) (node (node (lf 24741763391523) (lf 1135014320964337722) (lf 24741763391523) (lf 24741763391523)) (node (lf 139100905906333) (lf 806234502648332300) (lf 139100905906333) (lf 139100905906333)) (node (lf 1585320401457348640) (lf 7305793433487435923464) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3162395) (lf 8117459193125526880288) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 286725) (lf 3490079) (lf 8707800039481580060704) (lf 286725)) (node (lf 55528894308389) (lf 1008913531800387648) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808193998979228) (lf 846775145632071692) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101321437) (lf 7674737322161552801800) (lf 15101321437) (lf 15101321437))) (node (node (lf 106507) (lf 3293521) (lf 8191345269503022563398) (lf 106507)) (node (lf 12550791341) (lf 783718703803252776) (lf 12550791341) (lf 12550791341)) (node (lf 98531217821735768226848834) (lf 16577593424) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1884388) (lf 7231970430594467725324) (lf 1884388) (lf 1884388))) (node (node (lf 1261038683667218440) (lf 3391869) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 11216124835161333678120) (lf 138548129792120) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 123159329751184) (lf 1112496871911751728) (lf 123159329751184) (lf 123159329751184)) (node (lf 1859795) (lf 936856480001851406) (lf 1859795) (lf 1859795))) (node (node (lf 86441664369572614550798358) (lf 878307491057238046) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362543129) (lf 8412580091001303466042) (lf 4362543129) (lf 4362543129)) (node (lf 16846119067) (lf 8117197971152999383048) (lf 16846119067) (lf 16846119067)) (node (lf 16980353213) (lf 122060555403356) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1597603) (lf 3440943) (lf 7674728330355460833316) (lf 1597603)) (node (lf 125906229436549) (lf 1008922877850550356) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325179) (lf 1112511163147206668) (lf 17114325179) (lf 17114325179)) (node (lf 1843361) (lf 936825693675831308) (lf 1843361) (lf 1843361))) (node (node (lf 918828892453732493) (lf 3293533) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 59926403915789) (lf 94567664582700) (lf 59926403915789) (lf 59926403915789)) (node (lf 1477224663142137864) (lf 936847139119169562) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 68727060930661) (lf 8707854071681992327180) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 85232590957989897477251082) (lf 107214061830190) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864788446778294416) (lf 1008892085954936860) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1531287651155091538) (lf 891816088298897468) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16980549845) (lf 107762474844186) (lf 16980549845) (lf 16980549845))) (node (node (lf 35736342749213) (lf 107213658914856) (lf 35736342749213) (lf 35736342749213)) (node (lf 12685107355) (lf 2023475) (lf 12685107355) (lf 12685107355)) (node (lf 139103053766869) (lf 90169080578056) (lf 139103053766869) (lf 139103053766869)) (node (lf 17114833121) (lf 8191147086930162090010) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 1105927) (lf 3359035) (lf 7674728336952530599984) (lf 1105927)) (node (lf 15503581351) (lf 13087211632) (lf 15503581351) (lf 15503581351)) (node (lf 12953575601) (lf 120958292295694) (lf 12953575601) (lf 12953575601)) (node (lf 13134604257418382426180) (lf 6051225687487578062860) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 114910844559497) (lf 3457383) (lf 114910844559497) (lf 114910844559497)) (node (lf 130304812916909) (lf 102264245977146) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027432077) (lf 936836688792412192) (lf 14027432077) (lf 14027432077)) (node (lf 138554371571884) (lf 882790193923571726) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 33537319477261) (lf 878287699444989976) (lf 33537319477261) (lf 33537319477261)) (node (lf 846777897163571364) (lf 7084360464600666636328) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14430134471) (lf 1112518863486812228) (lf 14430134471) (lf 14430134471)) (node (lf 2056315) (lf 103365099356196) (lf 2056315) (lf 2056315))) (node (node (lf 106113677910169) (lf 1144021519279570988) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221977645) (lf 738665113665699848) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690034775) (lf 8707556831907562078216) (lf 53332690034775) (lf 53332690034775)) (node (lf 3547567) (lf 8707800036183045177370) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143286557491204) (lf 3293509) (lf 8707746011679214305340) (lf 9740205143286557491204)) (node (lf 11342766245) (lf 85771571626012) (lf 11342766245) (lf 11342766245)) (node (lf 1630403) (lf 12013928496) (lf 1630403) (lf 1630403)) (node (lf 130307497435301) (lf 8191075021639542636556) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5838675991) (lf 3506545) (lf 5838675991) (lf 5838675991)) (node (lf 12819243183) (lf 116557897203796) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 1112497970618089508) (lf 14966989007) (lf 14966989007)) (node (lf 1007733) (lf 882795691481792526) (lf 1007733) (lf 1007733))) (node (node (lf 990879889489084556) (lf 878296495806578716) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 2023609) (lf 9298023798844391161900) (lf 2023609) (lf 2023609)) (node (lf 15034122392) (lf 1112511168515915868) (lf 15034122392) (lf 15034122392)) (node (lf 68726792364093) (lf 114361826410556) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8265006124671624741008) (lf 1026927929504596020) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 103916399599773) (lf 1112511162878771208) (lf 103916399599773) (lf 103916399599773)) (node (lf 8265145767599913156766) (lf 8707601867903835865096) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244303) (lf 8191147090228696973344) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286739) (lf 3326241) (lf 6936768495413189017636) (lf 286739)) (node (lf 88255274414891845003001860) (lf 1135014321366990912) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523358271) (lf 1112496869495832588) (lf 8523358271) (lf 8523358271)) (node (lf 15101321377) (lf 8117504215927661133832) (lf 15101321377) (lf 15101321377))) (node (node (lf 1206980094170578948) (lf 3473749) (lf 8707854109065387671632) (lf 1206980094170578948)) (node (lf 12483674284) (lf 92368640999464) (lf 12483674284) (lf 12483674284)) (node (lf 98531217821735768159698950) (lf 16577691740) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1884328) (lf 7305793435686459179020) (lf 1884328) (lf 1884328))) (node (node (lf 10268893321) (lf 3359103) (lf 10268893321) (lf 10268893321)) (node (lf 97318524526737) (lf 711654510547943452) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107603027) (lf 1112503468981616688) (lf 6107603027) (lf 6107603027)) (node (lf 2007157) (lf 936857579513495566) (lf 2007157) (lf 2007157))) (node (node (lf 122606352326807) (lf 1026927928028200990) (lf 122606352326807) (lf 122606352326807)) (node (lf 8120639513) (lf 1008922871206674504) (lf 8120639513) (lf 8120639513)) (node (lf 53332555816989) (lf 720650709317566472) (lf 53332555816989) (lf 53332555816989)) (node (lf 1720444884832141374) (lf 7231844337501482516506) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 2483101701) (lf 3244337) (lf 7674737337554715590692) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 1135023667417153620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581121) (lf 1466382) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 84671790792716) (lf 7181475939) (lf 7181475939))) (node (node (lf 9961593097067773902854) (lf 3277151) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11879686285) (lf 864786795630952494) (lf 11879686285) (lf 11879686285)) (node (lf 876635) (lf 792721498770374688) (lf 876635) (lf 876635)) (node (lf 13429788193594314408036) (lf 11006148622) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 837756402579759250) (lf 13087408200) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 417827) (lf 756691606333358110) (lf 417827) (lf 417827)) (node (lf 14295916741) (lf 891820483057057843) (lf 14295916741) (lf 14295916741)) (node (lf 16443416757) (lf 122056126218266) (lf 16443416757) (lf 16443416757))) (node (node (lf 53330676293663) (lf 878297596391964716) (lf 53330676293663) (lf 53330676293663)) (node (lf 16845856923) (lf 1112466082901360648) (lf 16845856923) (lf 16845856923)) (node (lf 123709890928797) (lf 108860778528776) (lf 123709890928797) (lf 123709890928797)) (node (lf 17047716064) (lf 8117414153830718210074) (lf 17047716064) (lf 17047716064)))) (node (node (node (lf 2617368583) (lf 3277117) (lf 7674737344151785357360) (lf 2617368583)) (node (lf 22542605918217) (lf 711652313672171544) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557105825) (lf 129754385448974) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789637) (lf 7305604284502109274124) (lf 15369789637) (lf 15369789637))) (node (node (lf 936845489248239752) (lf 3391851) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 130303739076749) (lf 1026926277821235264) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906611405) (lf 1112510064977739808) (lf 15906611405) (lf 15906611405)) (node (lf 15503843503) (lf 1062934181702746126) (lf 15503843503) (lf 15503843503))) (node (node (lf 10478164998020239958042) (lf 878300893584719896) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1098981675319574692) (lf 837761897184313384) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14430036119) (lf 990900781685899334) (lf 14430036119) (lf 14430036119)) (node (lf 8523833403) (lf 120957285662756) (lf 8523833403) (lf 8523833403))) (node (node (lf 106113677893785) (lf 954870335063883822) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723839311901) (lf 1112496869227397128) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825498701855) (lf 7231844327605877866504) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227913) (lf 6493992592248802672672) (lf 3227913) (lf 3227913)))) (node (node (node (lf 92918464454791) (lf 3227975) (lf 8117459212916736180292) (lf 92918464454791)) (node (lf 101716705222821) (lf 774706006990356510) (lf 101716705222821) (lf 101716705222821)) (node (lf 55531042054213) (lf 12617932860) (lf 55531042054213) (lf 55531042054213)) (node (lf 1612353544697692230) (lf 7231862344203410636812) (lf 1612353544697692230) (lf 1612353544697692230))) (node (node (lf 10268893319) (lf 3506547) (lf 10268893319) (lf 10268893319)) (node (lf 26941189365801) (lf 1144031962760986710) (lf 26941189365801) (lf 26941189365801)) (node (lf 1827023) (lf 1112503468176310308) (lf 1827023) (lf 1827023)) (node (lf 811091) (lf 999889283538255886) (lf 811091) (lf 811091))) (node (node (lf 1302559) (lf 878307490923020316) (lf 1302559) (lf 1302559)) (node (lf 1564839) (lf 9298113870836938735660) (lf 1564839) (lf 1564839)) (node (lf 6241869851) (lf 1062971569863491678) (lf 6241869851) (lf 6241869851)) (node (lf 14020088513050138345532) (lf 108864805060676) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6644080675) (lf 1135014320561684532) (lf 6644080675) (lf 6644080675)) (node (lf 106115557138589) (lf 12013633548) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371950412022486253726) (lf 8117360100739585015816) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3391763) (lf 8117414157129253093408) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 8117360116132747804708) (lf 1204357)) (node (lf 125906229436579) (lf 123158389325896) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341871) (lf 1112497969007476748) (lf 8523341871) (lf 8523341871)) (node (lf 15101305041) (lf 8707854069482969071624) (lf 15101305041) (lf 15101305041))) (node (node (lf 95117487743109) (lf 3424599) (lf 95117487743109) (lf 95117487743109)) (node (lf 33538393350181) (lf 810742500590780460) (lf 33538393350181) (lf 33538393350181)) (node (lf 1035945575395639430) (lf 15839158380) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1630370142566047842) (lf 8707745985290935238668) (lf 1630370142566047842) (lf 1630370142566047842))) (node (node (lf 12416393353) (lf 3506559) (lf 12416393353) (lf 12416393353)) (node (lf 106114751766697) (lf 8264916049926136627228) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295916691) (lf 1112510066051481648) (lf 14295916691) (lf 14295916691)) (node (lf 8121131061) (lf 990906273405468686) (lf 8121131061) (lf 8121131061))) (node (node (lf 855771900802187414) (lf 878296496611885096) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12953526441) (lf 123153356161096) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057693) (lf 882780298318823432) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816735) (lf 7231862351899992031258) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 4630814725) (lf 3506485) (lf 8117504231320823922724) (lf 4630814725)) (node (lf 3154452519) (lf 1026943873429831776) (lf 3154452519) (lf 3154452519)) (node (lf 11806208975238779568176) (lf 98418102239246) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15504007331) (lf 103363488743436) (lf 15504007331) (lf 15504007331))) (node (node (lf 88520417976457) (lf 3490145) (lf 88520417976457) (lf 88520417976457)) (node (lf 15906218149) (lf 1035926880006225972) (lf 15906218149) (lf 15906218149)) (node (lf 1794253) (lf 846764698862321696) (lf 1794253) (lf 1794253)) (node (lf 13429788193594314358828) (lf 13288128526) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 981886983952621714) (lf 125357412974692) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1466531) (lf 774706004842872862) (lf 1466531) (lf 1466531)) (node (lf 16443416773) (lf 936856486645727300) (lf 16443416773) (lf 16443416773)) (node (lf 974951) (lf 103364830920736) (lf 974951) (lf 974951))) (node (node (lf 53330676293657) (lf 107213927022636) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738222026797) (lf 9127780360) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053652125) (lf 129751499767816) (lf 139103053652125) (lf 139103053652125)) (node (lf 17047486656) (lf 8191237158922709663770) (lf 17047486656) (lf 17047486656)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 8117504237917893689392) (lf 11208302727)) (node (lf 31338833158153) (lf 810733704497758236) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953526449) (lf 10737836064) (lf 12953526449) (lf 12953526449)) (node (lf 125909316706469) (lf 8707556834106585333772) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1204243) (lf 3244397) (lf 1204243) (lf 1204243)) (node (lf 26941189316623) (lf 123154966773832) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 1062937480976498720) (lf 1695823) (lf 1695823)) (node (lf 15436726446) (lf 882793492458504206) (lf 15436726446) (lf 15436726446))) (node (node (lf 103914386186381) (lf 1008913529116033048) (lf 103914386186381) (lf 103914386186381)) (node (lf 417831) (lf 7084360466799689891884) (lf 417831) (lf 417831)) (node (lf 14430150809) (lf 1112511167039520838) (lf 14430150809) (lf 14430150809)) (node (lf 16980598971) (lf 107763951239216) (lf 16980598971) (lf 16980598971))) (node (node (lf 106113677861009) (lf 107214061568046) (lf 106113677861009) (lf 106113677861009)) (node (lf 95509714830349899919622172) (lf 1112497968739041288) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 105784551419033653416149022) (lf 8191075019440519381000) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178765) (lf 7674584212968361459744) (lf 3178765) (lf 3178765)))) (node (node (node (lf 92919001325701) (lf 3490121) (lf 8191291225207982391364) (lf 92919001325701)) (node (lf 12416524453) (lf 963857191340261406) (lf 12416524453) (lf 12416524453)) (node (lf 11953940565910645915652) (lf 16577495108) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892579) (lf 8191093036038052151308) (lf 1892579) (lf 1892579))) (node (node (lf 10671546503) (lf 3424633) (lf 10671546503) (lf 10671546503)) (node (lf 62126769446959) (lf 1144037460319125600) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271052884099144) (lf 1112510065246175268) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2056437) (lf 936845484885409806) (lf 2056437) (lf 2056437))) (node (node (lf 18144022421519) (lf 1008913529384468508) (lf 18144022421519) (lf 18144022421519)) (node (lf 2023591) (lf 9298167914032467279916) (lf 2023591) (lf 2023591)) (node (lf 14967087323) (lf 5682227753418909384712) (lf 14967087323) (lf 14967087323)) (node (lf 16980599005) (lf 129755526299716) (lf 16980599005) (lf 16980599005))) (node (node (lf 1368227) (lf 1026927929907249210) (lf 1368227) (lf 1368227)) (node (lf 139101174472861) (lf 720652909616037900) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332689952801) (lf 7305757404690416893960) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473689) (lf 8191237162221244547104) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1335431) (lf 3457321) (lf 7305757420083579682852) (lf 1335431)) (node (lf 99517145063557) (lf 13087146056) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575583) (lf 1112503466565697548) (lf 12953575583) (lf 12953575583)) (node (lf 123709890896033) (lf 738667307118739468) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 112711552966797) (lf 3178845) (lf 112711552966797) (lf 112711552966797)) (node (lf 59927477755949) (lf 954857688666898476) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535120453641) (lf 1112492472388780058) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129722712109) (lf 8707754992490189996044) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 32437673631771) (lf 107212853870620) (lf 32437673631771) (lf 32437673631771)) (node (lf 864788446912544936) (lf 954848888547246108) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1744981) (lf 882808893070671932) (lf 1744981) (lf 1744981)) (node (lf 7852564565) (lf 87971265249306) (lf 7852564565) (lf 7852564565))) (node (node (lf 999903581619609750) (lf 878307491728326696) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 11585104751533025091634) (lf 138546787516488) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12839492374438441861148) (lf 999873890375286792) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114587327) (lf 8191093043734633545754) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 8707854084876131860516) (lf 11074117765)) (node (lf 11745435815) (lf 125357412712548) (lf 11745435815) (lf 11745435815)) (node (lf 11806208974138999439392) (lf 135802839924750) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 55531981545509) (lf 120955675049996) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 114909770817677) (lf 3539301) (lf 114909770817677) (lf 114909770817677)) (node (lf 103915728511141) (lf 954865385248292922) (lf 103915728511141) (lf 103915728511141)) (node (lf 119860593524930) (lf 882793495881351200) (lf 119860593524930) (lf 119860593524930)) (node (lf 139104127393965) (lf 15838576654) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 51129505521691) (lf 13087408240) (lf 51129505521691) (lf 51129505521691)) (node (lf 93091568025198314593337380) (lf 954849990474891294) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641470535) (lf 1112510067393658948) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023639) (lf 120957017227296) (lf 2023639) (lf 2023639))) (node (node (lf 10625756967207516209176) (lf 1026927928967725100) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 33539064504349) (lf 806232303356608520) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976811278492) (lf 7305604282303086018568) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3227907) (lf 8191246166121964421146) (lf 3227907) (lf 3227907)))) (node (node (node (lf 891803995751907463) (lf 3178821) (lf 8707854091473201627184) (lf 891803995751907463)) (node (lf 10920724719606218145800) (lf 954848892573876252) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1597507) (lf 11006271524) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 7231844329804901122060) (lf 16443547845) (lf 16443547845))) (node (node (lf 945853788618670227) (lf 3285391) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11879702695) (lf 138548129792072) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 846775147242684452) (lf 6375989319) (lf 6375989319)) (node (lf 202317723697232) (lf 999887084514967566) (lf 202317723697232) (lf 202317723697232))) (node (node (lf 121506840682637) (lf 1135014318682636312) (lf 121506840682637) (lf 121506840682637)) (node (lf 93696104730989123072213014) (lf 837764096207568940) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123159665344664) (lf 990906279244038224) (lf 123159665344664) (lf 123159665344664)) (node (lf 1144052860663316666) (lf 122057602613296) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 7084274890716363292816) (lf 878307492533633076) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115557187741) (lf 990890333439754248) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202833862815) (lf 7305649318299359805448) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293453) (lf 7231916398394055458848) (lf 3293453) (lf 3293453)))) (node (node (node (lf 756683911430455428) (lf 3178833) (lf 8707863109667572662340) (lf 756683911430455428)) (node (lf 11879653513) (lf 86871083253790) (lf 11879653513) (lf 11879653513)) (node (lf 1026932878448541828) (lf 16577511494) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15503777959) (lf 7674638245168773726220) (lf 15503777959) (lf 15503777959))) (node (node (lf 1253401) (lf 3539321) (lf 1253401) (lf 1253401)) (node (lf 62126769446953) (lf 126453501788262) (lf 62126769446953) (lf 62126769446953)) (node (lf 123159329751244) (lf 1062939679261089828) (lf 123159329751244) (lf 123159329751244)) (node (lf 2023651) (lf 882808885621522446) (lf 2023651) (lf 2023651))) (node (node (lf 34636696870927) (lf 1135014318951071772) (lf 34636696870927) (lf 34636696870927)) (node (lf 4362543157) (lf 1144008871808729132) (lf 4362543157) (lf 4362543157)) (node (lf 14967070931) (lf 6936606350433440595976) (lf 14967070931) (lf 14967070931)) (node (lf 16980549853) (lf 129755660517446) (lf 16980549853) (lf 16980549853))) (node (node (lf 55528088969251) (lf 1144021520219095098) (lf 55528088969251) (lf 55528088969251)) (node (lf 7084401006900703232156) (lf 1112479277309526028) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1585320401457250336) (lf 7674728314962298044424) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195163) (lf 8191246169420499304480) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 155655) (lf 3178785) (lf 8191345248612301635616) (lf 155655)) (node (lf 55528894341157) (lf 1026927930309902400) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592315) (lf 882782497342382092) (lf 4362592315) (lf 4362592315)) (node (lf 123710025212065) (lf 8117459179931387346952) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 122891) (lf 3342673) (lf 8707854103567829532742) (lf 122891)) (node (lf 12550774947) (lf 810740301567524904) (lf 12550774947) (lf 12550774947)) (node (lf 98530627489893313900199942) (lf 14764703795) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15436906664) (lf 7305757406889440149516) (lf 15436906664) (lf 15436906664))) (node (node (lf 10330428900450345598984) (lf 3416479) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11216124835161333661736) (lf 774702706307989528) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 123159329734800) (lf 891809487940640816) (lf 123159329734800) (lf 123159329734800)) (node (lf 1859763) (lf 990899676335603726) (lf 1859763) (lf 1859763))) (node (node (lf 88521357615255) (lf 107212987498526) (lf 88521357615255) (lf 88521357615255)) (node (lf 8120705081) (lf 954865383637680186) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956933029675162) (lf 8190984947447971807240) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104127525053) (lf 129757136912476) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 873787397950718084) (lf 3522863) (lf 8117450188125295378468) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 1026937276360065108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819226783) (lf 1062947927746248716) (lf 12819226783) (lf 12819226783)) (node (lf 15101206689) (lf 990868890009583628) (lf 15101206689) (lf 15101206689))) (node (node (lf 918828892453707908) (lf 3342685) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 59927477723149) (lf 94567664648236) (lf 59927477723149) (lf 59927477723149)) (node (lf 745551) (lf 738678303241830432) (lf 745551) (lf 745551)) (node (lf 62129722662957) (lf 8707863078881247084556) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 85232590957988797898440714) (lf 107214464483380) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1466419) (lf 1026906484464451612) (lf 1466419) (lf 1466419)) (node (lf 1531287650685304900) (lf 1112497972228702268) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16980549813) (lf 108861986488346) (lf 16980549813) (lf 16980549813))) (node (node (lf 53328528793629) (lf 107213658980392) (lf 53328528793629) (lf 53328528793629)) (node (lf 16845873339) (lf 630578718045208584) (lf 16845873339) (lf 16845873339)) (node (lf 121510733455517) (lf 96766150443016) (lf 121510733455517) (lf 121510733455517)) (node (lf 17114833089) (lf 8707655920994969059354) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 1006706695) (lf 3440955) (lf 8117450194722365145136) (lf 1006706695)) (node (lf 15503515783) (lf 138551552344176) (lf 15503515783) (lf 15503515783)) (node (lf 12953575585) (lf 135804450734094) (lf 12953575585) (lf 12953575585)) (node (lf 13134604257418382426148) (lf 6493947545257412608012) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 114910844690577) (lf 3506535) (lf 114910844690577) (lf 114910844690577)) (node (lf 130304007577741) (lf 102264246042682) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832738501) (lf 936847139521822752) (lf 14832738501) (lf 14832738501)) (node (lf 1135037413527748780) (lf 891797393312530446) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 51129505521677) (lf 878288798956634136) (lf 51129505521677) (lf 51129505521677)) (node (lf 9002857885867424759972) (lf 810740299420041256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134423) (lf 936857586157355078) (lf 14430134423) (lf 14430134423)) (node (lf 8523849851) (lf 107763145932836) (lf 8523849851) (lf 8523849851))) (node (node (lf 106113677910161) (lf 878300895061114926) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738221977629) (lf 1112479277041090568) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690034719) (lf 6051252706886319079432) (lf 53332690034719) (lf 53332690034719)) (node (lf 3383707) (lf 8191345245313766752282) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205152082650513412) (lf 3342661) (lf 8117459208518689669180) (lf 9740205152082650513412)) (node (lf 97318121824393) (lf 1134992877669023772) (lf 97318121824393) (lf 97318121824393)) (node (lf 1728707) (lf 11812134960) (lf 1728707) (lf 1728707)) (node (lf 134705543946405) (lf 8707583855704349605900) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 5838725143) (lf 3539313) (lf 5838725143) (lf 5838725143)) (node (lf 1433767) (lf 1135023663994601556) (lf 1433767) (lf 1433767)) (node (lf 1712335) (lf 936838887815667748) (lf 1712335) (lf 1712335)) (node (lf 1007715) (lf 891802890870751246) (lf 1007715) (lf 1007715))) (node (node (lf 990895282853224602) (lf 878297595318222876) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564851) (lf 94565516771372) (lf 1564851) (lf 1564851)) (node (lf 1794139) (lf 1062970470351863900) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675347548) (lf 120958896275516) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8265006124671490523280) (lf 1035935128759353396) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 139100906021037) (lf 1062947927477813256) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918371161194654) (lf 7231916385199915925512) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3260687) (lf 8707655924293503942688) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548883) (lf 3178789) (lf 7231916400593078714404) (lf 548883)) (node (lf 88255274414894044026257412) (lf 1144021520621748288) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228341791) (lf 891789696731340812) (lf 4228341791) (lf 4228341791)) (node (lf 15101321425) (lf 8191291192222633558024) (lf 15101321425) (lf 15101321425))) (node (node (lf 1206988890263601156) (lf 3490133) (lf 8707863122861712195676) (lf 1206988890263601156)) (node (lf 12483657890) (lf 1035920282936459304) (lf 12483657890) (lf 12483657890)) (node (lf 1035945575865442498) (lf 14899634270) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1867944) (lf 7674728317161321299980) (lf 1867944) (lf 1867944))) (node (node (lf 101715631349897) (lf 3383707) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751783081) (lf 7084306414808068325404) (lf 106114751783081) (lf 106114751783081)) (node (lf 5704933395) (lf 990888681219186736) (lf 5704933395) (lf 5704933395)) (node (lf 8389599349) (lf 990900775847247886) (lf 8389599349) (lf 8389599349))) (node (node (lf 122608365609119) (lf 107212987826206) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953526453) (lf 116555749425224) (lf 12953526453) (lf 12953526453)) (node (lf 51133398294557) (lf 738665108095483912) (lf 51133398294557) (lf 51133398294557)) (node (lf 1720444884563509310) (lf 7674566195271317061658) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 4630585349) (lf 3309873) (lf 8117459195324550135844) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 1144030866671910996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738222010417) (lf 2023438) (lf 35738222010417) (lf 35738222010417)) (node (lf 7181492323) (lf 87970325725196) (lf 7181492323) (lf 7181492323))) (node (node (lf 9961593105863866925062) (lf 3318163) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 15906250925) (lf 95667176210478) (lf 15906250925) (lf 15906250925)) (node (lf 12175328519692063621130) (lf 792721503333777440) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 13429734148749317144620) (lf 11811553294) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 981871590655615122) (lf 116561319952468) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 417811) (lf 774706002158518302) (lf 417811) (lf 417811)) (node (lf 121510330785989) (lf 891820490371940420) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 129752707727386) (lf 2023543) (lf 2023543))) (node (node (lf 35736342732825) (lf 878300894926897196) (lf 35736342732825) (lf 35736342732825)) (node (lf 9224227824150620029082) (lf 98415417606152) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218653) (lf 114358336749576) (lf 139103322218653) (lf 139103322218653)) (node (lf 17047716032) (lf 7305793443383040573466) (lf 17047716032) (lf 17047716032)))) (node (node (node (lf 4764852231) (lf 3309885) (lf 8117459201921619902512) (lf 4764852231)) (node (lf 26940786663433) (lf 83572548304920) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953559217) (lf 135805524606990) (lf 12953559217) (lf 12953559217)) (node (lf 15369789605) (lf 7674539165976971395084) (lf 15369789605) (lf 15369789605))) (node (node (lf 936845490254913676) (lf 3441003) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 130304812884109) (lf 105562780860480) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832738445) (lf 1112511164489383968) (lf 14832738445) (lf 14832738445)) (node (lf 17114456239) (lf 738678302235164686) (lf 17114456239) (lf 17114456239))) (node (node (lf 88521223397517) (lf 878307490654584856) (lf 88521223397517) (lf 88521223397517)) (node (lf 516153) (lf 864783494948585512) (lf 516153) (lf 516153)) (node (lf 118211661586583) (lf 990900777659367494) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255266875) (lf 122056797306916) (lf 8255266875) (lf 8255266875))) (node (node (lf 106113677893777) (lf 963877534318641198) (lf 106113677893777) (lf 106113677893777)) (node (lf 33538661785629) (lf 891787497708085256) (lf 33538661785629) (lf 33538661785629)) (node (lf 52232909938719) (lf 7305631303900850290696) (lf 52232909938719) (lf 52232909938719)) (node (lf 3260681) (lf 6936714450018637217824) (lf 3260681) (lf 3260681)))) (node (node (node (lf 92919001325703) (lf 3342663) (lf 8191246189211708604484) (lf 92919001325703)) (node (lf 97318121808009) (lf 783713206245113886) (lf 97318121808009) (lf 97318121808009)) (node (lf 11953940565910847266882) (lf 12617441340) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1612353544697692198) (lf 7305649320498383061004) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 14429659287) (lf 3252619) (lf 14429659287) (lf 14429659287)) (node (lf 62125695688749) (lf 123154966904928) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 990882084149420068) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 1062939679260966926) (lf 811059) (lf 811059))) (node (node (lf 18144022454295) (lf 107212853280796) (lf 18144022454295) (lf 18144022454295)) (node (lf 1564823) (lf 963864885774172204) (lf 1564823) (lf 1564823)) (node (lf 6376087635) (lf 1112518865231642718) (lf 6376087635) (lf 6376087635)) (node (lf 114852565098911132447113276) (lf 114362363281476) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11208532131) (lf 878307492936286266) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472885) (lf 16577036300) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843297) (lf 8191147077034557440008) (lf 1843297) (lf 1843297)) (node (lf 3375385) (lf 7305793446681575456800) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335429) (lf 3375401) (lf 8191147092427720228900) (lf 1335429)) (node (lf 99517413531813) (lf 125357412614216) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341855) (lf 936825693676134412) (lf 8523341855) (lf 8523341855)) (node (lf 1843421) (lf 8707863076682223829000) (lf 1843421) (lf 1843421))) (node (node (lf 95118293082253) (lf 3473751) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 837764098355052588) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466157489704943750) (lf 15838666860) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 7674737324360576057356) (lf 1941613) (lf 1941613))) (node (node (lf 828750302635278472) (lf 3539327) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 97318390276241) (lf 774704905331245084) (lf 97318390276241) (lf 97318390276241)) (node (lf 14698602707) (lf 1112511165563125808) (lf 14698602707) (lf 14698602707)) (node (lf 8389566565) (lf 999920069864292366) (lf 8389566565) (lf 8389566565))) (node (node (lf 999887088878043286) (lf 878297596123529256) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12953526425) (lf 1135030259721961544) (lf 12953526425) (lf 12953526425)) (node (lf 68725718556701) (lf 891787497707782152) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816703) (lf 7305649328194964455450) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 9463472261) (lf 3522869) (lf 8191291207615796346916) (lf 9463472261)) (node (lf 6912548903) (lf 123158389456992) (lf 6912548903) (lf 6912548903)) (node (lf 11806208975238779568160) (lf 135801497583630) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1035953273856082082) (lf 107761535320076) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 97316510998665) (lf 3514795) (lf 97316510998665) (lf 97316510998665)) (node (lf 12684992653) (lf 98965711093812) (lf 12684992653) (lf 12684992653)) (node (lf 1695939) (lf 1112492472791433248) (lf 1695939) (lf 1695939)) (node (lf 139104127590605) (lf 13959299086) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1286173) (lf 126456924602470) (lf 1286173) (lf 1286173)) (node (lf 1466515) (lf 9371720695450234617886) (lf 1466515) (lf 1466515)) (node (lf 134705007206597) (lf 990899676335603763) (lf 134705007206597) (lf 134705007206597)) (node (lf 974935) (lf 107762877497376) (lf 974935) (lf 974935))) (node (node (lf 10625612834976808796184) (lf 954870334929666092) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738222026781) (lf 16577003528) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811344076) (lf 6493947543058389352456) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16913268928) (lf 8707745992987516633114) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 8191291214212866113584) (lf 13355786375)) (node (lf 31339370061833) (lf 837755302262030364) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953526433) (lf 12013797408) (lf 12953526433) (lf 12953526433)) (node (lf 16443613413) (lf 6051252709085342334988) (lf 16443613413) (lf 16443613413))) (node (node (lf 10109185075051814371347) (lf 3260781) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 34637904994319) (lf 125353990062152) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465223) (lf 1112518861070893088) (lf 5436465223) (lf 5436465223)) (node (lf 17047339182) (lf 891800691847462926) (lf 17047339182) (lf 17047339182))) (node (node (lf 121506572230797) (lf 1026927927625547800) (lf 121506572230797) (lf 121506572230797)) (node (lf 516135) (lf 810742498443296812) (lf 516135) (lf 516135)) (node (lf 15101255833) (lf 1062958370958917683) (lf 15101255833) (lf 15101255833)) (node (lf 17114816731) (lf 108863462883376) (lf 17114816731) (lf 17114816731))) (node (node (lf 123705863905425) (lf 107214061633582) (lf 123705863905425) (lf 123705863905425)) (node (lf 95509714830349899516968988) (lf 936847137911209992) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 105785658228184424664121374) (lf 8707583853505326350344) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195149) (lf 8117306070738196004896) (lf 3195149) (lf 3195149)))) (node (node (node (lf 92919001391241) (lf 3162443) (lf 8707800059272789360708) (lf 92919001391241)) (node (lf 11342749833) (lf 1008893187614048286) (lf 11342749833) (lf 11342749833)) (node (lf 125908377247941) (lf 13288128563) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007367) (lf 8707601870102859120652) (lf 15504007367) (lf 15504007367))) (node (node (lf 14429708439) (lf 3449251) (lf 14429708439) (lf 14429708439)) (node (lf 35737416605737) (lf 125353990160484) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513271053890756686) (lf 999897534573559844) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2007267) (lf 990888681219162126) (lf 2007267) (lf 2007267))) (node (node (lf 34636831121423) (lf 1026927927893983260) (lf 34636831121423) (lf 34636831121423)) (node (lf 2023575) (lf 1026915280557473836) (lf 2023575) (lf 2023575)) (node (lf 14832853203) (lf 5903588682303826657288) (lf 14832853203) (lf 14832853203)) (node (lf 16980598973) (lf 114362497499206) (lf 16980598973) (lf 16980598973))) (node (node (lf 1859747) (lf 107214866874426) (lf 1859747) (lf 1859747)) (node (lf 139100905971885) (lf 806232303625043980) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332555735073) (lf 8117414143935113560072) (lf 53332555735073) (lf 53332555735073)) (node (lf 3490073) (lf 8707745996286051516448) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597575) (lf 3506473) (lf 8117414159328276348964) (lf 1597575)) (node (lf 125906229469349) (lf 13087211592) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114341567) (lf 990890333708189708) (lf 17114341567) (lf 17114341567)) (node (lf 15101304993) (lf 792710503452491788) (lf 15101304993) (lf 15101304993))) (node (node (lf 774704907479523460) (lf 3195229) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 59926672416781) (lf 1008900884195442732) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120437257) (lf 882803943590625306) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478821) (lf 8117504218126684389388) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 50029859659795) (lf 107212988088350) (lf 50029859659795) (lf 50029859659795)) (node (lf 797232803100295312) (lf 1008892084880998428) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 51132995625029) (lf 1112496872717058108) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852564533) (lf 90170288537626) (lf 7852564533) (lf 7852564533))) (node (node (lf 999903581552459926) (lf 107213658587176) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 94905178124558541550665754) (lf 1026937270790029396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492372788973043740) (lf 1062924286097997832) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114816735) (lf 7231916395095520575514) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 13221601413) (lf 3473719) (lf 8707863092075386617892) (lf 13221601413)) (node (lf 11342766215) (lf 125357412778084) (lf 11342766215) (lf 11342766215)) (node (lf 106115691421873) (lf 108863664209934) (lf 106115691421873) (lf 106115691421873)) (node (lf 64328745918533) (lf 122055186694156) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 114910844559501) (lf 3359079) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318390243469) (lf 1008908580776837178) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432133) (lf 1112496870838009888) (lf 14027432133) (lf 14027432133)) (node (lf 138554371768524) (lf 738675003700232206) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 33537051025421) (lf 13087408248) (lf 33537051025421) (lf 33537051025421)) (node (lf 11363716799950966136882) (lf 1008893185466564638) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12618104422856248672278) (lf 999906881429028932) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 206716307161204) (lf 122056528871456) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 88521357631633) (lf 107213927350316) (lf 88521357631633) (lf 88521357631633)) (node (lf 68723570860085) (lf 1112477078017802248) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298154428528259072156) (lf 7674539163777948139528) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3252619) (lf 8707755000186771390490) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 3195205) (lf 8707863098672456384560) (lf 1122313)) (node (lf 10920724719606218129416) (lf 1008892088102420508) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 565315) (lf 12013830180) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 7305631306099873546252) (lf 16443547813) (lf 16443547813))) (node (node (lf 1237015) (lf 3441009) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 1008922874427998292) (lf 12819243183) (lf 12819243183)) (node (lf 5302181903) (lf 882803944261713956) (lf 5302181903) (lf 5302181903)) (node (lf 202317723697200) (lf 1062937480237678606) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 121508719763613) (lf 1144021517937393688) (lf 121508719763613) (lf 121508719763613)) (node (lf 1515699) (lf 9297996777246626889772) (lf 1515699) (lf 1515699)) (node (lf 123159665344664) (lf 1112510068198965328) (lf 123159665344664) (lf 123159665344664)) (node (lf 2072701) (lf 129754184122416) (lf 2072701) (lf 2072701))) (node (node (lf 8264866511433774596240) (lf 107214463893556) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139101174472891) (lf 990866692798906376) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202699612375) (lf 7674584199774221926408) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326221) (lf 7305703374689027883040) (lf 3326221) (lf 3326221)))) (node (node (node (lf 756688309476966532) (lf 3211601) (lf 8117504250012521594950) (lf 756688309476966532)) (node (lf 12416524425) (lf 1134993977180651550) (lf 12416524425) (lf 12416524425)) (node (lf 1026937276495052932) (lf 13959299123) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504007367) (lf 8117360102938608271372) (lf 15504007367) (lf 15504007367))) (node (node (lf 18143619768329) (lf 3187075) (lf 18143619768329) (lf 18143619768329)) (node (lf 11215908654132681343016) (lf 9664659568) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1008921229322190992) (lf 1062947929356861476) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056419) (lf 891816085010481166) (lf 2056419) (lf 2056419))) (node (node (lf 52228882915343) (lf 1144021518205829148) (lf 52228882915343) (lf 52228882915343)) (node (lf 3825639449) (lf 8412580087702768582708) (lf 3825639449) (lf 3825639449)) (node (lf 16846151899) (lf 7231754255613330292744) (lf 16846151899) (lf 16846151899)) (node (lf 16980549821) (lf 120960238452816) (lf 16980549821) (lf 16980549821))) (node (node (lf 55528357404707) (lf 107215269199936) (lf 55528357404707) (lf 55528357404707)) (node (lf 9298023808194401697964) (lf 792710503654096908) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1585320401323032608) (lf 8117450172732132589576) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3277083) (lf 8707755003485306273824) (lf 3277083) (lf 3277083)))))))
set_option maxRecDepth 524288 in
private def p43241 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c414447e18866135425584a9060620ac414890111fe234c42587e10d620f547898e0b073613840239089015605b40b88fbf0b0212f40118134a3bf397c8d58ff91dae470405c88d311ae373c48088dd105621348e1830707ae092c129833923963f4a8eac1f1044d470e2708ffd085a1e6430787b49cbf477c85582eb0952397c21991f9120220ac18182d323861ac446b88dd109a47528e1ce9d23861f74457884f23ab47541ea51f9895612a446987d70d62024474e51f79202212a8fac39708b547ce8ca81e4a3e3130430e8502a3df0b4c2168302a3db007414851eba1123a6c8c78e08a3d3005409951e7898a235c46e88a309aa129c28185ef0c3616747fd51e39012478c0dd51e5a05a472e01e81f12395478e2f78502a3c3160409a51df9c72051479c50ab853a0a6c74e4e5f895647048558e5e8fbf21443ef51dd8a6216e28e1c4ab2385476e26c8f7aa3b30acc05351d78f261b5a405c8dd101547561cd91a9852246a414651d39202227a8e8c6b11ef9473e14880250979473646b90df0b39472e1598226a393182c2f451b98aea1e648dc51c7829216728e2c463099600fc330847ca31f00ac8c751c3828a02428dfc581025d41a62549089237e41a28e0c4a91ffe3fac8dfc29d0d6146f63eb88d309521ac47058e9d237700ac04751b98c0217a28c7c4a9231d46de39e87390bd946d625a84b123671cf439c85e2a36307c401351af8056019a8d6c3a5026146668cc84d72357136c75a47ff91ba1ffa8d4c1f105a1469e0f88290a34b15242f1519f8f3217a28ccd19f2331468e01d807ea3431ddc3bf870aa33f17bc25a84b10a9246228cec2b1233707c4115518fa31e023a8ccc4d909b63aea8cbc765054e052c35890aba1560242452c8d911494656223845706f1464e2599191866e0cd4013518fa1561ac28c6c6790925462e1258306905f22bc41751898f32178a8acc03322b1461e26880a6a30b133425e5091846e424246cc8af11b1460e26580a68bd7010423f45e78bd612e42f35181807611fa8bfc7470f1b1ccc3c6517d86620e4c1a4517b8fc223fc3e4517986c60d840cf487b90f612ba8bbc85f10fd45d60199173811e13cc8b8c7df10a2221a89ec08f0fb2019c3e6c8ef0f99243689e890ca2df2404469516da2360cfa1cfc32b023a0e7a8b5c32b073d45a64299167921e24328b2c57302fe048a8b1d157011d45863f1885f9202217a8afc07f01994576298847aa2b742bc3ea5159811a11c48abc7df10a2219a8aac86d11de1f928a9c7352121216642c885b121521164878844a2a30504792514f9e6e38dc09c8f24a29b192c385419b83360cfa890d121067d452e2a485e4a29304440f051478a561c2a895c731070244aa8a2c4290da92246398871321521d0489e8890a18309641ae90c1102d20de11a91328f8b1f1441b433f86520cfa8a1c9071111450689a8104a27f0cc41f7838f0e4e0d2289ec90f11e144ce1c58731226544ee898825c903b238c40e513990ae23d647b88f4a26f041c89ac7c311f50d36198834ca26709743a09131903a238c47c512f86620e3c1a4512d87161cc41948715040244ae3a0833d033720cc4794197832e0dbc0cd512992022022893cf2302823d9a892c7c510b1445e88b81068fe723dc3f95123912e231647188c4a243447408147f1920e1fc2474c7ef02051f1e3e388e90de1447e87f87eea23b20cc3f8511b90aa20ce483883290731f1c41c835c903723dc40d48bf921e22fa88cc10306ba43043f751178fe623dc42b48e191c6238288ac1471e39444e3a8870aa2231b5433d8378a21f1cac1a5510d822201fa885c49917a11fde0a081391e791f0e3e187f6a2130ccc39c87590e150d1e198834686970cc41a551078e960e76195839ca20b22fc48787eea207080c12c5101917e243c40b50ff921e224287ecd831afe12646c04b4983e20a2a0f7c1ef04912d162bd812e868b0cc41a24b0f961e2d141de8b48a1f70e1c1c08b44a1f31c943c450f788760d748608852a1eb00fc0504813807a204a879c399214e1e6c3da50f188aa11141bc50ef8a92124246ac8d510c323bc43050a3807e428a249c465092543b601f84cb014543ae15f80a2a1d300c414b808f0602439e3eb8901105543961cc90a6a1c70b8436a47bf811e1f643df886108e543863ed90df91ba228a86ec45f0c8211ca86dc45f0c8200d423945138a261c2a86cc2bb0d85435e4328815915e205286ac57d0e15432e2c084bc8a0f00c4283808f810a023a05fc017017e432a869c03504a6126c868c04900cd433e04380aea19b0abc54d50cb855a204a864c01d002e431e13e807ca18b14fc3788893120e23aa434c8ff10d1430e40889010f9543064878838a17f09bc03e50bd804a007433c8492a177013c05750b984ee01f285bc4c3216b139c28050b38faa42c647f87e0821304241bc50af91fe1fea856c7fd12021f8a855c8d9115e1f72409c4c50145141e10587d911de204a282c5050962141a1a9c35306b210da45ac8b7116942a6285853ea14f1cec1208378a14b10943ac83aea147132c23e50a1881606b421d509f84720b6284ec55101de159284dc62b0c8d426618b809705a1425e1be8329040e0f1419e509584f609a41bc509386fa0ecc21a50918c5619ba39fc7310e7d2c261be83851611) (q (ReplayFast.packedGroup 6 0x42408c9011021226645b8898911f22dc4474875916e21d2400c8b7100122e647188ba90e7238c43948af920e23aa41fc907107d035e48380d69153241c4824879920e22e234ac90f0d29208e4878822909f22bc42747bd91de1ef2436c8ef10d920f647f883c8f7323fc3dc487791fe22a2378c8ed0de11a5646586949083233c34a483f919a1a52257c879095d20f643b84ae86bb21041ae483b907e0d723f6c83d06b91eee41d835c81af1fb406b40118f7600423e0c7c100211ef63de80108f731ee400850bb89be021c85d518188c64602935c41522fd17ae23185eaa1f70e2c87d449788ca125a247c465091d2c261c38b088a37119c28d447b88c611ea06ec33701b90d261988348a12f1c7c84b449588ca1252248c465092118de234863688f3118c23c448188c6120223fc46308fd11f6231847ca17b13ac85e45518e7a154229bc4630a6d49a615a8b48a147118c85148dd8a3a16e2456c8dd1159499e0108287026549961548b48a4c7217c3e55261855208aa92fc271045514de02084c70a6e199c24051dd8c32477292ec4eb097948862bc9220a36300e48d851dd898e477292dc633004d4966274914aa4af193432e870aa48b02ec2679244a4ab114c921522d818248b2057c04f010e11843e587e310d6019403380ad015e121c0728413046a4302929c033054a19043df52518eaa0a3a927c0870f961f8c03280ad01fa05b40ef524380a6490a926c44324970b9419152498cd61a22923c0bb099e0574922c2ad014948e60429238a47b02d491e524380aa0de2860d1af00ca0e2486052418ebe18e435a523f86ba20f447b882505b1181e27685750c0e1792880d10104b1235646a86aea47b133c0ae923b806e0282918c499006648c427a5239805648e23e9c8510fa548e6918922ea46f14ec91ac0fd0ab948ce0a98b44a46321fc3eb808ca45f127427a522d8222020e13e80818102004c041522b88c6131c298804108f548a6170828aa44f1d942ce5225809246ba118c27506f108a611880170451488e3918788a44315dc385521f84fe0de28f7c5e30abe15fc87c4f8f9f1e05148f74f8f9cc204fc7c7512985a60bfa421c35d10b6210a3fec9010ff9228e1ca845a913f44a444f47cf8f9e228a872c5650d1e4394342515d88c6131c01d915c9f5b118c25f847a9f173e2c72d8e49027a3a227c5cf8b0272051c7d64f8b9fda05047c5521d8f961f5e48087d6a437118c020847ca4330a44852c3332149218e45188dd10c5485e3b286b0a42718842814f91883a484c0ce4e51872e480408b43af8666108c1d74e439c86051409d81491ca1390e7c8814b0286390a7c8ce63027e3e424d6c99513660bc44d651cd8952129c3b291cca42b0ccc1d7521386c6116a908c4330605483e15990eca41b0acc905c1f1051d230e47b88c2a413052c7bf483190a220c2903c5110e1547368e686b091d723ac378406b80d6137c26b8eb6a3ff00741154805916e20128f7c13b1c9d1f3e46e87ce80d701ac7b151e58b3647068e9887e91a7234c480887ea3571ecc855d1ef0dad02a623184c7097901ae054875f238247fc85584e123ca183c8d5406980d6000403452058a3a1592901c0fd03c948061b7845aa3ff470430a91c10982135427e51fd901606f28fcc8f51165225647b8894a3d707c411651e783ee009a8e0d1c11eed479684287652111478e3af91df8f32182c3d651c18152136c8e090aaa3931e648e451c1a382476a8e8c6170b79473e443880d90a220328e0c0a90ebe18148d5c7990f5942ae78987651e1d222621981ba9027073c3db47f188c600ec23e44ab8fe22222054cf63235602a42558293052a0a748559083206602f440944ab9d6a13847bd80a9238212ac26280bd09aa470e3088502a38346ac7bb51bd8b0204c28cfc1f70521463e309919ea0d31e8c2f446f78dee1bfc3c444ab815246ac7bb84ab1f7f189c28248d78eaa0a42255c0a923563ddc06184ab09c247ac8de89011056135446b830305a6397e3cc86d691af46ac0548f77095613848f58611085a212e3cc87b489573c4c711918f1b2d02a68d58e5f015204dc2558295053a420c81984c5109912ae05481371cbe46ac26a84ab027605244258f77098a02847938f79003223462bd84bc909702a42558433026e397c8d584a91eee131405c884d109647fc183484d807a47623f0c4690e1512ae05481371cbe46ac7fc8ed7238213144698901105612ac6e7803701720282255d1c306060c1c169825323f63f4a054c0a9053a3df2054c4a911a246ac72f84ab0fc23efc16984331d6a02a442684c509aa478a426c4330952420c35888d311ae240446e8809105621340db830707aa0f5c07e824b07360ce48f2829104a6007400b80791c093efe21984a90606212e468882a8fc312ac72f91ab1ff2479c8e044ab9cbe46ac26a84a923be10cc7bb84c501721f8416991f909c202a425591d11202234c42586b120d20f547df839b0b02473a8e8c433095220ac18391fd0d62235c46e884d24020f52255c4a90956234648088d323a11fee07e8062895710cc25584a9094e20ac18391fd0d62234447f87fb024a48061cd828d056647fe7a482531b5947f67058253206647ee1598b48a3f312a47898d970d62234c46b890111ba20ac426830707aa094c1cd8ee70566) (ReplayFast.packedGroup 6 0x4f4624d802f27a14f6e3aa9214a187430c10553d98c72428a9ebc4d12611435e86b820aa7ab092c18f53d38fa6019a96ed2dd08e54f46869864125454f3e42f8472a79b15fc25e53cb806a190423a53c9809e137c05653c78a9a12429e2c221068d4f0e2ea853b09214f0602b88baa74b00dc9d253bf899e055c05053bd87021d0245dc46511754eee28e8470a77305b491753b78a92156a9dac8a90ed14ece05b937b858e028a331c1790be64dea328c5850b061944331870aa763043c9b993af8fd6229a9d6c171245d4eae265884ca7530ab405353a7807e132c9d2c0b7055a028a9d1c03f09964e86298847aa73f1334361539d8c72141a90fc26b243d4e6e08a810d06f14a7e2b6938b0be642bc94f53998aea46129cbc46d140d4e5630085b8821f17cc08753938f961f5c92953918fbe023a9c7c215004d4e36125868ea71705cc2b98122a713185c2db531789924c5a378c88f0de12236285862b0a4a191c45c888ca20308dc88088ca9127142c29f85252286224a9c1c07b270601fa9c3c843113614fc3c7856b0b354e162b681710ffe048a9c1c27d019d4e0600e822c84bb20e440b825ca6ff0404421889aa4bb119492e537d82da02b29bdd37303724de640587e6a6ef196423c537580b60de29b9c4e102f202b29b8c5430a354dbe02784df02e204e49b6c0ad216602329b5d249091949860f89260a62f199498b5369808e01929b3d34d01194d76268935ca6cb19648515363806e02d405053618cf21a229afc4d1059a00f4053535d8576029a9adc4d101760b1c0525359852e023a9abc1f70c6d4d5630c87810b794d4e9a590baa6a313840bf80b0a69f023c9a6d15708e54d2e3f193498fae023a9a3c7810d894d16244934385a619ac36a53418ebe166299fd22109794cf631c8472a677118c26484bca67316141d68132a66f13848ac5335855e1b0a998c4c926614c3e270930e83e707cc33b8636a667008411553318cca486a989c29704a64c4c912532f84e21a3a996d0b125a74b4c85d532b89124ca68aa90baa64f0a5c1299325a37648748d75323855e0a2a990c11303cd4c7e2c1870aa63b18ac11b866f0e3a4c6e46088790c8d4c6626686570c9648842de85b90ef2451a988d31101194c5e16086c2a62b0a5c8699313a43a46ea96dc85f0f9a4b6c8dd53118fb21f34032530f82fe02b2986c2b50d854c2e2688037016a4c2615d80a2a60f0abc13e831ea5af0ad40f8827725ad4c163359303891a4c0629d8562a5ff14ec2ae52fd899219643f852fba16642ea97cc2af25994b2601d92c8a5ef1dec38552f5899a4bce3c086bea5e31f8c3eb8090a5df18943db514d8cae4532976d2e708e54bae25886c29077231441d52e9a42a1d5436252e78c721b0a972c39106914b8e29685350e15049e2b68126821f15a42cd4109821e0422970c7df01194b7e23892dd90d2217296dc0330936489496cc20308e54b5e01c865b04554b5632d86c2a5a70b4c93452d188424852967c86b0fae0232966c4c90cb21b0a965c03d057e027a964c05700f54b1e3cc86d0a58b18942b252c38eb60eba960c379257f03c407a8026a57b42c405647ff8ffe1f9c05652bb8936122295cc7290a714ade05d82ad256a005c04f52b5855a48a2959c679091d4ac623e847b255f14b4394864d0e15432e27690caa55b172c24652ab85a6433a954c057004d4a9e2aa8490a54b152424750ada41a2d24169839b219e42b40935203885a480a951d26308e54a860888080a53700f494d529f913a166a94ec0bb25314a6e159809ea1eb132c87a5299855a43b294bc14101214a561708322a31f07cc8c752938a764a463128562a51f0b8436b528d8bde4a2e0888564a51314ec2ad5287915e2302942c0c104fa0c8a941c6d90bce4a06335927f8a76123293ec56d024949ee42489168d631ac493cc4ad0b3949de00b828a8ccf1954333870aa4eb060442152738cd61a12938c4590f6d49be2c088e2a4db1fb4488525588864952929c02b011948e627586790da948be02380aca3730a7c8dd51b189d612428c7c64f231b19d431b516585a646a28acc047219d452e0888562a2570de4124c67b049143ce0478001219d43be13b807ea18305fc46690a9800e02b284ec26704f20de2849c0470faa42c4867506989d241a2848c05708ca46c2834c5752295397e01590c0921f03bc8794907810a45623dfc0330f7d241639e909c9203135c91c48ff89ae48ba47bc715225523be22f925291db188427e48eb89da397a471c4ed231d233e2769068919b02248b248cb8e6a424245dc4e921dd19c639a86708ce71cd4339466d8e6a19b2337c7350cdd11c622f847088eb117c23a446f88be11ba239c45f08e514fe39b853e8f1f1cdc85447438e621d0a3a0c7310e81150639b85408e671ccc3c747918e661e42246c46109190e8619583a08243022409041278112049a092c08902491216230848489171184245448988c21222091c089024502c604380b0867b0ca419e434186520d02055c087015502ce04380b2815b021c056448788c2121a45bc40721250236042808c812302140484093810a024a445c4eb2319216e27691b89093216c424482790b6209a410c85b10411fe642d87f88fdb23dc3f6485191ee222a3e0c8510f811fae42887ea895f240425740119202))) (q (ReplayFast.packedGroup 6 0x53763259220a6cf00cc9b354b18cf21a32961c0f3004d479e33c8684a0830cd40fb92208f6708648cf4223a14a51843d9421d8aee15ec25d853101ba010c013421989721cec39c86d880e715ec2ba822322f252c40398219258611443c2840523ce16ec10e90218e5a0d2a10cc0730aea15ec1119179096a1624147828d298a005c19a81f103ee0b8417491e7033e0ddc1a292210efa53ac36287b7038e08645548aa51542294c54a8aa70d4a0e04a6e421984323a2ca6f900d854e0a948064e8b850e41041509018850f0a6c14b9020843338cca6f8e8b01eb0a5473b4073a96215d42bd822301ea01cca71877d29ea1eda039c5750af6088ca5880f522f212d400b821929ce0a440cf82e705c20dac1bb828126c601cc0f3845105a21e04a6b864b29d6488207ad17909764b0c21183db050e0ac4155819f03ce0dcc07a80f1050201cc01354b1844615ec2ba84bb296253cca778423050e4afc0cf54efa9e652c411194ef29c715ec2ba84bb29c6067c1bb80f501e2467c1418026a9eb15ec2ba84b50976071c228844708b202840cf837701ea03c401381f105060b448cf94eb29ad53cea5882230af615d48f392c3051e0a3419a81f705d2067c1bb94f0a3cf15ec2ba84bb08a21e1420284030b760cc43968423033e0ddc07a80f123ce4882a58d4b108a253b63c287b6a96353b4a5882230aea15ec00b94e7033e0ddc1b592c305221b2c9ab94f1a44253be3be85330b7553b611185750af6005ca73819f06ee0daca7592210c621a32a75c77d0e5216eaa58c2230aea15ec00b94e7033e0ddc1b584b90da21eb43be94b0a9d3011c05554e7884e108c14854e58a664882a71c371084e467a2d2c4db016102ce02784df0165088e2d285bb0a66088aa70c4db09e9537e14f8299053a39aaa6bc4b50d7d088e2d281e108b2077c25a82230d8a0aeca6b84b529594ef638a93bca9bb1c6c1e9833f0ee21f1448554db91ea237aa6cc8451205535e06694cf096a1afc2bb85750c9651ac910836b29ab15442b154d38066458c23854d189ae13d2a67c4b9299b1cec39c86d0a997013c0238de8a99300b4a63c04700cd531625a80a72987005c14754c1827e0242a5ec0590925088e0f094bd0b4a077c11185628f7f117c3df54bf89760dac02e9190a2c3458485d53f9860601ac41793f884471eb439c857b0af21144a3084590aee15d425d94c10aa20dac07c80f3244207dc1478637004e088ca5f54c18af615e4228946108b2115c25c86d505ce51ac34690bd0d0a0a0410d828ea97f025416854bd8e760784228857b0af251842d294b9233d52ee85890baa33f0a448cf8335244152e636587ac8b4b16942b254b7989a42ec6ac54b5a48601faa59c015002603eaa58c675244152be3ea808ea95b139c27e54ab8db613daa54c69b10794af602392bd0fa9529e357863908fd52960a89484a9471a7441e54a182da1792a4fc037016a01eaa4ed0e10b35526e2b484d9095d52663ec87d710c221fc23884f30a3a17bc2dd5497809e12222e0ce5f237516ee2dd84b50b81525609c829f0121524e07a80eb00f55246019941ea76700dc9d9548f809e121aa46c58103161792a45c2bb051d218e431859ea91345c427b4e5f8056011c8ac80ad235e019420980e305da08d472f548789325012a42c4b529070e94a40c13328ff0084147547d8092121aa3dd17708e151e60a0947780660232a3ac3a502654ece26893b2a8e71c4439f547180c244caa37c0e30356041a3a9c7530979070e0e1819ca8db10543c6546b80ae222aa34c49909e5519e267815d0b71519622f849f0f7d518e38a8740a8c3106490a545f8e32165c3b5545d8e320e141e4833ea8b71c4c0819459a26a1d02a2bc7270eaa48541b0842124d20d1aa2ac72521f2132429c4437881610daa29c3f922f90ebe09483aea8a30e1c3a0944fa27210daa26c6250abd512e254888109e9512636d88fea88f136c27a940d219d511626184fca887021c0bf857327ce02b2880c0bb014943763ec87d710c243748808472a88315d427684bca4bf01040f8866124bd50fe018943d854a023aa1dc001011950e62f885690ba550ce279824d01ca50caa1bd3fd11fd4fee0a393fb28094ffe30b93fea86b1d7c36254338be250c2875c03d21d550c636f88df112b230c44a942f8cde1bb429f510180921f2c435806500ce12241c491009033096440c8646a85b0124017845f0f9621ac43f8065090e13cc07f85f50362023448387d91126218438e8472a8531864a14542b8af616e2a14c4590f021eda40cc87910314df69be81e0a84f1d0489c8434a84b18148c45423a84245c4a0254218056507e0a3808ca83b500c279541b8af604caa0cc11302160de28c4c4ed2311505e95e87c8a82b1ef43ec541388b2079aa08c4590649503e95e887ca81b1fac443540b89da182c3cc816d0bd1502643e90b1245d501e0b880aca80b17dc27954038fa6221a3ddc01101af035c3dd54018f32179a9ffc7810b6d4ff64368880a7f745c404653f9910a13d29fbd171011d4fd62b684aea7e70c0405893f1a16220a29f7c82f060d4fb6270817901614fae85893c8a7d3006c03f53e78fd621ea9f2c02f09be126c91793e3a2c211ca9f0c13710994f1639593c4a77342c49dc53df88e6219443388150fa6082c9eec00900cd) (q (ReplayFast.packedGroup 6 0x1c7c19f4e439c863e2aafbc5cb2a5557d6396917cabe708e48a955f18e2257be1c58740abdb0e3454d511781c60e1488b8436abd720543ee808ea20f211488355e991c21b7aaf3c383284f1c54a1355e58e1e1d02af1c71b067d0cf638a833cabc31c9c1a355df8e8e1e4295ed2bd24a5214e42991670f1950f645488f2a6a350349a85157806650f48ab93caa8a31c3ca2855dd8f0a16f2aedc74d0f214e4e01580472726019aaecc3910e56087c1a555d78c724d9a9a2c4df26895756396912eaba71e0c36255d18f9a018aae7c7870d8957364998026ab2b01f4a49921ea1cf0c1c8738090916356542ea47eb8fd622c2ae5c0b127e20c0aae4c147012104860b8813901621f8c3eb87fd011a000c090434380720d0c1398226a0cb419414d8e94ab8f0adc3d955c5852a4842ae1c1612b4d57060ab80a6ab7f0a6c0a58090ab7b00c49ac55bb84ca19f40f755b98af651d28d6c57b02b246b2adbc253052e0c1aadac34304ea089aad9c2d323f52d962708b64ab634fc418055af856e0292ad3c03d2b4d56b63858469288156ae15b80a6ab5317dc27b55a78592029aad2c3990501568e3ba870aab1f012424e958eab430dcc140558fab1e23faacfc39306894a9627492a4ab3b0304950559b8a76125a8e0d1c10b3954668ac8235008e02b4015806501c6104ca8c404b809605d40565417a82e0192accc16d085a06ea8ffc01323fd498601c9260ab2f015c249559591621fac056559385120084099559189b6011c27a958fa806019aac6c49d11fe500c912558b8ada05c40925589826a0084144558781b2061c09750ad856642b2ac2c2b72b07056c04f558182922222abfc2b1169155f62c091c989da4722abdd0e1012155e61659552aaef0f8c11455758be2466626c84f689f313d48cc84f8a85b135ca165573896a1b0aab8c32b081e210aab7c4170e6555b60bc8282aad705dc9175569874a0a32aabc4df2aad559e15a920aaacb196c2689563859a1b0a9a2c04f216221a49a290cea5d30a2c14782df25d1558626882cf0149048e2b6813d0245557e01b9524aabb05242f98569244d234e46986aeaab700bc24f8470aab300cc2384b558a622d52943c62b0d264a1c8a953c38ad221dc85885f326e605e402293c2aaaf21a4858804f291e02b4a50c53b294155560238e5f040646baaa9c1f1074a0a3a27fc4e30c2a13faaa8c0490911553e14f808eaa9b48842db48dd826e2372aa5c4c111d955263048504aa8f188428255458cb61b02aa1c6210ac955060a392e18b3a4b84453553f81fa079aa9ec609276d54ee06d851aaa73456c04655378f061b02a9ac44904da0c92a4ed49d012154ce2ba93ff899a4ffaa98c2f5037554be9e08f76aa5b0dfc081552b81ce1e3a294c5910e3214a2a94c02101b2549ea73819ca6eb01649ba5525899611eaa15c1572855548e03b8399022d548686087d4aa3f15942ad80ef21ca1a3c1b08077022d5476267884caa37127c02384db0faa1f6485887cd219e02b4033950501c6104c11a951987124462a8bc13f2181120601f8480aa2b011c26d941da83a0192a89c9050ab55446024849b00c9543e1388228aa1b09648988740a3d747ac1685463868220cca31550b8a161492a31c8f328c55426189828aaa0f011c26d922f22f65412a79c13928ed4ace27592b2a9c70c6c34754bf90f223ca1ebc203040a0f5aa5cc49f09e54e060099380a42b137ca47519f89b613ca5b2c17f245d2d7e01e8b5b8566028a5acc2a101252d56263847896a7296c52e846d14c12a6e38987408f67133c0b080a68aef2a7c2788a9a8507011ca0b8066843b3a2c74140958efa1eda039c07316ca2d641d98b5e80e701cc5ad83bf16a901ce1dc83c916a5010e10e80430efa01cc8c794b880e7010c3c2877d050601cc3c085790af60b4404a94cf20810a0e2bd84b905c21ecc85286d6812b4854145407380861e142bc857b00e6518485287b480e7010c3be821d00e61ecc17380950e761b2ca8687b4812b15d42bd807300861df43d982e90aee16a4a628283043a12e4a6786d10f4e078c04a95072a0115de075819e844700bc95195048087087403985790af612d42bb85a72a16010c4269021233e088c3db81d50142005c14882e702164654938c7390f59467e22895088087010c22887b68087542c2bb94bf043a01cc2bc857b096a088c93886c5056a53cca678729233e4104a7194f90086541a938c07324e215ec2bc82230f6e08748d482e7299e54360859194aa17044c0395509856e1012a5fc531297d209e41388c8a97f15dc10e877d297d541e25d80ed81da03a40135501822653e2a5fd4f52973533c910521585c20ba41689215051d15de03985bb039a1eda10ec0730222540437d83330f660b8419a828f096a12e410e8531274248aca7b8013007e0b44249878129710876a80833506d20dac2bb85750aa20174a5f8041007e08742ad5501896a52b4039950106661bec3d982d301fa320461684db008e433c3f287cd18e6541624f802f00c9540e15b8f64aa0301cc0888bb2a9ff00cc04754fd89b6433aa7dc78505a153e617382e906f153de0af87850b7553d632694eea9e71e04a6b54ef8cea4d5aa71c2e705d20422860d0af2162138486054598fae21fc27a4107a8b2041aa2dc38d28b501ce03985a70ac9) (ReplayFast.packedGroup 6 0x4f42cd568dad1a185c3ba877d228e50aaae0c4cf2b815a860b08f64849307d4124569fa7361592b4ec26b2d3719ec346569583e25a52118c26504615a6606c8134ad2f147407e8560ad2b0e941588288ad2719ec0f754c591b21aca415c82b060d47a615b83a502aa5214a6291e9014d20ae8b7882aad23055cb47c57b02615a36267815729cb185ca72568b8c2e50aa0ccc1590b7504ae211812b0331234e4699198913f05242f9955d113e22225d2c4cf174953962de94e50b755a260a281baad0f051479d51158fee4454795538f844a4e3a999c01526655a1601981412d06438404956838ada05042ce5681828a59f2202c44d080959fe25a86c4acfb3cf40a58f34acf704fc6d04dc38ada15a46e1567988a609ec19256778f0e1b02b3ac0332ce74fdc27a56718e76125ab37c2c519814cfe266933eacdb051c087566b89621b12b34c7bd2c05599e07e824b00d159962b981730249598e2ce85a1094e11b42795661866e0ccc0994c2ba4c6556a074c0e91855597e24c94d0acbb10b431281e0acb71cac8be531f8b0a4c7a968c28f25a20a2a1f1c22f07c61b1ab2cc51d27fd46662fa9198acab21fcaba5653a9120232b25c019004a089aaf5c72b068d579e39e80f706f1576e1ff81290809575639d8686ab871ee43e4558b8d060c72ab6c03309321ef4a685553ac2621f28bbc47322ee589286bc03521ad510e2709442a70b04f49c2552985fa579a879c4db21e5445e0d49116aa4b1384ab65487aa52065a468c4cf11a1515626b94868447127c11145b18b62515294fc13d253d4b1e27692c6a32f02148cb548f89be523aa7bc13d2b1553063888740a92f0a9ca60500d853e4032143c29f050d010e30f80428387109c0e148f7865223da19ec3810679515e26f9496a8a71044aed53718562554a9acc61f29ed497e154925e87c70f8ca2b52f38afa4dc2937c18b24dd235646a8472a5cf133cae152d387da5752864c03f2a4912062658480a0430e4c8104c878e4e514a63fc7bd09e931ae2268324974b15ec92e47bda2ee11ca375c4cd268d0c9e13e822b8cb61a3a106c4e908ca4e62074d0c917625964019845f010e0cbc196804f0f7a1f94074820d25a63172074d0c91762083462e8039174a00cc22f8087065e0c9c1968c930dd60a4c14f82a718c631ac13781f1068658fc11592430c7203a463b804f0f7221742398499217e31fa074cba5064e4244921826f007201fc07483790cfa0b740f746eba1922ec4019845f010e0cbc196808f0faa1ee40279658841b00cc1068c930c820a94af586ea841b083464384cd0066592c63582a125e6318c15795eb054200cc196832925ce083a979d64b18d60a841068c87099a00cc196832926b21f7440a820f0c724bcab25c20d190e5916266878728ff0ae436250c9841a321c019845f010e0cbc19680470f721f548dd829328fe317415282a1219151fea3f926518c551fe22f8033010e0cbc19680470f721f548dd8293041a321cb22829b2193324c6358cc1899a573a650c2770101315606290c8979f0e94a3f812c8dd70a94b25420d841a1bacb2c46ef818a431a375c20d2caa117c043804f282a051c62a835581863efa106c03308be021c197832d041a013c26f87b9282a1f54047835509362ec21aac32d08be0cbc008886b0f7221743e086eb06aa1bbc23884730912163c337887b11821a8441f420daca65954019845f010e0cbc196820d19422f3c02387b9282a1f5409b814b028e023c6908cc10526188ca4294ac841b5954043888b2cb6139c019845f065e0c9c19680450f72203c10693750cf24512106c32d065219e4342868d0c72092c13a820d18b9596e39e92b2a17f00e485f565785c20c82b2acc7f2cae5954b2cd46b18ed595e26d803308be021c197832d009e12643dc941510ba21f4238859309e5595663f8bb109b600cc22f8087065e0cb402387b9282a217443e955b0b2652e2b29c14128f2456c093565185c255a2093c32f0656049aa0ac32f065a00cca0a9476a28b4514368564f90ba11cab26c75f0d69592e19683290062083a46ed55911ba51dab24c45f120d591e26d845f010e0cbc1968047093e00bc27a87c1110d460e01f9182ac8b0cbc19694152a9d590e0249504ac83135c24e9550ac7b062cb1e563f85560e8c16f8288ac7b16040a8812ea17f031485f44ff898213fab1dc66b24fe1792b1cc16b14a558de9cd807eac6b0a7cb19d5a922e25722b18c4e3092158be012828aac5b126486d562b806e0ab405b809eac5349ec2eb562785a64562927c047249d589626c85f109e5588e2a492b2ac071364b015621808e4dca96ac5690b390b0616092d48fc3119c3f0561f805a094cac7561da3a645bc2cd84ad0d5d586ead990baac334d143e453d585a64f52b0bd0bd245158562a9848eac2711842b484dd107958463359550ac1f15ec0a991dcac1b19645aa560b8ad2167ab04c4e12785581e01d847aa743131c9d0540989b65024a02560590ba219c43090b10fa62204867806705e613d2a15c4cf2855435e86b8472ac0717d4279548f8936523a458c17909c217cc2b488b0ac0315242ae55ff89b65012afec4e1015957ee28e9558a7a74f4c43351c389ca470a93dc4110e9a0e7493d878cabf3152c2f246cf8d9e12f2932c2e124c93e2e3a5876a8e3f)))) (q (q (ReplayFast.packedGroup 6 0x139c8f85773854a0a9c77157718f9a397abb7d4190ac55db642f887d110211cc85887cd2aa95dae3e587e31cbd5da62f7919ead635ac44635767895a1662bafc2a9063d37e62b48df8a1bb00cc86e563d8a9606342f353338c724cccb1e5759806611cc31c919ca777052c75c50dd89be43729a7d1bb243a4da294ac639269d2f6e39c87b4978b136cb39450d831605441d291bc880b14749ac4269a45a499494a840508b21a5c235862717b22f5c31287b70a1a1ed43a882690f364254a0c85650ac61c9428880f70e1607940fb83172451243e2758679296252f4bac9094880b499494a84050932243c15297511bb9243e22c803308d6023c3ec8861121e09a413d86250d2e11ac3db87b50e721e6c5e28ddd17a24f2ca0c9204978b19e4445868526ea1c8c3838668921f116434b850d8c4a5d843db4405a4ca4a542868bc511de09ec22c8bdb1bc2187c04a890f05260a9c6ec815f0f0a0d2c202490f91de2f6c6f0861f17861efca6986390a3a15942ad890f0d092f6e47784db0066021422f86251096378c2b496250be221fc8ba885f095e1a842394bc5a4ca4a54baf450da4ca4a54286975e9783217c9dd93588a1b1164bb38bdb0c3e116426d9751006659cc4778bc1178a3774286884b1bc52f6e22c8bdb2ecf0a4cbb2c2e106395d7e4778d8ea8f75064948537d8a8a156a98fd31f02692f7ea3d84f497b700cc042845f09b6023c8ba96730f7e534c3ea85ef0d3218e441e858b17be2f6c42586871c2619e42868e06a52b189c9be9295093e5d7c9329765054a3d2abb2d265008e116434b803308d646ec3ec87cd0c4a1edcbb0824b00c603f42b292910e4a5d8e2888538aec35d5c391868eaebf4a5424f86271d6d4a56313845924ca4a54477975f2eba3d2abafc047006646eca6987d90f9a0194badc0fd2e314a5693292952eab0a94756537d8c4e116430f937d054e5d5424f975aaeab4df4153861f0c4e1164baa975b2ebb011c149803327c60b4c18e824b2b22019c35392a2aeb753b47b253e3808e00cc26d944722b21a9c9f15755a6fa0a9c152861f08b24994a768ee2a6fb187c22c80950c4e1a5c019846b011e1f643e6886126fa127c24d9755008e49943db87b52eae1e6c125826904f6018c07e8565252214742d993cb03c233a4af3575985ca1e6c36957578d1e1a343188668aeab5d44786537d8066023c3ec87cd0faa21a4858861f08b2025431388ef0f7e18e494a804700ca019c07e824b2baa499434387b70f6a19ac33a86790eea1b24a2b8ce30fc240b491084bd09b616d49be575382da078294ac7bf0c7223bc019808f0c4e0bac94a92651dd25cb477384eb0cf21a1c18886d4ae5b00ccb96529591de00cc04787d90f9a1164932929504965d04773975189d619e487146278c4e031c28240ab85a605b40554503896e12cc28151478a66451a30dc4c10c3652b2ba7c7b7085a06f2ba6c4410f3a1ed2ba5c6212ccd4b562f992d483331e140cc574982963d92ba3c6250f695a3e0a9968eae8b11440a881e0ae8710b43db574189364892a9cc8ef1e954e2e09c953927155cfe2a88560ae7b19047a5573b8c16152c2b154018c165002b9cc57b02694e2e09c938aae6f152ca5957358e4619a2b99c7432e6324343c6572f8a221542b33c5652cce1a3a286c033010a117c3df808f29a645d431f863b0d321f5441e88690a1a15c42e288af090e121446080510cdd4fde9fb94d0adbb19acb2052db90fe220496d96dcae5b135c86e572b87e22a92b94c0e5020612aca855727a8320782b92c38f06f15c8e31c868eae4309dc347571f8fae56f47a8571d86660cd414850b9807242e2b8dd4cf236d5c6628e92c4ab0700f4ac157178a3a4f2ab8ac5390ac15c4e0a981e0ab47568c29c57118d961a1a452c8a50d695c3e28e955aa3e718948f955838592560ab86c73d0e72179ab85c29d0eca1ad2b84c87f2c495c1e90f810901015c164659105a20a040ab81c89b0ff31fe408156d380925b4ab80c66b258d5bfe2a59194ada700bcb698066adb714ecb6d56d3a8fa1224b2180e52da55bf62bd9586adf757d464385b6adf309acb7bd5e70ac55bd621683d4ade305ccb7856f3a3d23ca2b78c13b036d5bbeb628472addb19d436853dd805e436c320829904a6219c86b87d327b95bae44c952aa18b148428f90c4add3226429f56e7aaba3d92b72c2d30da55b8ea0194b8adc3019c31c96d6adbf092c34356dd8092135c017887f10fa220442f88690f9a556c2399551263a019ab6dc6170abd5b0e31c96c2adb35544b6bc24b24915b568f48f96ada71e3c89188caada3588c84356cf8a864622b66d6231ef95b2e2f88dd4ad930e6c1ea56c787220a02ad6c7750efa56b2378c50b0de2542ab62c6392d815b0e12596c1807a0acc8cd56bf853a1d94358c1490d614c6e315931b0cdd1ec636d87b0a1df00e487756bd91b21ad2b5dc41d07e2116ab5cc0d9004d5ade2fb905aad6b1e6430587b4ad6714ec2b0427384e6098c1bc56b191321e3aa25c0eb06f1484614e9210825703c409548d582e65aba3d8d0db006a190414c8861289623522f0c5e10f615abe09d8888ad5b21f48cc56abad562f6424d8d48ad57127c24c8bd4a42f0a7490b56a38ada5a8ab54c5ed0aae17a2b53c49b1eed20ae41586b4ad4b133c0ab884cad47) (q (ReplayFast.packedGroup 6 0x22c065840519263e0c64b97da880b024c7a08c931f06325c67e84db2f9e494c0fc97d08237189c08d948301263e0c0d080931b6a00cc0478c93192e546a08dd4830126046c6da8f83008e024c019845f010a136c2029367011a4e4ca0a87d70406325cbb54405812610142268f6b02963e1a202c1370066241c239847109b600cc6498c971f0e5f542c995552806467a08dc11b01263dac15092651ea1046e22f840501263e0c049811b1b69241e023885d10ce218485887d311025d4a08dc4db0526024c01980851926325c4838f2f02362f02a41c0931d79241e2bd815f290510162028906abd305048605119a4a24b42271c4e309f90d7601994c70712011c26f948f2aa24f2485d873701ca08dc2098bc506ba4dccb75435b80665e4c1ad4bc58712011c8ac80ad046a44621adc033011e1f643e68bc5269e531cbed838906b6040caf487f4aa6b023c3ec88612a6a11cabf4c4d72da53b260b98ec8afcf130c99a57e5987e310438555c3811e1f6443095c2afc719ac34657e1858a54dabe2c033011e1f6443097c508e5492631c9248afbf00cc04787d910c211cc3eb887f0faa21a485894d32bee467abeed0b110d257dabedd1bb00665e4ca8d57d9a75a55ac06b511981c6104c88c44ab8a4a12ac08157d7af92570a0ffc1ff26cd5c96a669724abaf04dcaeb55c388e607fe31c93348237011c22f81ff08e6217443390b10fa602b4a63811b03f61f020ffc20303fe570a635c0c718d55f563f190b110be21f42388593233d5f4e9b3808d27261f5c101976aafa31f5cbb557cf89b600ccbb99417297133f626d8293012600ccbb9919f2f9211cca0b808d27261f5c1018cfca82f069c0d89416af9b18e43ed87d70d82437c43f875f2cc55f2e3b9870aaf93217443390b10fa64f52be3c54928995f0612597c0af8b18e4be1c4cd26695f0622c831caf7f092ca635753a6d2136c8cf80ad01fa17bcba957bda33e17bc22797bb8f061eda9ead4c727aa4562bdcc047298e136c9ea90ce99fb40e426d8d0119fa5dac6f257b784960c72bdad0b122b12f065e0976aaf671f2491255c3808e0a0c033811b2b855ec60bc93c8af5b064c46756e58cd65b92afbd457242a4f2485d823922a6448cafb4093a4ca024ab92c37905c60c8cb43c41f0dad1bbeb438f6481271bbc3df863901254f8e61990bb19c5024e9f1809285c70b8cb9246ef8dde0a941538f448ddf024c37787bf2a6b18e49f1c27d0d1d31561988335044d1bbe149809327c65eb41378039018a315437783252a6a089c02a8053087e0cc41bc97af8e761a32bd6c09327c6031434b846b04fa5d8456c86a915b953b622794eca7c749949f1575582da0b4c058572585ca0de29f1c2a527c65d54bd797252f5a3d2abd7c2a51e960a9414997ad026e04e478f857b074a04cc0109228a7c70a949f157ad806602349b387d70d4e21fca7057ab85c20c7abd4d5ff2f4f45c4a4857a5a1760b4cb9657a384fa5e862279782af3305146d455b982b256e2baec4e32a9543762c58da281274994049458b828e36c2049d75d2f4243742c580332f32024c3ea87d910c2436c6c784e72ea24d146ee5799a1ba09a40a288ef1bb20aacbcc575da1ba5d72bd0d0dd04d20a4c15282a71bb25e649b386a70d560b845908b9d07d20a32bccd7991b8d5e7e84a868eaf3b03944495725828e3d32b00c6092c0154e61989724a1bb162c86e9538ae970b8414855398066023c3ec87cd29a614743df86392e95437693290dca27b44f43f150ddaa720a9c14988ef05d600cc7568f452f32023486e979baea23d22bccc1370272051c78f8f4d074a15eca405539a4ca54e2bcbc60b23115e563cc928eaf27023c3eb887f0faa42c426d934f2f2348bc0d5919eaf170aacb96575f90d21f52baec26911de371ab96c44f063954e647793e384d23cc22c5c58b27c609a404580cb05c223bc6ef82712ebd4f8e2c5808b04d2032c75b95390066011c8dd87d90f9a019c125933dae461efa89ec85f2679162e170808b04d2032c2c5913d27c61efc31c8033178a09a447784db22ea023c3ea808508be1a643ef887b0ace4cbc2f78dc70bea378c27696232aae37729f1c8ef05265e2c6d2513d84d2162c170808b019600cc6c6913d011e1f5c43f960311d6367289ec8ef2f22363a2c5c2eb0066021422f88ef2e5a136c02393e32eba51949a791bb29a62f148ba913d07121f543ef8699046a0964858887b103e02b42c588b50b8e06ac2fd575dae5a0b84045826901960a4cbc582a70526136c477826900665d7418f844f04963f3c9c982832ee6069c8cf577389b621fc43e88810fae42c43e69253245e068c9b4572d85c2022c13480cb05d600ccbb9808f0fae5cb443f97931dae580c4758f10af275dcca328639265e00cc04787d710fe23bc1348ecf2c06588c776577385265e2c1499773089e0c82bc5c271063d54e6a9c8293054e5e2c2278f64af230a4c153978b089e364abc7c27129614f8e01984db27c6424c047528588b24a12bc6c14b027e3f02bc5c27106495e266a3849b17ad54361c5950caf0f062c92c578589c220f2bc1c2e105560c72bc0c2ab24515af6b5e87dcaeff19a4345577d803a005c03d577b80ae1252bbcc67726ad49861379260a3e3031c8f85417808e505abbbc7390da55dd62b48598a3e3) (ReplayFast.packedGroup 6 0x34fab75c33506660abc14753d58056136c3ea87d921621f349ea56e1893e046a988c0fd026e4c425e5d10b17961274697510b893e442a954c335066e1194954568182ae5802b3dc37d076645b445b563182b25802b13c71b1f15585e1a7839c94ab0ccc1988a5714aa0ecc52c5187859e461ab00c57b2cc1575e04b816aa613134401b9308a67f195c99f55c38f3a43926fccdf91bed564e24f8092a24f052489355698e561c2aaaac6392719438630b87b68b4343842d05535895e5c22a6ec65729b954be24c8092a90b12746e654838a3a4322a0ad2e308f54eee2f485530bd94ede330868ea6f718e497a53778092126443f887d1102217c43487cd08e65b84b205361ae0614fa9a4d2f91f0d49de93b847ea68f147498cc4c926ed4b76268937aa5b713341579346a4db19ac8f8c24b0d1944f61c58258a24f1d942d04431886249b25acc03116b143362589346a17f4e6c03d50b7854e0a9480d50a99c6e3d9e0188f4699fb326464a8378991717dc2f88e64990715640404c6fa24e04fc0a58f2a98d700cc42f81fa978357acaf086c095675e9ca2a49078aee2a923e0c73b0de61bf4bbf472f828e3dfa301d489011d1426b3d8da884db3d040a28f6a84c309b4130837889ab05c4854812286b70f7409a420180ae58c20fdc4730c721b0208dc11b03f6080406290b6840307ec08d820106b613540199535052609f42848f7f1e76051ca4893670faa1f6c31c886921be1b043af868925aa19ac7c094572a5d142696b85090c065ea47a682a11ecd180e79882a11e69142601997e10c7211cc43088812f79135608d84cd0066180cae143fd82a6561a100c1fb023608049168eb71d563ae41fe85f7052645d426b946b1d69130e26b946887fb3adc7558eb90bee051ca4897cd26cd080608d80332f8618e423988670fbe08021add22d03f508060198201011d07fea358f1083f7046c0ff84c30066570c0fd811b03fe130c14983fd0e5e36c4bf3863926ce04dc2c581411b460d6c6d043fd852607ec1fe81ff0066135431c847326ce219c3e994c704961424313967d2d021de60a38f668a1331acb28911489ab5f9c08d41fb823607fc26180332b86046c0ff84c303f659bc39741fb8066046c0ff84c3266a18e423988670fa64d9c32d83fd298e4da4b3781fb054205148f88f3083f70a4c26193350cb61b143bc8389008e00cc31c847310ba42c443386570c9603a422f808518e231bc6368f450c4e1c2c91087e103f6093479a8509230a1f0407f84d52fb10ff608d81ff098600ccae182012fce18e49b393bb026e0a4c75c8eb1028e05047558ea906b731ac22683a52bb20ff20ffc35b1b5e241c1ad803303fe023c3ec87cd0faa42c408d80e901164d3ca638c8317822f140d080cb2199241e75b835b83fe046c074809305d6241cbe2835b0066023c3eb887f233e17bcbef94d30a3a36b46d89625276e36ca483c1ff0066023c3ec886108e618e43eb887f0f9a534c28e811b1b165f1475c96251d76182cb33460385261baa202d4852ba507fe30182930236022c0ff80cb080a36bc48386ef2726092cbd54907acde3dfc5e08906880b03a464590bf19fa136c20297a918b259f455950bf89b60a4c01984cd2fae1cba645d66f191633f66d197a91b61322e14984db00665f2485f440589b6322c79e97cf156507fe07481ff080a36bc6418f7f17822acc48397489783137c2708f772c463e02483c04719060a4c0748907156700ccbe94907806604dc0a08f29179e52140b69335227a02b2202c405120e36a415092651b49241e26d829301d2241c8cf8bc108b22aca5e0c03317820a840a592651e992f0609b8f670b26116467e4907806621fc5e087d718de322c0a5808c880b11344838db125b621fc202919ea5b70a4c01987d710be0234a3c8473026e368431c94850d85241e019844d05262acc09b8907217f11cc31c97e09567136c9c9925304961f5418e90b12c4d07fe266966f156613340ff872f9b520a841608da483ff0a4c02384db0c3213340d080e9006607fc99a81370c7211cc111885d10ce241cbe490b10fa60c4ca63971d178a1cbc98c4cfd920e11c25e0c0332eda21fa559cf6505420b047a54615899a1b04b3f95d70b79180e08d8d8b1d6e080475c86151d62180c755942309b2135c75d88ddac463ad230ac2a124ca3ab2301c11b0526024c22684050406585c75a420389ae080ca5c44058bde5eea101c87f0fae4b6a100c4cd2cde3ac415082c11d59046e08d827d080a4cf413e80c505260c7c192841b01020e5cbd78093151a031464a9243217e3d44101820115ae443c55944058236520c202827d012600cc7a08f8309b65ea47c3861510fe180c9a446158066580c7c493c10d1a1a3c7be866b0c724b74a2b46038526024c019887f10fa1f5c858808d026e051409c8f6b1e5e15ec8d69755074a564a202d22d02350d761d281348237024c6da811b2906024c01984050c064d3c8dd94d30faa1f6485888690f9a147407e80471e82324c1ae93731efa58047c446038526024c7a08615028e180c7c34615992e324c01993672726023431c820304961f5cbb584df26c23df2301c047012600cc0a281391ed63cbc2bd860300ca06c40d7861515aa2e2418995688c0713043e587c90fae217c85888dd26e6180c7c444058126))) (q (ReplayFast.packedGroup 6 0x34d21ebd4372c810cd61eb833518e5157e26d915887af3254b7583d68abb053c9ad43d78666325419a855d2ace0d7c1b4828129622ecc017849f0df61c245c285390abe13b48ef96b50f321d7c3c1842d0da219ac63c84d700922ac4a34964110d621bc8fb885f0fa6556c239806707ae34448698cf087af164c62f83d718d9157e2d4862506be0da4140870906d615442af80fd18f20124b2182230f9218e443496dd0d0d2e16017849f099a1e0435f863908e6219c3ef8b851952522c5fd4ca9805e11cc43387d318ca434c63c4b85970a023a626c15b2ac1157664a83350aba006437d8709189a13b49cc853917e216a2626c5a90e120daca358551187f04449484c3b82a6580261cc4cd288130d61b58c338aa24a42613d71908e1157664a948b0aba2f2461a85a918662fa45c295bd0fae21fc9548c3f09ae1264a3494d3180b17bc28e928a8abb32541999567192a522c5a0971d25520a4c169855d093231e22aecc5f0b52157460894d317ef14745f8c1112589157601a84db0b5242ec3f187e52162217c436887d08e24854a34851d0a7617bc088855c866f0ccc19b814f02592f9e265814f24750cd619a882d2ed92f261999566905b13244164ad18a7603f4948482d8cb211f219ac33506d20d9c1af836b161e33f219ac03f17da010462f8c2d066a136c014882d011e1f548588b7f22b120b614b82a11a065bac6954335808200ec01f802900262ea45e18bc90542023c3ea90b1175e0cd4199829105a6222c85d8bd08d13196434445a996fe16a441697bd16820a4c5688c2719a6313426d8be70fc61f5cade809119fe05141588c6c97cf3134a5b915928d62f9a5dec87f10fa1f5c85890f295a3315cbde8b4105261b6c5688c2d09b62ef487980b10fba1f5c417887f060606b427b4bbd8fc61fa485887d7105e21f40488303036613da568d7bd0db62d04149882d06ce0dac5fb8be909b62ef4ae580b1086642c4602887d2b5213dc60f8ad12e112ef65f4817117e12b46b1881948b532c3c2d4407580ea01bc0134acd8d961a3255cc03326ce023c09b9498956300bc9bb4a558992196435f45a998da315c41685a9028a2fb22d4d7bd18ae10cc175836706be116c41684ef0b52033c56845a994aa16a4bde8c5708660cd4199829105a62d04ab382eb06ce0d7c22d8b850ebe1ae441697bd05d613bc19880cf15622b3455c809117f62fa410290bb27e20bfa55cc7dd0faa20bc42790b105fe0f5c9f14a558b525ef462b8433066a0ccc14882d31682559c175836706be116c5c2882d09de0cc46088ce3028a02443ee882f05fe092c0678ad12f8a1ae456645a9905a5ef417584ef18ae10cc2328b4106660d9c1af845b0662033c5688ab1157213ac35e83bd097a29542d4816a970b0a4c5a04b0f85722d02543c49f2fb520b6a458a872eaa20b4bde8b0f1976350c69786db09ae30ec5a091e1009e0adc0568d1d0fd220bc9088b7f866a0ccc5de4b0f950e5d54bde87070e061bec3848b0f189a5f946b384990f6230ca58dc4990f612c3e38386fb105a5ef45439755161e30e40fc866905d60d9c1af833506662d0414982b708b62c6c24c87b11a5610cc14882d321761fa43f2882f10da0bfcb6b945696370ccc1988d591a4619042198b7f170a2c6c5664c399872359c6714c398932013c6b38335066633fc36d9447177b0b4c1484b0faf7a2a1cbaa8cc319a62d0424c82b30f6232a2543cc3916825ef44168d6727e62ef4175836706be116c1b4828105260aec66e8a8704a632a467f84330db62b3a543c33306622a1c54483b3161d337668e8d2b19ba571624f87b0977b0bac1b3835f08b60da414087070df60cc45de8bc317920a542198a992f8a2b4456693f98d7219a29f9d7bd05d613bc0684d6786664832416cc39105934a636d958e98730adc5a0c33506660a3a568c33306622ac455c83bf15a120b6a4597bd18ae0bac1b3835f08b65eec02284ef066a0ccc906828f05220a4c1698d671a561b6c416975500d630e486790b110fa56a48ae8d28905b3374bde804505d613bc1b4835f17920a04129802d16820c0441687cd00c630e40d484db27e5359e19a833305220b4c1478293241a5eec02282eb06d20d7c2198d6705022c3c9fc8cff0db6484441490b129fa30ca9fcc33506660a44169804504a62f9c36d9211105242c4a7e8bae9acf0b4cbaa8d6719fe4f8c36d8d6da7e248426b3d7bb2eaa0114864851d27f21b6c626915d2d6a359c6b6814927614fe621984ef0e0e1c0c37d87092b8a4fe40358829105e42c444290cf2b525c0cbf2548b866a0ccca454b4186ce0d7c22d80d115152c6e1de809716352c3e199833116822c3c04b8a8aaf8b2a2c1028ab0a41f034490757c3895a167abded74918c95c0eb818c44af77118c01f9190af4f00ac24e9792aee7126408d53d58116136c277805f00561274065977327aa13cca0b9252aeff0ccc19b9738aedb0da41b3835f06d633f2bb5d0ed21ea0b0c0b35755806e4aa2ba9d1d309b6021c2fb813d0ada56a4257869b0b395d2e26d8171245e42c443e87e323a6011c04385f7027a15b49c295a90b3a003c34d84aeae930cd4199974aae1317d442d8c22ae0712648ae8c3a97e305b4199833717d22fc40bc81350b02308a9f5d3eb0fa94786199833702da05c40bc8c9f23c2) (q (ReplayFast.packedGroup 6 0x2bb454085c914e92bb62e585cd15d961461c9841b2a721bcc1a4584f92ce08d44b15847827a3b0a637cc6f308e38d2c26c2352a193e3e7c78f6496471744a954b1fa2fa1cac37983310d1e111484a4ae995ea2ba42e88a769123039c2e88890963b2c745918591163d612e20d873b048a54e2c24d181022d5ce60b5973902c5611e6378e2d028638f2123c2472b3d4d3e015934eb08b165c2ca8adea26344f438791310e7d610e15398418eca3472c1fc75528c12f3e58a8a5f0b22297258aca6715ce164c579424787260d243798419162a0a1410b95390e561a1c1238bcea0cb0e2c4484b19a0ca0a7414f8e84962b0e4c1a484190de654e41738b4896272c5458c85911625495611f9254ab430e64a9180772b4154663ec87cd0faa42c4a8c581d82826072c1ec11100ae527ac1dd21f300d60e634d92d4b06f5894c1ad8131ed160ce2bd9354b063011c458541d898a23b29a5c03326964dca9b0c4d7005e126c02484c3283a21fc43e888110be21a43e6847128fa019c28f80e507124d829a6c02f269a46ea995c04f09be4caaba9c0172569003e26d8171270a02b400787e3216221f4ba9582f88b25ad2b7fd6b525225a74b7f573789b6217443090b110d22204b7bd3c9242a172c279559d85c20a323b8c2170ee153be1d88768a4ab08ec0134733882a1d04486873284f353bc97142678222567413c826724aa063cb7b5255ab3a0444060970d03ca4954221807b2e6e4272c16c01500361064c15d21f00fd60a63ce84270bd15f2e38a93bd276b4ed447942118d861b1432b864b2f9508260168062800b084400282088eb71d6c96858279f9605e47664d11a3a645bc68858258dea1bfc33457ffaffe1d02489c74d0f191b863c686e111c2244ac11c36d06c20a02c10c17f0505607e26d93e32bfd60760198cc3303359249b387d730166062c0dd3c9281a130ac0cc87f09854b3e01592cf28ad4cee276933ab02f14ec02288b0a78714ec2708147278553ce09c90c10faa53cac0ac04f2ff15e1e30685812f0d604e01f9811899613b4c02580f80925072c06c4e509f9470e26291c2b0175f743ea5809896a6012c03c08100fa01549cd580588c64f3495858038b0a160c92b580199860504a9057ffa9b61b82a6cd4d922d5440e11a82ed22051dc61c895e08edb1db43728770a1ef1cd41c1823721ed5ff6198839106f110e621e834f08715fee0ed845a96e30eb41484b378e2a066e0cd93bc96632dc459885c9166d2dc62e585cd16e14b2602b803b259201f42aa86832ef55fe6b01940d26e55fde01f82bb26ba43b40ae80d0ad774dcca069198ad2714742cc50d1805a094c86853218c4a4c829aac4cd26a9589e1df96269a070e14681424985ce09225e7c2652d2507060e096ba91a30ae45e74653803e23420f9c65303e52f9e05a8be686831c841a04d5989a235627b3c0331ecd5c6e276971aabcb0e2caf241c381d6070a663c5a9198d358619a8d60815f137c057528389da4a0a943c63f250d50b6559942cafeb1f54a3b57f38fc657463eb95bca877094c01595bd0a0e1f6400495d0a7874f0c45887d528755fc63c986d0afdf4b8c96257eda8fa2b4403252378a6248dabf5c5332ead503e26d8047281e52e296fc53b0a3a4b7c90a57e7809e1e64276932b8dae1b44169866b26555f9616992388017138404390b1107a002c9b9532188ae4c82a53d49d0fba147446c94a6afc31264bef57db806612649fb52a780ae09dc33091a30fe2460425892a6afb3015c85c57d7816a044465053e390fe4f8c43e524b816a0444296807b00a630ca878d0f124955f5601b935cafa700b41298066a67f192c99f57d18cb61a1ab3fc7812cfe4d52be7c4cf02ba2132a64c25329915bbe125885f2ddd5f3627a940326d15f263af97c588b24bba96cc02f0f9a218496c94c6af2700acbc950c3805a430ca6356d7adae46ba416c88b002620b2694c2531a51507626b849d28391ace3f8803b0c7211ec359851d2f855eee3109444af2b126c9a25303a7364c0abb6c42d23155c2627388ec8cab1954971565185565942b81c03b00f5482e158920aadd72a9455486a5154152868aa9214816712d425880b329424852b6ec3dd051d5afe7cf904902fe3bc2806c015003601f2745d00d1d1559ae00e801700f958c614b829f207957f643a88faabbb3a340278e20ab630a9414f900eab5f56c486755ad89a251a2ab0d66d028e4ec445380010fbe507aa5bc2b7230547463c091d0a93305e42f885690b36227445390df2162203444180b103760bd4aba5469829e4d8aa1bc63909014d0628e93408fd71fac2e953958aea14c49ca53f387ca05aa8dec16b23794fc616787b2a7c71ff485884d4a7ab0584ad753998c0a15d48c487990a8656b43d653779176004c9d0527989da5e528f0c0a3002e4b42879c5f70db656a443f91d322de5afa6acc2cf2ba5350e30794ac9a5705049294d2382e24f2268ec0910fba1f6c46c90df1a2349e43594801816a43d20a6c33f029a200441a4d03835210da1a0c37f068133feb3586d699fb04fc7544073852a01ca671c463098e510266ec74d0739334e17b8434998705040464cbb805612749ea82932f2532a624e84d7284503ce28c80f301b9317e1569100970b185caee4a8b808e57f2542ca9115160bd4542486f8b52) (ReplayFast.packedGroup 6 0x14cb83410980f601f41358108967b18e423a4b298936046a593c04728852c7e60c97551a8d2c7628e918095f32c749168af8963b00ec7d680c50a0a09f46414b138a3a550a582c5690be24b8257dd0b315152be62d48c8095d7182c8d24ae7a742004c4454a9dafbe02bc42f8a9c9577011c55d4ae5a12646ea570c02b011e4874ba04add893e5642564c381166d2b1e594873e9583056c87a4abd85a62aee85894fc9557136cad74a97893e00bc02384db0d4e13d4a238af32b2221f411a838921622a5c8814a9d893a011c26d962d08e61a9c27a944715e6563c43e8235071242c412c8a97815a205c533c41301c620e2530c04709b6023cbc995192649297624f8af294af011c111411d9fca61547f1407180e20e4c8878a57023911d6019916308e908962338463096616f429c4215844a08543958331271e2b1c428c75d0fc1211e23184b30d8a19a23fbd43d14c9148eaf2838b227511fe35486de87df1c4c39f43a18c9238da04fd11503b238f2038c11d07260e8408e83eb013e01c43968b1e8743114408b4071813e408408e839303aa548c08b807123390a264238b1c848f3a9474886411ce5027e08e83ed07d6148c1c98b13022e1cbc52e83a11c7a148c08e83ed07d60fbc23f83931626148c08b811d07da0fac3979849013e0e841f78247155638da123c6ab0d522e7c2cb8b2683b338bc09e8e2c813f148c1d08a5d048e04743fb81d907d60fb41ec83ef0512530c04f4847908e165c2c98b96908f2e442ca8b8c85130a2475247f78a460e84123811d07d60fb41c981171c821cbe01b809e8c933dc40a38f3687430e84291c1d52a461a3a1d0c3930c92076408b811d07de0fb41f583a108fe19240ec85ef048e10b407e91810e5e148a3b7c1471e660a7c7a045239ece148c0a38f31054a3d02291ca6714c22d4c04686ab0fb647f47fb447f9552294c2cb8a9c874319240ec8a5d023a0fb41ec83ef076211fc5308af915c22b0457d870f0e96155c3fb8aeb0742211c428950a88ff04741d883ef07b20fac54b8a5d048e148c56d8ae5160a11b4355847e8a4704741d883ef07b20fac54b8a5d048e1c44a3988f311522af42918add0ede2aea55ecabd15ce1dbe3a586ab0edd148e236847f054a148a324c11d07d60fb41ec83ef076219245648a96965751cc594d1f90bfd192608e83ed07de0a2408e83d907d6091c52e8b2b08fe0a9414f83930c92113c59446498bd66124226901488ff41eca61847e8a4723e447988b9228619243768522965704741f683d907de0ec45a98aab16561aac57c8ae115821c3c3a58a651212240c47a88452c2e2a6a595ca5d048e3e1a594d07b053e411a58fc3930e5e0d2a54bcaa115522a9c54b8717121223d439f4b1388a20472579c4db2f992b265898af315922dd2579c5970b2a2daa56fd6311d4a0a647394ac98b262db254bcaa9152e2a9c3878f8a958f12ec0134a8995121a3a555cae715f611b456e4a93806e1eca52ec61714b92a26853868494bb04741f683ef0b76408452bc3d92415145607980dd0a2a156a397c277081f47fc85c432b8e5e3cea144cb15179d091e08e83ef07d61b02109c49f2ce904761239845023a08f4109959e823b44fc08e4233927a24941798920823b0e4c58f984506da116c0e681d92bea16ec0ea824714ba04745648393163e61141b6845b03aa091c5638a5707262c7cc22836d08b607541238a8907262c7cc22836d08b607540ec8247157e2c7c1c9984506da116c0d085970e320a2447888f311f622fc45488b50bfe3d6c1c98b1f308a0db422d81d50466091c56286db05e61d9c55586e7309619bc561411d94ba0e4c58f984506da116c52b81c503aa0cac2cb871907861d2c5328909120623d4422839f023a2c7c1c9984506da116c0e281d514f90e7e207839e823b0a2454d834f22d60474535432b87262c7cc22836d08b607540ec8af307262c7cc22836d08b607140ea8a7f14ae29741958393163e61141b6845b03aa103c5498b1f072661141b6845b03aa07340ec95f50b76068411983490e1a1cac2c98afb160a57c43989859071623c441c81811d7129761c98b1f308a0db422d81d52bea2b9c1c98b1f308a0db422d81d92bea075456f8a5707262c7cc22836d08b6071412395f50b2a297459e8b87081e04741e1874b22d6212448583490e1a299252eca570b2a0e4c58f984506da116c0e282472bea1c3c52e81d50b2a1c3caf788f311522af4532c3c31f1529765958b4b081e04741e1874b29b23e2a52bc393163e61141b6845b039a0754afa8a5d07262c7cc22836d08b607340ec8a570ebe07540d08b2914be29942c8873f11f622d42ff8a6309e2296ac2cc73f301b47e42fd4a57963e6114123839306da116c0ea81c5039a0764afa8a670f4e603452b585392de009ac06ca5d0e262992534ca813019295e52b985314ca24345344b298e261c64594428987162a6a109c213042e0a22c2bcf651be6127483058558be617c47f055fdabfa1282c29ca5f14a2173453458519fe617d4839490d8e7e2434a295845b0a2091c8d3959e9f1b134435f468b80ee1a2a6fbcf8d1bee3fcc09d8fb29f1b418c7d4813d1fd137de0a481431f1904b60968dc180420a4258ac137308a2c52576cf6502863ca2574cdc11b0a04fc6fb4a81896212d42f44a7595d2))))) (q (q (q (ReplayFast.packedGroup 6 0x154c4f585591462256c0d780e5224163a62368a34b1cf28f42368a28b1cb118c23398e38e5a14e2c70cf611e4a04fc71b54758976008ca3a58bf87f60094c5f58df8e5619a2116c02500321c8c11658dd896e5a1e20d9686b1b71a944de58d789660064c6b434181c60d02637cc6f1239636651e86ab148d635e05381cf0145097e392853884b7097c1a8825ab1ab006400f910cb1a712cc25b86d50d061afac68c3df07e60a3ac67c3351a69633639c87510fc1632e2318dff3193118c2329073093a41b2c63c17926d94e0e00c801f2705629625d98a4ad5312ec25b96a8b18b20ec33758c3809e4d2ac60c14926f108b6393822cb17f0fa414758bd85f62872c5dc9dd077e27ba9cbd397140162e61da83b3135d0eee1dd89b107a227ea1ddc3bb077e270ac5bc4b30032028c1f880a0b0cf17dcc3355ab89660064ad558b5a7c656a2ab1c4b30cb6558ac59c927076624a2c58d34510f95b4e49589410792249a93ac24f04ae00bc961847108e6013c26d86db2892591c1eb944710fa220439a88cb05ae42c443487cd2da6232493a922eabe30aecaf858af8932137c019847129a62f7c42e82ef2975606624c981928ed62b638e824f10d2440aa4fc111293d62ae85991ba8923015c24858a9884a10a414858a7804a0a3ac52c023025e0f9409a5481874a0ae4a40537989ba013c0bc80ad26f22222c51c02f093e45dac50d43510fd45468a88f709d13051c62d47799d121de40a281491c79146e00980150a8a146c25c8490a4b711a492d589f85ca23aac4ecdc10265229686490a30a3a18e4452859eb1370ba4148828b07460b42c4cc03b300d612e1cc984ab12f1d1ca2f5895870e530489cd1393101624e20d831323e9624617e825906ae10ea59bc38d166d47d60ea91f4ad7310b417e8a84a8a307c415883429d1359f47174e5b8eaa1e221acc70f28a21d041ac91368ef3396c3bc82611d11396eb3e8e5a96d7014cb5c4a9b871a450454d485581de03ac2f64835872e106c5b5837901de17b21a9c3c7067e20d441987c310aa0d4c081588fa2da10e2c46c0e3081620e2890c37f0e360f4c890588b84724c6a951c3ed225d0c3e18792a290b30bf421a443d8d520bec21e88590ed9441e88388f0b0e361c4b134b878b2e2e1a911c6b9244562261c38742884704a4211876a8ee30fdc3b85887871a44dac42c1cd23e9620e1ca831508b5081e10388f6b103102421a587f871e0fac22d587da3ea0ec447b587b88360fcc185845ab0f30e1c21d913929815166a2c8090b0ef4dd424b5875871a5302c39c37f2bc561c648488f5277955c60719570b0df23c49de586d806a2f7a122c73b048a0de2c35ce590db6399ac34c6d1048a1b5a130c1491c69090e01882a1011d07be1bc826103de090c113586789b64f8c27b425d881208d41c1825cb0cb45eca6358638ee61afac30c2492c6d439e219814521cd617e39e8562a6a34d44aba585d8ada050c15188a50b39616e02c9855a28a08c2c25c23d16d56126019954eb08b1144977460389b6180abe6d7cd26a95fa60eb807ea9135224ade57dfaa9e45c68b894aaaf9b537497a4b3d8a3a2cf2bdcc2d32afd5e1639e855aaed71cf439d848eae0f11443c192eeadbb1b6c19a543b852e50eab3ac36306c206720a6c593029958c6075842b214d1ade35b84bca67f12e499f56198f0651fa363c2b303e21b1cb605617adba029ab02c41908360a42928d2510e1557fe3b9877b0fc11ab625686aca7bf00bc9ef48a3b046228aaf8c49f25864bb2aefc4d7093a5012a96c1550586460a94ac0330f0e330435f82932529546611a82f32279542e20e819ca9b31024a2848d182a22342a06c4db015a5034aff54c390ce1f4c42e90b12f7150d68e994350b3952be2b48b9084cf1834133544fa1be220cb12544b816e50f613e82ad2f5550de276934510b94f6e13e80c1249a04229c7c5d705a61e2c36b518580ae01fa866c2af219a4612989c2991ea5466e9fb958d0526092c8cd52e5893a4c4a961c04709b600bc24f96048bbf127cb1288692fd1161e28b85df0b0d4b0688c86c485bf0ea416f829099a70e0c669439f8e960e7a951c395047a0a0290ec1c7019147fe33085eaa3fb4794a5551a5893221744309557110217bc26141f785160a340fb83a725c5458e14f91631e8145ae1d3920aa2c70a5c8b1865b1e61458e14986c105361e0c79a4a5994c60bec52c513b8e4e0d22363d2e5045d199624f804725b21f94a7e4421aace49a4268935f0cb610843b586c68cab428c32a90c887c71324ab381f10cca01041f151358066424a88fc02f2546531a340c05b0d02124a88ec2d3222b0aec1455103a636590285ac0c92a8d42ae10d8684a1274d14a57502188e618e486c40b98172131485a4fad897e5c227c5c79921565ad2641c0b72ed52f3e13896c0973f0e2491f40bf817e4ad25cbc0492c32019a5c8c0872f092e36081913527792e1e1e98718886f069421b4b75870e06cca278a9a96db109c9604b6b884e512a1a0c341223a54b25a9c57f0bc52c8ead081f911ed24560e895d69133174420b8b232bbe226448a488f87d6567a3e2c129032d03e607c92c28a83038c0d5952c820b03942858541223e04123b5c3e927b51c6638c833f106a1f14447890b0a4a1ba43b54b4b8a3a50da084c10900aa) (q (ReplayFast.packedGroup 6 0xc8c48d935507623a2cb6983bf310a10644945355927e2b24493432383b224844a095e511e2459c19194711259441e24c8deaa17f1c54c8a4e8b9282249c1e9891c9367640c4d4488f9242249c10289348de7646c4a0435d8b9a247a10ec921127a0bf449541d99282076410e835d0de5212642486a5147e23dc4f2484993d223dc52246f383b210f44a0447f937e0f444f4435d8436646a10ec1d90d2e250423f84b300320874187991106ba6474051435d92820c2c1ae81d90d2e1bca10ec35d03b21a5c4a0830b043a1bce168843c843b076434b894108fe0c2c2598019003e028c142991100f6087420d950c86bb076434b894108d2118c1ae86fb0cd2646a1aec84908fe0c3cc5b84510836076434b84bb096611a42318019003e12dc011888f0cd21a0c39486f32b2a1b443d485b706ba0594c8c488f9282646c0ec4849909225040ec869732220872424c47f12820764142843d927a1aa4491435188d2118cc6f41d989660d4435f86c5087a07641c893c483b311fc25983510d8a0a144a097eb03b2087221ec4b328fe0d42214c46908ce0cc4ab4435188520ec4c80894103b211fc169830b0966118c012801908ca0d44051893d1256248c17d828f074a414c8258e8320b23e9c1cd849909ae3bec49f8121303a0e1c21e435188520ec40ec8351128211fc142892b12521d2c9098849121664443b4442988523dac0ec8351128211fc18584b300320e442e88285014603d42fcc9b3079226ba214d9011ac210a22e8d909317510a600f847f047a0c2c1a8828103b221e400c87af085242fa10ed1071255076623f830b06a20e5418789410966006400f81d90d8a24fc03d888f124e08741d883db2f961d2c494421d8836006400f807b2a1a12ec011845b310a0a14099935518dd07661ca830f0836007c0ec98b7293e116a0ecc1d905a20ec41f583db124e24a43a597cb127d07660128923051e03d41ec892703b224fa07acf6b1d1603d410e41d987a24ef47b588f308a23d041ee83a5115224743b6814703b10d464a081f906a2086c10f893f1246249c1e888f686a3250423f85d106a217e484dc6cb0f5d21e639c87ae8bf307e448d892b126a24dc1c28717213621e447994c1127d0d4623f841b072a17440fc89410616246c49a871706a21b2c3d6893f12861d1cc3a862511e6116c45494ee8ba3640425986bf1ac207e44a0847f047a12ec23184b7073217e4c2594cd29f224d448f80ef12620d4436587ad106a250c2e8855931d241f21a8c717126e426c49f931b10f20d444798742b097358425b94cd309517e64a087af0e72640425986bf1ac211a4233847f0f261c2c38686cb03f217e4c8ec92b050a441ac8dc9350d4a24f2c8cc09f1239645e20897318e9a5cc49de447f896e1b5c4a0847f0f52007c01280190046573449f870f127a12dc36a86830e7e24b449a88f909e21a9447086dca9b713c436e447f928224ac492893d05ea12dc49f870f070e1b54341874129b611faa2dc18128b564561c09462b1b7119c23280f70aa163661c68740afd71c6c38789eaaa1b12cc00c80a1316e62120dac0250032007c011892b2b9a06d448d54bfa1720b42909c74b080e0ee41ce5107927e24a41c38741080e0ee48834711870e10ec42b88f50e821c3c3888a408d573bc424c8ef48bc3119c23280f70aa2182c2f045f9928224dc49f89351256248c38783870d5618ac3a094bf0c8d0c5618a89c331b626fa18ad8d90d521a9c520430b86160bac2348463128224f4138893f0e1e1cfc47c88fd11c2449423f85f90d2e1aa433489230e560c541848927125624941be83c9310117e61758941127e1c3c39f88f911c21b7c49e447f927a24d435286de86470d5c899917f12850c2e4a0892105d624f449f95e511e223e48b388e10bf20c8c3d7894324d62494185847f12450c8e3d48acd064544ce11a8237124a1b2c49b45f992821eb43db8459089e00940118019003e5734490893d127e12cc25b9213125a2b342788925046a579447c88e105d61b8c34b88fb116a1c3c899950d03f25fac23184651eca1b8c35287651e2a4004839907f0bf2644e0bc93e4b22311a4231870d0e2e1c3c3348a3ead33045c0b380eb2d315fae25d84b308c65fac9c4590f943e27c44ef83bf15916436075950ab21707e434b8668b2130f241dc89daacf727e4b3d89eab20f2b244f448598706101c1dc8858b20b101c1dc8434b20726641e4899cb203188428146e1882a1b8265dc1a1197550b624d942ca46302149184851883e2142a88c02f2a2158c61cc963084c3051c13058ff8e420cfa3e2c1bf0f8910861598420a43b0c4c90e55d3858a574ac7ec37f067d63ee0198472a7ab133c9ea521b8cc2486a1cfc3c3073d0f8e15a83e2a0d3180483458f989ce51128e1c0bd238556ee02d95ba8d0313ac34057e7802e4f5a101c499040502be01580aeadf309fcb7c551b805e546ab46c4df2fcd48c626b9230acff1334b3f5681ad025a32c7bc02531eb0c6414558e9926a24b4236892e944b63a451258f382fe3c72c71c46308ce16b4c7158f1831a57e2c77d8ef03a6076c48e58ef804a006400f802312ea073cae658ed8b1214e210ac3d90429214625d837108322142c75ca2d08da2902517ca23148611b451749d393a611b44e65121931a11b44c44a31b1ca) (ReplayFast.packedGroup 6 0xec439183b3078a27c44da86b91cb50d76216838b143a11a4233875f2bca21e43d788f311fa20cc892885913e21d6488484290e52277c50883c931fd081e1038a2a861325ec1e389ea845b373c24c8dd0840f287c2368a3e836b25442368956829b086c3344079829a01e425b87a5036a19ac36841b5836a24fa0e9c3310e4e1c2a0dac93d126e1cec0da81d306ba053403c87a508d2119c4a18927124210349de952911f20f14c59881d12460ccc3aa82850e162494391888f2a31074e0da81d30e760d740a680790f4a11a423384b70d061b5cbde91a1045a249c49a8923078a081a116c35d050a0c24c598f5283a70d740a680790f4a1ccc0e98943124e101cb9841b5829a01e43d2835d0e761c9c234846706621c2c3aa88550e8a06d447891670f1a250a0dad88906b90536116892b029a01e43c0814d00f214042d9892f08d2119c3be8775036a249c1be843d076624a4199842322121c2c48f89430e7a24c4448893e887b01e40a687750efa1e1421e4501829a01e425d84b3123a16e439287850eea1e040da8927078e10f62808f6b2f7a140c49e86db1ec906d603c814d0eea1df43c2846908ce0cc43858365227506ce521891313e905360a680250046006400f95cd045a01e42818bdb036a08b4495893d036601e400c84b3014602841fd81d3076610f47b2414d829a00940118019003e573411682eb00f206cc0dac92706621c9cc6687b4836708b4495893f070e01e49de88fd224a428445b891f1252108c48e81b3078e10e20a6c22d125608b45ed8503029a01e437983fb036a3d4c7b2893d087b1b6c7b583352bfd06d60a686f3087a06840da81d300f20fec49487550846488c48f8935081661e449f41d3925224f414282f5124906d61168bdb00f20ecc0da81d32bfe0cc449341d380f2053437983fb0f121d4449e8079029a1bcc1fd82d103f20ecc21e81a1004a006400f80232b9a250c0e9892728a6321c3b88911122e246c490881b224a0e14c4846f3845a2f6c03c846908ce1cccbde91a12bfe24b43938e5b0de524b621e81a1029a1ccc233822d17b601e423497bd23423d4cc5c95ff004a00643da98cd0e4608bc4968941137a24cc205987892830f1407a89e90d4e2792499c9b108462602496c9eb078a2702485c9fd076a271242ac40d080e27f23bfc38711211cce49182fb12791bce7a98923076a24a221ec14d00f262fc0b541e7853a3d020dac0790e4e249a0a6c22d00f2118c0a681b503ce10f4386877f0e461c9c3bd877912ee25ec4b48f371e8217263209914887b08b40a681b503ce172403c84bb096e6334499891d128610f40e991b3199d10f62348467234210f438545c98a06331a1aec22d125505360a680790f060d74bde893d0a06358436d8c8086bb00940118019003e57341ae822d125624741d88079319a250c49f840d16ea0e0c497435d8efe01e20a6c22d00f212ec0128019003e008c63781192cc24ce4495891d2b9a06cc1ae892706fa0f1c280870d0e4a05344974501804a008c00c801f2b9a01e425d846908ce12dcc66870b128646cc0e98f6886bb00940118019003e573403c84bb08d2119c25b95f50e4e24bcc66870b0b26250c8d981d31ac908ce47e8742845b01e489f80250046006400f8079045a24bc3928233070616acae68589124e06843d3894303a660341ae438388c6119c29c423380f208b449787250706247428084b30032028401298d108d2119c21e85c90e160d7c11945c986ca0dc422d4501896600641c180a1045a01e42348467096e0bac22c844f2f7a24bc48e8725087a5334385443d8976008c3aa87750266390a1f6c72531990f6624d8e0e870701e4116892f06171c94185435da77a24fa185c46308ce16cc29c422d8616092c03c84b308d2118c012801908ce007c01187a70f5624f44a195cd127e0e2c38981d30e662434492892906661d5414280a312460c8c17c95ff0e161c8c393822d126a223c353902b203239dc236811a864712dca6641d383a60d72185c921072a147403c84bb0966118c012801908ce007c25b802308ca24f4c6e830b0da21a0c28098e9125a1eacae684f11a6a429c2ad856510aa2412185c7a700f108ce1b3845a83b3126c88341d38b861724c6d893080f307642348467064601e40e98921128224f449583830f5e24fc3a188f911fa238489288591252442439586f30dbd0876110835083a712cc19181d307d61b141ec802309760fb409998b700f20c2c2288941087a24747f38e8302723e9a0e9c323043a0e3c03c83450692074c0fc870d124a613449f421d86460e3c185841b08b601e419181d91242250431287ad127e44cc36591310d0e07e4af541d383b2248203cc1d91242250419181d9043a0e3c18584bb0966006400f893d04660be420d892330fe0fac9e286bf323624d41428f6b0e2e24a41e1874b123a63bc96981c1310a074c497891f00f2246c2db8591071238543b38d69049e55c4485432386462504bf581d9043a12ec0118921127a24fc49395ef05f223cc49188a91d1662dc22883f107b624740998929013e1624b134e8b83b2248449f83231282249c745893d05f2248c119821d050a24a43a597cb0db6645c7b289430f52140a745c32303b2248449e82f9124608cc4938941077e0a1449443238616250449f89272fd6))) (q (ReplayFast.packedGroup 6 0x6400f8f6507a60efc1e883c1063247d41f2867112d50f96234846722121ca42b243c180f200941dd89650eb20ebc1458981312615044a44235840a12cc2348467096e1bcc11a841f0f5213f440d89e92fd6278c4f584f10e7e23e447988fb11c222a445a83e51eca1d0436289af0d520f0437189db052a442432f90388e8301e400c801f063247d44a6852512d219c60e78657812e620c03f80d28a4b16540d885fe87cb0f941f883db12d2276c2ca8a6487cb114422783b113d201e42598019135e033c35480a70ed20f743a589da846b1ce411a865713b908d640d89eb10361bcc1c3870f07ca1ce4102807908d2119c4f485250ce20f342e8896906661d648848285229a197c4e3909905ea266411a87708ce327a41c3870f0e8223c4422807910f20c5c7a982f5138e0a14447452593d212cc36289af0d520f2c7b543e58de6206c4ee89e9040a27acbf583870e8223f489288f31152450c47c88e111e2211445f83b108d2119c43c868313ce2164373874b13b6442439489e10a4a1db42cb896907ca26bc17d84350dc60d5c24c86708a4b278437487610a4921661d8846908c6216434b86a9135e086c334872913c2517c4b483e5111f484c4ed487993d627a44cc868d05fa1b2c39389c690b31c3c1c393b50e81206e39c86568ee3148c24f97fe8e4f1c3c1c391390e811bce39c89ed0caf1e4c214421f8e5611a4423821f0d1916ce39482248b2327cc23689f4886f25c4236897688471c8cc66421d8386158a102c205043a1ed42118205043a1eda211c437040a27fc10e8a15143a287c1c38bdb096e12cc27e8469004a0064233801f00466334aff91a10e461c9c50b89df277a23cc47e8833224a425c4da859113e20a144e582f5312a42841e389870846614a2c8d3bd11fa44941d988b71ed63d943d888f6886f08144ff8a1d143e11a4231833106661becbde89df13e20bd417d83b3139626d436588f703f24fe43424205840a1e9c21b8205043a01e425984b709fa287c1fa859106620d7c1b389df23ea116c1c089510342071c4c380e317190fd603c84b300320fd41f98451014e033a2c8c2051446087450a84b7096613f421b807908d20064233801f0b22195cbd791a1312616cc03f845701a1195e1ca846908ce12dc2d994cd234116ce20d8a1f00f2624c22d8951038e0e343a1898711e217348b3956e8b2312dc36b4437886e01e2102c079040a10de1898656840b16cc21b821d0e7211a42338465040a272c36587990f2624142a8836b0e161ca4342439f847a1a32102c5b3144210dc50f870f083e01e410291f512a263644788845073e140422d439f80f212ec0128019003e008c0e381cf130e614c097839f214a27c2280c46708ca0d8c3cc8550840b288421b8a1f0e1e287425b821d096613f420f8a1507621144102895131b2140447986c5136a22a43548f4105de41642fb876c840b16cc5108437143e287425b821d096613f420f8a150976119407e855501de10f450885b700e2267c2c889df05e608d4827905530fa08142918049044516ce5108437143e287425b821d096613f403c85b314321b2c4e5856303aa10f44cf82f3046a148c02f80d10caf63dc03c45b3843a12dc25984fd2fc610f42b14501876261fc59b89de887b01e418d807703aa034221bc7ad043b10f450f821d144610dc1c3838d070227fc4a889df0f5615640388a21142203bc0758a131132261a21bca1f143a288c03c843713fe0c6c0ed87ab072a288438787470e8223c44799167115249ac4e5841b08b60ec43b486a9136a61fc1ed990e886f287c50e8a23085a1ebc3a188f111fa21148928437076214044f883330eaa195c2d989de8caf14044f884b7078a26d414286d68b6711a4233872707225784385821f06ee0dc4544450187660ed44ef8771136910de206843505ea0bec4e589b5050a33744f8421d887a287c3d287a9144227fc38783870e8223cc47e8833224a140421b821d07220e644ef8951079261ca21bc079004a006400f802303a20724c298987079a10da280c07905d60c5c18889b513960f2cc40421d887a01e410e8077143e28743d489ff070e1e94510870f08d2119c3a088fd224a14042d9865b0cae0a04884823d13e2272c17a99048b67287421e8a1f0f4a28843d489ff0e1e0e1c3a088f30a021bcc47e9125115223e4470807900ee11942d989b507960bec21c876d20a61b8c6f88733956251522d9c5b300f11bce03c86a9136a16ce10d95a08a03287c38783870e8223e447085011439087650f8a1d087a1ea44ff83870f4a288438785b314221d0447c88e10a02287c3d28a210e1e1ea44ff83870e8223f489288f3115211a42338729221227c43a583b9320a1da4c5e8697136a0874c8745b392a227fc5108a1f143a57b447c88f311c220cca2e89df2bb2140650b86a5143a1a1436589cb05ea1b7a21eca1f0d1e267c21e89ff0f561ea45108a230e1e57943a388f111e6459c454926b1396188420d8079062628840ed8a1d004a006400f80230a021da434b86a9019e26d404b850330a61ca4a2f8a108a07118c15997568a0301e40ed8019003e0ec48fa807f01a110f64cf838b143a11a423382fd2f7a0d7451087230f4a288c206874311fa449421a97af2bfe1c2c3ba83b10e4610f44ef821d1cb626d41da89f0887b) (q (ReplayFast.packedGroup 6 0x1edc21e856481f70534259819b0d7e1ce4102846908ce12dc23280fb09fa1edc16d841f06b20e5421e868515121b2c3c9870b0e1a1cb41be81d10ac6017c07b83af147228dc4f189d113162554398873f06520e0447888f914ce238436e86df09320b5478943af875e29144f5899112b6536c1bf946f0fe6237a1d7c73f11f223ec47087c329b625644c7838d28dd041e51f8957146a26341c681ab020d0df639c80fb03360b6c234846706b205343c9870b0e1a1edc20f84b7096613f421e8205062a0df41d78a3d147e255c51a98d909e223ec45a852512ee0fc41f243af86fa05340cd83150e7203ec16d846908ce1e4c385872d0f6e107c25b84b309fa1904352884913d20ec41e983e512f10df60a6819b0e7203ec16d846908ce1e4c385872d0e1a292452085c913d90d660a6868e867f538c03c40fb804a0cfcc5480fa867f01e431085590c4a0ce405b938286730534259819b0d7e081403c84650d1e0c5c18a81d183a2126c24c8e1083a3382c24f908281f708d439c81d101f50c2e90f868e83a30d8c03c8019003e18842ac86253056034207dc7a9029a066c11a873900f211a423380fb0c42185c2ac85530c4a034402f81d106161a1436587930e161cb419c8a0b146225ea19cc7170e7e23f4892833912da25e44b4896716120f241df43398e2e1cfc4798833067227741c083d30e3d0ce61e68b09067206bc564894c867353641ac894a86172924506897d14662574a39838701ca06bc89b41d19482281c51f895712ee0e1c1e681af06b104a63b2884881f71564c71807903a21ea40a6819b046a12cc35f801f004618842a9860b019e025c18a8a8901f6065caed81291ed617441dd89ec846b1bec23184670b79066e3d2819b0ea2053439c8205096611a423384b708ca13f411a837d05b60fb48d098e7040e28949de84f111f623f47b288b5224a0ecc1e283c70b2210dc1d79121035a42842fe82f50b86172c48289b9050a273a16dc4b7096613f40a6820508c6119c232836b0d1e1e642a882db0b5230fc5e542db840a01e42328d4709362f5c03b8562846b066c39c875103a6053410289e513d211b44f083ed2f7a0bd434286cb138d066e39c875103a6066c3d389dc83a711a423381d283370534102819b07da1e9c9cb419b840a053425984b706661bec3d287a709fa28144f78a09272e13c411a414d83360c2c0a687a7141105360cd842306660c2c4fb87390ea210a44f4814d0e4612cc25b83b306720b6c3d284fc867311a42318335321623da185c19b08465ef425984b70f4a13f4b6e8c8085b71c8c234846311ee3d940fc87830cd108d623184670a720c2c3c2896d077a3d920a6c19b08465ef41028423066627e439c8751085227ac5228723096611a423184b70f4a1e9c27e8a39141613c417e82fb07663d944d389c10f0605320cdc46908c6119c11a8339067e1ea416d819b087628ac3949109080216b429c45bd8c2e14e221dc23508fe0b6a0cdc2db076208d419f87a903362b24505419b846a0b6c39083b106fa10ec0cd8a44887708d419f82db08760ec42de8ac906fa1c841d8865712b645b403c83bf086a275c20589910bba070a32bc37d0e420ce403c8719311e59ec2cb81a912f626442ee87c48b7b08d419f87a905b610ec03c82eb05ea0bf417d847f1382275c4d3823d043617844ad85bd223651722f0c0772b4916f628e83b112b6340c4c885e10ac111fe1d88ac888770ec45648a48877f0bd4c4042db840a08d419f87a908d2119c1df847f148e2924506838115924ef41d983c711e223f44fd897d104643fc892875922120a141d7872913b2264c51682f5081210ec0d4895d05b654ac2ab8a3285b705e416d447f8f5211fc50583c90c423d9424c84651ec511fe38d833900f22b241e483d30ba225b414281d1012e272431080cf01960bac18b805f106e26ca1dfc235067e1ea425986c5077e15047b585b30c4a11fa2d9ca450d5227022a0c33907a217e223fc235067e1ea41df802508fe1a34365828a88ff12cc3628f6b00f24ef447b88f3106611fc354829914121c9c7a9831113a911fe38d8079004a63f44a48b23079f0c4414543bf80f2291c5248a0d13860e1c17d83c5225a509c7a989a908120c444ec433f846a081425984b709fa1edc1df8a47149228ec278871507024ef447988fb10661f0c19f8a3b083e01e40128f6508fe270c1dd83cf0eb251844be81290516264cc49854112b911fe03c831923ea0f941e0856487cb01e418c91f50032007c33843bf8f6e107c25b84b309fa08d403c8019003e0efc51c8381277a23cc41983e508fe0c648fa95e307a625d4c77865688ff28dc25986c513761aa41e88f6a87cb4ef4479883307021c6c19f43bf846a1c6c1f28a4507021d0c4798833067e0f945228205046a0e043a188fb0f861edc19c84b308ca0efc24c849f0b661b144df847f1ed644b447b8df5134a0a6413e8f528b67081424f841f00f20c648fa895928de263c0e3845b0a02158a1f2c7b7096e12cc27e8235040a01e427883e50b663d941e983d112f627040e780970632033a2d9c4f10f6e12ec25985b307e216f44bd85951efd16ce25986c513821aa47c143e5846a1c6c10293bd11e620cc1c084f111f61f0c1df833f87620cfa1e0c4bb0b650efe3db841f096e12cc27e823500f2) (ReplayFast.packedGroup 6 0xf1603c81cf00320c641f88097310647aa0d8c38d03622e321dfc79522990eee1f895d6876b25643528956875f0d8c90041d3896600640e942fd92f625b44b482fd11ed0e1e151864127bd0cfe4d6833f134a0bec4ce4383a10e17dc7ff437d92f2258c179896686b3118c2338e5b0a720bf41ac436786d615421a8d2752b1d0cfe17b82ed13910ca62d783fb12290c2623484632e690bf617e8969076e276a17ec3c7076625aa15ec309141508ce1198499093e3822119c3d9210108565238a0d05fa26a2102c205141a15044ee4205840a27b41e289c2840b0f2c2fc41db82aa461a0e9c3db03a505364d389a9133226844b190fb170d03ee1d68166814f03ec03c8019003e029c1198205029a1ebc3d681db042a01fc15e420792c625b417e8978829b081c01282052f5e0534391846908ce00641948c5524a10ca610297af040e118c1949760840b081413f807900ee08cc053814d01f6119c232833f0f5a0d441be860b0e520dbcb9f433f829a11a41b384630e4619a43c0820500f201dc1038467168257fc39e9714840b0d9c0a68233014e03ec102807908d2118c232982306fa1c8c3348781067e1ed431096ab2bfe0d7c1b48280867f608c03c88a323ea0cfa1bec7af0f5a0e54bfd43678466081c053814d01f6197c13b827506a20d9c3da862505790d9e03c84b3096e1eac27e80cd31ae03421a8c0790f5e1eb4bfd836710a10ca65a095fe84670bacbde84b3040e08cc36295ff004a01e41e797ae84670bacbde8207029a03ec234846707060ca41be872b06a25ebc0fc870b0e8a0e1c3d78755075e0e2c1199125104244f41da8357141e27144858cd2876b0e2c89e83572e650ebe5258a0b138227e442a83b50f1a45a4669438781f601e425b83ae865303ec0a6838305d65ef4103820500f211a423384b70652269c4d5872b2f5e1c2c1c387af075f0c4c36b43878e8a269417580790eaa266c1c387ab0626268c4cb84f10dc10e1e208899505d626741c383b510a610d21c1c07908d2118c18d87af0e4609c4334432988c6009400c8995044e269c4cc976113520f44194437d840e03ec03c8463004a006412582272ec254243d7420781f6081c25b8079061a1b5a1acca0b1402280c50783591309081e25984b711da081a1acd0fb11210d3e17982fd13910ce64d08a0105e22732103c0fb069e1ed40a6846906721c8c23186b90cd2086c2818206869f053423483390e46118c35c86690436029c07d80790966006400f84b70f560c6427e86d73126140c8af433f87064b1219cc0a701f601e401287af0f5a076c19c960531050ce603c80a701f61ebc3d6831903b612cc00c801f096e085403f88ed01a10cc64c489610b2e264a10ac079096e624c36b40a7829a03ec10a80a6846b16cc5244215896e06ce34186d0814f03ec0d987ad0f5e053423480192f5e029c37d821518aa211a10ac33100f2076c25d83f12cc208d419c82150e1e1c4c51640a781f606cc3d7844f08821eb403c81db029a12ec23484670046029c1f8987f07b604cc3ae870b0e1a1ca410a8339897612cc2df897b2b56027a10ac3db07e211fc4f089ed13b625a41f785970fed029e07d81b30f5e1eb403c81db0762053425d84b308d200642338211042a0d444238729314e0f742df80a7067251d404f897b12c644b44b4433993822b244d74329935226ac4ca8999134a1d1c35497ca857b01e431080d0842b007c01182152c9506ce0a6846908c6009400c87230f0619a416481b305d609c415e972d2f7a5ebcada82e2836703ec19487b5029a1c8c23484630f0619a425984b711da06ca164c46908ce0dac1bb91a08367189403c84b3019e0344ad382c904ee06ca194c4b3096e1eac22784fd07e9081e03c8019003e033cbf480cc83670fe4b25419b80664d4a0a6c4b7029a12cc476414d81f6066c3da814d03661c942318467040d066e0cd81b300f212cc00c868f0d0a0e5418d824131ba0fd4140845b039e4764066419b83361cec342419b833605340d982db8e4a11a423184672b45066e0a681b30e4a03ec03c846308ce12dc34780770dae066c103c5ab0a71066e1af836b066603ec25d8467096e11943da819b00f2009414781c730f506d639d868b30bd06ce07d87ad00f212cc01280190c4a06d419f868f019e0d640d982b72c2d074e1ee80a6836b03ec3d741b380f2006400f80d100fe0e54c6e845a833717a4a6a414d81f628bc1038205096e639c0a6819b272e0e1c20694cd0dae06cc23694c111e223cc8b388330f1a1d143a681d30b2227841429097136d06ce2068387144e0fbc47891670f1a06cc3a2828503a626f44f282fb078a509a0cdc14d01f61eac25b84b309fa01e436b831307ea624c2b2414d840e0814c75870f01f628bc3a398e70f5a1ebc03c868f072a0c6cc6e97fb0762053451386a50ed2242448188f522ce53041a7917e829b63ac387874707de23c44799167115245fc3b49897082e0c5421b81c1224103ee16d814d01f6081c10298e703361ce403c846908ce1a3c34286cb065244843d48793272e0e1c20589d305ea5ef4388870b034206a438681b52ffe01dc277833901a106d60da895286b3075c03b80d086530b6c31082db0bba636c03c814d0d0a1a3c07d820508ca158403b963122165e2216dc0fb033612cc25b84fd06b2)))) (q (q (ReplayFast.packedGroup 6 0x70c0128079020e158403b868d0d96017c0e980a70f521e9430b86250c16089423182c9314a053415e80b7074205940758962857b029c03c8463019e411cb5f80970661053603c82eb057a033c04b814c8593009408385610e7208940e0842b2d3a4e6a15ec34f07ea28220e1c02500f2041c2b080770d1a1b2c053868f021a017c0e987a90f4a185c312860b0976118c011965b2c5e24540a680eb1bee04cc0978425033903ae1be897d12f6613c2914025820e158403c802500ee5ebc0838561004a045403c8077064608940e081d30c2e189423484672bfe4684347913b014e1eac03c84bb08c6008c39183091cb607e4b258329026637dc17e402588ca118c112812903a6029c19187ab020e15840e086170c4a01e425d802500320b24c2b81c306c60ddc075913b2bfe0af419496991cb61c8c347822f2452568215ec0a70976118c01182bd025e37dc4b6896112e625c43bf897e838704a42328463044a029c0e986250382041c2b083230592615c3d586170c1601e40128019096e045ca91836507261a3caff83090e461b5c11381c306520d62164c46908ce46841648365022d0c8e11283230f5e074c3128079096e1b5c18980d086471ebc0838561044a070403c8019003e01dcbd7868d0cf66374b1b4319814e118c7aa4315805607be0a398c683a7041c2599785096e13f40e081ef00f2156c2b287b701de0e5c0ea81d3022d0b6e365839e83a7041c25984b709fa5e140e081ef0f5a119c232855b120a1e742b287b700f201dc566807903aa0e5c01282db089e033c0e9829085b701e401298f508b507060948107014e118c0e08bf110dd07be083846708ca07bc3f087230ab6159448280ef2b8612ec25b87b50bd20e5c20e8a8883df119c23491a12bfe1bd43a8810700f2118c00c8467003e11942ad85650f6a241407796a9072e07540389893083a116c18d831903de5d5a094c1070966119c25b8465142228741918129143e1c4c18a84fd08161f842ad82db120a63343aa85c3144624344f84315820e284450f8713143a04a419182250e7e102c47887e122ce1d1418a98cd0eaa288c4f884110f190c560838a11143e1c4c50e80a70e7e23e445c86170c16089448c84b308c611742328a21062a1afc50b86a50c8a41c483b907d20f618b426b85692a690c56510812906462874112840b0fc21d140838a11143e1c4c053873f11e622a430b86250c1617bc234846308ca0c54334835d136a1aa4838907720fa41ec7fb876909ae58942cb83d1079621f444389df13fe21a4406821f0f5206f40dd866b14460e34448848486bb041c5088a1f00f2086c110899f13be0e2c1ae8b8713fe0eec4b7431582520c8c50e822508161f843a281071422287c389873f11e622a430b80790966119c34b82110ece1da42cb83b1122a25ba16dc12906462874112840b086e1f82094ca1f0e1a1cfc1128a1d0df60c8c053807908c604a439195ff142e3dd47b786a70db61a3c4da83171ea904a611288f32286287c38681071422029c231846708ca28847b68f6f0a4e14a426b850b142a13cc509860b10fa155c2a8886912a2037ca3e8a9a820f029c2598463020e287409487250e52288435f8a170d4a3dd2094c107143a0894205832308c6119c3f098ed0251089625984b711d904a623184670b7a1c0c0948107014e118c25b8225086e0fb49958f06844b1dd40838a21097608942348467143e1edc3d692a32212277cc3889f082530c8c053846308ca34bc3f0812920da185c3ba84368253118c23398ec820f041c2328463014e3db2083c4b3096e041c2ac84fd014e118c16d812910de63540e041298d1e1ca42ac832302521f8216dc10700f201dc053846308520b6a094c07908d2119c25b8793025210da16dc4b3096e041c2ac84fd084504a68eb91a131261ed2083c0a700f212cc2318025003212dc20684fd020e158c0e082db0e4a1ca439685330f6e1eb435f86850d1e632c20f867b0a020c6c853828101be07e411783c50252380c24e907682530ed40948a49147627b40d8897c85b712cc25b840d09fa041c0e0856306460b6c19183148383029c2318465179634d2083c4b3096e103427e8323014e01e425d846908c60064233801f004601fc2b190ef04fe09f408384350cd21a5cc6787e12bfe084411283c10f6e1eb40e0809707e21d64b9c4435814e12cc25b84fd064601e425d846308ce11943428315086a1544b5a8799277610740e3886f214d10d61b582da862b119c232843723be0d9c3f041078032007c03f840d096610d4135827f014e158c02f84630df61c3439287290e5a1edc3d686bf0d0a107c85395e701be041c7ba87ad0f6e107c25986bf076a0c541e2843b09e21a9451d443b946e29144f481b112f106ce25b8793036510de3c987ac886b118c25984b7081a13f40538f6e878301e440983c0881b029c23186250c2e188421a8f6f08c6029c79b84b308c6119c29c87250e521afc0538f7509ae006400f807f08c6119c29c87290e4a63940538079062a0c5c7b88f550db643cc2064435814e118c2118429893a36aa211c0a708c63dba206d90714890ed61da895c8817029c2318d352dba5ef2200c5f130350fee26b84c327fa12221fcc4d7156213ca1fac2f113a90f960178a5c87b721f4b2f43d985a24b421e7c04f1161) (q (ReplayFast.packedGroup 6 0x3ccc1e284d7093a4b940e98e5d0f961f243e6885f110211cc23884f32fba386a19ccf331e721a5c1c683b51e721a5c1be83c509ae12742d483d12c4a13cc2f783ed197e3f447fa918f09da0ce419f96ce87db0fd43ea83ec87eb3ce4024849d10d2590433583f50f96019c17c96df0c72196c3df8e5687eb1f5c1f6c2c91c5d0f4634b837d078a012424e887f10fa22043eb88690f9a5904033866b04960be48dd97d11cad0df61e2849d06fa39741e5d16327ed0ed6024849d1fe6398c7f182c922c64d3497283b4878b00ac0178e5c87770b248b1934d076b1f5499298ad29a50e7e1279102871b4d9479c839f005a134402484d7093a0ed41dd8fdd071a21fc43e888110be21a43e684732c8251f4a8880671196039412a9104871b006465885a92c4a0e347f243c19562597a1ddc39f076a00b40fc84d7093a017c2d481d30f961f243e6885f10d22204b20947d2c4a13cc335853b077618e423992c71fe90eee26886c3059e0eec7fa868711465ad21ddc5ef08e611c4bee8c311dba13b419f9188876b00b424e8ff31fc6434c3e587c90f9a217c440847308e2130cbee8eda873f0064268849d0b5255946558fd71fa20fe42f88fd9071b13b419f84bc871700bc1bec4d7093a597cac78c7f17be0f5c43e88810e3a18ac43487cd0c8e51f4a8888bd01ca0e243fc437789ae127463f8bdf263a0f5a1aec23726350d66a019624869f052c913434b8f4e5eda19fc57d0f325bb419cd1df0ee64bda198c565057a158a194c24b2d8a31fa191c4ed251d0c6e196832f0f710c661d892d0862f0fdcaf0431187ee4f12186c41301c643da184c01921990c163c0861505fb0a4c9bd8ab885f7457478442db82fe13840a0936c8593458ca7f42bd8e52481a11ac2b721d908963b2985c84430a341d692b083b30764826849f1bd1087e02784df270a000c9b74215904e0b62103c6692f7a131c92b92210a5e16e2102c385311a23a20e9c49d21a1070e09c81c1a5e2348a0d9c057236106a61d28151025906961f095f4829b23ac7004129ac825d7c8dd410780562e5a075c29d2035037e1519312814f05845c24079828a0a9c0484025893a43f2011c7d52371007e8f48f1c8033029c03c84630032119c00f8465020e04a40e982250c16189430b81c1004a14ec39e85570aa2037c01181b311f221cc0a681a501d637349c1807f016e06a2075c129044a029c0e9860b0c4a185c012853b020e155c01181b311f221ccc6d801f01d605340d284a109ae23f4892873d038217bc03c84630032081483c8e0121de4e0c03f9029016e092c82481c320fa57fcc6942058252089405381d30c16189430b80250a76636c07581070aae008c0d988f910e605340d288f10e62119c232855101be01e423182051a6e37fc783938302f202dc4a38983208e0e3416a82d7107108160948225014e074c30586250c2e009429d81070aae008c0d988f910e6636c00f814d034a128426b88fd224a1cf40e085ef00f212cc231801908ce0f3c6ca90ef270601fc77280b704961aac0e18f0b057608420e1c6db29560a648798959131e221468193ee834b029c2318465319212748378fef30623c0a0a6c0a708c641cc7f89075094a60c478240eb820e04a40e980250aae008c0d988fd224a119c23280a70c1615441b9836301be636c39e82250382185c31285ef00f2118c16980eb04960c440d481a500be6324069814d0502558c7b780a708c6119424e906f20e2136436d94ab21e625644c788851a0620bc18241a5820e04a40e980250aae008c0d988f910e6029c0d284a083670fbc3a1838d12a506960838129044a074c31281c1004a1cf42ab846708ca182c2a880df004603ac03c83110352636c30b81b312b2254c4a383ef11e2459c0e1894f128e06944a28079040a0bec4a480972bae62940b24205814e118c82481790d55070e3d587a912ba257c3a384170f1906ce0e9802508ce1194305855101be008c1c691410e8506a6053846308ca3fbc7f881b3093a28a44ac98872bd903ae0e980250aae08943128019003e01fc17080d100f1008e0e9860b004a636c2ab873d044a070430b86251322008c075895b148a029c03c84b308c60c440d981a3035225ec50587ab07761b1411a8f748367029c259846308ce3fc47ee86db1fee57fc35f81b32299008e0e980250aae256c30598db132212dc01181a914161ea436b40238252089405381d30c4a182c01298db1322155c4ad80eb0386275c522861700f212ec23180231fea3b549c1827d02fe3f7478e82ef025e0554aeb89c08387029c03c846308ca034418d8a0b03523fbca428ff081d7074c09480250aae256c053860b31b6264431284630032007c03f89a700c2373470081791b2900960e980a7004a1ea43d28107044a185c312812901d6632c0e18205043e081c3128079055a032a103c07901a6053404b82150672165c103421f80f20c5c068420583860094083856100f21b2c16d830d0d1a1a1410d85e0838704a411281d3014e03ac01287a90f4a041c2b0807908d2118c23384652c5e1b2c16d868d0d0a087c1cc8311040a0a04c2b865f22120ffa0a6c0a708c611946f39045093a410a075c1d3004a1ea4083856100f201dc34686cb038603acb96833f063103ae03c81070ac201dc347811501d61cac110834a81d7) (ReplayFast.packedGroup 6 0x34425dc03702ce4d72232c75b051d10de3ff927c88230f2400243398eca2292160c5690be2167207dc41105823ce4024849d01f610dc71740fb867203ec79c82c108224e8c23282c32ea61eca232c2ad256a0b84ace80172b824294369866b2c8221ac42f962d1e6d0f76024857510b61814297918881f70ce420882c1005a3ce402484d7093a12ec265803f01f60b0ca9691831e3a14a4ace83dd2f06092c03382830f9205fc23287991e7d14de016804908c214e2294c5a91862149695883a72b3903ee25d803f099600b4024849d08c21494043852905460ab4ace93a901f61d9429b85410a7321f418d85388a8316a4b128ccf25621d545b4453990fa129443487352c8114de00c83232196429207dc5a9199a03ec958452f82da14ec056915528f914a624e85a9196a3fb465b8cb3094a60da292c4bb007e132c0168049093a3b6c76987650546149443f888123ee1f3403382ad05c256749d4824b073604dcb7a831c8a4b30c42d496250a47604c76e44bb893a0b8429184bb093a58b4a1b97371e7d148e76d8ed52c5a2184440962511d63b72285c73b2eed10462088f408a0751f429892fe887b21a43e6843ba8fa48dc0324411887a0b0419c8f39093a59bc208811b25f200b426b849d1fd20a84121917308761f52208c411087a386cb068411058200b479c849d1cba140c31c8473286e5cdc7324503a5ea10f67a0843d067210441608f39093a142c14985030a46149429485f11916046c7fa45299cc6046c7f94525805a135c24e9173233e2fe45fa84a51cc5148e24e968c8a1700b424e805f09de032c28194c30a1618e423984bb997a32e47f984a50975142e0168049093a4bac9a2932b0f92019c1259711063d140e70d811b1da910462088f410672140616386ea88d3172ca3e441185820ce479c849d0b5211a423f8cd719aa33448048edf094a589420844a5810e00b402484d7093a118443f887d110242c443487cd21764f24b20947d00ce08e420980e704aa1fb44218803119219bc31784af293615b40c244699e720ce4160849d094a402476f84692c4a12ceb46900a88d33b7c66a802d0092135c24e887d110242c443487cd21764f24b20947d00ce019411c80e704aa11a2252c4a5005a0bac24e82c709a21b143618639096612dc76a834b09775894b468ff486970064024849d10fa22049a284650f9a12e4367834b00cd12de016804909ae1274239822310ba219c43088690fa62204b20947d2866019a259c2c709a21b0c31c8ff308e63b6ca1b9737200d129601683d724da563a23fc2c7259911a66688edf020642ec9e4846794ce1fba160c2c10672497c7984465809242c443494fd2dca5902231c79325611176c098fd8887b4be419c43cb8bde0c12160c2c107963f42160c2c10797499419c42c185820ce479c849d0236395a160c33924ca0b021dac575273213b48d942c1876a0b0479c8049093a3f6c7e8802f07823b3c65584cf08c216a49cc86171fb25cdc23984710d321474a21942b1e390ed679c833924ca12747eb8fd1156258947ec968d1d9d0b0619c82c12aca006465584d1058e16a497a87810422185c99f852b0b6d0b061da84d106723ce416083ca881758942f898a087973f5c7e884d7005e1a5c1758049093a4cd431c822308e62174433886110d21f4c440964128fa019cb1283c581ca08dca1843b586721a5c79c83b50583134416043b587163f4219cc3391e650df62ba942486730ce436d837d1e810ce679c961f1e720f2c19c837d076a0f149158e568797127401583ca87db14dc973803f0cc21b1a1e2cf3906720df49d183b5878a102c1da43c5893a0f141e58e671cba563c93a8e1a876b0ed4024849d07da3f421dac4d7093a00bc63f958f0c72092cb6083b486fb3ccc19c960d06fa3ce40e987cb10be4b940168339093a10f41dd8e5c887b108c19c443b8032127426b886928fa42c461c8ff50b962a2c76a442385761baa1ddd37b08e50df67998f3906720df4b0686970776105e32d92f48777012424e8fd10776395a1becf3906724d9424e878106fa0b34aa2437d86fa3f447c6863908e64b0c76743f598fe2f7c38e931a86733ce4024849d06720fd420b84231cb23f9c21bc2a5086b4c949368128884700b4972825330d6563a20bc05f09de034c024849d082e39647e68fe31fce108c7ee84350cc21a3c56b824b0d4e4c9221ac02b093a4fdc3b78900884700ac7f38caf195a127454e8ed0882f3d04a24887f0fae46e4717440d8f86040a1fac3391e72012426b849d07ea10340168417084613cc43e888110d21f34b20926d00cd108e65885a909de604c08e4417805a135c24e85a903a6094c3e6958f11021b6c2798cd7201217c4208d8132015103679c833907ea017c277920f1e610fd624e83f508163f747f3962d1da25cdca1b8fe4881700b426b849d03a6094c3e587c90f9a563c42f88810db613cc7fb847308e25f7476f43f587ea3cca194c3292b1d0fd6024849d07ea00bc7fb8fd10db60fb21fac3f507ff1b6c7a043f58092135c24e958f11fe0f5c12b887d110221a43e6947d00ca03941da83d107db47ec76a82d3288d0f46b828c7e876b12747e88fdb24ea3b3a1bec02f1e6d0ce679c833906fa3ccc1c6c1d30f9221a432c92732c810df619c93311e610ce61c68f390672))) (q (ReplayFast.packedGroup 6 0x64013439384da03ec6d192fd1e810696330918f04ee42e465087f12302103c9c084b52bea06941c983f724864b8c3d0875c8977626cc1d426d84da0b2425d952f1e6d12ee13682c909763cda2dec2d32b5d12ee25d829f1e6512eebed97e10db63b42193c6db2ce50a263c99147271109b6164828904da5dcc7fb426d81f612ec6e6828904da0c9c164435b8b020d6c8df459184fa48a400b9860864f3b54162827d064e1f8cbd243278b220c9c7e845918fae00c4046966f0c91154e3c382fc89770b24bb982899e820b2413684bb051114e616583cb8cb654da144c2890f0e3cdc17ec4d705fa31ac43f84c30bde1852144cf3707963ccc26b91630f7e534c8ba86390a3a17bc3c187b72a6e0fc414443cb9fc6458cbf08eda8593007c717426d81f609b41648dcd25ae3fda164c26d01f60f2c93282c88a53217cc7d42c99e824b5c24c84d71b92458ca69917505921efcc058d8c879709b400f8e6701f6007c96b8d7684db3cdc136801f2ee638ba136cf37003e38bc79883cb04da606476f43cb8a52126429c82a1079514e67a991632fc23b4a294c16b2cfa12642d4947726ce59243eb887f098617bc28e86392a3e296a291c01918710f2e26b83cb22e912ce33586d883cf03f42b1401f803e079c07d84cf274a368a0f3c01f27463ce400f84cf03ce16e401b80a30966148c1598f370a5217f47e6452996363cc2291c4b30d2e007c26781e70b7200dc0518ed10566181200fc1e7003e4a640f3801f21da0adc00f8eab0b7219142598f3d1e6614a436d8522896719147a0401f83ce16e4a1e801e87ff49947eb401f9e720ffc75585b9003e17e47ee401f87fe19147558539003e3cdc027849909661b6ca2382d323f617721ffcf390c8a3aac2dc803703ce16a4277855319623f8c7ee8fe7093217f47e682770ba23c741ff84c3023a16048e48193300d154e3228eab0b7214e42c885531e3a3cdc24c8f410db616f22a9c5531e6d19162dc803703ce4f5a316c639179d079e0f380b70b7303ec6d141e783ce3cca112d4e529e21dd48a385b883cf089427780d1006e571c0f346059daa3b3c58d8ede83cf089427780d122ba079c79c4423869a567c299856483cf3cdc00c822509de034475584230b22079c2678037093218148fd920d05662134a2082d30f8a570485d90a50fca42c4436887d242a597c261853b0db62cc48054605803212641128eab084616440f384cf28823cc43d8803520165cdc23884730a3a18e4b45900b19ae126402784cf0b523c740cb817f261e606c59787e50bde025c43685bb0b72515c3be9041244219ac31b4225844a3cca2fcc5f9003d17f624c962d08ba5cdc7f245f99ab23f9c7f185d188023f9422e846f1f99117624c94372c59089611284ef01a235642e885f91e723cf48f48f1d0ada0adc8c1813709b63d0436d85a9238a432428e91fd0bde17c422e8299114a17f41698c5b03ed17f63af90bb0fd220bcba1830288bb16a4655845c8bf33b5c76d801f0ada3b7c26b8c310b520adc8c1813721921474c0991fd0be23b722e8cf3923d214e47558f1d0ba21b6c7fb84b38932100425945d18a723c74755804f0ba217e48fd82d30976511a2fcc4bb0bbb3cdc3d88f308ba3136c7fb84990802597c237887d1fb642c4434803530da4f2485d9457242a31fc2dfd52b05aa16ae8919152890313b49a24225844a3cca1ffc87f10fa217c85890db217656cc7e64225844a13bc06885ab0b7e0ffc79e84811e82148e01b90a3219218e428e852303ce1d9435a88d9110a55d400c84cb21963cfa291c4db099616a465b98132562600c7b485690be247f41d681370266521c09844818b5230c476d8ed31dbe079c36d848110fe55d4291448180321d9436d84cb23a645bc90b86b5095a18e486584811dba14742f885988b7f14e47558f3907fe16fa2e4c87d2162586a2dfc591097616f626d84f510fa42c485d82d323f6136c27a887d21624f24434921501ce515c39a90bb05aa104c43f885f22de474c0f381191e821d9490b86b5095a1a4434991531182231c8a18805030a17c429e85990e3a22bc293962d194d16460278fe91ed6126436d87b10b2116ae11284ef01a24bf47558f390976006426890cb0b5616a42de887d2c4a3cfa2dec4d105761b1485888692176515c90a82d30cd614ec88a828d0da607d41d487390f4a16be9cd85628b573fcc80384992e6e126426895651fae00d481044bb89323cda112c4ef01a2089479984bb1e7a14a678e8f35028615b47a083398db60ce2112cf1d044a3f7c7688fe31fba1264200968d1fc9089629485390b563fbc7ff8f1d1fd60a743b286db0b5e3f4c32082250d6a17c446d8ffd106216ce2768f8a8b5f3fac3b2829d0db60acc0f8911916f516ae27780d11d5616ac79b45ad82da0b4c3cc92828a83135c2a084f48b573c742a9c49908de154c3d88f408aa7126402785ab0aa511be24c804f09ae15b413b91fb2d820b4c31c90bb0fc642c442f887d08e611bc26180030b2642b22a9c4990ada3f6c2a98fce8b573d0436d829d0b23511cad98fce8aa7050c36d87652cbe150643f887d23a645bc2cf859d2fba1ad229ccffb1fe63b6c8048499009e1b6c3d894472b663f5a297c4d7093200d4297440182fe1002297d0d718fe11cc179916086730a7419c452989de) (q (ReplayFast.packedGroup 6 0xd478c8d9b0c8258b402482232cd2217407e8f1710d213b4b5a84870f32477c305844f0a7647ba1a5c49909ae0d2c2fb945510fe21f442f90b110d21b8c7568087009e5fe4a0690bb0096515c90a817704721cd46d2874788c200bcc07955b06364dfca9546e3a8aa21f443490b110fe217c24c84d70d7a00d4b16863d08e21b8c02797f92176012ca2b92150e671e3c11c8897118a19ba371cd9f0dc63bea1a5c4990e220d2c02797f907f21ccc847905b2892384a399c4c3069600d424c845d286e385482e8727aab611cc0e997dd0f911c4624c8de1202a3bac81e856b805e0d4636d835087f321fc3a3885f2c5a38521a5cf1916363bda13cc27906960fe400f856b25fa4ecc71b435b89da09f49d993c9217605b416986d70daa0c743d1867b06b64e6c363c01527d10d6e8df835b02d515aea2a849909ae09f49d9856b006a1b1c0278e188ad74ecc71843f984f20d2c2b5801f07f235cc24e80492bbe21f444088690f9a5904718866b005a019c12586891c425fe439343f9803e0d2c13c856b0bee0fe46b946bd8932515401a87bc8ad70b1c00f93650d7a36ac26885f709ae118424e80492bbe21fc43e8881216221a43e6964128fa1cd47a3802d301e019c08080ff049a3acc043940d2ff255ac18d81a3108650d444d856b0a7d1af6268849928aa21fc42f87331b4a00d4976434b84f2007c1a593b31c4e4bf40278e9109321af2363c87f10fa217c4348473249212221a5c279069638f235ec6bd1c4d0d2e175801f058e134436186390d8e16a426882c70d8a4d9438890271bfe3c1c016849d0696467a379c4ed0bf21c7a363c5a90932134434b84d70de6013cbfc874d2cbe1b1c3a5802f2c9d1d3643f887d10be4d1423984ed006a40ea379c4991b3600bcb3486f28e9742c443490bb0096515c90a823928611d1e017849909ae21fc43e888110be21a43e6955b08e651f4b2186432f391d0623987318c7216aa393d34509da3a4a2d5c4d121b109e62d582788dc342c4bd8427989ae007c13c92fd0dc23a442fb87271c4257743c191df1d264dcc0bc85690fce202c45685d70f161ebc21683a103751cb628e929e8e4f007c13c92fd0dc23a442fb8e7909de3a140a480cf1c424de4749816b0c16297a370d2fd0dc23d52390c8b10e2f198c38b93b08dc33564370471f89da533486a840e8dc34bf437085f71ec2052475993791ee616a438cc4ed299a1ae238bc53b2d2d1ae626886b88e2334f426885f50d7241e213cc5a90e220e3471987170992196498c8e310dc62eb4c3182788e2f35fc3718e6c871b3a446c28e73071a39fa388d3650e223d549b28f470dc636aa388cdff208e409c24e81d30fa220bc3888d5920c51c46016825308660a5417f82d311d641e4a928f068dc7577ca0181d28dc34bf47b845bf83a636aa2d5c01f093216ac71880351c7a515443f887d10be11cc23885bf1c3e013cbfc934509da3a022dfc5bf1c311af6bfc968d1d451ade35e91de8b5712642d484d10dc200d435b85f728aa21fc43e91d310be42c4434847308e218e47c686c3059e1b8c02797f9281a42eca2b92152a5608e42d546e38ebe1b8c25e8ebb1d62052496a46e38dc616742b3856d081e13b496a8eca8dc70524c2346b789321adc77b804f2ff25a3482d46b789a2126435b96032cbe1bcc37187e310d642eca2b82d305ea0bbc33582bb0da61b143d38b608dc700d437146f3988e1ae478b46b7806a1ada370c6e128aa21f424c86f300023ab4bfc934509da3d3a379c6b728a91b8e42f84d109324082370c4991dd61b3e02797f92d1a40ea363c4d117c2384c35cc4ed067e103a35bc4d1093221fc42f90208b7f515443e88692162126402797f9281a42eca2b85bf24291a2e399801e86bb1264024964106ba019a32bc08927e90fe624c83f88b7307c4a4994e704e6601a2cac4ed0ba10e4ea53809085935a749cd91df067e5cec32b830a81f74bd431c94dd2cb211d200fcf3901f6499400f426d89da424a00fc0fb04da16e413e97af00760b2400f85a922ba0e4c170868b0b2a1de479e88eb0d6d1aa604286a88d6f3cd479f86ab8eca2c12354cb052c261a6caba4595af025e0c00e843f30c1164614982a12b3a48a47b583a3003a16421d3c3a7051d03ee799801f04da03ec2ca84ef019e16a43308da3034a09dcaea467182da0b4c941459587261b6c164916304da135c07d85a90b2a131c8ae8b550a622efc6e3868b0c72197432692212b7a5f7c3ee85ef11b259342db459587261b6c164916309de007c067826d09ae03ec338868b2fbe553c2f787dd0faa236441790b110d21aa431c86b50ebe1aac35b85f10b2a1d943db8a632e563da235bc5ef09ae3b6c803804f2792172c24687b70cd610b48c5868c8d571b6caa787dd11b2458c31c91e30d691aa6345954f0faa21a485884d72fbe1aa435585f11e7d1aae26b8edb200e013c9e485cb24e61232354c7f1096a553c3ea90b11d561a96a0593c88ce31b6c34b91631b8e19c401897de8d1700c4798467189de034c6e985f11baa0fce55291df2d6a0fcc168401980322daa32bc0190d6d191e00c92be8c8b00645b640f9803203e203ac01900e9185600c925481db0064076460580321b3a2fec019232117e600c87528bbb0064a2045d180324f3225ec0192195103e00c84bc804f) (ReplayFast.packedGroup 6 0x42c485d82c305a612d410c87f08ee335ec6c386db2d751d9e00f81a30bee16043b687671c651dbe16880df2c711d9e2c084ed09de033c26b94ab10fa42c49e490bb058605b416983a5236e0b443b3476d8bee135c6bd90f3295635f443e83a521620b0a3b0c4ef09a639e425e86db2d763a4a04fc4ef019e007c00785f71c8e1b6c04f81652d76297c3058e528e3f013c0078e450e3e39a417096511cd61da4397c8eb1ce91c7e027800f1c8a17dc26b86db21e652acb5d8e6b10fa39d41d290b10b020b0a38bc2a30eca052468846cf8c722c72358c2ab074a5622331c717079d176e17094f506461e7c192d2e3064914969d896970cc50c9627686d50dae19ec3d1939b0ac2176c2b242c3a79242ec0b682d304b7370409a409b851a0a3c17482e70135064e13c80991c31059e13c80991c79027613c8e410133007c0b381930586026404e825b0996149419293a523d23d4c3b484bd1eb9149686484cb0fe2197432686390e5e16a46418f210a3a1cbc02784cb0bee135c36d90f329560a64b5d887f2c3a04dc8c182b7193a08847b4425b8e5e132c12d8325274a47a47a28769097a405a192c04f0996135c36d90f32d7647a425e8f6884b7132c3f8865d0c9a432402785a91936320c7c986db2d7608847ce409d81320b0c0c98167003e135c04e825b09964e94757425ba1e605568f48eb0813b432428e84d7013a320c757409d8bee52ac43f91d32d463aa204cc2c3003e064c0b385250132027438f825b23d20c943b482a302921d942fb86b104fa0552358d0490b0223ac16990bb0fce4724b5a880b2b31113e3b285f72b5221fc8e9916f0d610c96a258f5284b7007c292804f001e512c7cf4155816e0c9204ec09d2896403a04ec04f001e17dc02f849928aa606cbfc887f10fa474c43492151e3e3d0c05b827d02aa3d14893952b112e207412d8a8c8133013c00f85f709ae1b6c87994ab2d7621f485893c9217605b416986cf0e3e1d8422791e90b0200dc2d48d1f097a02643b3809d24ce62748df80190752487c80647678b520a3414583a903ea026e9cd977c8133026c04c828b004246fa3b0c01f0bee135ca55887d216242ec169804f0db65aec00788eb1f691b3e26b804f21e6003c3678f1e8a4b14943b08eac82ab02dc0aa4325855a2aa454f87ab06491d8635e944b1de11af632086bc8a4b1494399cb1b1d6514962fb84d72956149426b90f30e661d4e26b85f7295621fc2b4887d10ee1ff4879813d02e658a4b32452589ae43cc29287339d7e47a4771452590fe474c2fb813d0ada16743af91df1dd90b0e0c98167003e3af4161852509964e947af472f8bee520c397452589ae432428e87330ea652640a485248ea716a43a6cf891932604a399c5f721921474797872f9a464ebcb5142198432600a161c01f03263af47a8871f1ee9055616181550e5d1c7e02785f709321af401a945530360fecbfc887f10fa05d442f90b110d211c485d92152d6257ca2e8d2150c7a1cca292d1e91ed5064e0b3801f03263ae2289cb1b075d064e7c3819309964e947ad84cb0fe21974326804f0b521b6cb5d8f8509da174438f444fa3d23da2110c4ed081e174428941939f0e064c11083af2896411a1d7c04f09ae1264b1697f910ba42c443493c92176012ca2b921502ee08e484f889510490886a2590148327013c26b86db2d76088414c8b1b20f2064c8f48fb302e25ad4216844e8327088458d804f0db65aec83c8d3d05320bac2d485250b025ad48ef91c9075e5d840c9921e8a4b418c21984d71f6605c4227d5cb04470b4c4754221809e1b6cb5d902720761264b2f84ed3161059e00f8223089e1d343b08db50ea6059c2778525009e007c26b85a90ece43cc0a484cb097a00fc864851d27622f941108dee8ecf132c02785f7097a3da46fc97b12d761d9c3f190c90d36474cb494525aa5a055406890f482cf00fc265804f001e135c2928db921e636dc0b393a88a4b2eec01f84cb0b5213bc15b90ed0a4a03423a9c01f0ea6379c027800f1b760b848f48df311d638043b4d7b1275e55723b3c08709ae11842b493e72f611d4e027800f1b76135c3a94221855a0b84110476183463d1c0d1804f093a5fe42d48c6130263d3a0d1d5df10fa42c485d88692c8208e439a849d09ae51f444087cd10fe474ca04817502ee013cbfc80870bee118401694c726d20c6c12a81a3270d1d3600f844f0e9a362a3aec765238d1d6e39a873709091d4e87991e91be51d3624e80492bbe21f444088690f9a59043358ead005a47c4033474b8a3a5a8a367d1e91e89113e111801f1d723d346d8804f0b521274bfc83f9233e17bc2278f8530261a2e27694cf2365113eb46907887f3127402797f9005a021c26b846110fa2204858886906361f3485d804b2ad65904a3e94c70e6a08e412a88431192226ca17434b91d641e2111c4d7003e126411185f728aa21fc43e885f216221a41a58087009e5fe4a0690bb0096515c90a817704721cd43a38da52c5a36d21a5c01f0446515443f885f1d5a58b43458d9e8447007c1a582eb0932088c02797f9089e0fe426186cf0c8258b437194371c251b8e9f281ab14ad1b3e24c804f2ff20fe4261965f006a135c70a874b0f922174b21847108e603fc0d586432792224c3f2886d291d113e24c86ce8447126426b801f1dd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x190e38890268b93554cb1244898eca5d9c90b4481816a4a6a130c5ef249d08ae0a1854082ef00bc1eb958f04a609820bac0d116b5049e04c812701ee05d493285a904ee1984aea81a509de033a0bac0f7003e172404c81270bee135c0ba945502ee499473c417784ee52ac1158e9482eb499470c887d21624f240b697b109ae4f8c0ba84991c9655f474941759c3213bc067887d2162135c02597b110d209dc2fb921501022b54546855915b6419456940ffa5ae38aa07bc099024e03fc00f85c90bee07e426b80f70cc205d40bb864324ca013c0078d7510fa42c4bd88d870b021db20bbc49d003e1724aef887d01fe02640fc812701ee1984020847d09624d120bac175266236220bad5df10fa4cb472040f7809e13bc07b8697001e134c0ba90fd1aea5fe425e8d8682eb013c04385f709ae1274aef94092ff221fc43e817502ee217c8588869217651f4b2082390e6e1d1c72584bd1d2503de02784ef01ee35fc87e981f2ff235d46c38489097903de02785f7093a577cbfc887d090203da321d4ab265e35ea07fc099024e386204fc09f005e556c371871d01fd172604c81271c791676b5a831311d5049e9328126891312c424c98b128a9049e35e801f0c86049c2448277238a013c0078697007a1674b0d90b110fa51547cf8d0523d207c48fd920d23965b0400c82e705d20eb439595390d1a1e2484d459d8bee135c2e494aa891313bc90785c90bee135caef94552956379a093d265238a049c0b7c4991d65055624e84991b29049e35e801f0c863acc75784d721e6049c0aa8ea8824f135ca02887d10d221fc42f87fd23a617dc230813d024e15b432b96a30ea6167434886930d3e11cc00080030912121c091873502de431235ec01f0c863ae48e2803d0b521ecc24c849d1a7a37fc13b8787208e02dc35e82e5300d1e1e13b86db1a7a00f48fd82d305ce0ba485d939b0fd252d441794510f0d1ef602787948f6749943d5c04f1eb61e7636d8795ab66511a3c3d21120c51d7626b8d9b1dee0ca601786db0651190e8e29565003e190c356875d09323dd23b4c5812f2d1d7626b85c928091af613b82bf016e0c7a356d5651f0d190eab28ebc835706ac5a5912687f33a9c97e8d8681ef03dc749435d805e59a2130c02f093a135cac7823707e906ae3b286ad0eb903de26188810f9a21f4434887f10be1264017809f2ab611cc290835c813b1e2c369409981321af40d58e31003e026435e809d09de0984321853122ba032c1fc8d871ae217d40bc861714ee156c2b2967501ee045a1fcc3f90bea38fa1fcc49d09ae13cc1fc8e188c871a5c2778e932bba3884bfc96bb093a43f436d8e7904fa14ce30b9757075f1be4299951284c3007c04c86bd013a0ebc671857509da18048d986970b5235fc8e491892d6a477c2a5841d04c117963b491de875f338c24e84d707ba3882171c4c70e3d098690f976083571d9c720409d8b5202740d585f50bde098458d82e3075e38a2171cb1b0aea13b422e91b31c3e5ad41be88eb08aa152c171426197fa39d43cc91df06fa13b43be87750a865bb438541ab8932130c43f887d10be21a4b168e1d009e5fe4c0d92151cea05b429d857509da18042f2409d893216242d48795006a09842f785f50f3a15d427691b30f0e4694aab847308e21f2431c864301fe0274b5a885b06fa10742a5830a813b02746c440ff8bea12649b481ab01fe4f2444994a08f3b1d8475342618b521e5413087611c551e563b08e768f1f583473c478d857259da3c3c09d1c551af614480988a2715ec20742898d7a007c144851307764e8c00f84cf0f0e1e349d28daa8f1b013c24e97f91ee51e1e0278f732d761b6c7aa46bd803e0a2428986bc8eff17d4a5591cf11a91da613e97608e3f15d420745138e3e144c24c871f009e5fe41dd8f4e8e3f16a4756962d10c2220426185ef0ed2126401a86412cd23aea144c01f05121c7c10c87678b521d863c0861724e21d8238fc04f099e16a424c97f90e3e1d9c13085ef1f121da626783b48ecf013c24c97f9207e18041da471f809e1264bfc85a90e3e09842f787690a3a1d9a3b4c0350a4611c442e90b1268a348c25c84cf1e5a055c8e84767af0a4bd4a6e93fe8e3f148c38f4761a5ea1eb432594dd0f26451c9ff471f809e1264bfc8f4e85130a2435ed3a31d6517460ab857b23a10a2600f8ead006a0a2475e43bb899e1772144c4cf0b52148c1dd85ef0bea312c3c092f50f5a192ca6e828887771264261887f10be0eea1bbc02f06ee563a292d3a31ea90efe0168d28814f133c05341a38932135cc36965f03465f7443e427989de5fda130c499009e5fe401a981b09860fec0ba887f10fa217c858886908e211cc2e890ba84334e8c7ba41a389ae126401a8c7e8327126426b84c3301e21fc43e80fd10be21a4aad947d0a3a5b6a0b3c787059e4fc401481fa813f012424e84d7005e130c1fd887f10fa217c434955b08e6121c38e888c813b18043c0953324e21eb429583bf25e9026600f819302ce09e404c809d0e3e068c35e85a9013e086493c801f2ca2013c71f83cf0a760984292421985c2013c0078e4b1aea2fcc13e85db1ca61da4bc58e48813f007c13c8099032602740b3871f009e027c00f804f0d7a1d840d185a90ece1dc471985f7009e135c36d90f329565aec7b4887d074a) (q (ReplayFast.packedGroup 6 0x4714ab2879d1ee908ae04584830456049a2dfcead03a6362a200c5bf1e8d08ae115800308023abc9858ebd1d5202d42b68eb310022b0409b83391d6110061158eaf04561004359cd8b077e3ab2200c22b1d7a4d943e2422b8116120c093800308021cdc26b822b2c4a13d436d8f5518ca31a43ae422b8e6e02d443f91d322de08ac7aa8f430996200456080df026e3d4c3b286b2845721f443494570cd642c485d82d30e6e02d401b822b2e3a13b436c87390f460422115c6db27921a5c05a80372b0a1d347a78f2d1ed21ef42b6876504551d3636d86970ad205fc7928f1f1e4620043de8765026e150239bc335016a1cdc858887d2c4a4c2c3a68f748e6f013c9848f2f261e1cda35ed2fd1ea910060d0800308021af40d087ab077e512436d8f1f10fa0f5c858866b16ca4b1c7a747ab810e3d546328f4318d214dcb12875db0263d7235ec04f09ae369c6d086db09ea511c43e82d321624c3c35cc8eb1b651006001833503da10047a88c9719261294b1287368803135c35e962509ea100401686b88d7b021c29b93651e8d100620096252d1a4d947b94401810e21f4440853721621f347a190bb05e6531a0f6cdab26ca36d2001c08b0906049c0f6926503da100400186ad8f565f5c3ae41ed80061004356417d809e0224230962d10ba42c443487b9279242eca2b81ed03d605f43ff46ad9e9a58b475c973708ba3e12200c0030d5a10043f7846f9e421af4754440180061ab40d0846f08021fbe05d82bf04e25042200c3d11d5e10043e7d68d1eb911be00186ad24ca000c356846f2fae362a237c0030d5a1af42378da68d5b1ab40d087cf1e3e58b442e8861216221a44408ea92c4a06123e7c4d7005e01240d087cf10261f2c435887f2a0a019ca3e96412c4a0e2411b80e502061fbc40ec8bf21fe50ba409c85f2c5a3ab23e7c1a107a21f3c2b68401100a60bc7a748038f325d1a3e7c7cf08021d3a1e8c6db07a106169e490bb28ae4854209823901ce061444a88028d5b1ab4409922d1b41204e409881ba45a362a409c56d05d6100440292791e9d201604484d708c258b442e90b110d220f49e490bb28ae1a440be82390fff427c413866e8d5b0b3401b80b50f9e1ab478f8b1b1e411f3e7578b1b1d591ab6200874f2b0a1ab23a7cf4308ba3d72356c56d0db62c6c7a2876502860a742a042cd9b4e2c6c6d24003859a1ab400142cd80060b347978ebd08021cdeb468f88859b4d7c0ad82cc881721744349641005e012443387d300ce08dca8284d728fa03949619430859b1344166821183e24b02001c2111f0e102c108800301760b1c26887371d71102e001821108151d0615d92c08a5f00bc3a0440b805e3d347ad90d30f961f243e6885f1102556c23984c32fba3ae2108c0030a5e02ec1088f2f09a20b1c39b8ea88423084475e8401305e3e22108c0bb066a134496e82c726b6005409b87370ada00bc0248c2f08163aec10894112f8a4bcc125875f0a3a019c3e7859e881715b42054737805e530c97645738fc621acafb452f800614bc02f846b0f8a3cba297c1a10a5e3d7c75e8f5108021c9c9b0452f80be11ac3e24003800614bc6c5930b1d7914be2b9852e8de34f5c7c34573822202d401b833526163264a4f805300aa04240c791f28a5f14bc6da400380063aec6c58eb90222589443f8ead10be00d461340a3816a4f5a001c0031b66028c2688f88814702d401b80a305763e22001c04f0ae610040bf930f0006606c3f284d10bde21b470a921502224c022b9cda1006e02d49eb8f2e80075cdc0278461080205fc98794430ae61f8c3f287fd10da515c90a87350c5e36c49b18137119a0494001832f0e9e11c4239871d0de10f6e017804908c25cdc5b2944308e642c434c83da86770df4784432d89ae00b4a64825321861f2c3e48283065a07b40f58811216221a400290bb28fa590419d82d70e6e039cc6247f9805e012426b86db2892563c5ef8c7f10fa220412b871d10d21f34a3e97292a091fde91e87f389061f8604580988f8b022c24183c1024d1d4e15d97e725810f063e28eb31b16134434b87531dc20aec1e086c30c7212da3a9c02f0d2e0cd43a0886710c21f4c44090d30986589477685ef0ea51ae67a78c610d711f46a1b97371bdd1f160d087c51b561f443f08d5920351f8604384d70a6e13d43f08d591ea51f862d5863903a6094c3e490b121760b4c177911503d2430a3e8cf47010e14dcb1285ab0c721f44b4690488fa3074c12982950f92430c85881e9223a42ea3e2c7c50a5f369415d84d10d2e00d4976885d10c25cdc858886911024f2485d9457242a597c07382d3047244542d5943103d218e4177852e8f8b00bc34b83350f0e597cb1285ab0c7211cc96184b719b61ae480b47c38e4e130a3dec299052a3daa3d9c2e12b3a42943694727805e4b0c39343fb816a527c022810907f619ac8a24787805e021c43f887d0a6e217c85888692ab611cc85d94570a42622a3b6c5372c491d4e34587108bcf3c6cb5a8799038e111c22b85e7258e152c12288ea8e8f2ac46cf472b9df6367c0e98eee8b5b4f242d690ba8e2313b430687992d6a61a4b1e91948dc749bc6ce43d189ae13d443e886928fa0f5c44087cd005e590cac780e504ae0f4234fc499093a37fa321c6970d3e190c35ec6db0f791a7e58d83bf1bfd) (ReplayFast.packedGroup 6 0x7b40b3808b0906049c24e879d1b4e08740b3849d1b4236a42b68143067108760b3849d0116120c09390a3219200fc265814f0142460c2418bb3176e600c958852d2b0e12f493383ad0c4a1544148821d02610cde9378f5c82cf059c75c83c107b60cdc0b3809f0116120c093814f2c56027c0a7935b1d7a02ec04f814f1d6658b443388610fa6220426196250bde504c07e95110dc50f6e19b8167013e022c241812707820f6cad68ebd013e022c2418127029e51a425a9661096200dc3998ef1186e0fec2f8926f1df10f6e1e0833702ce0f6c3e28ebc87b73abc34b8b1b0eb90f060b38eac866f027c0b3808b0906049c19b814f21ea02ec5f3803f26ba0cd426b872b0f9a2204b1284f30bde179a19bc09f17ce362c756809f029e43d405d83bf1d5d059e045848302ce049a0ead22d1b69059e04f814f256e059c19b81d50659079e3f1886b0309075604f814f21ea00fc26583372f7a079c24183c11a2a49bc958862503a90f0604f814f21ea00fc26597bd0342021c26b8483078214dc27996250bde49bc68b92b103ab1c042c287930f6a561c0ea8c32878300fc265809f19b6604c95890170b0a589443e90b106930eb4161433783ce059c0d08337077e3d3404f814f23060a4ca24887d216221a490a86db07ae1cd4027944705aa21fc8b791d3077e0684043811908c247a40c285f1293614f434886930cde230462e8f45115e1d94244871d0d690cde1df83d11e8d079e04f81e7066e2f9c6d3433782ce0cb67a18f550e9e5cdcb1641e783ce059c04f8be709ae1b6c27a887d21624f240b6833710d2515c335804f288e0b4c01f84cb176e118a0f3c167013e135c36d84f510fa21a4a2b866b009e511c169821928d212c436a41b7a16221a40c24167813e053c0d08167036e132c01f9183052647a425e935d1ed6079c82f905d1a363464166901883cf079c81e93d90659079e0438f510eda3e220dbc167013e053c0f381b71f0e08847ba42cd894a5892110c1a10f0e08420dbc05f26ba00a400b911505a642ec3f287cd29921f140db902683cf3d7c0b3809f09a212f40f3905b208e5cdc29741e780be1f120b3c09f02ce2f9c01f814f26ba36d20b3c1e7096212d40b380b5006e027c0a79587066a5334995879b307508467c3962524de3e220f3c09f28d2059a0dbd35d0b56005c31c911508e60b4c8b041679b620f046da409f813e3aa40b39265036d059e0f38211013e059c0018f9304423e9422e8ce31f3d08860b3809f0422000cb9b962d27463e7a0f3c003099e022c24181e7013108462418221003e027c1088f2e844306dc923800283cf057462f41b7813e059c790409f836e027c93281a10fe506de0db81671d5d06de04f81a102ce000c0458483009e5fe404c9265034216a42678f5d18d24e6204fc483003e027c001815d02ce133c62f8eae813f000c241801f02ba133c62f81670906007c0018525000648f40b38da7013e135c1ed83dd1eb9027e04f81b70342120c045809907da000a04fc003036e079c04f82111d79027e26781a10906022c04c90eb016e348c3f187e510be1f3410881a10906022c04c81f90b123dd404f8db48423120c0d0808b2aca02620f3c1b70342120c045809902ce079c2108efa83cf000c0db81a10906022c04c84cf09de348c3f2886d28ae19ac5af80d104ee1a320dbc483003e000c0ae8167099e0d2462f8f5e82cf079c0db82eb08de000c0b381b709ae1b6c27a887d2162079c9738483003e348c75881b70db6135c27a8885105e120c0b3801f24220b4c8fd81e6836f000c0f381b70906059c00f84cf08423b34c0a85dd1f95079e24181670fc106de0db81670006133c3f992e70566084475e41b78906059c00f8d230fca21b490a853b216221f43f3880b02e2000c045809925ce0884219813b2d5e06dc2f781e684433dacb0185231ed1059e00193a302ce000c0ae923d0342133c2c48221109a09e626b86db09ea22043e687f9080108860b3800302ba48f417584cf109a08661668daa82cf059c797800302ba08820b3c00302ce11ac10c923d05d609e2378c51d0086519a1a4c0030443133c15d935d002e3304960416780060574267884d066a000c0ae8167185e5f3475e4167800648f426784d70bba059c6da8f751ea23e2401781fb84a660820b3c00302ba48f49ae82bb0052005c14582d321761f8c3f2885f0f9a10040fd81672231000e0458483024e1bc400183490996022426b8f2b04424e947ad422190023234644813709961b6c27a887d0fe2197432690c91d7243041108f848de3000c1a480b5007e0224378434980064a7404483491eb636c41df80491e9a1b6c3ca8eb88693000c94e800301120d249b28fc887c713b4232840e8693000c01f80891eb636c47c383e326ba3d3409b81d31d721f24860968d1f0908ae96e8017058e4ba2001c0031ee202260458483024e022494e822a8113022c241812700063c941158003011202ecac182bf03e24b4437a8271239659e41a4408981123d1c3ff8813a45a36aa3ffc1a11d6614dcb12982f1ee51ef61cd828c8f5717dc00f479d82b652da3aecd95077e3c2a3a6c6913189118e23186d28e6f3edc6dd83bf1f291b6685888692176515c16a862f0cde230c420422b8456000c36c91c51ea91b6600186d9238a3aca36cc003009e))) (q (ReplayFast.packedGroup 6 0xb4c17a83db029a0eac2b3933b1b650f6e9e4816d009e120c2b482db2f62007c1d58dbb0c4a23445658df30296527452f851d039a4b121d5c4c90cb229549a0847886c32f1c1d58dda851313bc00180cd009e135c2418de52b7a0a5c3ea90b1219e0b4c17a88eb1c2e5ec400f8625153e0a245654327813e039c0bd832709ae120cad4957509ee007c2f7833509de000c06683db080238046ed95d106c11006264865914aa11e423e8725002e46343798be50ee64b8a1edcde51c2e0a5c075833785a2241a07bc327009e000c26b9625280a0cdcade8031052e1f543ec826d036e1f3470b80f70232050452a878302d2296a19bd68d1bc50c9e43f87d72b7a36920bdc0e7013e0cd40018d89000635fc32c84c9175a0cda073c04f010e135c230849d02f600ac193813724a64e4c967890126da1f543ec8735046e42c4434831b0f9a433ca3e806508260bcc0738b9e864f05ec015849d013e13bc00180cd09ae120c1ed840120ba411c9668293064d100624e804f25ca0e3481e9027259a0a4c99291bb07f70bcc97d43db8056127402784d7090632a400f83db07f6589427985ef249e1f5c661808d036e052c3e48f5300ca1144a9f43fb995200ac24e804f010e135c230887f10fa220429b87d721620c6c3e68cd90b810f5e654802b093a013c04384d708c223fc1eb967310fa220429b873521620c6cbb843db890632a400f802b093a013c26b838d07b60fb427985ef249e1f5c66191bb036e0be4bd943ed90fe22043eb87cd23760be48d743dbac4a17c443e917321620bbc867438d8056127426b958d11fe59cc43e82ed297505ee24e8003090602640d0817b1cd239fc5ff8c01094a5894b468e8082f7027c001817b071a3a920bdc003090602640d0817b07b639b20bdc49d009e021c26b8461299200b412985370f961f241419625216221a40db90cf2aa251f40bd865705aa18bc36c866f0dd25ba446343db866a000c73b8bfd0757132432c833794aa618c3bd94f50e1614b498c432da8320ca697185648443135c241849d044256c40158327a3765e4c8b987d704c3098400f4221800639b41df8e78813f027c0b38da7009e135c6d2943f00621f54bef90b1219e0b4c1108db085131144168427990d2013c23085c70b9606045c8874d091908862f886b8843312d49584167800635ca075c4512d69027e24e84d7013e00ac06d8c6318ce3d0c1528a6081b70a7c193409f800638cc1df8e308007027c932808b0906036c001808b0906057404c40db8132027c9228002813f027c24c80eb01b63d52075c0030116120c0b3923d01325594001809f02ce48f48ae84991eea000c241808b01324b9c00f8499099e135c0758efd2d4a3b143bf85dd1e1103ae36d80030906022c04c92e7003e133c26b804f2d7603ac15981f123f60f8c1698f691ada433a0b3c09f093212746d580dba746000a04fc0db1d5e000c04f8157099e2134001848302ce48f4144416782ce000c26785d1013d059e06d86b31d79036e001809f02ae036cbea80db013e000c0ab84cf09de0aec0b380d10149059e0ab983281ef3804be9902881b7000c04f8157099e213400187f70006133c04f8157109a036a075d6a50005036e06d80eb09ae3d447ba8db51ebe074c39396e281d7120c04580990342036c0018589043209e419640db8006027c0ab857b09de43d48ee80d08113036c097400382ce03dc001808901d6022c2418127029e4d7c7c34167811203ac0458483024e5f5c8e2869e81ef03ac0458483000603dc09380bb029e4b2a07bc08b0906049c07b80890d5a03aa07bc08b0906049c001814f011203ac07b93ab1e0d03de001814f01d6120404480f70c86411a07bc003029e4eac07540898116120c09380892fae03aa044c08901d6022c24187ef01ed0226045848301ee059c110815504420ca40b380eb0112053c9af8f0b0e8e58949378f1a84430ca40b380eb0442127424c8e0326be053c210422181d602240a7935f0652059c7ba82211b690ca6045848301ee0ca40b383aa8653059c0758089066e135c6c58eb306523aba19bc04f09ae56cc867944721621b6c43e9625066d059e8e280eb81d60f6c0b384990906022c093849d1bfe02d469c8d3d293e014c08892a1047e00dc0f643db8906022c09380eb007e0f6c05a8c89191a0424088836f06da07721edc16701d612746d840eb8116120c0b3812701d64a7491683aa87831e2422c87512e8d07b60ee810881d707b4045848302ce049c07583ab016a00dc24c848327ae02d401b83351a8a0f6a075c1ed0116120c0b3812709320f0401b80b501d65ef468283dba93e4a840848111047e014c0eed2c523e64a440c7972e81d7022c2418127078202d401b958503da0f04045848302ce049c05a8499006e077206fc0df01d5077636d8f6118ea31cc3b2810902225df4b0294e703ca0774306813706723dca1e0c1ed02ce0eae24c842886c3013c26b87e310d616b219cc5690be24704aba41ed8116120c09381ed067202d4265803f21460cd432c8c9906c10ce60458483024e07b405a84cb26c6056c09b8be7007e0ce4bde8c6906c3042408892b106de0d841d5977d29f20a4219cc4d7219214741e0856d067247f46368c710be260d21e0cf2318a2314cc0983390ad23cb210ec6591b3d07b60b38499093a) (q (ReplayFast.packedGroup 6 0x3952073c3bf013f000c718409d81ce04b404f81a7208e409cade87d52162135c02790cf05a6086483d834b21624f244348d391a7a013c26b8483261e5ec47d9801f0692044404e85cb091a4a44962866b0a224534342409d890642c4bd8801f02224f244348d391a7a013c26b809d25224b142e78511091a45349394219ab7a1f5485884d7009e433c16987dd105e0a5c01897df069617bc36d90b1279205b426b804f219e0b5c16a8d371a7613bc987827930a23ecc1288111060e5d142179062834f4bf40d3905d202a50fc3ea90b1279205b426b804f219e0b4c4348d1518ca0864161905a8433013c26b84832f620bd20d3d2fd009e135c10c8f4d2b7a1f5485890cf05a6069c475908e834f3d34ade87d52162135c02790cf05a65c749e4816d006200ec00184ef2fbe17bc0d3970d07e210840868111019e1e8cc1d43f1a1624f240b6970d09da10842b287a30f3e14b40bd92e324ae57e429341a79e9a00c426b97df009e56f43ea90b12792086400192fd15be120c6b28d630db64bf427783f9003e033c0d381ad154a1dbc53183f1159d0f6ea05936c8433000c02784d709060864ade87d5216221a486797b105a60bd61ed801e8433170c97e8adf207a33d467886db2d760fe400f40e785ea04b404f80e70432403c82484050d7a412a164c4ed067e0b22202c04f09ae50fc3ea90b10446433a161c4ed0f32475c369817b0cd649fc2f6421984320b0a192c6d70daa1e7c33a832485874bf47af42199e8650fc3ea90b109ae013c86782d310d200ec97e800309de120c1ed801f019e087c0a3876f043223ac7d24219a87e1f5485884d7009e433c1698c6506920e9447582c31a2e08621edc6250222617c25240e785ea04b404f804f0ad217c41ed900f00620b6c7cf80e7209600c404e87d50486023c0468f53052604dc202409d809e135c04e40e7a01e013c26b80e687b74bf41ed8f5e88bb14eca7a834925c611da1edc5f10ad2013c26b8f4301cf50fc3ea809da162433c169804f09ae120c858886910ee5ec404e80e7003d0bd604f812d07b60bd422e95bd0faa42c426b804f219e0b4c4758f7288bb027c09683db05ea117419a8483205240ac6708523003e087c7ca8581059313b430588eb30520b22291cce1066a118a22ec48309ae0a7c36d9633003e013c22e95bd0faa21a4240c111258a4a44288853b091a19ac95c868488bb337c8148ce108c50bd622e92fd05ea0b4c85d971f0fc50bd6027800309ae13bc2418481003e033c2fb8147066a00ec97e85232b7a00c43ea87db2ca642c440590cf05ea06f407e97032efa014c4758d6f0975148e475903e89030cd402784d702224bf4312985f08c640fcade85230fa911de8c098032a76495a22ec48309ae0a7c36d9633003e013c23b82d308ba42ea23bc48309ae0a7c36d9633003e12042f784772b7a14943ea45278cea18dc90f801d2345149626b804f0222617c291c86909490d262c28348894b120c94892c50a761444246866b0da61a14963879306ce495a240c29f2fbe52ac0188bbd05a611de4758f4e88df14740a5859a87b704b404f804f09060f6c23b846f0faa56f47a3446f8ad217c4088804f09ae42c44348877219e0b4c23743db809e120c1ed8477803e051c39043dba5fa0f6c08885f10ad2013c26b92910a763d44ade87d50fae12921edc5f10ad2013c26b829f295621f45de886910ee0b4c1ed446fa52214ec04e412d825a0ca2231c1112dfd0ca60018e32825b120c04c809f0006135c0968e91183e308497e8adf29ea118c75184ed0076013c088860d300a0ca425a879f1502178c0b6818f2df214ec9e487e50aca21b423b936a88c7000c97e8ea50db6308460f804f09ae120c2e183f9822253d401d92fd0c4a4a4496285110aa214d4971836306de1e4ca5a87ad0496468472d91652b5d04b604f812d09060264237833500060fe47498463022213b43cc848087f3017c1fc84ed2d6a1e64088848188ae111c36b86d12e760912237c483013217c42b485c3066a013c00184d7090611bc74a81110c4a4a44962853b0a22154428e8481113a474c252d0b1255611e2240cc0d0b32166c3af81370f6e1eb422887931d0a45340a194d72b0e392a23cc86b11560272237d2fd1c8110a62f88569009e021c26b84f30b9221fc43e91d3216221a48679457242a0b5436c862f0a7a1b943a4866f0b3223048a18526825b120c04c812d013d108602790b110d2433c33893c8825b04b436d804f0006135c2418421053210a416990cf08bb56bc3f4824b105e0c0c216845c88c75ad4749445d8d1a1b2cba3442991d63a4c6128c23007653d40889291258a14442a892e306c60dbc8eb8793296a12c436986830fe110865fd8bfd1cea1cbc088973b2d6a0b9c8ca412d8db61082044c12d075a4b8c044442189ae013caba887d2162433c169887710d217c42b483db81ce0276246809d0ba50c9e1688aa4811300ec23d9181096a022492b409d8cd602720bdc4b50afa495c3f840f78db6135c27a887d10d24854073c53b187d027e0738da702f6039c04f8335009e135c07b8de117c237fc70a95bd099219643ea86bf2162433c144c2d329ea11e423e92e3002e235a07bc17b01ce027c19a84ef0006033407b832709e20a2402784d706c256f401882970faa1f6c85890df219e) (ReplayFast.packedGroup 6 0x5924238858d10ba20f4434928b0ac614ec243848500a219ac317866f0d0a230432582bd0e8a20fa21ad537203d10760148287080a135c24c803301b60cd4241917529a653fcbf0851d0fae3bbc43f841c880b00cc26b849901b60a5cbf095bd0fae21fc8ba85ef29a6147420283350906107620e801f2c06120c00f85f70bde5e141648f16883b1264a6984d7180a45d2202c4831e325154945801e850f00a424c8405050e0bf63c082fc850f135c24c803301b6120c777804f2fc262bc143851d2d1a4d6481f97f9003d0fd624c84d72cbe21f485888692176515c16a83f4880b135c01484990066036c24195bd052e1f5c8ba97e10f7e21fc2f78639060a534c28e8335251a007cb018f1b0d1e5ad41be885b04fe09ac20e95e68803526cb2a43fd8b8a20f21fcc1a1252217ec29d88b3091a230c33791530d221aba1f9c5f7028e594a1f8d15d1b490f663b297c3232d0efe0018e36813b474cb4140298052027475942f58be2039a10ed69d0f161e6c2e9939b2d65039e2b481110c4a039a0b3d2c71df1039e94892c50a7614742e985990f161d7c3d6402981ce02740b38eaf098e14c423d802916aa193432e863922ba583417a821d25ca3bba17ac4d72a9e5f7c14f86db025a1f742f788d92f0a1ad43af85b7175e48820b3c0e7013a059c17a8ef7066a0efc77d93190992196452a853508fa005c8c686f31df10efe2f885691e8600c47af8327a59a0eac1499391114d0bd604e80e705ea059c97e8ebc85eb0274073816705ea0c9c97283350802367a193c335064e0d8624e80491dde1964966868f0526092c99242f5813a039c0b38361090617c42b482f5003e32a40a383bf052e527428e93191b690efe19a832686c33bac9728d9a85eb17c42b482f525ca56f43ed90df075636d217ac5f1066a189417a8327093a01241f69624864f0d846f242f5972612746d24219805636920b3c1671d5d074e15281a7893a012421a41678d2e000c26b84ef09060a7c36d86b31d5a00c4bef8167003e58cc2fa80cf07e63c5a0b3cead287e1f7441784d700625f7c34b80030906069c0b38c4901d60b445a0416789ae00c4bef943f0fba20bc2f7811130be1b6c14f848308c6044401d8166834f17bc088985f00761b6c14f85c30be231140b3d291258a14b42a8836306de52d41258307085a5d1c3c994f525c504b626b849d0056036a073c09d00063884096809d000658340b380e71c55059e0018e1e81cf457400180e71ae104b604e80031c42000c70f8003025a0cd410c81671c3a069c98c84c90cb2295429a847d002e46343798e28834f000c26b8d891d4e12740e987c910d25c04aa84167834e059a10cd2fd1c55069e19a8003034e4c6426486590a6a14b423e8017231a389c2b485f1075622843e681d3175a618c38541a780063a946c4849d06b2074a0b3c0031cee39cc97e85690be235e41d5849d289d04b624180990006059c09683bf1c5218346b8811130be2fa423141678db61a5c2418099000604b414c83bf02ce04445f48beb1c4e17c431292c529ea2dcc97182d10f261ddc3d6412d8006387204ec12d013a069c19a915d0ec23dd20d3c219025a02748ae82f5034e403c824943f058715d4110c7d521621a920d3c2f504320274096915d2b621a5c00184d709de120c36d81a7003e16a406782212b7a00c43ee87d52fbe20bc85893c9035a0c1c12587c1010259ac08a810d31360b0a110d029154a0b443c291de834f086426b82f5013a04b40d395bd0faa0884193434ba28e1592193d15d1ee5069e26b915d000640a40d3954f04421f5217ac219013a04b48ae95b10906170c17a8c651a0a403ca1f87d521624f24bd8816d2d7e007c2bd815324665a3cac381110c3260b48a442f5a2ba013c043800309ae118424186db2d76007c30c82f52b7a00c43ee87d52fbe20bc85888690636433c9e4930f05aa0b5c0b685cb091a1cd413c8251060e10b4217914902a6057c7d442f58db65aec00f81110b8645740d3954f0faa42c49878043258a4a447ca852b07fa154210cc09d043204b2161d4f9248644aa110c4ed009e42c443490cf27920b4c0b686d52502181a10cc00322ba38da0fdc7853089069e8ae90a8825b13bc00180cd013a04b40d38c6503f6379c10c87612095086624e900f005a013c26b84832b620884bd38137003e4db413681532d7d07eeb068b550c7219743268f5f098e14c423d802918ca13bc00180cd09063d0ca1f82a50fba1f5446c90b110d207ec10c801f26de5e9c6db84bd1bdd086629884c70c325e1491091dd0b6e057c3af82d10aee1ad20fdd3c9009e135c24197b1261e007cb078db7093a51f42e59172834f069c0fd833504324b943b08e0284330cd40d38761205507ee0d3804f09ae1a5c14f86db071a376cade87d52162433c169814d279205b42778003019a013c9878737235a0c9a0d3c4c70a6258345aa86390cba193423d8029034e3d449728db4834f013c26b829f0db65f7caa785ef0fba1f54bc288d921621ad4867875f16fe5532096c003013a120c04c8619025a319473c878f1806131c2988b552c1e1974326847b2442005c8ee85b702be1dd41ec412d800604b47368c091afe0efc3b08e94825b131c298960d08f600a409685dd0006361c0738ea6825b583c00184d71ae612740738e7703f6)))) (q (q (ReplayFast.packedGroup 6 0xc426b84831c0648b400f8147283e4db43ea817910d2074c83e4135811a00c424182a5287e1f5485890bb05a6204c00f81470bee4dbcbd888eb1c0209f47da868f2ca218e4c208f68811b00c40018dff245a081c83d81350742023209ac031090648b400f936f1f6609f469e82eb2f7a000c3ea90b12f6242ec9e4907905a605b42c084ed0daa1b5c33d87a327361b1c8df813527e60d6a103c483245a007c02784d70d2e50fc3ea90b110d25ec483c81d38c160bea0aad2f91c29027e014815500a2027c0e992f9040d0c4e02487d50fb221a43e69551235e19ac1258688840f081ca1f8ebc840f120c654801f0092127401884d70faa1f6443487cd2fd9074e024849d0062135c0e98f19259a0a4c04793250faa092c43496110d11027e014805102aa081c018809f25fa196498c84c91b36147435f858b283e17dc3af85a0813f00a40288155013e081a136c4ed0649087613e826c813f00c475c8147283e1f5c43f87d5043a367c354809e84db627c47596b50626601a10ec27d2f5e0bacbde85db04fa00c40a385f705c2087478d82a50d1e18e468e87652f163da210ec4d70bee09f4bd7803b283e1f6c86f87d510ee0bacbde966d0ad2147423d821d09624a3a103c4831036007a0aac05100520554136820705d65ef461e8d9505fb09f415782e105bf4c8cace831d003a005c20c986084db32a4783420780623c2ca1f87d50fae21fc783814705c223ac3548f0882ab01440148483003e081c0aa82a12e0e3bf20aac48302aa007a103c20702ab48b46ca849d0062135c04787d50fae21a443f95510cd6438c2768f072c4a3c22028c0510052055415082a5052616a4241801f00620b7c65d936f05fa0cec26695cf04da347c7d4827d05c248a4146801d002e0ea4c30433b854a35142c88e0285fb131cb06915d0a623dac6e2847b002a56e216fc29305be131c298847b002e48a216fcf752cde3bf20aac15500a21d9a0aac031011e1f5443480510052000c0aa82fd009e131c298847b002e2d5432685a909ae185cbc294ed0aca156c11281630a7603bc16f848d212a5f8a17ed15d0062023c3eb887f0906007c26b82fd22e6580c2f7833b19c6367219dc7d90f9a1f54434804908750bf624e82fd098e45742d48617076a367217ec031011e1f6c40585a90906007c2e185f50a622d54326865d22ba185cbc294ed0aca156c910979901fa24142a381bd022e10b413d87b50d1a1b24054415580a2120c00f802902aa00c404787d5216242ec16997b11976013c0a687d510d2135c30b82fb84fa1a3c34697570cd61ca4944848c82ab00c404787d710fe1f5443480510b52120c00f802909ae0554b0182fb28fa14ec19d42fb8062023c3eb887f2c060bec6ca415585fa055417dc5e505f50bf624185c302aa09f461e868f0c2e1a34c1286752eae451c15ec6f92a2509b66608df280a300a4a14805100520bf40148051057a0bac23b826d040e1212291c4d729a2563c579887d21622f12242c04f00620214230808f269e4c943ea8255049a42c4434831b21764f24a2b841301c61cd491f4477840e00a4018808f0faa42c485d82d3250909b601884d71c060a94a1f91730faa42c4434826d279248542e58e00857b0bf415e443d85d65ef413e803b2f5e4f6a17ec4c705d65ef4018861916aa14c4b07865d0c9a5e1423d9221002e477409b815f011a1f5485890bb05a6116490c9746857b12744094051805250a40284207854a3dd204fd2791b390256024861909ae2d54298865d0c9a5e1491091dd026e494c3ea843d0fb10146014922d00a2362c024861900620bac22c97c517b602543ba8eb30c322d54298864d040e4c449624051893a206c014c051065201447a182bd013e014417e8028857b00a4028809f057a11dc15097071ea511de24c84d71b4e10d6a7f87d910c263ec31c87d510d25b64570441d8932154a15ec09f00a200a415e82fd8906007c55982871eb50af604f805100521264b838bf11ea6147415094d2850f126417e409f8052014424c88ef1ebd01461438051013d0a1e0148051050e000c2028d7309320af2202c0031c310af655887c2850f00a401a84990f62120c0288099050e00d415e8499022218945f892df0ac50c1619a8760857b12643d88335006a1d84182887f10be0af2182c4990006130c2f7811130be389cb1282c91c510a1e2418099005212640018e2b050e0af65fb8470850f12640019737286e3a9a028c029050e0c1402882bd2fc101460148051060a135c24c803301b63bbc202829b09061074559801f2e0e3b8a20ec287060a3baa202cd8f073f53fc3ec87cd0faa21a424c94d30f7e1c7426b803301b60e7cba0430580520a5cbf080512b7a1f643e685be850f014426b8029093200cc06d8287060a5f841fa829305de0be485d87e30fca217c3e698fb2e8218e49cf8de4860b0a1c26b8029093200cc06d82fd1ddd0a1e02884d70052126401980db2b7a0a5c3ec91752fc21f342f783050e5501460148483050e101420e82bd00a2007c5598eea857b0a6c14984d7093200cc06d8003315e60641fa82ef21761f8c858885f10fa63ec26186390b2610d456f405180520a1c20284d7093200cc06d849902223bac02884c310fe217cb8c955880a304447779719022217bcc2f83350066021424c84d708c2) (q (ReplayFast.packedGroup 6 0x1a1c3f2866b10da55420d1c417002105f699890fc829b189400f411fad1a3a4a070c85b06fa05b429d809fa9424f2204cc4d70fc621ac43f96f680a3132425e4011800600440288e3080531964264847d002e4c6429a918d0de62952008c0110906014404c982f0051004604f802d0092127424180510132068401482eb000605340d3801101c23a9c08f8ea326c2068c25b840b08b2556cbee87c900ce092c1579764823f120c02880990342027c0a681a70022000c01482eb01c250a475340e1802200b424e90db10ba42c443493c9030a201408f817c8023021c0168049093a135c230973708e6004485888690636055485d93c92aa2130c0c181810e6a08e444087cd00ce454c12a883a80231274016973708e6556c38e8087009211843e4887d2c86019c261962504aa07f42b9801101c2143c25541a7829a014400181a71c7e027c014848300a202640d081d3005a012424e82eb2f7a000c26b81d509e658940aa8c210f921164be2974700ca019c3a880fd04964b14957868e83ab021c0168049093a068417584d708c221f444090b110d20c6c0aa87cd21764f24aa8951500ce1164312830d1711074e24e80031816301c1668e90834f069c00180511c7d069e0a6848300a2026404f802d005211640e986190092127400184d72a2a13cc07e887d216221a428181a683a7120c02880990c32027c0168049093a135c0aa87c900ca03f40e985310ac9074e02883be834f4f24987816d2e26392a0aad0b110d211a49e4414d80a21012094c2e1260d027e014848300a20264001922d1ae5023624c84d70faa1f6443487cd10c25544ba096432ab263ec11b83890c561c7440c405180525dcc046809f005232ec0288eac813f00a4028808d1e8e027c6d281a10b5209f4bd785da813f3ab47a783f11e9a02760a38095809e198a046c051011a027401482eb2f7a120c00f8155013e025409481a7052605320dec8690636554439a80ae834f00ac24e804f010a00a417584d708c246ec3ea87d706360c4c68080ae82531274241801f010a00a417584d708c204a414981a707ae074c34e824b08b20c7416990bb0fc642c43eb84af10fa494c2c684f2834f49e481d41558906007c01482eb2f7a027c04a802b093a135c0aa814d052646ec8b985f1062640f20aac49d010a00a4175812902aa172434e83d682ab0a9c015849d009e11846778cf3203e59447cd85230d3a510a094c02b093a013c0428461237604a43ea87d70e6a0c6c057409fa45a369204ec08d00520bacbde8483003e014404e809f245a0d846c7409fa45a363c04f81a7054e00ac04284d708c23bb47758ee30a1a3afc0a08cc30ada2404a5187d4813b120c00f82eb2f7a0554149809d029b4b347a8409d8906007c17597bd02aa027c0a6849d054e02147758ee30be258942e4965110fe1a8c04e8ebe82ab027c0a6802b093a135c8b985f11dd505369168d8e812b127404a409f813e0fc404ac02b0129027e24e83f0811b01447a34089828e1d9489386cf1a39014601482eb011a027c02884d70906022424e8cbb003e121415282a12692053427a96250dbe11640e988df11ce095447a91250e8610e45c54089811a00a404f804f00a200c426b848301120a4c15282a103aa007c9b78155028e17dca0f936d0faa1f6c0b681792162202c85d82d3037a4be47b58dc51c2e160435841bd85d65ef497e827d00763dacbd7831d085a10fc22481bd01fa52d20aac2a505d65ef40aa92fd1ad616420ead2f903a902260468029013e01440fb82fb25f200c404787d521625ec485d82d300521ae4018808f0faa42c4bd8936f279242ec16982eb2f7a09f4bd7826d0bee051c0d0816d0006022419d9826811353d417597bd2ca205ac044433b84fa1a3c31c8d1d0eca5e847b442fb8062023c3ea90b12f6242ec16982fb11d6384a17dc031011e1f5485893c902da42ec16982eb2f7a0becb8d826c85f709f4018808f0faa42c4bd8936f10d20bacbde804f09ae3f1c6b2868d0cd6117424641f7813e0234014805105f64be40fb42df8be215a41d541f78052120c00f922d0062023c3ea90b1279205b485d82d3009e0b7c0fb8e1705b63714b288f6b064b052cbe48b0483ef0b7c9168031011e1f5c43f87d505d65ef404284d708c20c94155844d2ca25e04bc18dc303d2092c41e85070c721a6493b957517ca07da192d22d0faa21a4192833a85bf53d417597bd2e360b7a19dd22d05d65ef426b8be508b25f14ba384a507821e6c08587232f3d0c963ed90df0be215a41a78da885f7120c00f922d1b610b7e30684ed06461b54103c79f0f4619ec1964135ac761b52046c09f00a200a41758483011a127465d801f090a0a4c09a814d2c4a11640e9824b2ec9074e9c99225028206dc3e4414d810a14da09ac2a1054a120c65d801f20f65c1c831408d8052027c0288031011a04d40a6829305d65ef46d5848304fa48b4bd7801f283e1f5485890bb05a60b7a0a6c0310906023c3ea90b121760b4c103801f2f620bacbde82af26460a3400e801703ea074c0a642078062023c3ea90b121760b4c43487d7245a2f3417597bd009e135c1579323051a07d41038e010c1a0c8c27687a321c650649824207979a013c26b82db0be215a46dd8479075214eca3d41d384fa5ebc18e84192c6d04d609a808d009e) (ReplayFast.packedGroup 6 0x3d52166c16f1b550b2e16680f781ee0b2c18ec02522a20044abc8f74859703dc008831d1e320b2c0339536867700440fc8376865305bc6d8431d9d7a0044012849909ae0c3414983ca8407080c012430da9a6164c8ba40f781ee3dc40128483063a007c186849d24a61f5c43f96252e0e03ac83e430d82de0c34008431d82de00940088ca9061b14e470140f78022009424c93670c720c3407b8f18811b0e7c046430d82de004417d830d059636d2189c02528ee1f643e69231093200440fc8049235e0be4046430d804a12649b3863902de0beca9b8db485f7126401294770faa1f5c43f87d90f9a4d9c2ef964882df01a40b7408980f21f6c86f82a70bee02220fbc4c7097905be0088277276e05ba0bbc29f01221f6c86f87dd11b207dc1ec416f82ee05bc00882770906000c01282fb026e31cc63a918f0222068c36398e11ec24ce40a58f710c320d2a17dc01f229e05149b88f6082ef0bec008827709ae12640bb80250066036cbf082a71ea6004401c919d0c7263ecb9b94371eb90bee7598177059b009426b849900660a1e06d8eae82df00940b798191eaa05dc0b78025002209dc01c800309ae120c36d829f01221f543eb90b110fe4f24a558287059a00442c4817709ae009414f80910fae21fca5585ef0faa42c49e4816d21760b5443487dd11b21b6cc0c804f04ee120c08886c730be48cc17d90c1193e061217dc11107f10b36277801f0b52033c0d6966b2f5e2b3cb029806850f120c0b78177004a0a7c04887d52162135c3eb887f295613bc001869709a60a1c00f90bb05a6004408890ef00a64a4496288eb2e5d0a1e0129819009e135ca0385f70bea3ecc25e907882df05bc0bb802509ae09e47aa8025002209dcb91936684f31b6c14f945883ab052c7a941d3850e00920bbc06902ed064e9b88f2e82ef05dc136801082ef064c0e981d51ebe0094bf080330932004413b803903f205da0eac1d30932004413b80251df607547b5829b267907560088c4f066a068e13b803928a2482cabf83a324860b9cb1b419383a63dd20bec14b1ec105de1fa829b05de3dac85d87e310be5d62093d73731f503fe3ba938880cf196c008402581fe07540018025093238da012c025024e019c0088003080a013c0be97f91d2649940018067009e5fe46128127034216a400884d709de033c74086db02ee13d4a23877110fa0b4cabf91a9007209dc8588d231ca603861d49806804b03fc03381a10b52004400184ef0aea038424c80250c02499413b8039181a033cc03966b29ce233a070c40501c203fa0bed7f91d4d049e0d180ff80ce0684241812681ef0b2ca9b409f8b8e171404f406780ce01a6932801080cf0ca407f806700d203dc0bbc4990ad503de241801f01ee186407f80670db601a4b2f887d21624f240b6849910d2485429d86070022000c2778177022209dc36392331c5a05fc71f4177819a361c2e58aee80d3019c36d80ff009e05f407b8483003e004400184d709de301c605861902ee017c24e9449019a511c442887d11020b4c16a82d7105e42c443487cd16924f2490a829302da14ec034860704ae3a4c13c8aee82ef120c00f817d000630246068011030a35fa033c17d00060b3474a849901fe03dc241801f09ae0bec6c492c3005e05dc239863907ba064c75381550f92590ca6380fd05e64ca403342fb80060b3461483350906007c0c2801081ff000c70f80ff093a135c17d944910fa21a4a3e853b11021f3443f885f02fa03dc241801f00061864710955b2c86147491a42fb800638ac166c1a301ed05f60ea80f6823f17c4bba40f78006101407b849d02fa047c73f8e91258600bc239863906a200bc24e801100063a9415a926925d64d1499587c92f7e5c4208fc17d000603dc24e8483003e047c6328c031cf22ac4b1287111d01047e001817d080a03dc24e811f07a238da08fc335093a000c08f8e950f0e5894b468ea6823f004424e8483003e000c32d82b524d24bac16982e705d24d14a6690bb283221f43f2962510da019c08f417d8006101407b849d002211ac020918f266219848ff847d0a5a14d417d817d059a3a9217dc49d00063194601870b09621e4c995417d896200448c7849d02fa0b3636d82cc82fb000c19a842918521c2c753879f265501a60349203060d03de241801f0022000c07b8c21183e06146c240f785f600442028483003e000c0be80f718ca300c6bd8185807209dc088807f00a60c3207bc0030906007c0088185007209dc088807f00a603dc24c8c0d18120c360888bf108c65cbc94840f7830a120c07b801e830b1b6c02780110006135c277848321fa2eac5d38d7f288e13d416982d510fe21f4abf8b4922de42c44348d7d05264854a2b8765242e5c2c25692870a8214f40a1818482fb10140018e410022000c27784830cb60ad496b92eb02fa4d1443e96252d1a361a17dc0110cc2000cb908d72859b12c4027801109f2511c43e82d310d2469ca2b91090965019e0178049093a135caa8947d0cd614ec343944d04961474615806681ff120c00f80110006135c70f8d71007209dc088807f008a03fc36d826d1c421264b2f887d10d24a4c243426d84ee4eda07fc011000603fc6b841f78d9e5c2a012c4ef090600920ead22b0021074e96b8010834f0044138849d0cb6135c93482d32176))) (q (ReplayFast.packedGroup 6 0x36bcc898f3a824f05c421b412182f2560207bc28b0d8607a49ce40998be66302034c651081d009601793d308e5000e008800324560044001925f004a03dc034812d01323d6a034c09900060044034922b1f0d026607b849d09ae0094a11808508c2049c0968167028205bc09091bb013213d427996250d3a163425781e682df009407b8127025a00449328eae824f009407b849d09ae05bc09080992c4a00ac66184832846007c2c480030022049c98b82111e5d049e01280f7093a135c0908099237613d409387ce82df0044001816f0cc2009407b8049093a135c0db81bd24a61f543ec88690f9a5b5caa841bd8022000c24180f7093a135c0129423003e1624024814126623d7c79783ed042106de00880030cc2009407b802b093a01048cd416f8006004498b8ebc81ef000c0b78011245636c4001801124be05bc07b81b70db6369a0dbc16f1b4e000c00886610bd6463c0db816f245603dc012829f037a1f543eb90b110fe42ecaba82d30d7106f60488bb3176e02348b592e2836f05bc6c541a7811a024207bc00302de00449988db4811b36a40a58db080d30044998800280cf36840a08ae880cb0a9c14f8f528007009400884d70906019c034849d00560234096806524a646ec00182a7013213cca0b801f24ca07ec7a94065804a01a4046812d0056012424e8085002207e426b84610faa1f643eb88690f9a21fca3e9551235e01942798389046e039412c8817117e43fc33786ed0d220ff429f400380063aca046c00300d2023409080f71ee9049e17c82ef244a45ec85d4121804a00ac024849d010a00440fc84d708c21f543ec87d7216221a418d87cd10fe42ec3ad91af09ea0bcc05740f780ce023401280690056127426b848324a646ec09b8293013213cca0b80f6813300948dd802b00921274042801103f2135c230887d110242c4434831b0f9a1d6c72f408d80063c2c0468069093a135c3ea8869004a554402487d90f9a46bc125866b06b502360018069004a494c8dd808d1e160a4c09b800300ce0094241809901ef59fc00f4099828a3bf2046c0031eea019c07b801080070094034802b00921274042801103f2135c2308003025a0234bf080990d4e63ec42e885f037902360018069004a54bc0968eae800701a424e8025023600940469819026e01a4015849d02de000c26b84ef09060334090887f285a0984261412180d2023409081271ebd02360d3808c824301a424e8203004902360908069004a074c3eb94ff011a06da101c85f31f618e43eb94ff05264e7c03341d3893a009400881f909ae1f2c435942d2e82590ca3e955101ca0e2411b81d304b2103440f41d389ae009424e887f09ea1f2cba0801103f20be41cf41b79ed60a6c77d41218242069ebb9802482430094033841d00d2012424e801103f23bec19d839f05f20fb41899741098604dc3c287cb0bde16ec42f95fa81ef196c3c64069859a0094034808d2ee61264033816f2fc2026407b8df10d4e1f44c7d40f781320094bf08293006612640b7801109ae120cc5780db05360bbc28e8f6b03e20a3c9b8935907363714090801e813300940198499002207e426b965f17be55b443e871d216221a485d93c928ae104c11c931b22a6036c10a4069804a12640b784d7011a01a401983511b3d02360e9806782de0094008808d05f603dc033809920f649941654099811a0bec0d3808d05f603dc033849d009e009426b84ef208e0e341f684f32d1a41e404c98510fae5c1c8dd829b20c5019e093802500ce5dcc24e801103f2344c82e8d0f2fc202bc54b8528824f12740278025071a4b0cc5783ed2fc263ec26182f92fba1f24ba04067893a009408d80250d2e0cec0338f5b093a5f8414982f925d6041a07bc01124ca06dc012808d05f6049c07b816f06960c720dbc025011a0bec09380f702f9049e24e802524a624040b383fb272503de24e84d7004a508c015804f010a1184c0c981d061a0a1c8588869063642ec3ad80f7152e049c0db40f7893a135c0129423002207e4101838b05de03da17dc329011a05bc6d580252ee60094c0c8287216242ec169816f093260746d0814b0066004426b926926e23d4c06d8f6a850f1264012885d10fa55642c984c282cf00940158049093a00440fc84d724a61f543ec87d710d21f3443f947d2aa246bc0329625046e0e240728259103a205a046c069011903de01284d705f600440fc8ab3071612642c985f12ab2217443388690fa651f4aa89741078a590a046c08d1e0e023401280f702fa02340b7802509ae0a1c24e802b24a61f543eb886910fe5544335836104f20b2c354816686c30a1c012849d0092494c3ec87cd235e092c26b87d510d25544335808d00220d84be8907a86c30094143849d09ae494c3eb887f00921f643e691af04961f5443495510cd60234b12835b258e41f21add7d100210a1e166808d81ee009426b84990066023414380db1ea6052c77b4287850e023407b835b1eb6009400881f9073e0a6c780435b8932009400881f909ae2acc0a5830d0716080c7a982f90b265d049319558850f023407b828686a3036c6c84287804a05bc6cd814b1b51023601280330932135c143802528ee00440fc8351062602321a8c32902de0bec6c5434b869636aa165d047025a37fa07bc2cb01ee0094166834b825a) (q (ReplayFast.packedGroup 6 0x10cc4448809101647dc44183d505de13da0dec697066a1f9c4058d590ec24074ac0902e8243026c26880c10d2e0cd416582bb0d8a00dc9ae8137276600946ac801f0ebe3d5c7bd82bb02f217d47b1829508662224404880723ee42c41ea83050b49026e0128eb5004a030400f8697066a4bf41a88ce51cde408c0de80cf02420ae46608237013640bc7cb839b0701048680892fd204600cc6728697066a0bd480e808f0fb6202c3b082c9205e40c42fb812086a3009434b833525fa0d840de80cf06a20b2c1ad4381a922456ca7b435b8572007c34b8335004a0d6c14b96190962533411b819714da05c40bc8fbc86b7342c8219051046e53cc7d043518d2e0cd400f82cb0d2e0cd40de87610062079c04787db10164bf402f835b01d20e041c49067210a05141a843898062023c3ed880b0faa42c426d85f7028e58cc1c48f6902f254c42d24389ab0205e47bd438189b600c40f3808f0faa42c402587d710fe1f6c86f880b1a123d4c828904f028a05e42fa934b2c4a043c1bbc1bb0b4a0024236825d0a0d0d6e821906120da41bc0a285f706b50d860128e3886b705e4444435182f217d4444434b9aa2619c651432189b6413cc5a8fa0863b413cc0f8fa081834c2ca3580c0860b0b4c3de40c181820bf60128f76818304a406042f583ce404414d901c82531a5c18240c1804a030497e81291e1a41fc8359707004a3a5c7b2814b205a413414b94ff0fb6437c3ea845f1a92351c02f869717e20b2428e908129a611d42b4960b094618f45c887630d2a21c2094c02501824bf434b83351c7204a417a8ce520223b9c81784db05fa51e4adf8f9701ee407217ecce50d2e0cd416482e520610bd601292fd01825c1c7bc8e390252079ca7f82f518821a5c19a82c923b60b9478842f583ce136ca7f81110d2e0cd4312985f05923dec172c7db21be1f5443b82f482533c0c811906d2086136cade87d50fb621dc86f8d330d2e0cd416482f520dd0306060812883cf0a840f342158be215a48f2957483cf0a5c7a941b785ca110c190416790fe474c08f415199fa3ac2096c2b9074d03de15c94a502a1025626882bb012a053c052409589a21d4a012c0031d6e02546ac8095004a11fc00180f71ede02542688025058e1b14361872305d65ef432586f30c724ecc001812c81ef02540b38024812b00949328003036e38940db8003012a3a8401280f7058a4b34747831d036e000c04a8ea1004a307417597bd059102560db8003042a398401280f72cde3a7c04a813d2ca2393a0dbc02501ee594407b81b7004a0b14966800305f906de10a802501ee59bc0db8003200240d40f38fc0842b5c1c07bc0f704290c766c1830d89365a3207bc02525f2000c07b802505fb0bf47828b291b310bf617597bd037b09f4bd782fc81ef0c74001830d01ee013c26f81bd00490cee8009373211506f67b282eb2f7a0b84157850b05fa032cbd58321072a2f04475833b054206f481a433b954a2a54553871507025ffa07bc02525f203da194c65909924c6423e8015002e463439292e30eaa4c7a07bc0031eca4824012800301ee409408d849b245a377a07bc025055e0b849918021009e137c0018f6500620a845ac936d0faa05b443480f7096212d4871812f0cd6123422c853b0642072c94840f7855e0b84be080f6863b4b6c01243159e764dcc7c04313893610d2186c2cf0049049e26f804f024d0b3e17082af0f665674852928f19fe0b3c97542fb80623d2a167d83f2b150b360f882b522321b0204cc1431c9d009604c8024851313b4207857d05110b2e27694cd05910a2627694cd09a2522c15d8595229a1b0a130c2cf198103ee0ae8e3a8133026400186eb0ec20aec60c40e582f263ca04cc09925ae026401280fb00060984149829b01c90986001826122ba3d9c9a98b7f0ec10986621876084b31bec3818707050d03ee01297bd0ec103966608f64813302640018f588133026414b802500060394235931504b22f6407d424faba21f2a072c0250d2e5834c6787608133000c0128099082e377a04cc09904c2009424d8049099a000c34b92951eca0a6ca7f8ae1269a534c3ea87d9049e1c7443487cd26365444245955101ca13744494287990a32043854099804a000c266960d01324c3481242618b12009212ccd35262a2f5a11cc75f25dd08460c788ce82df487cb1b4025804a08440b78003190a32047b784c9259a4bf432c8a55052636bc8dd87d521620a2485d416f80063d640128211000605bc6d7849b262a3d2c32d82b52ace55149759135020e0a6c12595771ec905be001802525ae3d2cade87d510d20844001846b009e137c012848125ae320464282c902dd08ae3af93470b3d026632d8659204900960018f7f04220264012821483b7056c7b240a3802e4d72012d56500063d647a58daf0456094c02780248133084410a803700063d6404c8f2903b6028c79d41db80063204642813d012a0b247c04099806e1344ad684bd03b63cec7c080991ec9054615c81510d86160c2c2914c82a30544a40423785720e9404d422ba6ca3dba012c49b0e62009210ac0031c7508460018eb6840745342d541e780624dba0e9cddf1f3240dc01582da837b377c7ea8315206d06de0018f3b043e3ca20b7cf4b06563cec7c08031318d059e268935b0176053c115412d9f02) (ReplayFast.packedGroup 6 0x90c3ea90b104f647c412187dd105e0a8416982e706020bfc36e88df11860a0c5478aa305020e441428ab507662b0a141c6730cda07ac315850684f737ac77a8047219e1384127d62320ad05fe8dd93252ce61f541798aba81d3548404840699b2a36eca8b8df2805304a404d80291b4a00a401280e9205e39cc0158eeb00d2405491c882d05a6409c2af849f0fc61f9485887d70f9a21f48dd94c705f25382034c025205e5b84034902681ef588c81740e9805238c40748029059103a601480e901ee15a42f884d909d648e4416867905a63b9436882830abd03de4169623205103a6014849f2dc203a4b12887d216248e4169855f1d5903a6b11849f01d21a5c19a901719f633e47768a872f520a6ca8d8fd91ed234ac07b8f9c8053026c01482af02fe093c5f084eb0d2e0cd491c867905a64514b118e1309b21a0424994bd06f2366c02290cf29621f8c13d87d72b7a37b2127c2af02fe00a434b8335049e0b141659239105a0b4c82397f30abd0b2e27594cd121d0b1691c82d3064d093e0bf8029049e0abc0bf8029093e5b8477b831d264d093e4168f0683cf59447b4417f82fe0abc014809b058a079c26d84eb049e17c42b492390cf20b4c368878b1116011416592b2849f136c91c82d3049e56f43ea90b1063a433a127d6231bdd079e2758d910cf256f436887d50f1621dcb1192b31b3a14ec26c943882ff0abc018802909d61a5c19a824f0b8613642f88569247220b433c82d3299a1b443c583252ea205fc0f391590fc61f9c85887d7115a21f412185d729723d4cb5f80f71fb9079e0f38ef082ff13640bf95bc83cf00c434b8335093e52e48b9887f052e079c3eb8ed1198603dc76043258ad217c426c941f02ff1f5443b817e849f0abc01482c5247220b41698325093e093c193c55f0cca62aa192c3270abe1f8c3eb95bd1ea9093eb118325049e3be2193d6231e110c9677c97d3063b01144454305ac463fd2157c02901360abc6c2802d1c4e011c91c882d05a63a44a7e849f0fc61f9442f87cd05bf11ccaaa94c6855f00a416282df060a20b4157831d2c4638a218ec679314618e43424305808e0c14416923905a60abca7e849f0fca1f34b1197d31d010c1641682af093e0bd40658c0117fe07f216fc09b005213ac6b884db247219e416986d10f16588c4458d87008a4acc2f88569059753f429d87ea858b5d4401442af9c420abcb118e92855f011c26d84eb0be215a491c867905a61b4486782838f161f9c456817f8ba6050e29d92b280d313242758697066a574c26494cd251e0abcace933500d2429209fc4db216221dc9c785a48233050c8604051804a36b2014c09b004a014408c8f792b7a1f643e6809b004a36b4014849f29923ad2014c025013636b434b8335027e05fc78180291e2105feade87d521621a5c19a84db22b20b4c0bf88eb20dd05fe0148f7a827f56f43ed90df027e0b7c781413fab7a17c42b482530fb6437c3ec87cd0faa42c40238b652c422a2c104801f02da03f416f8faf11a24b14237906082331a5c19a8e23182a3a646c084db04a600b408c8e4d027e3a3424f82f505063a6c0b684ed067e472209fc1191c9a1a5c19a8029027e3a6a08cc2cb02323a3209fcb650fc6474c16f411994aa132426d8c150d2e0cd425e8e9b05be22749dc832881970d64a6440518136009418280511c0e413c97c96e120d9014604d8025060a0144065811901d204fc6f48ef31a1207647d0831d2a3634aa09fc11b093e08cc6de8d9728f2136c3ea90b1215e1354c17801e8233026c012830500a2032c0128697066a046409f8d2b028215b43ed90df02fe0b140148f02858b34ac3ea90b10457136c1a8417fa0de08ac52a413f9f5e00a47de41198d2e0cd470480291bf5032e01281190196381cb70904e8197136401885f10196127ca5c811b22e6220496c8ef28233136401280310232381c787904f1f7641b4023817f26da04fc83382c5259904660128031019615a42f88f271a5605043ea87db2182437c1d58f02819736f4c008d9680a3009402881191eae009408d849f064e08cc25e849f004a0c9406586b70c16241a192d26f1c1104660748119004a0c946f48ef3209e34240fe4325804a0c94b708e06864b009408d849f1b2e0c94193c2a1064d0c96012849f17a600c42f884d901d2023c3ea87db2162202c192801f2ac205e40a381ef00960dda192c031004a127c1928327aca237d2028c025064e0d6c821805120a10d6e012803125f23c0c6fd835b20de136c04787d521620d461119158864f00940188351209e410c2f88569064d0d46012835106c10e0602381ee86c34be48364351804a0d447b6435b8542594483043518ad217c40188326860b388c73d8e991b024be4746849f05963934c0f801f05ea60bc74d42f582fe17c4a0742cb893e304c607811903fa3a6c2c0926f1e72502ca0441fd893e117c0168047010e17c4b12940f10fe22040c0818310be1f34aad8473298e147c12a824d03fa1eea164c0251e910a56a35801e846f025c599409ba8d6026a0dec887101a21f40bc85f5218206ec7d484331f3d048626d81790bea1752060c2970c05026e17e80251d6a026c01b93b309a2030400f8697066a009426d82cb0242404481881790bea06f42d282d305764d7414686c5026e0e6c1f4875f203a))))) (q (q (q (ReplayFast.packedGroup 6 0xd5a050c03904ee0aea028cf5d1f120d5c02881991f021b6c050946b01a24e8c11740a19f020d5c028819928d6034436d80a082c33c24ae28d9c8143133c275888b002602840b08f690866103c56785a30b4e39442b240a78c2e029c25c828a86af0eac7c040519f120ef47c08199076a1b6c1df80d100a208be1d08ad880a31b6c56c822f0bee2bbc57f84830cf213ac34092b329622bf4bb59615297a155c5718a4f07de23c447e88bf22ce4494339866d06ae1b9c3c88b030f361e943d4819d2ffa2c045678a7b00a2340a1dfcf81033251ac1da43bd9f0206641da83b78b520e3a1dac01f065e000c84290891e2243cc36d8f6930ce47a47de41999eba06647c4438d8fe24b24b0341999f020664067838d0757000c7bd43a79d26127c6c343a19fea127c6ea422f845e41e2145d76b0922565c2a2867d0cee46843db844108960a2a1c6c6db15b22bfc2d494b128d619e42758681297a5dac1c69855073f40a424f8de2871b07e414c982305022a940ce837b07320e541688a7b0e86293c56783b111fa449468141999f020e3406781988723185c5aa85312742193432e80ff2f0a146c38541998b5245741c780030db6007c788832f1d36382414f91b900562a943ea8603216217bc91593ad0a620b440cc8fbc871b3e042d48003071a0e3e959867909d61cf42a286852fe2495a1c6c6db003e421474d832f2c69067e0cf972687172fdc9e543898a3a4a2211fc88b296208fc02c919506ff08c43cd974686ef506495c92c486c32cf4342435d89be0c4a1a9c4eb0086103a1a0c033053e5af4aa7432585622a9218bc02f093e31fa166c0332a810b1e0678aee856b052c19c4289893e45d2117c49f1c25030601880c084532bec8dd41f38aca5d8c8a541d983b241120e6c545091d061e01580331bf905ae542816b2d720c920b5cacf05e22aba09ecb3b16162e3c1a08b8080a32b3c1e48ab68053182cb674025805200940f9805102d61a5c18b918f0cb60b1c14481f12ace0b341a982b52c0a1d54a6695730f4e1dec368870b027a09d4853845b030e561c95181cd045e151ca59413d856a44bc1144127827a049a033c08b00cd037e17580de82f715fc0bd435b893e0d7219ac4bd07c506be0d7833482031c5408042c9802a0b22051c73901450d662748aea812b313404a435389624c3207fc57901fd0d46086973a867f127c88f432f89ae476a0e2c1c5321900460fc801081af0cbc06b433586fe0d4a12ec2f104b90406080946286530a6c87343278e266162082c37f020905ae01492d702d50c768ed908109c23c32130d0851f764304787416b8052196c0b584cd261905ae18e80292aca0144066802924d2196c15a816b0d961a120b5c0292aca07cc012974702d61de41308f56864b0bcc556431d8a7200a218bc3351a8d0bf600f8ff8859f111c22b81112969075673d81d5209d0b2628c80f884071e8497140f981f215420f9c029058e2f242758679228a1b44a66865b247207cc3d287a72e22080c13a82310a9e61da163c029056a5512162d59b0ba50aee02b910c857303947648ed8855f0abc7848ff502e23ed2157c0e51daa05cc762429789d6015c12186812c6d0a2e02b824304f50a261ef9566850713ac340976b04f5047608e85f52d6d09ee9ba93c706f1098652c8a5284871cf4b3842038f6e1e4c97b409981323d92096c42b084e1b5a051c72522250266bc680991d3d026e2fa8dd280a34994014c02900a20bf2014c029025a098404d8029025a14045d284d101464972096c0291ab200a4a4582028253011c27094c722f6433a028c12900a1028e2bc84d1057611948f0801701a205749ae4051805235640288697066a00a404d8025025a40bc6ee901d1dce028c38c90308147011c26d824310fa42c408c90cf2c423e5c169801f05760a2c0a780a2848717c4a5c93652045080e101824280a300a46ac8050819747a47d74051825a032c04d8050819700a406584d10511032e0968029004a09ec065904f1e1e0a0c9b2906c850700b426895f0819700a49b280ca82cf059cb1240cb804a00a41418297055e032c24f8f6c855f342468381fd20850a5e01684d120a257c483742839e063c4439898a284f70094096802d0052134416386c30c7209ec8428f0f08fe41b424f835d08e6007c05d94c284f70b3c01484d1058e1b143af8025025a09ec23f82830aba007a141d1db029217dc7bd92d5113a437c85888832c4252e4781427ba0ce3bfc7b48d251a4207f49b2906083fb0bd40fe424f95222d0c5a6809716220ef41db83c3168e2d3c5a8838f062d080e268925d0b06161427594cd040504b609680290487134492e8243003a1d02121c4eb0cf21b4424b87570b0d04b601484d124ba161427594cd0d2e0cd42c1914d0b5600a2039c5f72d9500a60148f4b00520bf4014809b048630642758679299a5d4473e888b003a4acc03985451eca1a14096914c80e713ac33c91450da2533491c888b26ea4acc2a294b10d0a453418783910eae1d443ac925d0d7601ca121c2432c8a090c018802901365d44066827b05260a5c82a8deb1dea093c7d183a5217a0a3a127c04705b6093a13dc4eb0cf24514a668025161e0ae433c8aa311164dd48f88a8305060e4445f8a9530de2a9a121c0291eca19e491c82d30136009434b9751019a) (q (ReplayFast.packedGroup 6 0x1b6c05183191d31028e00186db0432080c3ee902f1c0e353441795b7022e10b429692ef2e8e53d405142198406086213dc051002e2b9c0d386250db60c441a482d129be09ea1a4c62508a22f6c97791e70eee193418c8c1f02c24b8c9be43198be2033457743118c4a1b6c14f820304321f7446c826508a20a2e168827b819a241a132d2ef2482479a10cd5bd1e99080e36d84d90be2522410c97de834f080c330922b23fe14b49db86850496000c1328e3900061b6c14f81a70fba1f5c417887f060e55d42168d4d25de5d1c37b80a284cb189422882652afd09b614f91bb0a1202420d3c29f2376069a132c6cb0f6905be088862502de158a00bc0171f05076e5a38b11078e0f4c4154119829655ec1a7407d8c6603e2037c179113d00b62b481470be6527200bc06f002e00b403dc4cb074100b600b91c5002e014403d802d05260a740ed9182805b01440378017274601ec6d78f7f1e9615a4864852d0a3a428c32e864d0c72132c129802d190232147bb8eb7050e058431281d30f263d943d685f900fa20a4407889d0516082c2cf86cd03d22dc4576407da16204641a48f28802f005c03e82038cc2479a07fc6252ed61c2c1ab827a80fb005c037839e802f01f40378051002e36bc330804108fa47fc2968625276e1a1412582650cd61cec07f8c1904064a440859419232a0c4497797470b620906365957e840707c407c40ff805646e43ea87d910d21f3407f8f7683a71d7c3b292ef08a23d9207fc4dd00921234568806281df0d8c0898c32802f01f407784c72c1e14c423d801701fd071630c8589034207ec168834d153e2a9c54a85ff23f24ef207fc1fb01fe3d94168831881df03bc7bb41178c4a4b1407e810b287618e4347982321c903be028806f00fa3dfc6d780ef1c7613748dc87d50fb242c443487cd005614b40248117252203f4031824b0d1e14b429a80490c721934a1d8ce919da3ba4385834903a5045e29d8551091a0d8c1b9866b05021a32077c05100de01f46d78e3b09ba00ac8dc87d50fb221a43e680490c4a4b142ad80fd0a76018c936848c813b4b14342868f0482178203ec06f01a601f47bf8f3b00a23ddc75b809d1c7501f626385310c2e156c2b2890501de145c08b8397073205ac30287b480df51ac037807d00ff432401d924a80fb01bc028807ba192147403d8eb700fe01f2040c293053a2a4c7b2407d85fa05e403e889f000e3d9494f91e91f7101fe0278f3b00fb4ec409b81492a06460a03dd3a31efd01be136946b1c7600ec028915d00f6044408a82fb019e01bcbd7807d2cd601141d3989b248501be086811502224574037807f0a3a15642aa81c501020dc439c819d14e907166218cc72ac23572040c5550ab2043490f8081096245140968675040629d2040c5550ab200ec95887a10622071453a407f8076460423d86830962464c36a94cd29f101ee01d807b010201fc00e8bf10a5a03e494840818466092c5f8852d05f6553c3ee882f06ce1fc425894cd0d0a30d433a92e30f26475c040974686cf0bec296824b0d061934aa787dd105e1894948828b30be0d9c198428b8f265d1c3698081885a44a203dd15d00760144067807b008a02043f884b105f60e9ca66838c810300ec067807b008a5df4040915d04660144341837b0a3a14b407c82fb0ac617bc145838d074f310c6638d5d09c207ba1c6c03b00f6014cbbe84ba86f700ec03d80532efa11ec2b084b10e7a03e4384914530750a2e6af85691d1252720b7c62517e200ec15d826b00ae457439e854d02de46549778311256243e4258828a86af465418843438a9a05ba188c7970f690b26a3987430e7e4ef43878af706f62adc1888b0080430084164424f974651cc3a193bd17420dec8878b8284670a6414f8e7082ef1b6c0a58176845f07c402f83b105620d0c228957f160e2d8c1738645222e2cd20f6c78521c2112c220828280a301447ae41998cf252c4342824b0c720cfa0b0c451045d01467c48f81049e07b40288199247a08cc0ae923d099e0d5c30c86db000616240d081610cf2222c022838d17262e64a2385fb05aa22cc4618672871b127c6d943578c321b6c69f8d411e12380411281fb008e19dc7b4868d053a092c193d7e51555093e7c481ed27463e0436d81ed0b1201440d0915d019a18642988aef15c60c9c57f41ed9f12093c1ab805103da3e021bbc10b0a9a4a420f6c1ed0db608cc445804502c20ddc1bfd7e5288d0dde1c684eb2ed619e4a5e81cd0d02127c69f837682c313acbb58679297a1a046248161232a3bb41bf94b0871b13acbb58679297a07343408be306ef465434297470f360dda119c0030db63824788906f008e08cc9ee94472b6640c20f6c003006e02d4a4f8111307a01540298d531aaa07b2127c35700a23e041c684cb049e0e8690d839f8d0252c4140835f071d093e001838d007e132c36d832f1aa635547048f11008e471431292b12062428c37a829904a656bc16987930f3a1eb43698f691cb61a0c127438d899602d41c683aa86af3e240cccf8103321b6c1ab83a1019a2b641d386db15b20a7c552888b076a01141cf43b58cf242aca58439f873e0584ade9239157a1f521d0c3571f020e84611838e87431b6c33c83a10cc21a121d0c67924720b4c1d08cf7071d0e868f890e8845f46849774199a8d6) (ReplayFast.packedGroup 6 0x3cec2f9817926e61f9c45685d724f6049cb7941558f6e107c3d6414d80de3cea03ec5630aca0cc4288807c8267012407cc0b5006e18940888bf10ac65df4051c51101f1012600b805102c20124051814d02661364001906d1bf617c410c414d8146012436d816100a2033400181551b023a64711849f0be2011cbfc814d15dd055636d84d9053e00cc10997df0be2381a051c04902c2005c05180e68267000c74640e780063db2051c04900a2058410184d9053e00cc00194ff2fbe1f642f885f510c235446a6801f02224b1428e93cb030a40ba024ce3b053e01fc024816129fe1f543ec90b110c2028c6af8d5d1e2a41fc027833b030a2fc4b8b9034814701fc0b080a31eee0a7c75b94ff0faa42c40278314814701fc028829f29fe058422f80850faa1f7c0d384a90092028c7bb829f29fe1f6c86f87d510ee039c14f94ff0faa42c43ec886101ba4f2402788690b961234335829f06c22fc206ec38b1dd1028e14f856901ba04647b286250145037614f94ff0ad21f6c86f85ef01463d940a5876517ee167a051c45124162f6c199818480ff005c7b740499c760124066845f02c20144042829f29fe1f543ed87df21be028c2b481a700fe12a434980dd069e04cc0aa869b059a37447ea931505f905567b28aa515fe0b2456488f1156e21141f083eb158a2b3c203839c82670a7ca7f87db21be0d3c7b283250d360b3479d40dd8be6374417e81551db1028e14f8e0d1e2a41fc270831280ff012403f829f01ba53fa03fc017009201442b4829f29fe058422f80850faa1f7c0d380cd014653fc3ed90df069e3d940c3807f0d321a6c23a968525c2147409b86250ab62c547948a9f07ce241428b85190265028e22f8085053e53fc3ea87df0146069a0aac49b02a9069e2b49613063a21ea051c5ef29fe1f5443487dd11b2028c34c84750a3a156c29d8f771b5e523c75b40a383f22a940e98aff0d6a42fc31c8ab7042e1a3a024c01702c2014474790731bfa41ac0c380a31d1e0a7c8dd87d50ad21f6c86f87d90f9a42c43ee884f0092074c78290bb279257a4169816d1f6206a47b291a902960e6c2cf83d50a3a0bc43fd92c482c351ac0b086db00a2136400b81db042a03340d3823d048e0c5c6c241a78db6136414f94ff04262a943ee81a705a223642288264842b076c0b086db002e08547368e211afe0a641298047064d0856028801702c2076c06686db09b20a7c10a8aa50be26144168902708a256f43ee88d904c9085636d94892fbe00ac6ed41db82c21b6c0288215019a076c11e8d851c4e08fe24f804706fd08f6aba887d04722b6424f8d71047635da11cc5f100fd08560b086db002e014406682151d2238846bf85f1008e2bbcb5d86251cb9085606681db8db60a7c1da8aa482c351ac00b805102c2076c11f81872a9e1f5411c82151ba2366411dc4eb2c11085611d8eb683b7076c10a8e711b063894129823d008e1f2442e82092eb64f2a10ac1db030e553c06ec7d910c236bc7a58c8101ba4f2a0b0c01700a208540b0823f9cc2360c7128e9f0287050cc184161830e553c3ea87db0472437c75b90b12bd205846df93712dce374211ece250477011c27090b12fca433a11cd0b11c1a3c540b0c4e102c108566408c85047d076e7478dfd1e0a061caa781ab89c21f548588161afca4562051ce8f1bfa3c147f8807b89c203ba00bc0a300f6005c08bc0031ef9043e02b834281df00ac1c040dd8a3a045a051c07b1ac20e3a03fc62515dd01ee03d915d01ba01ec051801700a2432428e86db00fe007c8cc800310fe21f48e980ef1ef21b6c8cc887f22de474c00185f502ee3d8a077c2b723d2460c09b810f04c10376a35807b81464e8c03d80a3002e014406e80031ef2007c36d919910fe45bc8e985f5035643240018f630a3a085409b94b681bb014400b80a300f6471436d84d900060374a55887f110a45bc408882f01de381c817829904a60c1c3ce9067214618e420886b481df1364a55887f22de474c00186db02ee03bc3ce8df481df1b6c26c94ab10fe45bc8e98177110a20bc001879d203a0a641298307085a428c31c82390d690376001803f09961b6c2f88e071a9a40bc6a882532562428c38086f50dfe18e40778161068e419c0ed828106e608ec11e861516e20372117c0e5032e29ea03dc07b0145076e548829d1686025c0ed4177ae162d2c24440a3802e05dc0518203800638e20bbc177002e1b6c02884d90006080c051801f0bea52247a440a3a8d6028a101c01700060a7c0bb80a30db6014426c8203003e58cc8ae8f7884074a9c05141778146005c0288177040608bc188c00322ba3a62117c051002e028c11785f100be1b6c001846b0c4a2e4cafe824e845f014400b80a3040605dc0018c15182206120bbc0030db61364101831129123d24088915d00060a7c01d86db1ef231f463c8177045e3d8a188c20322ba000c2f88f78840700ec954816e8147005c02880a30406000c36d83b7003e36048cc887d21625884711427b898e0e42101c0170146034c1018050843300acbef4203853e000c36d84d9076e007c2fa96332fbe2bbc01586171c0d069e26c809b2912371cb198de0813717c404d40a3802e014413d81a70c4a1b6c05184c703f614c45aa82d129be4b14bc2855b0c9a2a940e589050e120892051c0030c4a))) (q (ReplayFast.packedGroup 6 0x54c2bd958704e646540c491488093005c0248f750092035478c908d0006421c07681991c2903b6001946b210d0356024805101aa03b40898ebd000617c40998179281e048c70541339bae04a60cc801e8247222cc0b92b2822703540248105a8d6045a076c05101aa17c426c804901da044c0828d9e824314740c34113834217c43128db5005e127c961940f2a2a11c4a2d8b94820b628c24f94b90c7221fc440885f0f9a5c3c0c340ed81f2035402480ed0142045a076c04900a203546b0801701da0276088862525220ddc5f8985f0a8a0272076c00309b23a7481982e52b7903560248f82813b097c0aa92b90615012600b80510092044c04e80d501da3fcc36d919910fa42c40828dff2c423c1a082c00328d641b2076c0ed000641b469c814c81db1364813829901da37fc1298f07000641b436d8047030903b6001983d20d9035604e8113002e012402880ed0242035436d80d10209035600186db09b2035400f8f0321e6619c065c0cb20c1035636d957510fe1ff426c909101aa04a476a90f31dfa47a415781231d8904a636d957510fa15a42f884eb027e05e479b412181da0144089809d002e01240908d6709b21b6caba887d029a42c40018dfb027a011cad990ce82431b6c05a8105927604a2076c0510226027400b804901da04cc00181050db655d443e887721622214417812103a504ce001946b020b136400f813321e64182076c0510226027436d80172aea221441780ed020a04f40e9c6db1b2a3b9414c82532fca0c0209ec0031e050416001946b1e0503b608980510db655d444087cd10fa42c4442882f0006027400b84d9009203b408280510db655d443e8877216204862b485f109b248e433c84eb05a61b44a7e878b008a0b12082cdfb2046011c5b2922f0532094c1048faf02da0c1c07e814f2cb903b6c1e80e6813b044c36d805100920274082812101da034409e8d9b034f127c56c413d8b521b6c0a6813c81db000c076946b1e1d03b636d8277007a0acc0f896c12396197c09e918501da45f403891e9032e039459a8b2d05ee2ce209ec00309b23fec8cc817910fa42c4ad980b08243041404e811300a2012409086db09b204f46cd802f062e127c5ef863909ea147444087cd030f1894b33413d89b21b6c6d8802f062e127cb6195908243000c05a95830db60acc552829d307a419a082c1050226014436d809d08be012409080d1025324e420082b325362a9409b86a3067104860898051020a012404e80030242359c0a68eb482431b6caba887d2162000c2f882b323f60b4ca7e9351008a011c09091e9111636f2090c121111637d2090c29d0c4a2dca082c11300a2012404e97d728d61b6caba887d003e000c75a90b102f256cc2d2409d8226014426c809d020a048400186db205e378411f8eea8243000c36d82992b8a366c703888b296201141258184820b027408980510092000c07c810528d640ba082c05f28d6190401a829900061b6c7fd8f0f0bea4664b5d817911a621fc43e8887001212b48b7881110be21dc406820b041e048435a93cb04a204145c381b8813b044c36d8051009204a404e80d115fe04f41d8818711ee2adc09994b10d025b1a0c3c6db05320adc552413d8db655d443f916f10fa13640c38ad9093e04f414e844f2e1619046e3413d9b9608ec6c9409d8252044c0288049002e074c04e815b0db655d443f885f034e06842f8845f03b6628c24f955b14362b645c98b210a3a165c20081d703922e74350813d07ee2d9a0edc15b1786058204ec6db2aea21fc42f81db1bb2628c24f955b0c72147404e41db8db655d443f916f23a617c4b8584890c721474236809d813a2b620e9c6db2aea21fc42f916f0532571432093cb0d6a5c2c2cb8da902b60adc58b41a78be21b6c001957510fe45bc42f818702b6069c6ee8ee705ea5b520d3c6db053219049e586b50c4a165c59241878db655d443f916f00063d2436d95c50c825c2c6fa412982260144024812928d6136400f90f300063d8c099c01f00061b6c15b91e9032e04cc7738ec7053205cc59a413380061b6cc3381791f2e0a6459a412981f20122089c01702263dba051c5650146158a089cf7f1d6e04cc08980d100a201240c3845f1ace47ec1698daf034e04a424d814d05f9061e06884e10ad2117c0c3802f008e069c6628cc91faa067c14c864104a613ac33c92390da20b4c959878b219e14ec3f187e90fca1f9c408882f0f9a22b410582ff041217640f581810409069e27080870ad2588403781790fc63d9425782b723d2065c53d869d14d9067e7ea93d105f9061e6ef8dd1053201bc0bc8f65056e47a40cb8a6c8227044c75b40ff8cf213ac8c7837729620734340868504ea197c07f4113830e044c0248d67029b52c413a814c830f044c02881330092359c6d781872b6604a6023802f09c204a20c3c1f1007a5aac8fd82e905ce506494880a3258904a686781292dde1f8a0b0d1e9030d044e099804902263d9400b816102b60adc8f48b41030f1144312837725de2f6cbb086813046067a089c01702660ec40b08625247219e427594b10d021a14bb5830f050260943db835f02261bdc19841858b7a48e20b0cf771e964f446d740f9b07a03e2099d46b026505368fd82e9050504ce7bf8f7700a201240998eb709ba15a4027814d1eca) (q (ReplayFast.packedGroup 6 0x640318049247a16a436d8051002e01b42fa80030c2e2bbc1278ba311e620cc75a8075014e025c2118b7317060a6414e833c804f0144024801900c6185c91e80370db6136403685f502f24664b5d8b3f10fa01140cb90b10af6055cae080b105a6499c013812b052101b691e829480c7014400c8063019e01b406a80db009103c602396ba81b7033c36d8617058e17d40d38d7681ab1b6c26c829f00665f7c06d8213154a17d411694b124720ed412582d321d2371a036c01900c60144024806d0b521b6c30b82c70bea07b400f406d8032018c06786db0092014404f8617058e17d4bec801e80c701240fd806d00321b6c0288063019a027c36d80d5034e35c206ac0030db6136414f8213175e03fc6cb406380da0064024801700a2048c03140a58006388a031ce190066537c04787dd105e1b6c04f82d10c3e2dcc02f8111160e018c0a88b17037e073c2118b3516c62d5c2e6911707662df48528b5c80c7187c088985f0db6027ca6f82d11876054c2bd9587014a062458b81c716c6018c03b8ee280db0354066806d00321b6c02880f1034e35ca078c0cd0db60a7c55283b509b20a7c36d821301c3000c6d640d580da048c02440a582a648cc0f0976d0d8d028e08886191876617c06a86c680db006436d80510092005c03680cd03f6027e16894df154901b604f81fb05a21b6ca6f8aa529be0444583806d166a45e40df81c7162e2d8c1a2807716ae06bc71a863f0e360d02036c111160e187c5b9805f02da06042e68b7d214a2d7405181cf16c6445c1dc83b300d9028e0888b0716e62c5c8a48457068a2de40d88b56813f07ec0a9857b2b0e30ec36d82d129be2a940108b35039206240e382d129be1b6c5b18b1717b6018ca6f80030db601dca35901c80ef0f341e3806d96f62d5c3be834c80c7537c36d82d10c822ddca7586690c62487c346402182da5a3c91981531876187c5b985cb0b9a2dbc5be8021084a452422b828280c3034400a40199f06006475b4015ad4a005200cc06300320344024805100da01842678b5e80c301440248063003201b4068845f00ee065c15c8a7b00c20a7c34e8d83164e393a030c45f01c2028c53694f31b0600bc02396210562510c3f187e71eca1a6442f880b086629e423996f104360184535407780a20124031801900da01dc149829d1eca56e41d296950f0a05648d680d90806106c0ce407780a2018c00c807702f236bc1148e3a80ef3744730802f053e023c3ea90b1266e0b4c91c835d05f901b6068809f099e00540cb82b914f63cec0368293053a5a84052406d94da4f547b2843314e6228c7288a6b149a0bcc537841b14fa61fc5388daf04a6040200ac4cf277e055c00a80a528362d14b3a807706e60a049ea8f9100d9027e068845f0466027c0cb82b914da29ec168878514fe1a6c05180e129e6510c0238d8281c3393c1148dbe814737441148e60813f08cc068809f02f2028c06ed1ad00ee03c4adc4077833a542cc11807681473d94168843315323e44536409f84663744730802f033e06ac047401980c6012400b801900a1020613b864f0d1d006600c8eb680fb09dc8c24077884e05aa036c28502d5006630b806d003209dc34797af0c9e5a04a8e8d67029a09dc97384cf00720acc0f8846523965bec051401980da033cbec80cf00da00e430b827719420ebcbd7966b201a043403b801902c6549cbbf80e12e7101de13b868d0c2e1e1412087ac803359ac01c807722fa5804113857b007207c400c9527168a04c480683a9050a142c1394077832e0ae47c78a5080db0374040946b00d901d6baa8057099e00dc30b923b00ea53acbab86830cd209fc13595972ef61bf4319925b0972043c07983a92d221914c4e40758c2e06d4bbc822480db00dc30b83af2eae01b40ab80752e7a027a03ad8250cd21bf4383863300fa01d4086851480db133c01b8617247601dc036985f0ac6028c2fe8021044a496c31a868481bb08cca3580cf0c2e0ebcbab80fb0c82037428e97850aca156c08689050e0a1c24334921f154253ec0aa40fb9faa39c4c61902c81bb19049e5847510ba39843708e96813f055c0cb82b9046e29e2031c0631d6d01c6066813c80c70124031815d099e2134038405d86d60da402e85fc80e3012403184cf00a201c41a9815d099e187cb5393dd19d233b481682250c52339c6758047005e138433a809f10ba219c85888690fa62a2c85d92bb298e060c0c082d50cde095c41d409f88e618e49ab407181ba36ba031c05100920374066813f0c3e16240318d83182e306c60c80ff1d2e03ec01784e1010e068422f849b249e217c239863b0c7e01c434c84af0ae215bc04f87c715e223c4a39407195de2cac57f406383f63d9414e81f909c2187c019808f0faa1f6485895170f9a0614114804706264cdc0b6806302a6329407f8fb880c7078c0ef80fd021601c403182f315fe42fc55b41858c3e2f645eb8dbf02a615ecac39321231e53e4112989d09620ea4888413f819a08cc09ec61f034216240fd82d1038a2a7c553870d158d037602480dd024709dc01c82bb0c3e044e01c811121de007405140dda8d6012491e80511c7648f41198033011e1f6443080dd006648f4119808f0fb221843ea80ed8c3e07ec0888bf10ac63d9428e852b2a2e4f2c2a88f9902a65bf206ac2630c3e) (ReplayFast.packedGroup 6 0x3547aa809d1eb25ef403681fb014637b2036c0d31ea601b407f819929623b84125838680db01b46f640d580a2005400b8065013a3d6406a97bd02b603fc0b040d59eaa3d4c06987652c4a059c440851d0f9a369c01791770c72061a069c49f1b4d02760388f5880cb03e400bc0151c6601940288027002e005404f809c814f05e4a07409d80e202743c286172f7a05543db844b05050276bde811d071e02740508ded208e028e0cc8ef68143222c33c92b3008a1a1429d8639116236441ad8ef0813b13647ee8fe3195e32b46e48033093e0a2404e8ed0813f009c00a946b00e1027654b917680cb005c0fd801500ca014401380171eb6114431281a1076217c40668acb0872215c47a988915e101de00a807080cb005400b8065004d01d60018e7a80cb07ec03297bd02de01c60018f5680cb000cbde809d1ead009e00a8f58802f00540288f53002e009c7ac807700ea034c03880650146027a032c065013f185c915833680e3000c0698e7900e2410a03ad15d00e901de03b80271eb23d4c7aa80a1013e028e151922b1cd10286032809f8c3e48ac1454077804e457403b40818e76125203bcf5900eb000ca35904280c75ef413d40279eb2009c73c80031cf60126bde838e804f3d647a980491eb5006601d810906da0dbc088816f03b9005e00a8051002e00640678f590006009c72c8e1f1cf617d40bc940f28d635ea013c0650006009c031807180ca185c48383b505a1018e7ef8ef329964d2a013c0650006009c02b90b905a2185c48340279fbe3bcc9a58617008a52fc4834019802e005402880190006018c70f8e7b28d6009a031c06300ca53fc3ec88610f9a369c24f94652ab618e40904069893e493a031c0031ea6018ca358ef300863e82031c1530af6561ca35861f02222fc42b1852b0aa1006602880151dea138473e80650066343400b861f08d63d4cbde94ff00861f543eb8fa32162054c2bd9587003237ac0668229266e493c0b682d303b2078c8ca95bb00e1006677a8e7d00ca53fc3ec88610faa51ac30f811301d9005e00a8051002e018c08e801900d2396470f8e7f1af605e424f940880d313647a9806500920a246f64019a8d60062031cf5320aa39f47f0856900ca17cc08c4017802a5ef40288f59002e0064235809c80930194010c5690be2046200bc051002a3d64bde80cd0032005c0108e1f004f06646bd40219ea60194a7f87db0fae437c43f802111de589407f90148043127c2788ded0ad20d3a00bc017047239fa00bc4d91ea6019410980171bd900660018f5303aa39ec82780330d55005e3b282b4802b005c00c8f750032012400b802100c6009c0688f6f0db6005403b40278092018c2678027002e00641a980e680c7014400b80490032008401380630db601d436d80d300ee01a414f8aa50562037203fc01f028a4182034c6db00d201d672e8d7f01e23882034c0a101021f542fa90b1003e373476a97e50abd018e02481fb0042033400c8017004e1b6c02480511632027c0318e370db6000c03f84d904da63843ee87d514c620bc85880690c3e13ac1a985b5160246ac85291a7158a0b4c8ac830307723bf2031cc3b019a1b6c04f800301fe3db2010c0210092018c973923d099e009c36d80510032005c03a8197055e028c8cc93e1110e20342fa81bd11123bf2051cfe9053a0acc59a40758092018cb52802080c7009c00c8049002e018c03a86db019e00f403b407580c607ec0244063804e014400c801700ea136403194ab10fe1f5c71b80a19e6e01e47b0409784e60a5a040c4d9295621f485897df00023cdc9b98eb280eb005c00c80270042012403a805080ff01fc746407580ea000c0408e8d00ae424407991b08103000c050807f9e0641840218fae80eb000c7b680a32121018e2fa8f368043008401b80492b8e009c0018049004248f436d8019002e037c0318197055e01dc59a8097161a01d400f906102763eba031c0270042012400c801700062e947b64021804e1b6c00c8049002e01440318021019e027c55280770af6056493391ad074a56e406c819d084e0a4203bc197055e29ea01ec03d2359018e14c829f1cd900860fd8003004251ac74640218db6027c16880df00be0084031861f16e5018e7b080df0db6000c26c98e104f22c5c0df81cf03962cd45b18b07085e51bc3fa88730941008636d809f05a2037c0108b35038e1b6c06f82d116c6000c031946b20c1018e0a98077162d010ea8b87d5292d009e03f8019804e3af402180630032009c0288db5093e011cbfc813280c7006402480270086018c001806d0c3e382c96186f12ab5018e0248019004e010c03180030102358407f408183a2382c6ab8d5b1d3a4b0caac851d26b23dac14d8a8680c7187c06681fb01ea0cda030c02f15b9010e00c8027020900f6a4395b8804f012403184cf004e010c01e97cf02e9010e021802700321b6c024805100c2034430b8aef15b217d424f8d8c80c301240318019004e010c001806d1b2e571477340438092018c02880190db6009c02180d100c208ba021c0490032018c01384cf06a6010a036c4cf06a5010e30f80430006519c28e8dad2586556a013c0270032018c024923d0b521b6c02880a700da17d413b92e7247a133c30b808115de5ebcb408225032e025c59f8b7302e60a7476140a7804e)))) (q (q (ReplayFast.packedGroup 6 0x5d4478891770c82037207bc4ef004a018c07b8199022d03de03180f724ca000cba8801f02663d2207bc06301f202ec023802f093e04f400181212f3501a607c806300d2000cba88f0e80d3000c24f97bd008e01a409584ef004a3e1c0018131026603da098d623003d01a6bde813100d213bc0128003210e35ac48740698176011c017849f00d204ec09ec2bf2b06530c239863904e259e4a87831f22760b4cb7586a7288d04ee001813a80d3136c05d80470006127c32090db067e295c42e886100d2092c07e90b1110204dc0a7924d245e53f48cf826102da0b4c2f781e50a16114c9ba888a8263000c27780252da2000c09080f7a4ca03da095c12b02620ffcbfc978f210904ae24f84ef004a011c0958133199a243c00f413baea240ba099c4db093e190486d8a5710ba218485888812f2101a626d802f093e218442f88812ed201a2090c0bb005e127c09090da82633f5cbfc903a82574024bfc908e82430ab4a6140f980c6127c08d80f8823f190406f40f980c6047c090806301f213bc012812b2c460472095c00308d613bc01284d32ea2388c00f974b097a3932090c063305e047e07c80032ea2388c6098c0f1d3607f406f40f9aea2029a070c02f093e2f7c1f2851d01fa5f1a069c56302da03f4a83406380c63d5403180d309de0094671810081a7018c0698f5a80c7018c07c8daa80c703e407080f901a6018c6d840f981a603e4ba880e72746046207cc0f92ea2039a07cc11f01a65ef407c812b0596007c036800309de00947be8003024246ec3ea90b12c42338c7bd412b8006048e1658f7882430a949328f48823f03b4101411d80063a7208cc0031ef1044e1068e2a82230a94153901c81031cf4040410f8082199c23e40d381a601c406984ef0217009427586790da21e6400b410989de0122080c4ef002d034e06980ed01c103fe2c490dc801760e400540fb808a22ea02dc4e911761524306976b00b603ec0c7976e81ab1e2c94740d381aa034a07dc4e90c1a22ec92c80133011035606a97bd01f3189422c8bdb2e8e1e6c3c980f90c9a0cc40859419212a5a6a07cc4592e8e1e4c3cd862517b65e7c342810b0cea5fba07ac79b0f260cb2079c2a7023103769328ee681ab037426d80d5000603b400f820301de50843ea90b122b20b4c4758f7a81e3182c8ef96b511d6241c22a987a81bf499473740dd80065d4475a40d5a53a035407880df0bee037426d93ad0fc643248e9874a81e30354bde80f12e960b2c00f40f180063ad4076d7bd05950356bde80d509de000c16580251ef9037e27780251e81037627780251d7903660128f1281ab035400197511e4d035626597bd2a5a000c165801f1d6a3d8c63b8c7b00ee12f47bd40d381a6000cba88dfa801715a400540d389de009406980032ea241c2069c0d301b202ec06e800301aa037cba890610eca0a8c156959d256e06dc3b58aa881b3036400184ef004a03b47858ff720e2050c83e40d981b2036eba8801e81b35ef406980f100065d2c93c80f301b2036c7d740f380060b2c8378d2d1a6201dc8f4906081e3000cba88f0281db000c27780252c4641c206ed75124ca037206fc15b256d0376001902281b73c740a18ec481b33fd4784974b1f6903560a792b681a738dc06980db01aa37cc6ed814b16b21f6c86f84ef004a380c3b282c124f2380206ac0db01a613bcbde802501aa000c06e80df01b241c46a2890e81b3000c85b943f0faa42c406c9061305e008483740d981da157c16980d881db30f448740d58006035481140df89de3fa400f82a1004a3fdc010830481b75ef406d80031bf62f3448740db81b60376a1087d52162000cba88f032c42157c111906e81b7000c06984ef2ea2007c8118f03089a136c0129071287e1f543ed90b110ee437c2af82d311d61894be2974720de1d7c3c585f10ad2174c1c4811e81b3142c48740d599c2243a069d78f01cd02d63b28641279602d443284ad298902d643193ca814f000c74c40a3a32e12b408c40a1a1220ea4079409d85360a7c7b54095853e11d2036c0031d69019626d84d91c51006600c80490c1a0444c2f93c1000631e4231401980ca02d404a8065009201b405a86130222617c640801880db019402481110c2648f401b8bf106a2617c0f986fb0e4a4bbc0aa921f059d01960128065009213b43cc88eb30d20ba4036885b06fa150c12c809c80db3574036409f89be108204ec18d0c1a1a2c8ca880280db183434587991096115cb1e837880cb012430693c11f0638ec7ac8f771d6e0a7c3cc926f09be3ca40a0809108421f52028c17d1ee101260128016804f4fac0484017802a3d7c00b806d274600547ad806d002e014400a8065004e01240018ef3003e341c68480771ea647a47d0800f2192001c396406d802a3d540288015002e01940368f59013a3ccc2fa809f01a2028430b8ad5093e36440bc84eb111629dc3298196814317d477b80a71bd901b6028801500ca01b47ac80a328d60282051cfdd1da251ac0cc8dc880ef13842f980a280db01dc03640a382f215a4aae8149113a229c8588877001620349b9804b0162175c34981bb009a51b420a843080db019400b801500a23f848268ef502f213742f9856927921f8c3f391d3115a55742eb8f6524f647a40938fa280cb00540328049013901960328015002e) (q (ReplayFast.packedGroup 6 0x2c7b5800100c6000c78980572362313c052400ba4ca0004277802500c6002400880a31dbe000c7898057236214ec00d85f7028e313c57c803b1dde2d643ea87db10ee437c9e0800b1e3613642b492d50ba61d7c3c584450f5d029657c803b014a002a031c00128d6499400084ef004a004400180092066136c00d80a3003e00c40a387ab2ca64fec175846b00be128443a88e50dbd006e000946b0006000400484ef004a4574843400980125e040fa801d014a000457c803b04fa5ebcb1b40098012003ea3580008017153405640098006002400880010016006c77f400b8022000c93281110012022c00080cb00c610f43ea87db003e437c0a3800f001649e47b440cb8022000400dc089087a007a004c0031d6a0044051801f00064994088800115f200ec02f84db22ba40bc8338d511a9e352c13e943f028a1f543ed90b11016012c347821d0c7242142fa817926e616940dd8009003502b684e829680230044bd180008153619c0018e4c814b0aac1d1959c80234994051809b000213bc57c8025274e0b2c00f80a7002204740018c0f1826388c03b92791d35004673580111d0d028e21e80008137457400040738db60a7c007406b89de000400c801f1cf63a1c8798e9c80cf45ac32a40639d0e50fc80e405b86420a647cb401b84ba141a007d5c90fae21fc2fb84f7094e12a4000803b2b92051ca534001803600040078daa8003003c0018dad15ce0004007806300b6019a031c001001e018c02dc05b01bd018e00d8063014a0bac34b84ef002e000426d806b001e22ec6cd8d8d0026051c00084a9094e006c031806b014a0a7c36d839280030004001800f1b590006573801b00c60294175869709de0004033801700b7006c031806b014a0a7c007805b11765e1c5d78bdd16fe2ee402294fd21664a5a033c5ef09d65dac00785a900e61e6445d8549254a0d640098b530cfe12d4a0a4001801e026c6d880a50036018c007806b2fbe0a7ca55887f0fae024436d948900ce21f48588001014602a45de80ad05a605b40d4808c8153363c9b88d9280cf006c03180a500d60a7c43f87d70122003c0338da1252e366c6f097b91779026e035800f1b62006c03180a5053e003c36d96331b4502162f4857d015101ae042800f0006360403593a31c0d01ae007800317aa2f4403585f130263822035c06b0036018c17584ef013501ae001800f014a006c03186db0d2e13bc6fa806b01c5026e3ce809a815315fc08740298afa00a204dc0d10469005614e8014801f13bc05286970036018c17580172c46003a00ad0f302924732007c00f0aea13b404d80a90029026e1dd800f8136080c00d800301da3c0c8368047001e006c0018d2f1a661c42007c01b1e06136c03180a509de0bf400790f3019503b600d806305d600fc8e2805d30260d941ba82812f5d038e052801b00c61b6ca55887f23a645bc0bb40e1a3fe463c971409b8136006c03180a5053e00ac04787dd105e029400d80630db616ca06cd1992109005600d8063000602940428e8d23721f54858801504563c0a00ac69700290296042806580ca045a042c01b00c60194b1180148037029404280030036036204dc0a5010b0bac08440618066021422f8147283e15a458294a90fa9006e03284ef00360bac04d806101a613bc175801701c2127c26d800301c61b6c27a887d216248bc0b6885a81c7588c74e406189de006c175806500c2026c00b849f008e136c07184f510fa42c411194fc81c700bc24f92c308e618e400186db01c60bcca6387cd1102467cb11838281c7011c26d90cf0fca1f349c694c680c3006c03280610029038602384db005e127c076817e80c3068400d809b093e011c26d8065000603e436d94472c8e01841f284f505aa095c43e90b1245e03840714103a3f640ba071c0e3020631ec23340e189b6038207cc0032d9903de267840e8137019400d809b002903c617580168137000c46e401585d613bc00a4073813601cc70940ed805e127c26d80ed29c2018443e82ed2f6903b617782f930ca456206fc4db09b23672052c003003636b407680a481bb167407840db8eca598c68e40d9ac4636b2052cda70037006c2778065014a005a069c3bb002d029600d80698006588c7ab406589de009200dc06900361404bde806300d2006c03280d3014a036475d862d06b50366bde80a51d7a3aec06c8eac814b0ab4052801f1862243a069c06500c6034c023849f2ff2000c0cc8f7a81a7006c15680690036036c052c4cf02ba4402032c0690776006e031849f0236006c00180f680370294031801b008e127c03297f90251019600181991d35006e0349429014a019403480632f7a034c08e8003093e00bc0238e9b01ba39342bd81532b0e305422c97470f36425400d816d245e1f8c42f90db01bd006e0a9857b0c3204bc0f0801b0492506206ed30f0fc6047c9e740d38332018a052c063093e046c06e806901a6044c05240d381ba01a42ba806301a60c2408e40dd80c6564c00180dd01ef5d4471140dd80c6499406e40d38c0241a42a480d281bb011c26d80870006564c017849f08be037432090db067e295c42e824d04aa42c418d922f29fa038c20982d9104a1fb4ba88c1281bb5d4473740d98c820d6a034c0f700d213bc001975101b101a607b806900c6000c017849f24f2) (ReplayFast.packedGroup 6 0xfbc33686791735016604584ff0232032202bcc6509d65dac445923900b252c201cc12b040215342758057048600e405092a9012d04ae932810a81db03b4a35812b025b1314b84412b89d65dac5d4888b0cf2616ca5840ed80fe13ac02b8243090603b401c81b30a9a025c050c2e90142469a094c43d0031048625f94ac823f4994004409f813e1f5204cc7d510d21f5c04c934328ad04767bd8b651e4d016613a805929f1046630e84c109c5045e1d2825a82271d94b6441118f46139c27d812d150103a615780271f5d038e71b914f01d23c9201ec03d01c502ae307879911d602ac534410f8982139c38f410589ce0412084c02b26dd04162608512820701849b780708203610c367912680d705c403540e5a92236aa05ac2a3016902cec7c802481331f8c43580b281270394049406b82f201aa000c001013103e600082fa81ef000414340ed80022c7a073c0010655038e00086ee81bf00046af40dd80023d9206dc0011a8d03660008c8081a3000466540cb80023842060c001207102c60009082815b000480240a980023e0a053c00109450296000905481470004846409b80023572049c001200502260008f6e810b00047c0408180023dfa03fc0011b5d01f60008e3a80f30004642407780023cea03ac0011eb101ce0008fe080e30004794406d80023f12035c0011f8501a60008fc080cf00046df406580023ee2031c0011f4501860008f76809b0004702404b800241fa022c001209900860008d48803f0004706401b8002374200ac0011bd500460009012801f00047ea400b800240d2004c0011e95001e0008eb680071f54a0f400189de009400181050001000e0008015000e00240058003001e1b6cc2487d710fe466400893c103fd004600180071d69003e00a80090036000427780070116003c03697d90022033a007c00f002a002c0018009003600040038ee71de60a94a1f827d0fae21fc06e801f1e220cbc78780612331002e00a80090016006e00084ef04d20062004c00700123aca003c015000e008400d98490faa42c4000808b05d613bc00c80cf21720114a7e82d311d6040200dc015000e0004010806501160bac277801a8043001c27782eb002e001c277800105d601d200dc019019e5f62008c057010200e403e826f055249848ea80672cb5001e000946b00e24994bde84ef000e01ac00b4007a4f2000413e8015000e004400d801f801214ca00dd43f0fae21fc3ed90df0faa42bc85882a504d2007c04980330006136c00d84f11ef2051c03084d501b6079c7de401b8006136c1f980d880230054000827d04d2007c0018009206253cc7cb965102224074010853300c5001e000800309b60024811906f1a5a34c4018943f0faa1f6c858880b05c24a1400f81790bea012c9b980b1000e01349c58faf2ca2004403f9689037210241c2923e802b005400d810080cf00e403e82eb2f7a07c4b1f939b05ba56ea032c00901cd016e22c82ad2cad005600084ef00b6006c00c85a92782007c0338069000601cc03b8065188200540d18efe802b17dc36d801480cb000427780192782007c00186db09b6619c87993c100ca4f047b1407789de000403ac0190b5201aa039c00127820462035c4ed000200241a891df2d6a23ac9639761072a5a1c122406789de000400d80192782007c02d800909a6029c03a80030db6388c25e80a880cb47a4793401b8036512c0004063800640ba02dc57509da03dc00dc003000251ac71c40118012000c8304009801e000c75a800f00ca003c27780010012006400d808b019e004400185a90076016c04d8063053e01cc6a88067205e0ac49b885b914da05c47dd40678022000c04d801b09de000400480190116033c03180731aa21b6c02d85a9007603042f785f5210a0d44ba6983a80c7000c0048d0b09de000400c85a9004a00ec08096b506a213b4b43983a80b713bc00080090032006c04580cf0022000c26d85a9004a018c05186db01363544833805b065217bc2fa824b210a59acc4c879909da539cc4d8a810109018e004800100e602247a9405b8006419c827917100f1006e00780110006136c2778001001200642d4801b00d6018c2c485f700ee1b6ca55887f2abe428c28e863923d2016c1a5806680b70044c3385f70b12000c00482b723d2460c02d81372c3901de00180091ead018e03b80010012004400180a30db6000c000803b2b8e018cb56908480ef0004004800309de00642d484ed099600ecae3840f1aa205ea035c01b0762004400184ef0002002400c8025019e39ec18886db0bee02a41d280170f32182c57a927b157d006e008800309b613bc0008009003216a403580a5003601dc36d90f330ce349c7d5920d075a195203bc01b014a132c008800309de000400480190b5234247a98d071a1601dc32a859520a1006e05281f90022000c26d80090002028c36d801b01364214833817908660a74ae582d30205006e00d80a58996004400184db000200ec05287f108f618e405690f31ec502b628e80110bee000c26d80091a123d4c68390110e2e449c03b87e3113a414425e90af09aa3e82052c00301363de2051d15d209d01ae26d800909de0094000806b0621018eae382b723d2460c09b82608037132c0f882b306690046277800100120064005c00f003d002627780250012))) (q (q (ReplayFast.packedGroup 6 0x3e2430d8f87010e189c7df8f5f00b602f47be8e41093644d498a82db013a064c7a840878c363e1c2738f41306214ec95980951ef901be01480a8806713b4bca40298126025c014800d005e011cb1186270066029c05080330c4e350c30d861109da137c029806f013221748dc95591eb6163c04340a7805e011c24d80a19eae553c3ea90b10155024e04b802901260032019c609005e588c6a184c5006638e204bc00d0052588c18680608127552402f859d010502360c895f88067126c029803310ba03f49028470810755246a184c5019100ce27695112f2a1f22014c02901063244647803309ce003402f812d1c7e02347ae829f216a016c7bd849b226902366488c8f0236126c4878f7a810700340148033011a024c02384e1005e07bc04b80830ad2022c27394cd010e553c14f87d50fb608a457290b12f2a437c0b682d324721b5463c811d0cf606a47b191a902961d941d4859f28322c4a043c4e7299a117c04397bd18c6319c02d8f5709365e5447780af0faa217425791bb0d4263ea041c08b0105025e175826902365ef424d82cb1e71024e006808d0066139c014802f008e322464680931eb6553c14f87d526963cf402d97951ef1024e644811b0936048a046c03300520034046809309ce00bc7df80bd17de2fb402d8e3909364d143e4885d2a2211c407e8b12812704b40494095805e126c9a287c910ba0b7a049c0830c4e139c05f856909c238bc2f9962102f21f9c45680d50bad0236273941d1c79020e02f90b480b7188c27386790d0207348a294190d0a00e695c856480670034023803300fa02140148081002e003401b80770176016a01bc56909c217ccb1081790fc61f9c8e987fd115a55742eb80dd23d201c493d94f68053186c0068029008e00ce0428049006a09a49a580768053186c078861b00520184ba880748053186c006807d010a01d4014924700ed00a60bc93e50c82047a006c00d1b5600346da800d007200dc0198029010602346d64083853e0134111819a805300cc00680390052020c6f480918c1216742824083805200cc01b800d021e36c46d3826901fe01be02997f480d705b4abe4033806e003401c806b1b5a03c427380332a9e1f6c86f87d510d242c414f84df009e066c9e482d302da36ccc61930f0c36368c6d08db10daa06a42b4866b1b524ab41a7406b806e003401c807f1b5a369c02784df09ce00cc1348db31b46552c0bc858b26d901562628d42806f00a4096800d1ae500a603f800d801a3dd40148039001a00dc04483551e6d00de01b80891eda068402a864900d63d5414f8083012101ae0d080550c92022c7aa829f0386024401380e90fba1f540b68179109e42c483c90bb05a65c2425a81171ed246a4219811280ab1304273871f011606847aa829f1ee604140714037811204b471b4029801a00dc044400d807200340378037005201541aa8f3880ab013c26f84e70066117c04383551e663d0462c8c5718b6612414f87d5033642c443482d305ae0b549e480530daa1b5c79f866b0cf64c3c0c0848d0a7614f40358291234e07a479887b90c82141c12880d6805300dc27380551efa31f47ab8c7930921f5485888770c363de431097092a8e023c7bd81110f3200a4c34939b0f5a097c2b2408f89c205e42f98569271e4fb202ac03326de013c26f80551e5e04147c3949103de1f540298f8880ab186c02a808d1eb6020ca4840558c36013c26f84e70066023cc24829f0faa630c0cd8869191e324416986210daa1b5cb4e8054811f013c26f8f5b03de3d72046d84901071f54029c60909ce350c25a805280d71094035406f801a00cc045803900c2137c027806f09a60204046801900ee040c0f78082811b0184054803304d200d403b98c30206020e25e808480df0184054803300de006403a807730920a7c08187d5318615ec85886a5010901be054803304d201dc01a98c3011e0b0c042403581520a9408f400d8072003405c861b1c722fb45f78e3d09ce00d471f80599a8612d43cc802923be5ad402c88ea806b00d402784df17da2fbc27381790be615a41e793730a761f9c45685d70f161b5cc3482e900d718842d74059ad3a20d412f954280ab19ac3cd930280a7013c26f90b110d24f2485d816d05a604d201bc0c509ce0bacbde827d01060454086969d2e4900d61aa8e2e801b014c03e80550152006401c807901b201d4030808100ee016400486410532003406e814900de02d4042851d09da1e6430588eb30d20ba4b4f400d806a013c26f80d900f200dc8f482b700e2049ca03938507361f8c006828f051a2044105801d05d2092cc304059a3f64834169839b2176049c3f1807123ee4dc406e8149053a10cc3b283d480ab034c03e4053a4ca01f405b803705d65ef413e90c70f82601c02a805321e100e6a358dab28d636d402c946b00d6022c275976b007202345d98da7012a1474aa380c924724b141bb9500811b18e48f3403980d600e402c946b011a13ac1348da51b4636c407291570faa1474b04953d1b650236bae806ba8d601fa02cc06b025a0162035d46b1ae50166ba8810a80af01ac0494039a4ca03b409580391b5636d4b11805730921f6c86f87d508be120c5da8bb11b6601646d895e9295e3684348869326e202346d487652c16148428f87c7115e21c447888c1014e) (ReplayFast.packedGroup 6 0x540a0801923761f7440a882f026e12d41d29371313a002400782d304a6455c320800505fe14840d7943a804312fc00640018002386200fc0011d7900760008c2c8037000475d401980023aa200bc0011d5500560008eb080270004617401180023ad2007c0011d5900360008eb2801700046c540078002001a004c0011d5d000e75c80018006002c00086230241000601280a9001a003c001800b0012004c00c80dd054e005c3ed90df002a022c0b480010c1a009400d801d003e1d942b6859f0a3a5e140089749004100460668010804353d430684ed21c6081c191401f802a020200ec0030016002400c800d001e588c00980dd054e005c3ea90b10066019200dd6230026183427680410cc211f425a91b500ba63c410882310d1d006600580eb0011004e00c8af904cd0026007800901ba004c00e4009801e006c00f82a50011007e001800f001604a400b87d5216200740428b6500fd007600680708037000c03c80d922d6038200ac00319c6005200bd1bb00fd00560128017000614c45aa864d0cba003c00586192f0a003417597bd244247740af80dd00e2004e0218084801f003c03e80030996165486490a30a5a14d432680f680230b44529400f8092000c005929d00f90036005926f0092000c005800d09da18340c58581291a023404791b70bd2150c3cf82eb2f7a003a006c0030016189422c8bdb05d65ef4b078025001a13ac34087b72ca24a3c37b80f4801b002c312845917b6000c17597bd2c1e0094006400fa4ae5e7a006d65108b21894be2974729ea1e4c97182bd0f11002e044802f001a008401f8025001a02b401b80730016006c8dc87d5216200cc017400d804a02a4008800f001600fc0178015053e008cae487d52162007c45d854900260074006401f809a01940b8801e804700fc00a8011001e002c017800300de016c03d8171292a00ac02287d5094e42c4857808729d1005601b80748023003c005803f004a00bc276800309be004403681710272087c17180348023137c007800b006e00fc0178011053e070c033822315c9004603181090029003e017800f00220086b1182fc8023003c012802f0022588c0584011801e00bc2c0800b006e00fc0088023053e57243ea90b10ed247242a4816d009a007e11194e88023003c01780032c46020a007c02f0b02002c01f8037004a003c0568073003608848dc400f89be00bc2c0800b007e0094007814700ae00fc0078147005e1604008829f00a1004601f800f028e137c0178581001600dc0298014801f009400780110145003e007802f001600fc0018ce3003e01ac8dc4011807a00ba007c037005e00f4052400b805e4f0403080770016000c8ae8037007e0094017800f043e01b4031829f2b92182c3cc809e801f028c052806900b60a7c0e0400b800600bc9e0803b007e022c01b80cf0016008406d87690c16152c049400b805e1604001803f011600dc0678025001602b4008800f044250fa008ccc701a20692005c04f09be00fc005802f0b0200940a3804b002200c40604011801600fc0a38011005e1604001829f2b92009c3ea816d216242ec1698117008d0046025800b007e051c02784df005e160401b8011006300c41ed404b804a02a4005803f005e000c9b88047808e0372005c02f000645749e0803f011600dc06780250146012c04a800b287e01ae3ea90b100d64f2204ad15d0136037c0d2403f807e02260018089005d00fe001807d007e01e406c8003302200ba049d83b011f1604bd64089897e350a043c2d3024a0e6c04191ed1175020e27682e3009501ee00f9377009901be034937700c9016e09b813900d2131c9ca40578196014ea0592bc80a3502c0134047828e162404582a70eca572401387dd0fb605b442790df237a0e6c1ea81ad0201011695e936d01f6013201ec1f7000500de93c802f80063eb40174035a57a007a017c077006e00bc01a8057010a1384038807f02724af201ac085006e00bc01a807b00fd00d60bc84e1006e00bc040807f007a4af2017c0770006457401d8037008a0214045819702ca039c02b8a51019e009400180812ac2147423d84b1005e1f5401a95c8808b011401b8085004a014405485f30ad203cc030804701b90146001803b2ac2147423d84b1278606ca023c4e1009e07bc9b880f8808b000c8ae8080806f0114023807d00ee00940548085006e0202023c07f00fa01249d38002808b000c9d1807c801b0034a00402f90ee42c404740299a8612d47df835511d65ad490e88e28047588c022400da9ce191c0ca4003800602cc00186210049000e0148f750006003401480471c6e022401786272c463d547b680530045000e0068029008e38dc015802f1e6e0224b11861b1eda014c0018f70808f00bc0148055011100ce11190ba805f00a40068047011231d46398f7309ce186c2708f710ad200bc79b86271f7e188c02d8f55017a13f47b68e37096a00ac16d954f053e3c943ea87db15ca42c443490df05a62a2c36a816d0cd6045c24680511ec2172c913402f8052022430d8f7109c2139c00680ef283a38da014c02f00de139c014800d00be182430d96231a863e1c7be84c5093600cc04c8e4102361f2442e91bb28f2041c0418f5f21a663ec149809d1e5e092c9998f50805f01bc2738029001a00bc0238c99192a)) (q (ReplayFast.packedGroup 3 0x1c27380032f76007a001c003000e00140058355003600040628017028e003cb8440058006006c0008025004e00a4008849b000e031c004862300be139ca2294ad003e00148dc9367002a5922014c05f000203245948010804f551c0034025aea2001c273976b0046007400d946b216a001c2738679039a1a040108623228a506401c91e68007008400140239f5a001a010c61b000d006e09680068033001c8e18028802b147431c87d90f9a599c005400f804213eca3b87db21be202c004801700360a7c2f9802d25aa14743af954301fa5d3a002c147002e031c061800f000a002a007c29f00110016063814b0042) (ReplayFast.packedGroup 1 0x3000e000400280230019001e02a8006800b11ac003800300320074009802101160014aa480c909ca0162002c0070122000e011800d004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43241 : (runProg 6 (evenMask 217) (s43241,get4 s43241 0) p43241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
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
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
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
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  intro h8 h10 h38 h55 h71 h74 h85 h100 h108 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u120 := (R u128 (R u119 (R u116 Z2890 116) 119) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s43241 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,Z7462,(R u1 Z3 1)⟩,⟨Z894,Z4520,Z894,Z894⟩,⟨Z1549,Z6055,Z1549,Z1549⟩,⟨(R u108 Z2462 108),Z6843,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R Z192 u100 100),Z3691,Z7771,(R Z192 u100 100)⟩,⟨Z1036,(R Z4783 u8 8),Z1036,Z1036⟩,⟨Z1763,(R (R Z6202 u10 10) u74 74),Z1763,Z1763⟩,⟨(R u119 Z2639 119),Z6977,(R u119 Z2639 119),(R u119 Z2639 119)⟩⟩,⟨⟨Z582,Z3868,Z582,Z582⟩,⟨(R Z1224 u8 8),(R (R Z4899 u8 8) u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2060 u100 100) u120 120),Z6391,(R (R Z2060 u100 100) u120 120),(R (R Z2060 u100 100) u120 120)⟩,⟨(R u121 Z2940 121),(R Z7122 u71 71),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z742,Z4196,Z742,Z742⟩,⟨(R u27 Z1398 27),(R (R Z5613 u100 100) u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2317 101),Z6722,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u128 Z3198 128),(R (R Z7267 u10 10) u74 74),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3515,Z7519,(R u65 Z31 65)⟩,⟨Z927,(R Z4584 u100 100),Z927,Z927⟩,⟨(R u91 Z1590 91),Z6080,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u128 (R u108 Z2478 108) 128),(R Z6891 u71 71),(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩⟩,⟨⟨(R Z295 u69 69),Z3745,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1112,(R Z4807 u8 8),Z1112,Z1112⟩,⟨(R (R Z1842 u44 44) u52 52),Z6257,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2760,Z7011,Z2760,Z2760⟩⟩,⟨⟨Z639,(R Z3988 u8 8),Z639,Z639⟩,⟨(R Z1251 u120 120),(R (R Z5153 u100 100) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2134,Z6497,Z2134,Z2134⟩,⟨(R u57 Z2956 57),(R (R Z7176 u10 10) u74 74),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z777,Z4280,Z777,Z777⟩,⟨(R Z1472 u21 21),(R Z5839 u120 120),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R Z2355 u38 38),(R (R Z6748 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u119 Z3252 119),Z7334,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3578,Z7640,(R u65 Z71 65)⟩,⟨(R u91 Z971 91),Z4688,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u128 Z1636 128),(R Z6136 u71 71),(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2560,(R (R Z6914 u10 10) u74 74),Z2560,Z2560⟩⟩,⟨⟨Z396,Z3786,Z396,Z396⟩,⟨Z1134,(R Z4843 u8 8),Z1134,Z1134⟩,⟨(R u101 Z1933 101),Z6313,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R (R Z2801 u117 117) u120 120),(R Z7056 u71 71),(R (R Z2801 u117 117) u120 120),(R (R Z2801 u117 117) u120 120)⟩⟩,⟨⟨Z680,(R Z4044 u8 8),Z680,Z680⟩,⟨(R Z1331 u10 10),Z5316,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2194 u44 44),Z6552,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7199 u10 10) u74 74),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z806,(R Z4360 u124 124),Z806,Z806⟩,⟨Z1509,Z5973,Z1509,Z1509⟩,⟨Z2381,Z6773,Z2381,Z2381⟩,⟨Z3327,Z7371,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z161,Z3635,Z7688,Z161⟩,⟨Z1016,(R Z4762 u8 8),Z1016,Z1016⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6180 u10 10) u74 74),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2583 116),Z6938,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u27 Z515 27),Z3829,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u119 (R u85 Z1178 85) 119),(R Z4870 u8 8),(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u37 Z1973 37),Z6364,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R (R Z2884 u52 52) u55 55) u64 64),(R Z7083 u71 71),(R (R (R Z2884 u52 52) u55 55) u64 64),(R (R (R Z2884 u52 52) u55 55) u64 64)⟩⟩,⟨⟨Z717,Z4124,Z717,Z717⟩,⟨(R u91 Z1379 91),(R Z5454 u100 100),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R u108 (R Z2273 u100 100) 108) u124 124),Z6618,(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R u108 (R Z2273 u100 100) 108) u124 124)⟩,⟨Z3166,(R (R Z7238 u10 10) u74 74),Z3166,Z3166⟩⟩,⟨⟨Z826,Z4436,Z826,Z826⟩,⟨Z1531,Z6008,Z1531,Z1531⟩,⟨Z2427,Z6800,Z2427,Z2427⟩,⟨Z3382,Z7426,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3470,Z7476,(R u1 Z10 1)⟩,⟨Z905,(R Z4540 u120 120),Z905,Z905⟩,⟨(R u27 Z1558 27),Z6062,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2466 108),Z6851,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3708,Z7788,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4787 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1788,(R (R Z6210 u10 10) u74 74),Z1788,Z1788⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),Z6986,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩⟩,⟨⟨Z596,Z3876,Z596,Z596⟩,⟨Z1228,(R Z4988 u124 124),Z1228,Z1228⟩,⟨Z2064,Z6459,Z2064,Z2064⟩,⟨(R u121 Z2944 121),(R Z7132 u71 71),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z753,Z4220,Z753,Z753⟩,⟨(R u27 Z1402 27),(R Z5710 u100 100),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2329,Z6728,Z2329,Z2329⟩,⟨Z3209,(R (R Z7284 u10 10) u74 74),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z35,Z3545,Z7526,Z35⟩,⟨Z931,(R Z4608 u120 120),Z931,Z931⟩,⟨(R u91 Z1597 91),Z6092,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2488,(R Z6896 u71 71),Z2488,Z2488⟩⟩,⟨⟨Z320,Z3750,Z320,Z320⟩,⟨(R u85 Z1122 85),(R Z4811 u8 8),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1880 37),Z6294,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2768,(R (R (R Z7037 u10 10) u71 71) u74 74),Z2768,Z2768⟩⟩,⟨⟨Z647,(R Z4004 u8 8),Z647,Z647⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5190 u124 124),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2143 u10 10) u44 44),Z6510,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z2980 121),(R (R Z7180 u10 10) u74 74),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z783,Z4308,Z783,Z783⟩,⟨(R u85 Z1487 85),Z5954,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2365,(R (R Z6753 u10 10) u74 74),Z2365,Z2365⟩,⟨(R u128 Z3300 128),Z7343,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3596,Z7647,(R u1 Z92 1)⟩,⟨Z985,(R Z4724 u124 124),Z985,Z985⟩,⟨Z1643,(R Z6150 u71 71),Z1643,Z1643⟩,⟨(R Z2565 u52 52),Z6921,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R Z400 u71 71),Z3792,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨Z1138,(R Z4847 u8 8),Z1138,Z1138⟩,⟨(R u101 Z1937 101),Z6319,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u119 Z2849 119),(R Z7060 u71 71),(R u119 Z2849 119),(R u119 Z2849 119)⟩⟩,⟨⟨Z687,Z4064,Z687,Z687⟩,⟨(R Z1356 u74 74),Z5352,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2201 108),Z6572,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z3110 57),(R (R Z7206 u10 10) u74 74),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z812,Z4380,Z812,Z812⟩,⟨Z1513,Z5986,Z1513,Z1513⟩,⟨Z2388,Z6781,Z2388,Z2388⟩,⟨Z3351,Z7385,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3642,Z7700,(R Z166 u8 8)⟩,⟨(R u116 Z1022 116),(R Z4767 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6188 u10 10) u74 74),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2592,Z6947,Z2592,Z2592⟩⟩,⟨⟨(R u91 Z541 91),Z3833,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u119 (R u85 Z1189 85) 119),(R Z4876 u8 8),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u101 Z1995 101),Z6370,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2924 57),(R Z7087 u71 71),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z722 u74 74),Z4140,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1384 91),(R Z5471 u100 100),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2278 37),Z6663,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3180 u64 64),(R (R Z7243 u10 10) u74 74),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z830,(R Z4456 u120 120),Z830,Z830⟩,⟨Z1536,(R Z6030 u71 71),Z1536,Z1536⟩,⟨Z2432,Z6820,Z2432,Z2432⟩,⟨Z3388,Z7434,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,Z7503,(R u1 Z18 1)⟩,⟨Z909,(R Z4556 u100 100),Z909,Z909⟩,⟨(R u27 Z1566 27),Z6066,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2470,Z6860,Z2470,Z2470⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3716,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R Z4795 u8 8) u120 120),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R Z1813 u100 100),(R (R Z6216 u10 10) u74 74),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u37 Z2706 37),Z6995,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u108 Z609 108),Z3883,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1233,(R Z5084 u120 120),Z1233,Z1233⟩,⟨(R u121 Z2093 121),Z6470,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2948 57),(R Z7140 u71 71),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z763,(R Z4244 u124 124),Z763,Z763⟩,⟨(R u91 Z1422 91),(R Z5759 u100 100),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2341,(R Z6736 u71 71),Z2341,Z2341⟩,⟨(R Z3237 u55 55),Z7301,(R Z3237 u55 55),(R Z3237 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3551,Z7534,(R u1 Z41 1)⟩,⟨Z935,(R Z4640 u124 124),Z935,Z935⟩,⟨Z1618,(R Z6112 u71 71),Z1618,Z1618⟩,⟨(R u121 Z2516 121),(R (R Z6903 u10 10) u74 74),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z324 u8 8),Z3757,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1126 85),(R Z4827 u8 8),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1889 101),Z6304,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2777 u38 38),(R (R (R Z7042 u10 10) u71 71) u74 74),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4020 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5214,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2154 108),Z6535,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7188 u10 10) u74 74),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z790,Z4324,Z790,Z790⟩,⟨Z1500,(R (R Z5961 u10 10) u74 74),Z1500,Z1500⟩,⟨Z2372,(R (R Z6758 u10 10) u74 74),Z2372,Z2372⟩,⟨(R u128 (R Z3313 u124 124) 128),Z7354,(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,Z7655,(R u1 Z104 1)⟩,⟨Z1000,(R Z4751 u8 8),Z1000,Z1000⟩,⟨(R u128 Z1648 128),(R (R Z6170 u10 10) u74 74),(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨Z2573,Z6926,Z2573,Z2573⟩⟩,⟨⟨(R Z404 u71 71),Z3810,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨Z1147,(R Z4857 u8 8),Z1147,Z1147⟩,⟨(R u101 Z1941 101),Z6337,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R u119 (R Z2853 u117 117) 119) u120 120),(R Z7070 u71 71),(R (R u119 (R Z2853 u117 117) 119) u120 120),(R (R u119 (R Z2853 u117 117) 119) u120 120)⟩⟩,⟨⟨Z700,(R Z4084 u100 100),Z700,Z700⟩,⟨(R u27 Z1364 27),(R Z5413 u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2222,Z6580,Z2222,Z2222⟩,⟨(R u121 Z3132 121),(R (R Z7212 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z818,Z4396,Z818,Z818⟩,⟨Z1518,Z5994,Z1518,Z1518⟩,⟨Z2401,Z6785,Z2401,Z2401⟩,⟨Z3357,Z7401,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z178,Z3652,Z7738,Z178⟩,⟨(R u116 Z1028 116),(R Z4771 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1734 u38 38),(R (R Z6192 u10 10) u74 74),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2618 u52 52),Z6951,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u91 Z550 91),Z3858,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1206,(R (R Z4886 u8 8) u124 124),Z1206,Z1206⟩,⟨Z2028,Z6378,Z2028,Z2028⟩,⟨(R u57 Z2929 57),(R Z7108 u71 71),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z726,Z4156,Z726,Z726⟩,⟨(R u91 Z1389 91),Z5487,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2290 37),(R Z6713 u71 71),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3184 u64 64),(R (R Z7251 u10 10) u74 74),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4476 u100 100),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1540,Z6038,Z1540,Z1540⟩,⟨Z2437,Z6826,Z2437,Z2437⟩,⟨Z3433,Z7445,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3509,Z7509,(R u65 Z23 65)⟩,⟨Z921,(R Z4572 u100 100),Z921,Z921⟩,⟨(R u91 Z1580 91),Z6070,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2474 108),(R (R (R Z6884 u10 10) u71 71) u74 74),(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z288,Z3722,Z288,Z288⟩,⟨Z1108,(R Z4802 u8 8),Z1108,Z1108⟩,⟨Z1819,(R (R Z6224 u10 10) u74 74),Z1819,Z1819⟩,⟨Z2754,Z7003,Z2754,Z2754⟩⟩,⟨⟨Z618,(R Z3934 u100 100),Z618,Z618⟩,⟨Z1241,Z5100,Z1241,Z1241⟩,⟨(R u121 Z2106 121),Z6481,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2952 57),(R Z7160 u71 71),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z773,Z4264,Z773,Z773⟩,⟨(R u91 Z1428 91),(R (R Z5779 u100 100) u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2350 u38 38),(R Z6740 u71 71),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u128 (R u119 Z3245 119) 128),Z7312,(R u128 (R u119 Z3245 119) 128),(R u128 (R u119 Z3245 119) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,Z7543,(R u65 Z64 65)⟩,⟨(R u27 Z954 27),(R Z4664 u124 124),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1630 u64 64),(R Z6126 u71 71),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2541,(R (R Z6908 u10 10) u74 74),Z2541,Z2541⟩⟩,⟨⟨Z392,Z3776,Z392,Z392⟩,⟨(R u85 Z1130 85),(R Z4838 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1895 101),Z6309,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2797,(R (R (R Z7047 u10 10) u71 71) u74 74),Z2797,Z2797⟩⟩,⟨⟨Z673,(R (R Z4033 u8 8) u120 120),Z673,Z673⟩,⟨Z1307,(R Z5264 u120 120),Z1307,Z1307⟩,⟨(R Z2168 u74 74),Z6546,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7193 u10 10) u74 74),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4340,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1504,Z5966,Z1504,Z1504⟩,⟨Z2377,Z6768,Z2377,Z2377⟩,⟨Z3317,Z7362,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,Z7664,(R u65 Z129 65)⟩,⟨(R Z1011 u52 52),(R Z4757 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u128 Z1652 128),(R (R Z6175 u10 10) u74 74),(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u116 Z2579 116),Z6934,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3816,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1170 u21 21) u55 55),(R (R (R Z4864 u8 8) u100 100) u120 120),(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u37 Z1960 37),Z6355,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u119 (R Z2858 u117 117) 119),(R Z7074 u71 71),(R u119 (R Z2858 u117 117) 119),(R u119 (R Z2858 u117 117) 119)⟩⟩,⟨⟨Z707,(R Z4108 u120 120),Z707,Z707⟩,⟨(R u27 Z1372 27),Z5441,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2262 108),Z6590,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3144 121),(R (R Z7230 u10 10) u74 74),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z822,Z4416,Z822,Z822⟩,⟨Z1527,Z6000,Z1527,Z1527⟩,⟨Z2408,Z6795,Z2408,Z2408⟩,⟨Z3375,Z7406,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z188,Z3663,Z7754,Z188⟩,⟨Z1032,(R Z4778 u8 8),Z1032,Z1032⟩,⟨(R Z1759 u100 100),(R (R Z6198 u10 10) u74 74),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u119 (R u116 Z2626 116) 119),Z6972,(R u119 (R u116 Z2626 116) 119),(R u119 (R u116 Z2626 116) 119)⟩⟩,⟨⟨(R u91 Z558 91),Z3862,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1214,(R (R Z4891 u8 8) u124 124),Z1214,Z1214⟩,⟨(R (R Z2037 u8 8) u38 38),Z6383,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2933 121),(R Z7113 u71 71),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z733,(R Z4176 u120 120),Z733,Z733⟩,⟨(R u91 Z1393 91),(R (R Z5503 u120 120) u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2310 101),Z6717,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3192,(R (R Z7259 u10 10) u74 74),Z3192,Z3192⟩⟩,⟨⟨Z883,(R Z4504 u124 124),Z883,Z883⟩,⟨Z1545,Z6043,Z1545,Z1545⟩,⟨(R (R Z2456 u44 44) u64 64),Z6834,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3439,Z7453,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,Z7463,(R u1 Z5 1)⟩,⟨Z896,Z4524,Z896,Z896⟩,⟨Z1550,Z6056,Z1550,Z1550⟩,⟨Z2463,Z6845,Z2463,Z2463⟩⟩,⟨⟨(R Z193 u100 100),Z3692,Z7773,(R Z193 u100 100)⟩,⟨(R u85 Z1069 85),(R Z4784 u8 8),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1765,(R (R Z6203 u10 10) u74 74),Z1765,Z1765⟩,⟨(R u116 Z2677 116),Z6979,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3873,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R Z1225 u8 8),(R (R Z4900 u8 8) u120 120),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2061 u120 120),Z6450,(R Z2061 u120 120),(R Z2061 u120 120)⟩,⟨(R u121 Z2941 121),(R Z7128 u71 71),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z744,Z4200,Z744,Z744⟩,⟨(R u27 Z1399 27),(R Z5634 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2320 101),Z6723,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u128 Z3199 128),(R (R Z7269 u10 10) u74 74),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3536,Z7522,(R u65 Z32 65)⟩,⟨Z928,(R Z4588 u100 100),Z928,Z928⟩,⟨(R u91 Z1591 91),Z6082,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2479 108),(R Z6892 u71 71),(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R Z296 u69 69),Z3746,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1113,(R Z4808 u8 8),Z1113,Z1113⟩,⟨(R (R Z1843 u44 44) u52 52),Z6260,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2762,Z7022,Z2762,Z2762⟩⟩,⟨⟨Z640,(R Z3992 u8 8),Z640,Z640⟩,⟨(R Z1252 u120 120),(R Z5155 u100 100),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z2138 u44 44),Z6498,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2977 121),(R (R Z7177 u10 10) u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z778,Z4288,Z778,Z778⟩,⟨(R u85 Z1475 85),(R (R Z5847 u120 120) u124 124),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2359,(R (R Z6749 u10 10) u74 74),Z2359,Z2359⟩,⟨(R u119 Z3257 119),Z7335,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3579,Z7643,(R Z87 u74 74)⟩,⟨(R u91 Z977 91),Z4692,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1640,(R Z6138 u71 71),Z1640,Z1640⟩,⟨Z2561,Z6917,Z2561,Z2561⟩⟩,⟨⟨Z397,Z3787,Z397,Z397⟩,⟨Z1135,(R Z4844 u8 8),Z1135,Z1135⟩,⟨(R u101 Z1934 101),Z6314,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R Z2802 u117 117) u120 120),(R Z7057 u71 71),(R (R Z2802 u117 117) u120 120),(R (R Z2802 u117 117) u120 120)⟩⟩,⟨⟨Z681,(R Z4048 u8 8),Z681,Z681⟩,⟨Z1344,(R Z5323 u120 120),Z1344,Z1344⟩,⟨(R u108 Z2197 108),Z6558,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R Z7203 u10 10) u74 74),(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z808,Z4364,Z808,Z808⟩,⟨Z1510,Z5974,Z1510,Z1510⟩,⟨Z2382,Z6774,Z2382,Z2382⟩,⟨Z3337,Z7372,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3637,Z7691,(R Z162 u8 8)⟩,⟨Z1018,(R (R Z4764 u8 8) u120 120),Z1018,Z1018⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6185 u10 10) u74 74),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2584,Z6940,Z2584,Z2584⟩⟩,⟨⟨(R u27 Z518 27),Z3830,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u119 Z1181 119),(R (R Z4872 u8 8) u120 120),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u101 Z1985 101),Z6366,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R (R Z2885 u52 52) u64 64),(R Z7084 u71 71),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R Z718 u74 74),Z4128,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1381 91),(R Z5460 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u124 124),Z6654,(R (R u108 (R Z2274 u100 100) 108) u124 124),(R (R u108 (R Z2274 u100 100) 108) u124 124)⟩,⟨Z3168,(R (R Z7239 u10 10) u74 74),Z3168,Z3168⟩⟩,⟨⟨Z827,Z4444,Z827,Z827⟩,⟨Z1533,Z6010,Z1533,Z1533⟩,⟨Z2429,Z6801,Z2429,Z2429⟩,⟨Z3384,Z7428,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3472,Z7480,(R u1 Z11 1)⟩,⟨Z906,(R Z4544 u124 124),Z906,Z906⟩,⟨(R u27 Z1559 27),Z6063,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u128 (R u108 Z2467 108) 128),Z6853,(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩⟩,⟨⟨Z247,Z3710,Z7803,Z247⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R Z4788 u8 8),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨Z1789,(R (R Z6211 u10 10) u74 74),Z1789,Z1789⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),Z6989,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u108 Z598 108),Z3879,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1229,(R (R Z5017 u100 100) u120 120),Z1229,Z1229⟩,⟨(R u57 Z2067 57),Z6460,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2945 121),(R Z7134 u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z754,Z4228,Z754,Z754⟩,⟨(R u27 Z1403 27),(R (R Z5714 u100 100) u124 124),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2330,(R (R (R Z6731 u10 10) u71 71) u74 74),Z2330,Z2330⟩,⟨Z3211,Z7296,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3546,Z7528,(R u1 Z36 1)⟩,⟨Z932,(R Z4612 u124 124),Z932,Z932⟩,⟨(R u91 Z1598 91),(R (R (R Z6101 u10 10) u71 71) u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2490 57),(R Z6898 u71 71),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z321 u8 8),Z3752,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1123 85),(R Z4814 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1881 37),Z6296,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2771,(R (R (R Z7038 u10 10) u71 71) u74 74),Z2771,Z2771⟩⟩,⟨⟨Z656,(R Z4008 u8 8),Z656,Z656⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5199,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2144 108),Z6522,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2981 121),(R (R Z7182 u10 10) u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z784,Z4312,Z784,Z784⟩,⟨(R u85 Z1488 85),Z5955,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2367,(R (R Z6754 u10 10) u74 74),Z2367,Z2367⟩,⟨(R u128 Z3306 128),Z7344,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3599,Z7649,(R u1 Z99 1)⟩,⟨Z989,(R Z4728 u124 124),Z989,Z989⟩,⟨(R u128 Z1645 128),(R Z6152 u71 71),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u116 Z2568 116),Z6922,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R Z401 u71 71),Z3801,(R Z401 u71 71),(R Z401 u71 71)⟩,⟨Z1139,(R Z4852 u8 8),Z1139,Z1139⟩,⟨(R u101 Z1938 101),Z6320,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u119 Z2850 119),(R Z7063 u71 71),(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨Z691,Z4068,Z691,Z691⟩,⟨(R Z1357 u74 74),Z5354,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2203 108),Z6577,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z3112 57),(R (R Z7207 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z814,(R Z4384 u100 100),Z814,Z814⟩,⟨Z1515,Z5990,Z1515,Z1515⟩,⟨Z2389,Z6782,Z2389,Z2389⟩,⟨Z3352,Z7389,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3644,Z7733,(R Z167 u8 8)⟩,⟨(R u116 Z1025 116),(R Z4768 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1712,(R (R Z6189 u10 10) u74 74),Z1712,Z1712⟩,⟨Z2594,Z6948,Z2594,Z2594⟩⟩,⟨⟨(R u91 Z544 91),Z3835,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1201,(R Z4877 u8 8),Z1201,Z1201⟩,⟨(R u119 (R u101 Z1996 101) 119),Z6371,(R u119 (R u101 Z1996 101) 119),(R u119 (R u101 Z1996 101) 119)⟩,⟨(R u57 Z2925 57),(R Z7089 u71 71),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z723 u74 74),Z4144,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1385 91),Z5474,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2281 37),Z6664,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3181 u64 64),(R (R Z7245 u10 10) u74 74),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u1 Z833 1),(R Z4460 u124 124),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1537,(R Z6032 u71 71),Z1537,Z1537⟩,⟨Z2433,Z6821,Z2433,Z2433⟩,⟨Z3390,Z7435,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,Z7504,(R u65 Z19 65)⟩,⟨Z911,(R Z4560 u100 100),Z911,Z911⟩,⟨(R u27 Z1570 27),Z6067,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u128 Z2471 128),Z6869,(R u128 Z2471 128),(R u128 Z2471 128)⟩⟩,⟨⟨(R Z272 u38 38),Z3718,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1095,(R Z4797 u8 8),Z1095,Z1095⟩,⟨(R Z1814 u100 100),(R (R Z6221 u10 10) u74 74),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u37 Z2708 37),Z6996,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u108 Z610 108),Z3884,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1235,Z5093,Z1235,Z1235⟩,⟨(R u121 Z2096 121),Z6471,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2949 57),(R Z7142 u71 71),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z766,Z4248,Z766,Z766⟩,⟨(R u91 Z1423 91),(R (R Z5770 u100 100) u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2342,(R Z6737 u71 71),Z2342,Z2342⟩,⟨(R u128 (R u119 Z3239 119) 128),Z7308,(R u128 (R u119 Z3239 119) 128),(R u128 (R u119 Z3239 119) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,Z7536,(R u1 Z42 1)⟩,⟨Z936,Z4644,Z936,Z936⟩,⟨Z1620,(R Z6114 u71 71),Z1620,Z1620⟩,⟨(R u121 Z2523 121),(R (R Z6905 u10 10) u74 74),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z326,Z3760,Z326,Z326⟩,⟨(R u85 Z1127 85),(R (R Z4828 u8 8) u100 100),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1890 101),Z6305,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2778 u38 38),(R (R (R Z7043 u10 10) u71 71) u74 74),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4024 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5216,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2155 108),Z6536,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7190 u10 10) u74 74),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z793,Z4328,Z793,Z793⟩,⟨Z1501,(R (R Z5962 u10 10) u74 74),Z1501,Z1501⟩,⟨Z2374,(R (R Z6759 u10 10) u74 74),Z2374,Z2374⟩,⟨(R u128 (R Z3314 u120 120) 128),Z7356,(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,Z7657,(R u65 Z116 65)⟩,⟨Z1001,(R Z4753 u8 8),Z1001,Z1001⟩,⟨Z1649,(R (R Z6172 u10 10) u74 74),Z1649,Z1649⟩,⟨Z2574,Z6927,Z2574,Z2574⟩⟩,⟨⟨Z405,Z3811,Z405,Z405⟩,⟨Z1148,(R (R Z4859 u8 8) u100 100),Z1148,Z1148⟩,⟨Z1957,Z6338,Z1957,Z1957⟩,⟨(R (R u119 (R Z2854 u117 117) 119) u120 120),(R Z7071 u71 71),(R (R u119 (R Z2854 u117 117) 119) u120 120),(R (R u119 (R Z2854 u117 117) 119) u120 120)⟩⟩,⟨⟨Z701,Z4088,Z701,Z701⟩,⟨(R u27 Z1365 27),Z5431,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2250 108),Z6582,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3137 121),(R (R Z7227 u10 10) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z819,Z4400,Z819,Z819⟩,⟨Z1519,Z5995,Z1519,Z1519⟩,⟨Z2403,Z6787,Z2403,Z2403⟩,⟨Z3359,Z7402,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z179,Z3656,Z7742,Z179⟩,⟨Z1029,(R Z4773 u8 8),Z1029,Z1029⟩,⟨(R Z1735 u38 38),(R (R Z6194 u10 10) u74 74),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2619 u52 52) u55 55),Z6953,(R (R Z2619 u52 52) u55 55),(R (R Z2619 u52 52) u55 55)⟩⟩,⟨⟨(R u91 Z554 91),Z3859,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1208,(R Z4887 u8 8),Z1208,Z1208⟩,⟨(R (R Z2033 u8 8) u38 38),Z6379,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2930 121),(R Z7109 u71 71),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z728,Z4160,Z728,Z728⟩,⟨(R u91 Z1390 91),(R Z5490 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2291 37),(R (R Z6714 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u128 Z3186 128),(R (R Z7252 u10 10) u74 74),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R u65 Z866 65),Z4480,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1541,Z6040,Z1541,Z1541⟩,⟨Z2439,Z6829,Z2439,Z2439⟩,⟨Z3434,Z7447,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3510,Z7512,(R u65 Z25 65)⟩,⟨Z922,(R (R Z4573 u100 100) u120 120),Z922,Z922⟩,⟨(R u91 Z1584 91),Z6071,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u128 Z2475 128),(R Z6886 u71 71),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z289,Z3724,Z289,Z289⟩,⟨Z1109,(R (R Z4803 u8 8) u100 100),Z1109,Z1109⟩,⟨Z1822,Z6240,Z1822,Z1822⟩,⟨Z2755,Z7004,Z2755,Z2755⟩⟩,⟨⟨Z619,(R Z3976 u8 8),Z619,Z619⟩,⟨Z1244,Z5142,Z1244,Z1244⟩,⟨Z2112,Z6483,Z2112,Z2112⟩,⟨(R u57 Z2953 57),(R Z7164 u71 71),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z774 u71 71),Z4268,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1447,(R (R Z5780 u100 100) u124 124),Z1447,Z1447⟩,⟨(R Z2351 u38 38),(R Z6742 u71 71),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u128 (R u119 Z3246 119) 128),Z7314,(R u128 (R u119 Z3246 119) 128),(R u128 (R u119 Z3246 119) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,Z7552,(R u65 Z65 65)⟩,⟨(R u91 Z964 91),Z4668,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1631 u64 64),(R Z6130 u71 71),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2547,(R (R Z6909 u10 10) u74 74),Z2547,Z2547⟩⟩,⟨⟨Z393,Z3780,Z393,Z393⟩,⟨(R u85 Z1131 85),(R (R Z4839 u8 8) u100 100),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1898 101),Z6310,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2798,(R (R (R Z7048 u10 10) u71 71) u74 74),Z2798,Z2798⟩⟩,⟨⟨Z674,(R (R Z4035 u8 8) u120 120),Z674,Z674⟩,⟨Z1318,(R (R Z5273 u100 100) u120 120),Z1318,Z1318⟩,⟨Z2170,Z6547,Z2170,Z2170⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7194 u10 10) u74 74),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4344,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1505,Z5968,Z1505,Z1505⟩,⟨Z2378,Z6769,Z2378,Z2378⟩,⟨Z3319,Z7364,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,Z7673,(R u65 Z130 65)⟩,⟨(R Z1012 u52 52),(R (R Z4758 u8 8) u100 100),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1653,(R (R Z6176 u10 10) u74 74),Z1653,Z1653⟩,⟨(R u116 Z2580 116),Z6935,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3817,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1172 u21 21) u55 55),(R (R (R Z4865 u8 8) u100 100) u124 124),(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u37 Z1962 37),Z6356,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2875,(R Z7076 u71 71),Z2875,Z2875⟩⟩,⟨⟨Z711,(R Z4112 u124 124),Z711,Z711⟩,⟨(R u27 Z1376 27),Z5443,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u124 124),Z6591,(R (R u108 (R Z2270 u100 100) 108) u124 124),(R (R u108 (R Z2270 u100 100) 108) u124 124)⟩,⟨(R u121 Z3150 121),(R (R Z7232 u10 10) u74 74),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z823,Z4424,Z823,Z823⟩,⟨Z1528,Z6005,Z1528,Z1528⟩,⟨Z2414,Z6796,Z2414,Z2414⟩,⟨Z3376,Z7408,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3670,Z7756,(R Z189 u100 100)⟩,⟨(R u116 Z1033 116),(R (R Z4780 u8 8) u120 120),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1760 u100 100),(R (R Z6199 u10 10) u74 74),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u119 (R u116 Z2627 116) 119),Z6973,(R u119 (R u116 Z2627 116) 119),(R u119 (R u116 Z2627 116) 119)⟩⟩,⟨⟨Z560,Z3863,Z560,Z560⟩,⟨Z1216,(R Z4892 u8 8),Z1216,Z1216⟩,⟨Z2052,Z6384,Z2052,Z2052⟩,⟨(R u121 Z2934 121),(R Z7115 u71 71),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z735,(R Z4180 u124 124),Z735,Z735⟩,⟨Z1394,(R Z5504 u120 120),Z1394,Z1394⟩,⟨(R u101 Z2311 101),Z6719,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u128 Z3195 128),(R (R Z7260 u10 10) u74 74),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z884,Z4508,Z884,Z884⟩,⟨Z1546,Z6046,Z1546,Z1546⟩,⟨(R (R Z2458 u44 44) u64 64),Z6839,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3441,Z7455,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3465,Z7465,(R u1 Z6 1)⟩,⟨Z898,Z4528,Z898,Z898⟩,⟨Z1552,Z6058,Z1552,Z1552⟩,⟨(R u128 Z2464 128),Z6848,(R u128 Z2464 128),(R u128 Z2464 128)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3694,Z7782,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1070 85),(R Z4785 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1786,(R (R Z6204 u10 10) u74 74),Z1786,Z1786⟩,⟨(R (R (R u116 (R Z2694 u100 100) 116) u120 120) u124 124),Z6982,(R (R (R u116 (R Z2694 u100 100) 116) u120 120) u124 124),(R (R (R u116 (R Z2694 u100 100) 116) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3874,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R Z1226 u8 8),(R (R Z4901 u8 8) u124 124),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R Z2062 u100 100) u120 120),Z6456,(R (R Z2062 u100 100) u120 120),(R (R Z2062 u100 100) u120 120)⟩,⟨(R u121 Z2942 121),(R Z7129 u71 71),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z747,Z4212,Z747,Z747⟩,⟨(R u27 Z1400 27),Z5657,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2322 101),Z6725,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u128 Z3200 128),(R (R Z7278 u10 10) u74 74),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3539,Z7523,(R u65 Z33 65)⟩,⟨Z929,Z4596,Z929,Z929⟩,⟨(R u91 Z1592 91),Z6084,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u128 (R u108 Z2480 108) 128),(R Z6893 u71 71),(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩⟩,⟨⟨(R Z297 u69 69),Z3747,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1114,(R (R Z4809 u8 8) u120 120),Z1114,Z1114⟩,⟨(R (R Z1844 u44 44) u52 52),Z6262,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2764,Z7024,Z2764,Z2764⟩⟩,⟨⟨Z642,(R Z3996 u8 8),Z642,Z642⟩,⟨(R Z1253 u120 120),(R Z5174 u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R (R Z2140 u10 10) u44 44),Z6499,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2978 121),(R (R Z7178 u10 10) u74 74),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z780,(R Z4300 u120 120),Z780,Z780⟩,⟨(R u85 Z1481 85),(R (R Z5886 u10 10) u74 74),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2361,(R (R Z6750 u10 10) u74 74),Z2361,Z2361⟩,⟨(R u128 Z3293 128),Z7338,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z7644,Z88⟩,⟨(R u91 Z980 91),(R (R Z4712 u120 120) u124 124),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u128 Z1641 128),(R Z6146 u71 71),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R Z2562 u52 52),Z6918,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨Z398,Z3789,Z398,Z398⟩,⟨Z1136,(R (R Z4845 u8 8) u120 120),Z1136,Z1136⟩,⟨(R u101 Z1935 101),Z6317,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R (R Z2803 u117 117) u120 120),(R Z7058 u71 71),(R (R Z2803 u117 117) u120 120),(R (R Z2803 u117 117) u120 120)⟩⟩,⟨⟨Z685,Z4052,Z685,Z685⟩,⟨(R Z1354 u74 74),Z5341,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2198 108),Z6560,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3105,(R (R Z7204 u10 10) u74 74),Z3105,Z3105⟩⟩,⟨⟨Z809,Z4368,Z809,Z809⟩,⟨Z1511,Z5975,Z1511,Z1511⟩,⟨Z2383,Z6776,Z2383,Z2383⟩,⟨Z3339,Z7374,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3639,Z7694,(R Z163 u8 8)⟩,⟨(R u116 Z1019 116),(R (R Z4765 u8 8) u124 124),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6186 u10 10) u74 74),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2586,Z6941,Z2586,Z2586⟩⟩,⟨⟨(R u27 Z522 27),Z3831,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u119 Z1183 119),(R (R Z4873 u8 8) u124 124),(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R u101 Z1986 101),Z6368,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2915 57),(R Z7085 u71 71),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z719 u74 74),Z4132,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1382 91),Z5462,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u124 124),Z6656,(R (R u108 (R Z2275 u100 100) 108) u124 124),(R (R u108 (R Z2275 u100 100) 108) u124 124)⟩,⟨Z3178,(R (R Z7240 u10 10) u74 74),Z3178,Z3178⟩⟩,⟨⟨Z828,Z4448,Z828,Z828⟩,⟨Z1534,Z6012,Z1534,Z1534⟩,⟨Z2430,Z6803,Z2430,Z2430⟩,⟨Z3385,Z7429,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3475,Z7501,(R u1 Z15 1)⟩,⟨Z907,Z4548,Z907,Z907⟩,⟨(R u27 Z1560 27),Z6064,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2468 108),Z6857,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3712,Z7805,(R (R Z269 u8 8) u38 38)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R Z4789 u8 8) u100 100),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨Z1791,(R (R Z6212 u10 10) u74 74),Z1791,Z1791⟩,⟨(R (R (R u116 (R Z2698 u100 100) 116) u120 120) u124 124),Z6992,(R (R (R u116 (R Z2698 u100 100) 116) u120 120) u124 124),(R (R (R u116 (R Z2698 u100 100) 116) u120 120) u124 124)⟩⟩,⟨⟨(R u108 Z600 108),Z3880,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1230,(R Z5069 u120 120),Z1230,Z1230⟩,⟨(R u57 Z2070 57),Z6464,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2946,(R Z7137 u71 71),Z2946,Z2946⟩⟩,⟨⟨Z757,Z4232,Z757,Z757⟩,⟨(R u27 Z1404 27),(R Z5754 u100 100),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2333,(R Z6733 u71 71),Z2333,Z2333⟩,⟨(R (R Z3233 u55 55) u64 64),Z7297,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,Z7531,(R u1 Z38 1)⟩,⟨Z933,Z4616,Z933,Z933⟩,⟨Z1606,(R (R (R Z6102 u10 10) u71 71) u74 74),Z1606,Z1606⟩,⟨(R u57 Z2493 57),(R (R Z6901 u10 10) u74 74),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R Z322 u8 8),Z3754,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1124 85),(R Z4815 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1885 37),Z6301,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2774 u38 38),(R (R (R Z7039 u10 10) u71 71) u74 74),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4012 u8 8) u100 100),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5204 u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2145 108),Z6533,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2982 121),(R (R Z7183 u10 10) u74 74),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z787,Z4316,Z787,Z787⟩,⟨(R u85 Z1493 85),Z5956,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2368,(R (R Z6755 u10 10) u74 74),Z2368,Z2368⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),Z7347,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3602,Z7652,(R u1 Z100 1)⟩,⟨Z992,(R Z4734 u8 8),Z992,Z992⟩,⟨Z1646,(R Z6158 u71 71),Z1646,Z1646⟩,⟨(R u116 Z2570 116),Z6923,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R Z402 u71 71),Z3803,(R Z402 u71 71),(R Z402 u71 71)⟩,⟨Z1140,(R Z4853 u8 8),Z1140,Z1140⟩,⟨(R u101 Z1939 101),Z6328,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u119 Z2851 119),(R Z7065 u71 71),(R u119 Z2851 119),(R u119 Z2851 119)⟩⟩,⟨⟨(R Z694 u10 10),Z4072,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1358 u74 74),(R Z5359 u120 120),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2205 108),Z6578,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z3118 57),(R (R Z7209 u10 10) u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z815,Z4388,Z815,Z815⟩,⟨Z1516,Z5992,Z1516,Z1516⟩,⟨Z2392,Z6783,Z2392,Z2392⟩,⟨Z3353,Z7399,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z173,Z3645,Z7735,Z173⟩,⟨Z1026,(R Z4769 u8 8),Z1026,Z1026⟩,⟨Z1726,(R (R Z6190 u10 10) u74 74),Z1726,Z1726⟩,⟨(R (R Z2615 u52 52) u55 55),Z6949,(R (R Z2615 u52 52) u55 55),(R (R Z2615 u52 52) u55 55)⟩⟩,⟨⟨(R u91 Z546 91),Z3840,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1202,(R Z4882 u8 8),Z1202,Z1202⟩,⟨(R u119 (R u101 Z1998 101) 119),Z6372,(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,⟨(R u57 Z2926 57),(R Z7090 u71 71),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z724,Z4148,Z724,Z724⟩,⟨(R u91 Z1387 91),Z5479,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2285 37),Z6678,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3182 u64 64),(R (R Z7248 u10 10) u74 74),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u1 Z840 1),Z4464,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1538,(R (R Z6034 u10 10) u74 74),Z1538,Z1538⟩,⟨Z2434,Z6823,Z2434,Z2434⟩,⟨Z3403,Z7438,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z7506,(R u65 Z21 65)⟩,⟨Z918,(R Z4564 u100 100),Z918,Z918⟩,⟨(R u27 Z1571 27),Z6068,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2472 108),Z6871,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z285,Z3719,Z285,Z285⟩,⟨Z1106,(R Z4800 u8 8),Z1106,Z1106⟩,⟨(R Z1815 u100 100),(R (R Z6222 u10 10) u74 74),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2722 u21 21) u55 55),Z6998,(R (R Z2722 u21 21) u55 55),(R (R Z2722 u21 21) u55 55)⟩⟩,⟨⟨(R u108 Z611 108),Z3885,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1238,Z5095,Z1238,Z1238⟩,⟨(R u121 Z2100 121),Z6472,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2950 57),(R Z7146 u71 71),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z771 u71 71),Z4256,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u91 Z1425 91),(R (R Z5771 u100 100) u124 124),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2345,(R Z6738 u71 71),Z2345,Z2345⟩,⟨(R u128 Z3240 128),Z7310,(R u128 Z3240 128),(R u128 Z3240 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3569,Z7540,(R u1 Z45 1)⟩,⟨(R u27 Z941 27),Z4652,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1628 u64 64),(R Z6122 u71 71),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u121 Z2529 121),(R (R Z6906 u10 10) u74 74),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z390,Z3762,Z390,Z390⟩,⟨(R u85 Z1128 85),(R Z4833 u8 8),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1891 101),Z6307,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2779 u38 38),(R (R (R Z7044 u10 10) u71 71) u74 74),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4028 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5218 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2157 108),Z6538,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7191 u10 10) u74 74),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z796,(R Z4332 u100 100),Z796,Z796⟩,⟨Z1502,(R (R Z5963 u10 10) u74 74),Z1502,Z1502⟩,⟨Z2375,(R (R Z6761 u10 10) u74 74),Z2375,Z2375⟩,⟨(R u128 (R (R Z3315 u120 120) u124 124) 128),Z7357,(R u128 (R (R Z3315 u120 120) u124 124) 128),(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,Z7661,(R u65 Z117 65)⟩,⟨Z1003,(R Z4755 u8 8),Z1003,Z1003⟩,⟨(R u128 Z1650 128),(R (R Z6173 u10 10) u74 74),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2577,Z6929,Z2577,Z2577⟩⟩,⟨⟨Z406,Z3813,Z406,Z406⟩,⟨Z1154,(R (R Z4861 u8 8) u100 100),Z1154,Z1154⟩,⟨Z1958,Z6339,Z1958,Z1958⟩,⟨(R (R u119 (R Z2855 u117 117) 119) u120 120),(R Z7072 u71 71),(R (R u119 (R Z2855 u117 117) 119) u120 120),(R (R u119 (R Z2855 u117 117) 119) u120 120)⟩⟩,⟨⟨Z705,Z4096,Z705,Z705⟩,⟨(R u27 Z1368 27),Z5432,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2253 108),Z6584,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3138 121),(R (R Z7228 u10 10) u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z820,(R Z4408 u120 120),Z820,Z820⟩,⟨Z1524,Z5996,Z1524,Z1524⟩,⟨Z2404,Z6788,Z2404,Z2404⟩,⟨Z3372,Z7403,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z181,Z3658,Z7743,Z181⟩,⟨(R u116 Z1030 116),(R Z4776 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1737 u38 38),(R (R Z6196 u10 10) u74 74),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u119 (R u116 Z2621 116) 119),Z6954,(R u119 (R u116 Z2621 116) 119),(R u119 (R u116 Z2621 116) 119)⟩⟩,⟨⟨(R u91 Z555 91),Z3860,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1210,(R Z4888 u8 8),Z1210,Z1210⟩,⟨(R (R Z2034 u8 8) u38 38),Z6380,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2931 121),(R Z7110 u71 71),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z729,Z4164,Z729,Z729⟩,⟨(R u91 Z1391 91),Z5492,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2304 101),Z6715,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u128 Z3187 128),(R (R Z7254 u10 10) u74 74),(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4492,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1542,Z6041,Z1542,Z1542⟩,⟨Z2444,Z6830,Z2444,Z2444⟩,⟨Z3436,Z7448,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3512,Z7513,(R u65 Z26 65)⟩,⟨Z923,(R (R Z4576 u100 100) u120 120),Z923,Z923⟩,⟨(R u91 Z1585 91),Z6072,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2476,(R Z6887 u71 71),Z2476,Z2476⟩⟩,⟨⟨Z293,Z3742,Z293,Z293⟩,⟨Z1110,(R Z4804 u8 8),Z1110,Z1110⟩,⟨Z1825,Z6252,Z1825,Z1825⟩,⟨Z2757,Z7006,Z2757,Z2757⟩⟩,⟨⟨Z621,(R Z3980 u8 8),Z621,Z621⟩,⟨(R Z1249 u120 120),(R Z5148 u100 100),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2117,Z6494,Z2117,Z2117⟩,⟨(R u57 Z2954 57),(R (R Z7173 u10 10) u74 74),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z775 u71 71),Z4272,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R Z1469 u21 21),(R (R Z5784 u100 100) u120 120),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2353 u38 38),(R Z6743 u71 71),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u128 Z3247 128),Z7315,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,Z7554,(R u65 Z67 65)⟩,⟨(R u91 Z967 91),(R Z4680 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1632 u64 64),(R Z6132 u71 71),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2551,(R (R Z6911 u10 10) u74 74),Z2551,Z2551⟩⟩,⟨⟨Z394,Z3783,Z394,Z394⟩,⟨Z1132,(R Z4840 u8 8),Z1132,Z1132⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),Z6311,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,⟨Z2799,(R (R (R Z7050 u10 10) u71 71) u74 74),Z2799,Z2799⟩⟩,⟨⟨Z675,(R (R Z4036 u8 8) u120 120),Z675,Z675⟩,⟨Z1329,(R Z5282 u124 124),Z1329,Z1329⟩,⟨Z2181,Z6548,Z2181,Z2181⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7196 u10 10) u74 74),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4348,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1506,Z5970,Z1506,Z1506⟩,⟨Z2379,Z6770,Z2379,Z2379⟩,⟨Z3321,Z7365,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3632,Z7675,(R Z139 u71 71)⟩,⟨(R Z1014 u52 52),(R Z4759 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1659,(R (R Z6177 u10 10) u74 74),Z1659,Z1659⟩,⟨(R u116 Z2581 116),Z6936,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R Z455 u74 74),Z3823,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u85 Z1175 85),(R (R Z4866 u8 8) u100 100),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1969 37),Z6358,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R (R Z2880 u52 52) u55 55) u64 64),(R Z7077 u71 71),(R (R (R Z2880 u52 52) u55 55) u64 64),(R (R (R Z2880 u52 52) u55 55) u64 64)⟩⟩,⟨⟨Z712,Z4116,Z712,Z712⟩,⟨(R u27 Z1377 27),(R Z5450 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z6606,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R Z3155 u117 117),(R (R Z7233 u10 10) u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z824,Z4428,Z824,Z824⟩,⟨Z1529,Z6006,Z1529,Z1529⟩,⟨Z2418,Z6797,Z2418,Z2418⟩,⟨Z3378,Z7424,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3689,Z7760,(R Z190 u100 100)⟩,⟨(R u116 Z1034 116),(R (R Z4781 u8 8) u124 124),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1761 u100 100),(R (R Z6200 u10 10) u74 74),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2630 116),Z6974,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z565,Z3864,Z565,Z565⟩,⟨Z1219,(R (R Z4894 u8 8) u120 120),Z1219,Z1219⟩,⟨(R (R Z2058 u100 100) u120 120),Z6389,(R (R Z2058 u100 100) u120 120),(R (R Z2058 u100 100) u120 120)⟩,⟨(R u121 Z2936 121),(R Z7118 u71 71),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z738,Z4184,Z738,Z738⟩,⟨(R u27 Z1395 27),(R Z5505 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2313 101),Z6720,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u128 Z3196 128),(R (R Z7262 u10 10) u74 74),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z887,Z4512,Z887,Z887⟩,⟨Z1547,Z6048,Z1547,Z1547⟩,⟨(R (R Z2460 u44 44) u64 64),Z6840,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3443,Z7456,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3469,Z7474,(R u1 Z9 1)⟩,⟨Z901,Z4532,Z901,Z901⟩,⟨(R u27 Z1554 27),Z6061,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2465,Z6850,Z2465,Z2465⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3696,Z7784,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1073 85),(R Z4786 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1787,(R (R Z6209 u10 10) u74 74),Z1787,Z1787⟩,⟨(R (R (R u116 Z2695 116) u120 120) u124 124),Z6983,(R (R (R u116 Z2695 116) u120 120) u124 124),(R (R (R u116 Z2695 116) u120 120) u124 124)⟩⟩,⟨⟨(R Z590 u44 44),Z3875,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1227 u8 8),(R Z4962 u120 120),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2063 u100 100) u120 120),Z6457,(R (R Z2063 u100 100) u120 120),(R (R Z2063 u100 100) u120 120)⟩,⟨(R u121 Z2943 121),(R Z7131 u71 71),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z751,(R Z4216 u100 100),Z751,Z751⟩,⟨(R u27 Z1401 27),(R Z5677 u124 124),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2325,Z6726,Z2325,Z2325⟩,⟨Z3204,(R (R Z7280 u10 10) u74 74),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3543,Z7525,(R (R u65 Z34 65) u69 69)⟩,⟨Z930,Z4600,Z930,Z930⟩,⟨(R u91 Z1596 91),Z6090,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u128 Z2481 128),(R Z6895 u71 71),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R Z298 u69 69),Z3749,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1115,(R (R Z4810 u8 8) u124 124),Z1115,Z1115⟩,⟨(R u37 Z1879 37),Z6293,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2766,Z7028,Z2766,Z2766⟩⟩,⟨⟨Z643,(R Z4000 u8 8),Z643,Z643⟩,⟨Z1254,(R Z5179 u120 120),Z1254,Z1254⟩,⟨(R (R Z2141 u10 10) u44 44),Z6500,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2979 121),(R (R Z7179 u10 10) u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z781,(R Z4304 u124 124),Z781,Z781⟩,⟨(R u85 Z1482 85),Z5953,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2362,(R (R Z6752 u10 10) u74 74),Z2362,Z2362⟩,⟨(R u128 Z3294 128),Z7340,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3593,Z7646,(R u1 Z89 1)⟩,⟨(R u91 Z982 91),(R Z4716 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u128 Z1642 128),(R Z6148 u71 71),(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R Z2563 u52 52),Z6920,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z399,Z3791,Z399,Z399⟩,⟨Z1137,(R (R Z4846 u8 8) u124 124),Z1137,Z1137⟩,⟨(R u101 Z1936 101),Z6318,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2804 u117 117),(R Z7059 u71 71),(R Z2804 u117 117),(R Z2804 u117 117)⟩⟩,⟨⟨Z686,Z4056,Z686,Z686⟩,⟨Z1355,(R Z5348 u120 120),Z1355,Z1355⟩,⟨(R u108 Z2200 108),Z6570,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z3106 57),(R (R Z7205 u10 10) u74 74),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z811,Z4372,Z811,Z811⟩,⟨Z1512,Z5976,Z1512,Z1512⟩,⟨Z2386,Z6779,Z2386,Z2386⟩,⟨Z3341,Z7383,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3641,Z7699,(R Z164 u8 8)⟩,⟨Z1021,(R Z4766 u8 8),Z1021,Z1021⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6187 u10 10) u74 74),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2587,Z6943,Z2587,Z2587⟩⟩,⟨⟨(R u27 Z531 27),Z3832,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u119 (R u85 Z1187 85) 119),(R Z4874 u8 8),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u119 (R u101 Z1987 101) 119),Z6369,(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,⟨(R u57 Z2923 57),(R Z7086 u71 71),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z720 u74 74),Z4136,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1383 91),(R (R Z5469 u100 100) u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2276,Z6662,Z2276,Z2276⟩,⟨(R Z3179 u64 64),(R (R Z7242 u10 10) u74 74),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z829,Z4452,Z829,Z829⟩,⟨Z1535,Z6018,Z1535,Z1535⟩,⟨Z2431,Z6819,Z2431,Z2431⟩,⟨Z3386,Z7431,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3488,Z7502,(R u1 Z16 1)⟩,⟨Z908,Z4552,Z908,Z908⟩,⟨(R u27 Z1565 27),Z6065,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u128 Z2469 128),Z6858,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3713,Z7834,(R (R Z270 u8 8) u38 38)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R Z4794 u8 8),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R Z1812 u100 100),(R (R Z6214 u10 10) u74 74),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R (R u116 (R Z2699 u100 100) 116) u120 120) u124 124),Z6993,(R (R (R u116 (R Z2699 u100 100) 116) u120 120) u124 124),(R (R (R u116 (R Z2699 u100 100) 116) u120 120) u124 124)⟩⟩,⟨⟨Z608,Z3881,Z608,Z608⟩,⟨Z1232,Z5077,Z1232,Z1232⟩,⟨(R u57 Z2074 57),Z6469,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2947 57),(R Z7139 u71 71),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z760,(R Z4240 u120 120),Z760,Z760⟩,⟨(R u91 Z1421 91),(R (R Z5757 u100 100) u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2336,(R Z6734 u71 71),Z2336,Z2336⟩,⟨(R (R Z3236 u55 55) u64 64),Z7299,(R (R Z3236 u55 55) u64 64),(R (R Z3236 u55 55) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3550,Z7533,(R u1 Z39 1)⟩,⟨Z934,Z4620,Z934,Z934⟩,⟨Z1617,(R (R (R Z6104 u10 10) u71 71) u74 74),Z1617,Z1617⟩,⟨(R u57 Z2499 57),(R (R Z6902 u10 10) u74 74),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R Z323 u8 8),Z3756,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1125 85),(R (R Z4822 u8 8) u120 120),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6303,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2776 u38 38),(R (R (R Z7041 u10 10) u71 71) u74 74),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4016 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5212 u100 100),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2148,Z6534,Z2148,Z2148⟩,⟨Z2999,(R (R Z7185 u10 10) u74 74),Z2999,Z2999⟩⟩,⟨⟨Z789,Z4320,Z789,Z789⟩,⟨Z1496,(R Z5958 u71 71),Z1496,Z1496⟩,⟨Z2371,(R (R Z6756 u10 10) u74 74),Z2371,Z2371⟩,⟨(R u128 (R (R Z3312 u120 120) u124 124) 128),Z7353,(R u128 (R (R Z3312 u120 120) u124 124) 128),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3603,Z7654,(R u1 Z101 1)⟩,⟨Z995,(R (R Z4747 u8 8) u120 120),Z995,Z995⟩,⟨(R u128 Z1647 128),(R Z6160 u71 71),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u116 Z2571 116),Z6924,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R Z403 u71 71),Z3805,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨Z1141,(R (R Z4855 u8 8) u120 120),Z1141,Z1141⟩,⟨(R u101 Z1940 101),Z6332,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u119 Z2852 119),(R Z7068 u71 71),(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨Z699,Z4080,Z699,Z699⟩,⟨(R u27 Z1363 27),(R Z5369 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2211,Z6579,Z2211,Z2211⟩,⟨(R u57 Z3123 57),(R (R Z7210 u10 10) u74 74),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z817,Z4392,Z817,Z817⟩,⟨Z1517,Z5993,Z1517,Z1517⟩,⟨Z2395,Z6784,Z2395,Z2395⟩,⟨Z3355,Z7400,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z175,Z3651,Z7736,Z175⟩,⟨Z1027,(R Z4770 u8 8),Z1027,Z1027⟩,⟨(R Z1733 u38 38),(R (R Z6191 u10 10) u74 74),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2616 u52 52) u55 55),Z6950,(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩⟩,⟨⟨(R u91 Z548 91),Z3854,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1205,(R (R Z4885 u8 8) u120 120),Z1205,Z1205⟩,⟨Z2011,Z6377,Z2011,Z2011⟩,⟨(R u57 Z2927 57),(R Z7092 u71 71),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z725,(R Z4152 u100 100),Z725,Z725⟩,⟨(R u91 Z1388 91),(R Z5484 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2287 37),Z6680,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3183,(R (R Z7249 u10 10) u74 74),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z859 65),Z4472,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1539,(R (R Z6036 u10 10) u74 74),Z1539,Z1539⟩,⟨Z2435,Z6824,Z2435,Z2435⟩,⟨Z3432,Z7444,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3508,Z7507,(R u65 Z22 65)⟩,⟨Z920,(R Z4568 u100 100),Z920,Z920⟩,⟨(R u27 Z1572 27),Z6069,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u128 (R u108 Z2473 108) 128),Z6875,(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩⟩,⟨⟨Z287,Z3721,Z287,Z287⟩,⟨Z1107,(R Z4801 u8 8),Z1107,Z1107⟩,⟨Z1817,(R (R Z6223 u10 10) u74 74),Z1817,Z1817⟩,⟨Z2753,Z7001,Z2753,Z2753⟩⟩,⟨⟨(R Z612 u74 74),Z3886,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1239,(R Z5098 u120 120),Z1239,Z1239⟩,⟨(R u121 Z2102 121),Z6476,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2951 57),(R Z7158 u71 71),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z772 u71 71),Z4260,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u91 Z1426 91),(R Z5772 u100 100),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2348,(R Z6739 u71 71),Z2348,Z2348⟩,⟨(R u128 Z3241 128),Z7311,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3570,Z7541,(R u65 Z62 65)⟩,⟨(R u27 Z945 27),(R Z4660 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1629 u64 64),(R Z6124 u71 71),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R Z2537 u117 117),(R (R Z6907 u10 10) u74 74),(R Z2537 u117 117),(R Z2537 u117 117)⟩⟩,⟨⟨Z391,Z3763,Z391,Z391⟩,⟨(R u85 Z1129 85),(R (R Z4834 u8 8) u120 120),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1894 101),Z6308,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2796,(R (R (R Z7045 u10 10) u71 71) u74 74),Z2796,Z2796⟩⟩,⟨⟨Z671,(R Z4032 u8 8),Z671,Z671⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5221,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2160,Z6545,Z2160,Z2160⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7192 u10 10) u74 74),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4336,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1503,(R (R Z5964 u10 10) u74 74),Z1503,Z1503⟩,⟨Z2376,Z6767,Z2376,Z2376⟩,⟨(R u128 (R (R Z3316 u120 120) u124 124) 128),Z7359,(R u128 (R (R Z3316 u120 120) u124 124) 128),(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,Z7662,(R u65 Z118 65)⟩,⟨Z1006,(R Z4756 u8 8),Z1006,Z1006⟩,⟨(R u128 Z1651 128),(R (R Z6174 u10 10) u74 74),(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u116 Z2578 116),Z6932,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R Z429 u10 10),Z3814,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1156,(R (R Z4862 u8 8) u100 100),Z1156,Z1156⟩,⟨(R u37 Z1959 37),Z6340,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R u119 (R Z2856 u117 117) 119) u120 120),(R Z7073 u71 71),(R (R u119 (R Z2856 u117 117) 119) u120 120),(R (R u119 (R Z2856 u117 117) 119) u120 120)⟩⟩,⟨⟨Z706,Z4100,Z706,Z706⟩,⟨(R u27 Z1371 27),(R Z5439 u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2256 108),Z6589,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3143 121),(R (R Z7229 u10 10) u74 74),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z821,(R Z4412 u124 124),Z821,Z821⟩,⟨Z1526,Z5998,Z1526,Z1526⟩,⟨Z2406,Z6790,Z2406,Z2406⟩,⟨Z3373,Z7405,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z184,Z3661,Z7745,Z184⟩,⟨(R u116 Z1031 116),(R Z4777 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1755,(R (R Z6197 u10 10) u74 74),Z1755,Z1755⟩,⟨(R u116 Z2623 116),Z6956,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u91 Z557 91),Z3861,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1212,(R (R Z4890 u8 8) u120 120),Z1212,Z1212⟩,⟨(R (R Z2035 u8 8) u38 38),Z6382,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2932 121),(R Z7112 u71 71),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z732,Z4168,Z732,Z732⟩,⟨(R u91 Z1392 91),(R Z5495 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2307 101),Z6716,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u128 Z3188 128),(R (R Z7257 u10 10) u74 74),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4500 u120 120),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1544,Z6042,Z1544,Z1544⟩,⟨Z2450,Z6833,Z2450,Z2450⟩,⟨Z3437,Z7450,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3514,Z7516,(R u65 Z27 65)⟩,⟨Z924,(R (R Z4580 u100 100) u124 124),Z924,Z924⟩,⟨(R u91 Z1586 91),Z6078,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u128 Z2477 128),(R Z6889 u71 71),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R Z294 u69 69),Z3743,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1111,(R Z4806 u8 8),Z1111,Z1111⟩,⟨Z1831,Z6254,Z1831,Z1831⟩,⟨Z2758,Z7010,Z2758,Z2758⟩⟩,⟨⟨Z631,(R Z3984 u8 8),Z631,Z631⟩,⟨(R Z1250 u120 120),(R Z5150 u100 100),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2122,Z6496,Z2122,Z2122⟩,⟨(R u57 Z2955 57),(R (R Z7174 u10 10) u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z776 u71 71),(R Z4276 u100 100),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1470,(R Z5803 u120 120),Z1470,Z1470⟩,⟨(R Z2354 u38 38),(R Z6745 u71 71),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u119 Z3251 119),Z7333,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3577,Z7558,(R u65 Z68 65)⟩,⟨(R u91 Z970 91),(R Z4684 u124 124),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1634,(R Z6134 u71 71),Z1634,Z1634⟩,⟨Z2558,(R (R Z6912 u10 10) u74 74),Z2558,Z2558⟩⟩,⟨⟨Z395,Z3784,Z395,Z395⟩,⟨Z1133,(R Z4842 u8 8),Z1133,Z1133⟩,⟨(R u101 Z1932 101),Z6312,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R (R Z2800 u117 117) u120 120),(R Z7054 u71 71),(R (R Z2800 u117 117) u120 120),(R (R Z2800 u117 117) u120 120)⟩⟩,⟨⟨Z679,(R (R Z4040 u8 8) u124 124),Z679,Z679⟩,⟨(R Z1330 u10 10),(R Z5294 u120 120),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2193 u44 44),Z6550,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R Z7197 u10 10) u74 74),(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z805,(R Z4356 u120 120),Z805,Z805⟩,⟨Z1507,Z5972,Z1507,Z1507⟩,⟨Z2380,Z6771,Z2380,Z2380⟩,⟨Z3322,Z7367,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z7679,Z141⟩,⟨(R Z1015 u52 52),(R Z4761 u8 8),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6178 u10 10) u74 74),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2582 116),Z6937,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z512,Z3828,Z512,Z512⟩,⟨(R u85 Z1176 85),(R Z4869 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1971 37),Z6362,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R (R Z2881 u52 52) u55 55) u64 64),(R Z7079 u71 71),(R (R (R Z2881 u52 52) u55 55) u64 64),(R (R (R Z2881 u52 52) u55 55) u64 64)⟩⟩,⟨⟨Z713,Z4120,Z713,Z713⟩,⟨(R u91 Z1378 91),Z5452,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R u108 Z2272 108) u124 124),Z6608,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,⟨Z3158,(R (R Z7235 u10 10) u74 74),Z3158,Z3158⟩⟩,⟨⟨Z825,(R Z4432 u100 100),Z825,Z825⟩,⟨Z1530,Z6007,Z1530,Z1530⟩,⟨Z2420,Z6798,Z2420,Z2420⟩,⟨Z3380,Z7425,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3690,Z7770,(R Z191 u100 100)⟩,⟨(R u116 Z1035 116),(R Z4782 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1762 u100 100),(R (R Z6201 u10 10) u74 74),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u119 Z2632 119),Z6976,(R u119 Z2632 119),(R u119 Z2632 119)⟩⟩,⟨⟨Z570,Z3866,Z570,Z570⟩,⟨(R Z1222 u8 8),(R (R (R Z4898 u8 8) u120 120) u124 124),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2059 u100 100),Z6390,(R Z2059 u100 100),(R Z2059 u100 100)⟩,⟨(R u121 Z2939 121),(R Z7119 u71 71),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z739,Z4188,Z739,Z739⟩,⟨(R u27 Z1397 27),Z5602,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2316 101),Z6721,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u128 Z3197 128),(R (R Z7266 u10 10) u74 74),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z890,(R Z4516 u100 100),Z890,Z890⟩,⟨Z1548,Z6053,Z1548,Z1548⟩,⟨(R (R Z2461 u44 44) u64 64),Z6842,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3446,Z7458,Z3446,Z3446⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43241 ok43241)
