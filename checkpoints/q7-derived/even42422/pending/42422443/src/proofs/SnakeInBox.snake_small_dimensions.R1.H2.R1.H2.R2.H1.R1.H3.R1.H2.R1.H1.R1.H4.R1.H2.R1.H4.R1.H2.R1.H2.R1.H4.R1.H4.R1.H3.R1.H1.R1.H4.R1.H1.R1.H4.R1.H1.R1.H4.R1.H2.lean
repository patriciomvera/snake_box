import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s43725 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 70926621089889) (lf 999883785980166170) (lf 155655)) (node (lf 90068884532267569981440010) (lf 1080971124227833896) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901350691461298487368) (lf 8412526037910170271784) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 128108608659657) (lf 1062947928685772826) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1204243) (lf 3277083) (lf 8117504229121800667168) (lf 1204243)) (node (lf 2023615) (lf 1116999922857476160) (lf 2023615) (lf 2023615)) (node (lf 16711852233) (lf 8412724198492798189612) (lf 16711852233) (lf 16711852233)) (node (lf 62129856929839) (lf 1112518863621029958) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 85232590957988797898440714) (lf 3490135) (lf 8117504248913009967172) (lf 85232590957988797898440714)) (node (lf 8523341883) (lf 8412426949922274918424) (lf 8523341883) (lf 8523341883)) (node (lf 105785658228184424664121374) (lf 9150611983537613340730) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1007715) (lf 8560009904213916385294) (lf 1007715) (lf 1007715))) (node (node (lf 4362346527) (lf 3539327) (lf 9445804943405474496604) (lf 4362346527)) (node (lf 7047094345) (lf 8855247889082935050268) (lf 7047094345) (lf 7047094345)) (node (lf 59930430971973) (lf 9298276029010826690656) (lf 59930430971973) (lf 59930430971973)) (node (lf 16980599019) (lf 8191075026037589147668) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1220741) (lf 141304224751809) (lf 8560181047596826542106) (lf 1220741)) (node (lf 16040452239) (lf 1144021519279570988) (lf 16040452239) (lf 16040452239)) (node (lf 51132995624981) (lf 8855337967672552390696) (lf 51132995624981) (lf 51132995624981)) (node (lf 132506789159081) (lf 990890335050367008) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 46731190542357) (lf 3326251) (lf 8781695102167609573408) (lf 46731190542357)) (node (lf 12416622745) (lf 963886881576763476) (lf 12416622745) (lf 12416622745)) (node (lf 8255152219) (lf 8855301942174068244526) (lf 8255152219) (lf 8255152219)) (node (lf 131407411994799) (lf 999920075568562268) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 6241361947) (lf 3514795) (lf 8781695121958818873412) (lf 6241361947)) (node (lf 70922862534689) (lf 7084324427007554584600) (lf 70922862534689) (lf 70922862534689)) (node (lf 1843297) (lf 9298167925027583557696) (lf 1843297) (lf 1843297)) (node (lf 1728691) (lf 8191237152325639897102) (lf 1728691) (lf 1728691))) (node (node (lf 123705863938201) (lf 1026927927625547800) (lf 123705863938201) (lf 123705863938201)) (node (lf 745551) (lf 7084306415907579953182) (lf 745551) (lf 745551)) (node (lf 1062977070778040516) (lf 9372081028500401651824) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 141304224768237) (lf 8117450179329202356244) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 2751668231) (lf 3293443) (lf 8781650062872800903194) (lf 2751668231)) (node (lf 131954281660588) (lf 900827139937992756) (lf 131954281660588) (lf 131954281660588)) (node (lf 16443416725) (lf 9371972902526925963304) (lf 16443416725) (lf 16443416725)) (node (lf 16846266603) (lf 135803645329450) (lf 16846266603) (lf 16846266603))) (node (node (lf 7822122132367603810436) (lf 3440961) (lf 1044943972181000234) (lf 7822122132367603810436)) (node (lf 1126004372998078618) (lf 1080987068958376032) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810525) (lf 8412580087702768582708) (lf 1810525) (lf 1810525)) (node (lf 70926084202577) (lf 1153051255569834092) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 18144022454295) (lf 3342701) (lf 8560289158177139441734) (lf 18144022454295)) (node (lf 1613893) (lf 8855274908481676066840) (lf 1613893) (lf 1613893)) (node (lf 123710025212113) (lf 8855446071655795523656) (lf 123710025212113) (lf 123710025212113)) (node (lf 16980549813) (lf 8781587005880947834894) (lf 16980549813) (lf 16980549813))) (node (node (lf 6778363945) (lf 1026927927893983260) (lf 6778363945) (lf 6778363945)) (node (lf 7315529805) (lf 9297969747952281223198) (lf 7315529805) (lf 7315529805)) (node (lf 131407143297191) (lf 1112503466699915278) (lf 131407143297191) (lf 131407143297191)) (node (lf 115457138711704186634616894) (lf 8707800032884510294036) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 3154370575) (lf 3440913) (lf 1153009474127347744) (lf 3154370575)) (node (lf 134152768102578) (lf 1008913531397734458) (lf 134152768102578) (lf 134152768102578)) (node (lf 122609976631495) (lf 9150395803058917769260) (lf 122609976631495) (lf 122609976631495)) (node (lf 110016824868412175078228012) (lf 990899682174271556) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1677910037) (lf 3162443) (lf 1062971565098647594) (lf 1677910037)) (node (lf 8389140525) (lf 1117019164512288870) (lf 8389140525) (lf 8389140525)) (node (lf 123709890928797) (lf 9298185932829023305780) (lf 123709890928797) (lf 123709890928797)) (node (lf 16175194345) (lf 693632410759413774) (lf 16175194345) (lf 16175194345))) (node (node (lf 105014032031887) (lf 3375481) (lf 9445732879214366670928) (lf 105014032031887)) (node (lf 98531217821735768159698950) (lf 9298167903037351002136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15101206689) (lf 8855464092651374805076) (lf 15101206689) (lf 15101206689)) (node (lf 113643749955258445950943288) (lf 5903651739295679725588) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15503515811) (lf 1080971123556745246) (lf 15503515811) (lf 15503515811)) (node (lf 14966989007) (lf 9298167906335885885470) (lf 14966989007) (lf 14966989007)) (node (lf 57731273269289) (lf 1112518860265586708) (lf 57731273269289) (lf 57731273269289)) (node (lf 70927023841401) (lf 9445795896623801139220) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 548883) (lf 116061638510497148659695712) (lf 1153006175592464410) (lf 548883)) (node (lf 7315234859) (lf 810742495423397932) (lf 7315234859) (lf 7315234859)) (node (lf 1080987069898670280) (lf 9150422822457658785832) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132506789404841) (lf 98417028448288) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1812127763) (lf 3326241) (lf 8781587015776552484896) (lf 1812127763)) (node (lf 9076653869361316282518) (lf 963880284506996808) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101141145) (lf 8486529189186280128556) (lf 15101141145) (lf 15101141145)) (node (lf 61030076833839) (lf 999913478498795600) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 120407194837147) (lf 3244381) (lf 8781587035567761784900) (lf 120407194837147)) (node (lf 12953575611) (lf 7084306412609045069848) (lf 12953575611) (lf 12953575611)) (node (lf 140202833862871) (lf 9298239979323086733370) (lf 140202833862871) (lf 140202833862871)) (node (lf 2007267) (lf 882783596853936142) (lf 2007267) (lf 2007267))) (node (node (lf 4362346521) (lf 878287699444989976) (lf 8781713150650979549278) (lf 4362346521)) (node (lf 14027399367) (lf 8855274910680699322396) (lf 14027399367) (lf 14027399367)) (node (lf 7852630117) (lf 9150621013826612281444) (lf 7852630117) (lf 7852630117)) (node (lf 17114816731) (lf 9445453623052120358932) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 122887) (lf 141303956250817) (lf 8191291202118238208026) (lf 122887)) (node (lf 11745468585) (lf 900827139535339566) (lf 11745468585) (lf 11745468585)) (node (lf 64327135043605) (lf 9298113868637915480104) (lf 64327135043605) (lf 64327135043605)) (node (lf 8855486620552901755048) (lf 1044933530578911264) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10182981046451145187346) (lf 3408183) (lf 9445804910420125663264) (lf 10182981046451145187346)) (node (lf 16711688377) (lf 1080980471888609364) (lf 16711688377) (lf 16711688377)) (node (lf 6107586587) (lf 9298167915131978907694) (lf 6107586587) (lf 6107586587)) (node (lf 9372026984762366017742) (lf 1153042462899437660) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6241361941) (lf 3424615) (lf 9445804930211334963268) (lf 6241361941)) (node (lf 12953526433) (lf 9297933715856727310360) (lf 12953526433) (lf 12953526433)) (node (lf 70925010329681) (lf 9150611986836148224064) (lf 70925010329681) (lf 70925010329681)) (node (lf 8121131109) (lf 9445615749340171108366) (lf 8121131109) (lf 8121131109))) (node (node (lf 1008911880453079196) (lf 1135014318682636312) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 876611) (lf 6862972508620426952734) (lf 876611) (lf 876611)) (node (lf 1892455) (lf 806229005224329230) (lf 1892455) (lf 1892455)) (node (lf 141304224719069) (lf 8781532965983954173972) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4899282969) (lf 3547567) (lf 9445777885523826507802) (lf 4899282969)) (node (lf 434227) (lf 1026927929504596020) (lf 434227) (lf 434227)) (node (lf 9003002017000365523092) (lf 9150666016837537234984) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1941613) (lf 135804584968234) (lf 1941613) (lf 1941613))) (node (node (lf 1677910035) (lf 3178821) (lf 990906273405468714) (lf 1677910035)) (node (lf 4362559517) (lf 1135030264486920288) (lf 4362559517) (lf 4362559517)) (node (lf 68725718556749) (lf 8265042163909842763828) (lf 68725718556749) (lf 68725718556749)) (node (lf 70926084153425) (lf 5903624714399380570126) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 52229017165839) (lf 3285391) (lf 8707908146763358076998) (lf 52229017165839)) (node (lf 11953868503918762827842) (lf 8855301930079440338968) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 17248821471) (lf 8855464086054305038408) (lf 17248821471) (lf 17248821471)) (node (lf 9298276040562678857908) (lf 8707854072781503954958) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1315106069726691362) (lf 1134992876326379548) (lf 1315106069726691362) (lf 1315106069726691362)) (node (lf 1695823) (lf 8855274911780210950174) (lf 1695823) (lf 1695823)) (node (lf 9076870068535266164902) (lf 1071955127135223822) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304358887647) (lf 8560280123490093989908) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 96217938911367) (lf 3227925) (lf 8191237162221244547104) (lf 96217938911367)) (node (lf 466967) (lf 1116999922454822970) (lf 466967) (lf 466967)) (node (lf 14430150857) (lf 7379535393577343860780) (lf 14430150857) (lf 14430150857)) (node (lf 139104127639725) (lf 1044942873676283972) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268893333) (lf 3293515) (lf 1071984262045827114) (lf 10268893333)) (node (lf 8389042205) (lf 1135039060579942512) (lf 8389042205) (lf 8389042205)) (node (lf 1008927827197329564) (lf 9372080995515052818484) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141303419347177) (lf 8117261024846317568014) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7010483411371519295630) (lf 3473785) (lf 8781713142954398154832) (lf 7010483411371519295630)) (node (lf 8486466154191170060422) (lf 9150620972045170425880) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6913040483) (lf 9298167937122211463254) (lf 6913040483) (lf 6913040483)) (node (lf 16712114409) (lf 7674539170375017906196) (lf 16712114409) (lf 16712114409))) (node (node (lf 1384489) (lf 1144021518340046878) (lf 1384489) (lf 1384489)) (node (lf 16040714439) (lf 9372026940224896368670) (lf 16040714439) (lf 16040714439)) (node (lf 66527500738633) (lf 1112477079225761818) (lf 66527500738633) (lf 66527500738633)) (node (lf 70927023808625) (lf 7305631313796454940698) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 1204357) (lf 141304359002337) (lf 8191237158922709663770) (lf 1204357)) (node (lf 61026049810471) (lf 900827139401121836) (lf 61026049810471) (lf 61026049810471)) (node (lf 131956429430984) (lf 8412580081105698816040) (lf 131956429430984) (lf 131956429430984)) (node (lf 136905372803301) (lf 882793495881351200) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14161191059) (lf 3260709) (lf 8707854082677108604960) (lf 14161191059)) (node (lf 8120639541) (lf 1026930679290298440) (lf 8120639541) (lf 8120639541)) (node (lf 1008923978503880856) (lf 9372080991117006307372) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 110621361578709332567638062) (lf 1062963873282097232) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 981886983818403986) (lf 3162463) (lf 8707854102468317904964) (lf 981886983818403986)) (node (lf 12819325103) (lf 8412471985918548705304) (lf 12819325103) (lf 12819325103)) (node (lf 140202699612319) (lf 8265042170506912530496) (lf 140202699612319) (lf 140202699612319)) (node (lf 2023651) (lf 999877188910399502) (lf 2023651) (lf 2023651))) (node (node (lf 87046201075363972919820312) (lf 878297595049787416) (lf 9445804950002544263272) (lf 87046201075363972919820312)) (node (lf 128107132035269) (lf 8412616103305648078876) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474425541) (lf 9372026978707803340900) (lf 128108474425541) (lf 128108474425541)) (node (lf 9372081034554964132026) (lf 990873288056324116) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 10134610055) (lf 9482770506747171569856) (lf 9445669799132769419290) (lf 10134610055)) (node (lf 16174669993) (lf 1026927929101942830) (lf 16174669993) (lf 16174669993)) (node (lf 14295916693) (lf 8855446054063609479208) (lf 14295916693) (lf 14295916693)) (node (lf 7449976939) (lf 1112518861070893088) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525670547) (lf 3522871) (lf 999906875724562474) (lf 117108525670547)) (node (lf 9150449853405299277976) (lf 1008923977362178134) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16846135515) (lf 7084387492795500675124) (lf 16846135515) (lf 16846135515)) (node (lf 9372026984762097385646) (lf 1062977067421630568) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10537361557) (lf 3211625) (lf 8707800060372300988486) (lf 10537361557)) (node (lf 1153027620231119008) (lf 6862999526919656341528) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 53332555735073) (lf 9150620994035402981440) (lf 53332555735073) (lf 53332555735073)) (node (lf 8389566549) (lf 8560181040999756775438) (lf 8389566549) (lf 8389566549))) (node (node (lf 811043) (lf 878297595318222876) (lf 811043) (lf 811043)) (node (lf 1794255) (lf 9297942726354516951070) (lf 1794255) (lf 1794255)) (node (lf 108203214782563847118798886) (lf 1112477078420455438) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 1153060609606975724) (lf 8191246162823429537812) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 352267) (lf 3227913) (lf 882793492458586144) (lf 352267)) (node (lf 1482931) (lf 1135006070465912884) (lf 1482931) (lf 1482931)) (node (lf 12618104422856248672278) (lf 9372080988917983051816) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727060930661) (lf 140749501890602) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10671562903) (lf 3293509) (lf 1071971067906097194) (lf 10671562903)) (node (lf 8389091381) (lf 1035953271707844708) (lf 8389091381) (lf 8389091381)) (node (lf 105181121531399715726983196) (lf 8265105214304626065460) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 13577380161132323209296) (lf 7674512145478718750734) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 105014166282395) (lf 3457393) (lf 8191345275000580702288) (lf 105014166282395)) (node (lf 1026937276696404162) (lf 8486403077401597247512) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 141302345490593) (lf 8855473093253559795784) (lf 141302345490593) (lf 141302345490593)) (node (lf 974935) (lf 8707863079980758712334) (lf 974935) (lf 974935))) (node (node (lf 1368103) (lf 878300893987373086) (lf 1368103) (lf 1368103)) (node (lf 5436465167) (lf 8412580075608140677150) (lf 5436465167) (lf 5436465167)) (node (lf 66527500755045) (lf 98416223141908) (lf 66527500755045) (lf 66527500755045)) (node (lf 140204578824383) (lf 8560289130689348747284) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 113261375774854) (lf 3375385) (lf 9445615759235775758368) (lf 113261375774854)) (node (lf 1515687) (lf 900827140743299136) (lf 1515687) (lf 1515687)) (node (lf 16711950551) (lf 7379562415175108132908) (lf 16711950551) (lf 16711950551)) (node (lf 139104127590573) (lf 1153029268759904324) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12416393365) (lf 3244369) (lf 1153052355081388074) (lf 12416393365)) (node (lf 11658900736126092673052) (lf 1144050657881211000) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 1826911) (lf 8265042167208377647162) (lf 1826911) (lf 1826911)) (node (lf 16175177937) (lf 8781343811501069385742) (lf 16175177937) (lf 16175177937))) (node (node (lf 8191210140627843072142) (lf 3219847) (lf 8707863122861712195676) (lf 8191210140627843072142)) (node (lf 57729259987013) (lf 9371657643955939688476) (lf 57729259987013) (lf 57729259987013)) (node (lf 15772475619) (lf 8855464099248444571744) (lf 15772475619) (lf 15772475619)) (node (lf 17249018041) (lf 8707556838504631844884) (lf 17249018041) (lf 17249018041))) (node (node (lf 15637749927) (lf 878304193193394216) (lf 15637749927) (lf 15637749927)) (node (lf 16040714383) (lf 8264916056523206393896) (lf 16040714383) (lf 16040714383)) (node (lf 66528037642281) (lf 882790197346467866) (lf 66528037642281) (lf 66528037642281)) (node (lf 70927023743041) (lf 8560009910810986151962) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 1597575) (lf 141304358904033) (lf 9445615755937240875034) (lf 1597575)) (node (lf 11745419407) (lf 1026927928967725100) (lf 11745419407) (lf 11745419407)) (node (lf 14295916691) (lf 9298023796645367906344) (lf 14295916691) (lf 14295916691)) (node (lf 136904835899561) (lf 936836688792412192) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1220629) (lf 3195179) (lf 8707863089876363362336) (lf 1220629)) (node (lf 8120639529) (lf 1117002671837872200) (lf 8120639529) (lf 8120639529)) (node (lf 1117015867118911640) (lf 9150422825756193669166) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 132507192058031) (lf 1071971072536854608) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2214830107) (lf 3318163) (lf 8707863109667572662340) (lf 2214830107)) (node (lf 17114325167) (lf 9297915701458217795608) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161194654) (lf 9371846814931498893376) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2056403) (lf 1152999578522697742) (lf 2056403) (lf 2056403))) (node (node (lf 106113677910169) (lf 900827138058944536) (lf 106113677910169) (lf 106113677910169)) (node (lf 647245) (lf 9298113862040845713436) (lf 647245) (lf 647245)) (node (lf 134705812644037) (lf 9150666050922397696102) (lf 134705812644037) (lf 134705812644037)) (node (lf 8658067565) (lf 1071938082556952596) (lf 8658067565) (lf 8658067565)))) (node (node (node (lf 13356032135) (lf 3162371) (lf 8781641055673546145818) (lf 13356032135)) (node (lf 16174817453) (lf 1144021519413788718) (lf 16174817453) (lf 16174817453)) (node (lf 16443482325) (lf 8486529186987256873000) (lf 16443482325) (lf 16443482325)) (node (lf 7181459499) (lf 108863664209962) (lf 7181459499) (lf 7181459499))) (node (node (lf 117108525703317) (lf 3309885) (lf 1153029265336860714) (lf 117108525703317)) (node (lf 8254873643) (lf 1135024766928781398) (lf 8254873643) (lf 8254873643)) (node (lf 14967070875) (lf 9150422829054728552500) (lf 14967070875) (lf 14967070875)) (node (lf 70926084202605) (lf 1071986465699643500) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14832378013) (lf 3195245) (lf 8560280150977884684358) (lf 14832378013)) (node (lf 1614019) (lf 9150395792063801491480) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600452128) (lf 9372026958916594040896) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 16712114389) (lf 8117504219226196017166) (lf 16712114389) (lf 16712114389))) (node (node (lf 6778331171) (lf 878307490923020316) (lf 6778331171) (lf 6778331171)) (node (lf 1925339) (lf 8412526032412612132894) (lf 1925339) (lf 1925339)) (node (lf 131407277777095) (lf 1112496869630050318) (lf 131407277777095) (lf 131407277777095)) (node (lf 1153060609204256988) (lf 9445624759837960749076) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1409156) (lf 3211535) (lf 999887084515049504) (lf 1409156)) (node (lf 1482805) (lf 900827140340645946) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 7822230229749414133804) (lf 14430134471) (lf 14430134471)) (node (lf 110016824881924623630630988) (lf 936856480001851443) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14429708439) (lf 3227975) (lf 1062970465587003434) (lf 14429708439)) (node (lf 4362510381) (lf 1135032463510175844) (lf 4362510381) (lf 4362510381)) (node (lf 123709890977949) (lf 9150593965840568942644) (lf 123709890977949) (lf 123709890977949)) (node (lf 132507192107217) (lf 8707529813608332689422) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 105014166282383) (lf 3424627) (lf 9445723872015111913552) (lf 105014166282383)) (node (lf 1630279) (lf 9298113859841822457880) (lf 1630279) (lf 1630279)) (node (lf 141302345474257) (lf 9150666034429723279432) (lf 141302345474257) (lf 141302345474257)) (node (lf 2023639) (lf 8781695092272004923406) (lf 2023639) (lf 2023639))) (node (node (lf 11342766243) (lf 954870333990141982) (lf 11342766243) (lf 11342766243)) (node (lf 7449862223) (lf 9298023791147809767454) (lf 7449862223) (lf 7449862223)) (node (lf 62129454243913) (lf 1112503467102568468) (lf 62129454243913) (lf 62129454243913)) (node (lf 9445881521099733975230) (lf 8707908119275567382548) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 663567) (lf 3522841) (lf 8560181050895361425440) (lf 663567)) (node (lf 1466535) (lf 1008913531800387648) (lf 1466535) (lf 1466535)) (node (lf 16711868569) (lf 9371810775139363586092) (lf 16711868569) (lf 16711868569)) (node (lf 1135037413930598572) (lf 990900781685899334) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 50031738707987) (lf 3490133) (lf 8560181070686570725444) (lf 50031738707987)) (node (lf 4362592287) (lf 7084252369413516525592) (lf 4362592287) (lf 4362592287)) (node (lf 69825498701855) (lf 8486511182484352008250) (lf 69825498701855) (lf 69825498701855)) (node (lf 17248952529) (lf 7305631307199385174030) (lf 17248952529) (lf 17248952529))) (node (node (lf 53328528793629) (lf 3408255) (lf 8781695135152958406748) (lf 53328528793629)) (node (lf 7047028807) (lf 6862963500321660567580) (lf 7047028807) (lf 7047028807)) (node (lf 57731139264581) (lf 9371981940512506298464) (lf 57731139264581) (lf 57731139264581)) (node (lf 8523849851) (lf 7231844334202947633172) (lf 8523849851) (lf 8523849851))) (node (node (lf 90067113590792198824411146) (lf 963877533915988008) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7583965261) (lf 9371720700947792756776) (lf 7583965261) (lf 7583965261)) (node (lf 108807751488355205487591464) (lf 990890334647713818) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 70926889590849) (lf 882790193923702810) (lf 70926889590849) (lf 70926889590849)))))) (node (node (node (node (node (lf 286727) (lf 70926621089857) (lf 1044919782924959770) (lf 286727)) (node (lf 1417261) (lf 1116999921246863400) (lf 1417261) (lf 1417261)) (node (lf 132505178595529) (lf 9297969753449839362088) (lf 132505178595529) (lf 132505178595529)) (node (lf 128108608659625) (lf 1071955127940530202) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1543675923) (lf 3293467) (lf 8191291205416773091360) (lf 1543675923)) (node (lf 1368215) (lf 1135014321366990912) (lf 1368215) (lf 1368215)) (node (lf 14295834777) (lf 8855446056262632734764) (lf 14295834777) (lf 14295834777)) (node (lf 69826572574823) (lf 990906273405468723) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 85232590957989897410068490) (lf 3539287) (lf 8191291225207982391364) (lf 85232590957989897410068490)) (node (lf 4228243487) (lf 9297870665461944008728) (lf 4228243487) (lf 4228243487)) (node (lf 105785658228184424395685918) (lf 9298185936127558189114) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 111830139851395718072385586) (lf 8707583856803861233678) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6509830175) (lf 3178881) (lf 8707908159957497610334) (lf 6509830175)) (node (lf 114912455614661) (lf 7084387479601361141788) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315726437) (lf 9372063005305799114848) (lf 7315726437) (lf 7315726437)) (node (lf 16980599003) (lf 8560009907512451268628) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1613957) (lf 141304224686305) (lf 8707755000186771390490) (lf 1613957)) (node (lf 131403384938639) (lf 878300895061114926) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 9150485872852442087464) (lf 46734814781461) (lf 46734814781461)) (node (lf 136904835670185) (lf 1112510064977739808) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 46732801155093) (lf 3440943) (lf 9445777888822361391136) (lf 46732801155093)) (node (lf 16711622837) (lf 1008922877850550356) (lf 16711622837) (lf 16711622837)) (node (lf 6241869851) (lf 9150449847353957941294) (lf 6241869851) (lf 6241869851)) (node (lf 140203773485231) (lf 1044956071842349148) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2214830101) (lf 3539297) (lf 9445777908613570691140) (lf 2214830101)) (node (lf 11806492703664705568800) (lf 7379472332187444281368) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 53332690051153) (lf 9371954901322555981888) (lf 53332690051153) (lf 53332690051153)) (node (lf 9224480056518695862450) (lf 8560172033800502018062) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 123708011454621) (lf 1035935126880305176) (lf 123708011454621) (lf 123708011454621)) (node (lf 876623) (lf 6641602572536254922782) (lf 876623) (lf 876623)) (node (lf 1099005867797004484) (lf 9372081032898448162936) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 141304224768221) (lf 8191237155624174780436) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 335897) (lf 3318163) (lf 9445732849527552720922) (lf 335897)) (node (lf 131954281660584) (lf 954870335466537012) (lf 131954281660584) (lf 131954281660584)) (node (lf 134705007206597) (lf 8855473075661373751336) (lf 134705007206597) (lf 134705007206597)) (node (lf 16040943843) (lf 120958292295722) (lf 16040943843) (lf 16040943843))) (node (node (lf 7822230218758660702340) (lf 3473729) (lf 1062958370958917674) (lf 7822230218758660702340)) (node (lf 137451504287898) (lf 1117015865977405536) (lf 137451504287898) (lf 137451504287898)) (node (lf 53332555817045) (lf 8855301945472603127860) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926084186217) (lf 1153057310131617900) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 18144022454287) (lf 3162479) (lf 8707863110767084290118) (lf 18144022454287)) (node (lf 55531042054213) (lf 9297996766251510611992) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345490653) (lf 9298167929425630068808) (lf 141302345490653) (lf 141302345490653)) (node (lf 16443547861) (lf 9445669792535699652622) (lf 16443547861) (lf 16443547861))) (node (node (lf 6778429481) (lf 1035935127148740636) (lf 6778429481) (lf 6778429481)) (node (lf 6241755205) (lf 9371756724247253647390) (lf 6241755205) (lf 6241755205)) (node (lf 9076870068535266394310) (lf 990890333842407438) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 115457138711701987074490430) (lf 8781587009179482718228) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 5301854223) (lf 3457297) (lf 7305793446681575456800) (lf 5301854223)) (node (lf 1098979476296319124) (lf 1026927929907249210) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122609976533143) (lf 9297969755648862617644) (lf 122609976533143) (lf 122609976533143)) (node (lf 110016824881924623227781164) (lf 999906881429028932) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 2214797333) (lf 3195211) (lf 1071978764487606314) (lf 2214797333)) (node (lf 8389140509) (lf 1135033563021803622) (lf 8389140509) (lf 8389140509)) (node (lf 139103322218653) (lf 9150666023434607001652) (lf 139103322218653) (lf 139103322218653)) (node (lf 141303419363537) (lf 7231817309306648477710) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 122606218076303) (lf 3408249) (lf 8707908152260916215888) (lf 122606218076303)) (node (lf 8486466157489772093634) (lf 9371954879332323426328) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 17248821409) (lf 9150611997831264501844) (lf 17248821409) (lf 17248821409)) (node (lf 13872528070710259515448) (lf 693635709294297108) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 15503581351) (lf 1116999920575774750) (lf 15503581351) (lf 15503581351)) (node (lf 16040730831) (lf 9371954882630858309662) (lf 16040730831) (lf 16040730831)) (node (lf 66528037642341) (lf 1071955127537877012) (lf 66528037642341) (lf 66528037642341)) (node (lf 70927023841393) (lf 9445804903823055896596) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 548899) (lf 116061638510497148122693696) (lf 7305793443383040573466) (lf 548899)) (node (lf 892973) (lf 878300894926897196) (lf 892973) (lf 892973)) (node (lf 123159329751240) (lf 9297996775047603634216) (lf 123159329751240) (lf 123159329751240)) (node (lf 136904835915977) (lf 135800423792672) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5570256915) (lf 3178789) (lf 9445669802431304302624) (lf 5570256915)) (node (lf 1515577) (lf 1008916274136809483) (lf 1515577) (lf 1515577)) (node (lf 16711950489) (lf 9150611975841031946284) (lf 16711950489) (lf 16711950489)) (node (lf 69826438291503) (lf 1044949474772582480) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 837756402579759250) (lf 3277149) (lf 9445669822222513602628) (lf 837756402579759250)) (node (lf 12953575599) (lf 7822176175558769311768) (lf 12953575599) (lf 12953575599)) (node (lf 123710025162911) (lf 9372026955618059157562) (lf 123710025162911) (lf 123710025162911)) (node (lf 2007251) (lf 891790796242894862) (lf 2007251) (lf 2007251))) (node (node (lf 6509830169) (lf 878288798956634136) (lf 9445795937305731367006) (lf 6509830169)) (node (lf 128107132035271) (lf 8265006121918684200988) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693637) (lf 9298194966416557129828) (lf 7315693637) (lf 7315693637)) (node (lf 17114816699) (lf 882786895388819476) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 581639) (lf 141303956119745) (lf 8560226083593100328986) (lf 581639)) (node (lf 12953444525) (lf 954870335063883822) (lf 12953444525) (lf 12953444525)) (node (lf 12544308438262509879316) (lf 9298122875837170237480) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9150666052579047833768) (lf 1062937480237834272) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10182981059645553156114) (lf 3424567) (lf 891820483057057834) (lf 10182981059645553156114)) (node (lf 12416524441) (lf 1117009268907638868) (lf 12416524441) (lf 12416524441)) (node (lf 8255135771) (lf 9371954891426951331886) (lf 8255135771) (lf 8255135771)) (node (lf 9372026984762366017710) (lf 1044957171353976926) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 88521223397525) (lf 3457383) (lf 8117504250012521594950) (lf 88521223397525)) (node (lf 17248559289) (lf 9371720692151699734552) (lf 17248559289) (lf 17248559289)) (node (lf 53332689952801) (lf 9298185939426093072448) (lf 53332689952801) (lf 53332689952801)) (node (lf 8121131093) (lf 7674737325460087685134) (lf 8121131093) (lf 8121131093))) (node (node (lf 1008911880453079192) (lf 1144021517937393688) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 876635) (lf 7084333437505344225310) (lf 876635) (lf 876635)) (node (lf 61029942616135) (lf 720654009127665678) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304224653533) (lf 9445615752638705991700) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1188989886728962054) (lf 3383707) (lf 8781713113267584204826) (lf 1188989886728962054)) (node (lf 483379) (lf 1035935128759353396) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 9298239969427482083368) (lf 1761367) (lf 1761367)) (node (lf 68727060930667) (lf 129754385449002) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2080579607) (lf 3195205) (lf 999913472794427434) (lf 2080579607)) (node (lf 8389140539) (lf 1144037459110920203) (lf 8389140539) (lf 8389140539)) (node (lf 68725718556701) (lf 8412616116499787612212) (lf 68725718556701) (lf 68725718556701)) (node (lf 111225898279995991999184976) (lf 666610812995141646) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 17044242358287) (lf 3309935) (lf 9445777909713082318918) (lf 17044242358287)) (node (lf 11953940561512800755778) (lf 9298023787849274884120) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15101321377) (lf 9150611991234194735176) (lf 15101321377) (lf 15101321377)) (node (lf 991351) (lf 8781641049076476379150) (lf 991351) (lf 991351))) (node (node (lf 1315106070263562274) (lf 1144021518205829148) (lf 1315106070263562274) (lf 1315106070263562274)) (node (lf 5436465223) (lf 9150422816960100646942) (lf 5436465223) (lf 5436465223)) (node (lf 9076870067985174806694) (lf 806229005626982420) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304358887615) (lf 8707854076080038838292) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 113811198828687) (lf 3277077) (lf 8560172043696106668064) (lf 113811198828687)) (node (lf 93696104730989123072213014) (lf 1135009369000796218) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868629) (lf 8264979109117012951084) (lf 16711868629) (lf 16711868629)) (node (lf 139104396091621) (lf 1062957276212330564) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10805780631) (lf 3342667) (lf 1153049056546455594) (lf 10805780631)) (node (lf 11658630516849915559964) (lf 1144046255204073483) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1135030266232520860) (lf 8265006138411358617658) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 132507057856721) (lf 8191048001141289992206) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8191075032088930599054) (lf 3506553) (lf 9445795929609149972560) (lf 8191075032088930599054)) (node (lf 8486466157489704943750) (lf 9150666008041444212760) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504023779) (lf 9298185951520720978006) (lf 15504023779) (lf 15504023779)) (node (lf 16712114361) (lf 8117261028144852451348) (lf 16712114361) (lf 16712114361))) (node (node (lf 335911) (lf 878296496611885096) (lf 335911) (lf 335911)) (node (lf 13893165199) (lf 9372080983420424912926) (lf 13893165199) (lf 13893165199)) (node (lf 66527500738601) (lf 98416625795098) (lf 66527500738601) (lf 66527500738601)) (node (lf 70927023808609) (lf 7674566195271317061658) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1597573) (lf 141304359002305) (lf 8560172040397571784730) (lf 1597573)) (node (lf 61027123585067) (lf 963877534184423468) (lf 61027123585067) (lf 61027123585067)) (node (lf 1728595) (lf 8486367057400671240232) (lf 1728595) (lf 1728595)) (node (lf 132506789388489) (lf 1112496870838009888) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403111059) (lf 3309861) (lf 8781641058972081029152) (lf 10403111059)) (node (lf 4362543145) (lf 1035937878545055816) (lf 4362543145) (lf 4362543145)) (node (lf 1117015867253227672) (lf 9150395804158429397038) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 110621361578709332299202606) (lf 1062963869255565392) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 981886983952621714) (lf 3211615) (lf 8781641078763290329156) (lf 981886983952621714)) (node (lf 12819325087) (lf 8486258962213521129496) (lf 12819325087) (lf 12819325087)) (node (lf 140202699579551) (lf 8412616123096857378880) (lf 140202699579551) (lf 140202699579551)) (node (lf 2023635) (lf 1044913185855193102) (lf 2023635) (lf 2023635))) (node (node (lf 88521357631641) (lf 878300893584719896) (lf 9445804952201567518828) (lf 88521357631641)) (node (lf 15638012101) (lf 9298059818845317169180) (lf 15638012101) (lf 15638012101)) (node (lf 130307497681093) (lf 9298276031209849946212) (lf 130307497681093) (lf 130307497681093)) (node (lf 2072701) (lf 999880487445282836) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208351879) (lf 9482770506746634698944) (lf 8191345245313766752282) (lf 11208351879)) (node (lf 16174817455) (lf 1080971124630487086) (lf 16174817455) (lf 16174817455)) (node (lf 121510330785989) (lf 9150593959243499175976) (lf 121510330785989) (lf 121510330785989)) (node (lf 7315742763) (lf 1071955128343183392) (lf 7315742763) (lf 7315742763))) (node (node (lf 117110136283283) (lf 3178813) (lf 1044942872669356074) (lf 117110136283283)) (node (lf 1531963) (lf 1026938375871692886) (lf 1531963) (lf 1531963)) (node (lf 14832853147) (lf 8264979113515059462196) (lf 14832853147) (lf 14832853147)) (node (lf 9372022478413690945710) (lf 1071984266676387944) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14832345243) (lf 3228009) (lf 8781587036667273412678) (lf 14832345243)) (node (lf 1597507) (lf 7822230218754297856024) (lf 1597507) (lf 1597507)) (node (lf 70925010313249) (lf 9298194946625347829824) (lf 70925010313249) (lf 70925010313249)) (node (lf 7852564565) (lf 8707754993589701623822) (lf 7852564565) (lf 7852564565))) (node (node (lf 2886000675) (lf 810733699330375708) (lf 2886000675) (lf 2886000675)) (node (lf 1925327) (lf 9371729702649489375262) (lf 1925327) (lf 1925327)) (node (lf 108203214782563847118569510) (lf 98415820488718) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 1153060609606975708) (lf 8560181044298291658772) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 11611119749) (lf 3293449) (lf 891800691847544864) (lf 11611119749)) (node (lf 1532083) (lf 1135014320561684532) (lf 1532083) (lf 1532083)) (node (lf 12618104419007622332438) (lf 6862999537914772619308) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 62129722662957) (lf 140754065293354) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10671546515) (lf 3342661) (lf 1153035862406725674) (lf 10671546515)) (node (lf 3959791645) (lf 1080989267981631588) (lf 3959791645) (lf 3959791645)) (node (lf 105181121531399715726917660) (lf 9150548929844295155764) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 13577380161132188991568) (lf 8117234003248553295886) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 122606352326811) (lf 3482023) (lf 8560280156475442823248) (lf 122606352326811)) (node (lf 954873085387358340) (lf 9298059816646293913624) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15101305041) (lf 9150620998433449492552) (lf 15101305041) (lf 15101305041)) (node (lf 2040055) (lf 8781650056275731136526) (lf 2040055) (lf 2040055))) (node (node (lf 3154452519) (lf 878304192522305566) (lf 3154452519) (lf 3154452519)) (node (lf 6375989319) (lf 8486367051903113101342) (lf 6375989319) (lf 6375989319)) (node (lf 57731273498697) (lf 882803943187972116) (lf 57731273498697) (lf 57731273498697)) (node (lf 140203773386943) (lf 8707863083279293595668) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 113261375897743) (lf 3408153) (lf 7674737335355692335136) (lf 113261375897743)) (node (lf 1515671) (lf 954870336271843392) (lf 1515671) (lf 1515671)) (node (lf 15101255833) (lf 8265006130714777223212) (lf 15101255833) (lf 15101255833)) (node (lf 1135039063399416036) (lf 936857586157355078) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12416458905) (lf 3260753) (lf 7674737355146901635140) (lf 12416458905)) (node (lf 1564735) (lf 1144052856904466556) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 8412616119798322495546) (lf 53332690034775) (lf 53332690034775)) (node (lf 141303419314385) (lf 9445426598155821203470) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1318945) (lf 3416479) (lf 8781650099156684619868) (lf 1318945)) (node (lf 4899528773) (lf 6641584557038233780252) (lf 4899528773) (lf 4899528773)) (node (lf 15504007331) (lf 9150612004428334268512) (lf 15504007331) (lf 15504007331)) (node (lf 16712016057) (lf 8781343814799604269076) (lf 16712016057) (lf 16712016057))) (node (node (lf 15637881001) (lf 878307491728326696) (lf 15637881001) (lf 15637881001)) (node (lf 1712209) (lf 8412490009113151242280) (lf 1712209) (lf 1712209)) (node (lf 62129453998121) (lf 891811142845382682) (lf 62129453998121) (lf 62129453998121)) (node (lf 70927023611969) (lf 8707583863400931000346) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1597587) (lf 141304358772929) (lf 7674737332057157451802) (lf 1597587)) (node (lf 16040452263) (lf 1080971124496269356) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 9371810772940340330536) (lf 14430134419) (lf 14430134419)) (node (lf 128108474212521) (lf 936847139521822752) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 29138736029715) (lf 3244331) (lf 8781650066171335786528) (lf 29138736029715)) (node (lf 8120639513) (lf 1135017065582231563) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 9371783754641110941742) (lf 1794139) (lf 1794139)) (node (lf 140203907735759) (lf 1071971068510322768) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 51129505521691) (lf 3342687) (lf 8781650085962545086532) (lf 51129505521691)) (node (lf 17114325151) (lf 9371702677753190219800) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918371161129118) (lf 8412724209487914467392) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2056371) (lf 7305793436785970806798) (lf 2056371) (lf 2056371))) (node (node (lf 123705863954585) (lf 954870333587488792) (lf 123705863954585) (lf 123705863954585)) (node (lf 745549) (lf 9298167905236374257692) (lf 745549) (lf 745549)) (node (lf 134706081079493) (lf 9372026979807314968678) (lf 134706081079493) (lf 134706081079493)) (node (lf 8658067549) (lf 1153002877057581076) (lf 8658067549) (lf 8658067549)))) (node (node (node (lf 891803995751956615) (lf 3195139) (lf 9445723842328297963546) (lf 891803995751956615)) (node (lf 16174817449) (lf 837768491234181172) (lf 16174817449) (lf 16174817449)) (node (lf 14832803989) (lf 8855464068462118993960) (lf 14832803989) (lf 14832803989)) (node (lf 8255266859) (lf 114354578415658) (lf 8255266859) (lf 8255266859))) (node (node (lf 117110136316053) (lf 3326269) (lf 936857579513495594) (lf 117110136316053)) (node (lf 8254873627) (lf 1144031966183538774) (lf 8254873627) (lf 8254873627)) (node (lf 14698569883) (lf 9297996781644673400884) (lf 14698569883) (lf 14698569883)) (node (lf 62129856946257) (lf 1112519965682810988) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14832345237) (lf 3244397) (lf 8707854103567829532742) (lf 14832345237)) (node (lf 1630403) (lf 9297969744653746339864) (lf 1630403) (lf 1630403)) (node (lf 12987084341976450695200) (lf 9298276011418640646208) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16712114357) (lf 8191291195521168441358) (lf 16712114357) (lf 16712114357))) (node (node (lf 3557138467) (lf 900827138327379996) (lf 3557138467) (lf 3557138467)) (node (lf 128657491869890) (lf 8486313008707584557086) (lf 128657491869890) (lf 128657491869890)) (node (lf 131407277777063) (lf 891811142040076302) (lf 131407277777063) (lf 131407277777063)) (node (lf 2089087) (lf 8117504222524730900500) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409180) (lf 3260687) (lf 1044923081459843104) (lf 1409180)) (node (lf 434197) (lf 954870335869190202) (lf 434197) (lf 434197)) (node (lf 14967038151) (lf 8264952087519248678956) (lf 14967038151) (lf 14967038151)) (node (lf 110016824881924623630630956) (lf 936856486645727300) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14429642887) (lf 3260743) (lf 1071977664975962154) (lf 14429642887)) (node (lf 4362510365) (lf 1144039658134208579) (lf 4362510365) (lf 4362510365)) (node (lf 121510733455517) (lf 9298167918430513791028) (lf 121510733455517) (lf 121510733455517)) (node (lf 16175194349) (lf 8781316789903305113614) (lf 16175194349) (lf 16175194349))) (node (node (lf 122606352326799) (lf 3506547) (lf 8560289163674697580624) (lf 122606352326799)) (node (lf 56630687899719) (lf 9371900836136794882072) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709890896033) (lf 9298239987019668127816) (lf 123709890896033) (lf 123709890896033)) (node (lf 2039929) (lf 8781713106670514438158) (lf 2039929) (lf 2039929))) (node (node (lf 11745435815) (lf 1008913529518686238) (lf 11745435815) (lf 11745435815)) (node (lf 6375989263) (lf 8412724190796216795166) (lf 6375989263) (lf 6375989263)) (node (lf 62129454243881) (lf 990890334245060628) (lf 62129454243881) (lf 62129454243881)) (node (lf 9445881518900173848766) (lf 8781695095570539806740) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 5436088335) (lf 3162395) (lf 8707755003485306273824) (lf 5436088335)) (node (lf 1466519) (lf 1026927930309902400) (lf 1466519) (lf 1466519)) (node (lf 15101239497) (lf 7822320301741961707564) (lf 15101239497) (lf 15101239497)) (node (lf 1135039063399366828) (lf 1112511167039520838) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 85231410240267290920763402) (lf 3359063) (lf 8707755023276515573828) (lf 85231410240267290920763402)) (node (lf 8523358271) (lf 8264843990133075312664) (lf 8523358271) (lf 8523358271)) (node (lf 69825364418591) (lf 8855446063959214129210) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445818464107210014928) (lf 7674566188674247294990) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2214846489) (lf 3441023) (lf 9445777921807710224476) (lf 2214846489)) (node (lf 57729796874309) (lf 7084324429206577840156) (lf 57729796874309) (lf 57729796874309)) (node (lf 59930162520133) (lf 9150666047623862812768) (lf 59930162520133) (lf 59930162520133)) (node (lf 8523833451) (lf 7305631310497920057364) (lf 8523833451) (lf 8523833451))) (node (node (lf 90068884478223274941366282) (lf 1008913530189774888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223433) (lf 7379481348182792060968) (lf 6510223433) (lf 6510223433)) (node (lf 108807751488355205353373736) (lf 1112510064575086618) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 70926889525345) (lf 891797393312661530) (lf 70926889525345) (lf 70926889525345)))))) (node (node (node (node (node (lf 155659) (lf 70926620958785) (lf 1062934181702877210) (lf 155659)) (node (lf 368683) (lf 1135014319756378152) (lf 368683) (lf 368683)) (node (lf 132506252353743) (lf 7084387486198430908456) (lf 132506252353743) (lf 132506252353743)) (node (lf 136905372803303) (lf 1112519960179884058) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1812111379) (lf 3326235) (lf 8560226086891635212320) (lf 1812111379)) (node (lf 2023591) (lf 1144021520621748288) (lf 2023591) (lf 2023591)) (node (lf 16711852185) (lf 9298167914032467279916) (lf 16711852185) (lf 16711852185)) (node (lf 62129856897071) (lf 990906279244038224) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 87421711769747) (lf 3178845) (lf 8560226106682844512324) (lf 87421711769747)) (node (lf 8523341871) (lf 6420223625954293252120) (lf 8523341871) (lf 8523341871)) (node (lf 140202833862875) (lf 9371972912422530613306) (lf 140202833862875) (lf 140202833862875)) (node (lf 2023669) (lf 8781370833098833657870) (lf 2023669) (lf 2023669))) (node (node (lf 53330676293663) (lf 3309953) (lf 8781695136252470034526) (lf 53330676293663)) (node (lf 13490512069) (lf 7379535384781250838556) (lf 13490512069) (lf 13490512069)) (node (lf 7047258181) (lf 9372081019704308629600) (lf 7047258181) (lf 7047258181)) (node (lf 16980598971) (lf 8707583860102396117012) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221666949) (lf 141304224686273) (lf 8781541976481743814682) (lf 13221666949)) (node (lf 131404458745999) (lf 878304193596047406) (lf 131404458745999) (lf 131404458745999)) (node (lf 51132995510293) (lf 9298059825442386935848) (lf 51132995510293) (lf 51132995510293)) (node (lf 9150666052579048063176) (lf 999897534305124384) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 46732801187861) (lf 3522863) (lf 8781713116566119088160) (lf 46732801187861)) (node (lf 12953526441) (lf 1026937276360065108) (lf 12953526441) (lf 12953526441)) (node (lf 8255168603) (lf 9298023799943902789678) (lf 8255168603) (lf 8255168603)) (node (lf 140203773452463) (lf 1062970470351863900) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 51129505521685) (lf 3359079) (lf 8781713136357328388164) (lf 51129505521685)) (node (lf 12953575585) (lf 7822194189957278826520) (lf 12953575585) (lf 12953575585)) (node (lf 70925010329693) (lf 8486529200181396406336) (lf 70925010329693) (lf 70925010329693)) (node (lf 2007157) (lf 8707745986390446866446) (lf 2007157) (lf 2007157))) (node (node (lf 864779649745649816) (lf 1080971123154092056) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 647179) (lf 6862963501421172195358) (lf 647179) (lf 647179)) (node (lf 1099008066820260036) (lf 98416223772692) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 139105067180253) (lf 8560172037099036901396) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 598041) (lf 3326211) (lf 8707908122574102265882) (lf 598041)) (node (lf 131954281644200) (lf 963877534721294388) (lf 131954281644200) (lf 131954281644200)) (node (lf 121510330671253) (lf 9150620980841263448104) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846282987) (lf 135804450734122) (lf 16846282987) (lf 16846282987))) (node (node (lf 7822230220957683957892) (lf 3522881) (lf 1071965570347876394) (lf 7822230220957683957892)) (node (lf 4362559541) (lf 1135030259721961483) (lf 4362559541) (lf 4362559541)) (node (lf 53332555767885) (lf 9298023803242437673012) (lf 53332555767885) (lf 53332555767885)) (node (lf 62129722695761) (lf 1153052358504087662) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 34636831121435) (lf 3211631) (lf 8781650087062056714310) (lf 34636831121435)) (node (lf 55531042086981) (lf 8265006119719660945432) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212065) (lf 9371954905720602493000) (lf 123710025212065) (lf 123710025212065)) (node (lf 16443547829) (lf 8191345238716696985614) (lf 16443547829) (lf 16443547829))) (node (node (lf 6778429485) (lf 1080971123422527516) (lf 6778429485) (lf 6778429485)) (node (lf 7315497029) (lf 8264979101420431556638) (lf 7315497029) (lf 7315497029)) (node (lf 9076870068535266394278) (lf 1044933529370951694) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304358985967) (lf 9445669795834234535956) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 5301985295) (lf 3178773) (lf 7674728328156437577760) (lf 5301985295)) (node (lf 1098979476296319124) (lf 1035935129162006586) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798001593970114710) (lf 9371756731943835041836) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104396091627) (lf 1044942872669356083) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10330428900450345598996) (lf 3244363) (lf 1153043558988234794) (lf 10330428900450345598996)) (node (lf 3557138461) (lf 1144040762276560998) (lf 3557138461) (lf 3557138461)) (node (lf 139103053717661) (lf 9298239976024551850036) (lf 139103053717661) (lf 139103053717661)) (node (lf 17248952559) (lf 7305604285601620901902) (lf 17248952559) (lf 17248952559))) (node (node (lf 122606218043535) (lf 3424633) (lf 8781695128555888640080) (lf 122606218043535)) (node (lf 7896134315035445444742) (lf 8855464059666025971736) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 141302345375905) (lf 9298185950421209350228) (lf 141302345375905) (lf 141302345375905)) (node (lf 13872496543863466164280) (lf 7231817312605183361044) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15503515783) (lf 1134993975838007326) (lf 15503515783) (lf 15503515783)) (node (lf 14027448463) (lf 9298185920734395400222) (lf 14027448463) (lf 14027448463)) (node (lf 62129454227529) (lf 1153019920830693396) (lf 62129454227529) (lf 62129454227529)) (node (lf 70927023841377) (lf 720660605593452570) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 9518817198302440800262) (lf 141304359002361) (lf 7674728324857902694426) (lf 9518817198302440800262)) (node (lf 1941677) (lf 837764093187670060) (lf 1941677) (lf 1941677)) (node (lf 131955422773448) (lf 9371783751342576058408) (lf 131955422773448) (lf 131955422773448)) (node (lf 136904835915945) (lf 882793492458659872) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10134659219) (lf 3195173) (lf 8191345248612301635616) (lf 10134659219)) (node (lf 4362543157) (lf 1008916274136809539) (lf 4362543157) (lf 4362543157)) (node (lf 16711753881) (lf 9298239971626505338924) (lf 16711753881) (lf 16711753881)) (node (lf 110621361578709332567834702) (lf 1112516665268830288) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 981871590655615122) (lf 3293533) (lf 8191345268403510935620) (lf 981871590655615122)) (node (lf 12953575583) (lf 7895963151853741735960) (lf 12953575583) (lf 12953575583)) (node (lf 140202833862863) (lf 9372062984415078187066) (lf 140202833862863) (lf 140202833862863)) (node (lf 2007219) (lf 936826793187688462) (lf 2007219) (lf 2007219))) (node (node (lf 53330676293657) (lf 878294296514854936) (lf 8781713156148537688168) (lf 53330676293657)) (node (lf 15638012103) (lf 9298023790048298139676) (lf 15638012103) (lf 15638012103)) (node (lf 7852564549) (lf 9150666049822886068324) (lf 7852564549) (lf 7852564549)) (node (lf 16846250171) (lf 891794094777778196) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4764852231) (lf 9482770506747171700960) (lf 8707800036183045177370) (lf 4764852231)) (node (lf 16174669997) (lf 963877534318641198) (lf 16174669997) (lf 16174669997)) (node (lf 14832804051) (lf 8412724196293774934056) (lf 14832804051) (lf 14832804051)) (node (lf 9150666052578913616040) (lf 1062947929088426016) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10182981059645553180693) (lf 3473719) (lf 936856480001851434) (lf 10182981059645553180693)) (node (lf 16711622825) (lf 1135023667417153620) (lf 16711622825) (lf 16711622825)) (node (lf 14967087323) (lf 9298185929530488422446) (lf 14967087323) (lf 14967087323)) (node (lf 8855513644349823500462) (lf 1062971569863491678) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805813403) (lf 3539303) (lf 8191291226307494019142) (lf 10805813403)) (node (lf 141300197695649) (lf 7084333434206809341976) (lf 141300197695649) (lf 141300197695649)) (node (lf 70925010329633) (lf 9371972915721065496640) (lf 70925010329633) (lf 70925010329633)) (node (lf 8121131061) (lf 8117459183229922230286) (lf 8121131061) (lf 8121131061))) (node (node (lf 1008911880453062808) (lf 878288799225069596) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 99740291233317385855844362) (lf 8486285987109820284958) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 61029808365639) (lf 806232303759261710) (lf 61029808365639) (lf 61029808365639)) (node (lf 139104664527069) (lf 7674737328758622568468) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 122891) (lf 3178761) (lf 9445795899922336022554) (lf 122891)) (node (lf 417827) (lf 1080971125033140276) (lf 417827) (lf 417827)) (node (lf 52232641372183) (lf 9372026945722454507560) (lf 52232641372183) (lf 52232641372183)) (node (lf 59930565189677) (lf 135805524607018) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 5838675991) (lf 3227973) (lf 1044949469739221034) (lf 5838675991)) (node (lf 3959857197) (lf 1144037459110920259) (lf 3959857197) (lf 3959857197)) (node (lf 105181121531399715726983244) (lf 9298059832039456702516) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 13577380161132323242088) (lf 7231790287708884205582) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 52228882915343) (lf 3342703) (lf 8781713137456840015942) (lf 52228882915343)) (node (lf 11953940565910847266882) (lf 9371810764144247308312) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 141302345490641) (lf 9298185943824139583560) (lf 141302345490641) (lf 141302345490641)) (node (lf 1040503) (lf 9445723835731228196878) (lf 1040503) (lf 1040503))) (node (node (lf 1315106070263595042) (lf 878294296917508126) (lf 1315106070263595042) (lf 1315106070263595042)) (node (lf 6376005711) (lf 9371783745845017919518) (lf 6376005711) (lf 6376005711)) (node (lf 1908841) (lf 806232304161914900) (lf 1908841) (lf 1908841)) (node (lf 141304358756543) (lf 8781641052375011262484) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 95668115988614) (lf 3293461) (lf 8707745996286051516448) (lf 95668115988614)) (node (lf 1515699) (lf 1135014320964337722) (lf 1515699) (lf 1515699)) (node (lf 14430150809) (lf 8855274919476792344620) (lf 14430150809) (lf 14430150809)) (node (lf 132507057823917) (lf 1112518863486812228) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 101715631349909) (lf 3178833) (lf 1071986461069115434) (lf 101715631349909)) (node (lf 11658900736126495326236) (lf 1144046259834699888) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 1135028616763703452) (lf 9150449853951027707962) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16175177961) (lf 8559982882616152113166) (lf 16175177961) (lf 16175177961))) (node (node (lf 8191210140627843104918) (lf 3539321) (lf 9445804936808404729936) (lf 8191210140627843104918)) (node (lf 1646665) (lf 9298239960631389061144) (lf 1646665) (lf 1646665)) (node (lf 15772459235) (lf 9372026971011221946454) (lf 15772459235) (lf 15772459235)) (node (lf 17249018089) (lf 8191048004439824875540) (lf 17249018089) (lf 17249018089))) (node (node (lf 466985) (lf 878297596123529256) (lf 466985) (lf 466985)) (node (lf 16040845519) (lf 6641602578033813061672) (lf 16040845519) (lf 16040845519)) (node (lf 57731139051561) (lf 882790193923776538) (lf 57731139051561) (lf 57731139051561)) (node (lf 70927023808577) (lf 8117288053041151606810) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1204359) (lf 141304358969585) (lf 8707745992987516633114) (lf 1204359)) (node (lf 61026049810447) (lf 1008900880973979692) (lf 61026049810447) (lf 61026049810447)) (node (lf 5839167571) (lf 8855301938875533361192) (lf 5839167571) (lf 5839167571)) (node (lf 132506789388457) (lf 891811143248035872) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14161240211) (lf 3326245) (lf 9445723845626832846880) (lf 14161240211)) (node (lf 4362543129) (lf 1080973869248479243) (lf 4362543129) (lf 4362543129)) (node (lf 1117010369560772760) (lf 7084387489496965791790) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 140203907735787) (lf 1112518864292118608) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1286173) (lf 3277151) (lf 9445723865418042146884) (lf 1286173)) (node (lf 17114325179) (lf 8855193843688383250456) (lf 17114325179) (lf 17114325179)) (node (lf 9371954918371161194702) (lf 8486403099391829803072) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2023603) (lf 1062927584633110542) (lf 2023603) (lf 2023603))) (node (node (lf 106113677910173) (lf 878304192119652376) (lf 106113677910173) (lf 106113677910173)) (node (lf 15638077641) (lf 9371846795140289593372) (lf 15638077641) (lf 15638077641)) (node (lf 134706081112293) (lf 9372063007504822370404) (lf 134706081112293) (lf 134706081112293)) (node (lf 8389615709) (lf 1044916484390076436) (lf 8389615709) (lf 8389615709)))) (node (node (node (lf 13355835527) (lf 9482770504547611443392) (lf 8560280126788628873242) (lf 13355835527)) (node (lf 12953428137) (lf 1116999921649516590) (lf 12953428137) (lf 12953428137)) (node (lf 117112149942421) (lf 9298167911833444024360) (lf 117112149942421) (lf 117112149942421)) (node (lf 8255299691) (lf 1112519960582537248) (lf 8255299691) (lf 8255299691))) (node (node (lf 86321931657349) (lf 3244349) (lf 1062957271447273514) (lf 86321931657349)) (node (lf 4228341803) (lf 1080981571400237142) (lf 4228341803) (lf 4228341803)) (node (lf 14967070931) (lf 8412553066105004310580) (lf 14967070931) (lf 14967070931)) (node (lf 1974385) (lf 1153049059969204328) (lf 1974385) (lf 1974385))) (node (node (lf 10805813397) (lf 3309929) (lf 9445669823322025230406) (lf 10805813397)) (node (lf 565315) (lf 8412526029114077249560) (lf 565315) (lf 565315)) (node (lf 70925010214945) (lf 9150666030031676768320) (lf 70925010214945) (lf 70925010214945)) (node (lf 16980582645) (lf 8781541969884674048014) (lf 16980582645) (lf 16980582645))) (node (node (lf 124256760676515) (lf 878300893853155356) (lf 124256760676515) (lf 124256760676515)) (node (lf 1794243) (lf 6862999530218191224862) (lf 1794243) (lf 1794243)) (node (lf 131407277777123) (lf 135799215833102) (lf 131407277777123) (lf 131407277777123)) (node (lf 1153060609606910172) (lf 8707754996888236507156) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 11544002692) (lf 3326217) (lf 936836688792338464) (lf 11544002692)) (node (lf 1466531) (lf 1144021519816441908) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248573974) (lf 7084360466799689891884) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727060930605) (lf 891820490371940420) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14429642899) (lf 3162439) (lf 999920069864292394) (lf 14429642899)) (node (lf 8389091373) (lf 1117018065000661092) (lf 8389091373) (lf 8389091373)) (node (lf 105181121517887267174711324) (lf 9371909858729212428340) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 132507192107241) (lf 8191020979543525720078) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88521357582479) (lf 3539313) (lf 8707854109065387671632) (lf 88521357582479)) (node (lf 1026930679425286276) (lf 8486457120597125791768) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17248821469) (lf 9298194951023394340936) (lf 17248821469) (lf 17248821469)) (node (lf 2089207) (lf 9445732842930482954254) (lf 2089207) (lf 2089207))) (node (node (lf 6912548903) (lf 878307491057238046) (lf 6912548903) (lf 6912548903)) (node (lf 7449731143) (lf 8855301933377975222302) (lf 7449731143) (lf 7449731143)) (node (lf 57731273498665) (lf 891811142442729492) (lf 57731273498665) (lf 57731273498665)) (node (lf 9445881521099734106334) (lf 8781650059574266019860) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 927837191354310790) (lf 3424537) (lf 8117459193125526880288) (lf 927837191354310790)) (node (lf 2023609) (lf 963877535526600768) (lf 2023609) (lf 2023609)) (node (lf 16711868617) (lf 8855301941074556616748) (lf 16711868617) (lf 16711868617)) (node (lf 1080994218402152620) (lf 936857582130823238) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 828750302635278484) (lf 3293521) (lf 8117459212916736180292) (lf 828750302635278484)) (node (lf 4362592315) (lf 6346382606463792283672) (lf 4362592315) (lf 4362592315)) (node (lf 69825498701911) (lf 9298059835337991585850) (lf 69825498701911) (lf 69825498701911)) (node (lf 17248952553) (lf 720654008523685902) (lf 17248952553) (lf 17248952553))) (node (node (lf 18144022470681) (lf 3359103) (lf 9445732885811436437596) (lf 18144022470681)) (node (lf 57729796874311) (lf 8412471988117571960860) (lf 57729796874311) (lf 57729796874311)) (node (lf 15772442787) (lf 9298185957018279116896) (lf 15772442787) (lf 15772442787)) (node (lf 9445854497302812360888) (lf 9445426601454356086804) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 127555698237606) (lf 900827139132686376) (lf 127555698237606) (lf 127555698237606)) (node (lf 6510223439) (lf 8486276985408123666472) (lf 6510223439) (lf 6510223439)) (node (lf 66527500509225) (lf 936847139119169562) (lf 66527500509225) (lf 66527500509225)) (node (lf 70926889590897) (lf 8781370839695903424538) (lf 70926889590897) (lf 70926889590897))))) (node (node (node (node (lf 1597603) (lf 141304224751857) (lf 8117459189826991996954) (lf 1597603)) (node (lf 12819226767) (lf 1116999921515298860) (lf 12819226767) (lf 12819226767)) (node (lf 8043744303020015894674) (lf 8412616109902717845544) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905372803273) (lf 936836691409895456) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 46730922074131) (lf 3260715) (lf 9445732852826087604256) (lf 46730922074131)) (node (lf 12953526453) (lf 1135017070347386952) (lf 12953526453) (lf 12953526453)) (node (lf 6376104027) (lf 8412580084404233699374) (lf 6376104027) (lf 6376104027)) (node (lf 140203907735727) (lf 1112519963803762768) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1946378261) (lf 3440993) (lf 9445732872617296904260) (lf 1946378261)) (node (lf 1581121) (lf 6641602569237720039448) (lf 1581121) (lf 1581121)) (node (lf 9371954918370892693662) (lf 8855446067257749012544) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1859795) (lf 7674728318260832927758) (lf 1859795) (lf 1859795))) (node (node (lf 123708011454623) (lf 963877532842246168) (lf 123708011454623) (lf 123708011454623)) (node (lf 876621) (lf 9372026939125384740892) (lf 876621) (lf 876621)) (node (lf 9003074085041039229124) (lf 9298276037806919712880) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 8389566557) (lf 7305793440084505690132) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 204807) (lf 3227907) (lf 8560289133987883630618) (lf 204807)) (node (lf 105564794618024) (lf 878304193998700596) (lf 105564794618024) (lf 105564794618024)) (node (lf 16443416773) (lf 9150611973642008690728) (lf 16443416773) (lf 16443416773)) (node (lf 16040960235) (lf 114361222430762) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136348821) (lf 3350935) (lf 990900775847247914) (lf 117110136348821)) (node (lf 104466155454618) (lf 1026943873429831776) (lf 104466155454618) (lf 104466155454618)) (node (lf 16846119067) (lf 7896071253637961613364) (lf 16846119067) (lf 16846119067)) (node (lf 70926084202601) (lf 1153051255569743923) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 990879889489084564) (lf 3260781) (lf 8781641079862801956934) (lf 990879889489084564)) (node (lf 1728707) (lf 9371756720948718764056) (lf 1728707) (lf 1728707)) (node (lf 12987084341976450596896) (lf 9372062987713613070400) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 16980549861) (lf 8560226076996030562318) (lf 16980549861) (lf 16980549861))) (node (node (lf 6778363939) (lf 954870333855924252) (lf 6778363939) (lf 6778363939)) (node (lf 5436448837) (lf 8855247890182446678046) (lf 5436448837) (lf 5436448837)) (node (lf 128108608413863) (lf 1112497969141694478) (lf 128108608413863) (lf 128108608413863)) (node (lf 70927023726687) (lf 8191291198819703324692) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 11544002692) (lf 3293455) (lf 1062937480237760544) (lf 11544002692)) (node (lf 134702591025301) (lf 963877535123947578) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967038103) (lf 8412526040109193527340) (lf 14967038103) (lf 14967038103)) (node (lf 110016382146554406048989228) (lf 936856482619195460) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7895918115861830975622) (lf 3293511) (lf 1153042459476590634) (lf 7895918115861830975622)) (node (lf 8389140533) (lf 1144039662764933220) (lf 8389140533) (lf 8389140533)) (node (lf 139103053766813) (lf 9371954894725486215220) (lf 139103053766813) (lf 139103053766813)) (node (lf 141303419363561) (lf 9445399576558056931342) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 122608365609119) (lf 3539315) (lf 8707863116264642429008) (lf 122608365609119)) (node (lf 98530627489893313900199942) (lf 8855446045267516456984) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345474209) (lf 9372026963314640552008) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926621024313) (lf 9445795893325266255886) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 11342766215) (lf 1026927928028200990) (lf 11342766215) (lf 11342766215)) (node (lf 7449731087) (lf 8855446048566051340318) (lf 7449731087) (lf 7449731087)) (node (lf 66527500755017) (lf 1044933529773604884) (lf 66527500755017) (lf 66527500755017)) (node (lf 9408965512754617893054) (lf 9445777882225291624468) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 663585) (lf 3195163) (lf 8781541979780278698016) (lf 663585)) (node (lf 1564839) (lf 1035935129564659776) (lf 1564839) (lf 1564839)) (node (lf 16711950549) (lf 9298059827641410191404) (lf 16711950549) (lf 16711950549)) (node (lf 1957999) (lf 1044943977214443590) (lf 1957999) (lf 1957999))) (node (node (lf 85232590831888008332066826) (lf 3408215) (lf 8781541999571487998020) (lf 85232590831888008332066826)) (node (lf 4228341807) (lf 8412417942723020161048) (lf 4228341807) (lf 4228341807)) (node (lf 105785658228184424664186958) (lf 9150593969139103825978) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1007733) (lf 8117288046444081840142) (lf 1007733) (lf 1007733))) (node (node (lf 35736342749209) (lf 3473791) (lf 8781713149551467921500) (lf 35736342749209)) (node (lf 5436416069) (lf 6862999529118679597084) (lf 5436416069) (lf 5436416069)) (node (lf 7315693667) (lf 9298240000213807661152) (lf 7315693667) (lf 7315693667)) (node (lf 8523833403) (lf 7674566191972782178324) (lf 8523833403) (lf 8523833403))) (node (node (lf 90068884532267570048622602) (lf 1026927928699289640) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7583965257) (lf 6862999535715749363752) (lf 7583965257) (lf 7583965257)) (node (lf 132506789404901) (lf 999897533902471194) (lf 132506789404901) (lf 132506789404901)) (node (lf 70926889525313) (lf 936833390257455130) (lf 70926889525313) (lf 70926889525313)))))) (node (node (node (node (node (lf 286739) (lf 70926084087873) (lf 1071941381091835930) (lf 286739)) (node (lf 7315234859) (lf 1144021519011135528) (lf 7315234859) (lf 7315234859)) (node (lf 132506252353737) (lf 8412553059507934543912) (lf 132506252353737) (lf 132506252353737)) (node (lf 132506789404873) (lf 1153019921233346586) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5570207763) (lf 3244321) (lf 8707800039481580060704) (lf 5570207763)) (node (lf 2023575) (lf 954873085252239432) (lf 2023575) (lf 2023575)) (node (lf 16711950537) (lf 9371954890327439704108) (lf 16711950537) (lf 16711950537)) (node (lf 69826572574767) (lf 1112510068198965328) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 102815008792731) (lf 3195229) (lf 8707800059272789360708) (lf 102815008792731)) (node (lf 8523341855) (lf 6641584554839210524696) (lf 8523341855) (lf 8523341855)) (node (lf 123710025195679) (lf 9150666026733141884986) (lf 123710025195679) (lf 123710025195679)) (node (lf 2056437) (lf 9445453619753585475598) (lf 2056437) (lf 2056437))) (node (node (lf 4362346525) (lf 107215269134347) (lf 9445777922907221852254) (lf 4362346525)) (node (lf 128106595147973) (lf 8264979100320919928860) (lf 128106595147973) (lf 128106595147973)) (node (lf 64328745918533) (lf 8855473108646722584676) (lf 64328745918533) (lf 64328745918533)) (node (lf 17114816747) (lf 8781370836397368541204) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1105927) (lf 141304224555201) (lf 8117504225823265783834) (lf 1105927)) (node (lf 1071961176664227982) (lf 878307492130979886) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045589) (lf 8412670153098246389800) (lf 64327672045589) (lf 64327672045589)) (node (lf 9150666052579048063144) (lf 1112511164489383968) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10182836931263069331474) (lf 3359031) (lf 9445795903220870905888) (lf 10182836931263069331474)) (node (lf 12953526425) (lf 1035944475614822484) (lf 12953526425) (lf 12953526425)) (node (lf 6376087579) (lf 8412616113201252728878) (lf 6376087579) (lf 6376087579)) (node (lf 140203773255855) (lf 1071977669606621276) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 6241394717) (lf 3408231) (lf 9445795923012080205892) (lf 6241394717)) (node (lf 17248559295) (lf 8412490000317058220056) (lf 17248559295) (lf 17248559295)) (node (lf 53332690051105) (lf 8855464081656258527296) (lf 53332690051105) (lf 53332690051105)) (node (lf 8389599349) (lf 8781532962685419290638) (lf 8389599349) (lf 8389599349))) (node (node (lf 1008894837821505688) (lf 1116999920173121560) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 745539) (lf 9371720695450234617886) (lf 745539) (lf 745539)) (node (lf 1099008067021611204) (lf 806225706689396750) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 141304224719085) (lf 8707745989688981749780) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 598057) (lf 3514795) (lf 8781695098869074690074) (lf 598057)) (node (lf 1466419) (lf 1008913530995081268) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 9298194933431208296488) (lf 134704470204565) (lf 134704470204565)) (node (lf 1126030764565946594) (lf 122057803939882) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1237015) (lf 3547567) (lf 1153030364848504874) (lf 1237015)) (node (lf 4362559533) (lf 1135030259721961539) (lf 4362559533) (lf 4362559533)) (node (lf 68725987057749) (lf 9371810779537410097204) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926084186193) (lf 5682263785514463297550) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 52229017165851) (lf 3260783) (lf 9445732873716808532038) (lf 52229017165851)) (node (lf 97926681115943860034904130) (lf 8412580072309605793816) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101321425) (lf 8486529204579442917448) (lf 15101321425) (lf 15101321425)) (node (lf 16443416757) (lf 8560280120191559106574) (lf 16443416757) (lf 16443416757))) (node (node (lf 1315079681447624738) (lf 1116999920441557020) (lf 1315079681447624738) (lf 1315079681447624738)) (node (lf 7315628109) (lf 8412553054010376405022) (lf 7315628109) (lf 7315628109)) (node (lf 9076843046387410583718) (lf 1062947927880466446) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304358985951) (lf 8191345242015231868948) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 81605370723245044522893318) (lf 3195157) (lf 8117450185926272122912) (lf 81605370723245044522893318)) (node (lf 134152566751380) (lf 1080971125435793466) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101255893) (lf 7084387488397454164012) (lf 15101255893) (lf 15101255893)) (node (lf 130307900350637) (lf 1044942877702815812) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 88520954929301) (lf 3260747) (lf 1062977062656868394) (lf 88520954929301)) (node (lf 8389042221) (lf 1117024662070427760) (lf 8389042221) (lf 8389042221)) (node (lf 1135030266232520916) (lf 9372026952319524274228) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16175194321) (lf 7674539167076483022862) (lf 16175194321) (lf 16175194321))) (node (node (lf 122608365592719) (lf 3449251) (lf 9445777915210640457808) (lf 122608365592719)) (node (lf 8486430125394151096454) (lf 9298185917435860516888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9445746397716005126304) (lf 9372026969911710318676) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 13872528070710259417144) (lf 7305604288900155785236) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 8486285992611741450374) (lf 1135014319085289502) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966972615) (lf 9298239963929923944478) (lf 14966972615) (lf 14966972615)) (node (lf 62129454227497) (lf 806232304564568090) (lf 62129454227497) (lf 62129454227497)) (node (lf 70927023841345) (lf 7231844337501482516506) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1106053) (lf 141304359002353) (lf 8117450182627737239578) (lf 1106053)) (node (lf 1433647) (lf 878307491996762156) (lf 1433647) (lf 1433647)) (node (lf 131956429430990) (lf 8265006128515753967656) (lf 131956429430990) (lf 131956429430990)) (node (lf 128108608430249) (lf 882803943993278496) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10403094675) (lf 3227941) (lf 8560280130087163756576) (lf 10403094675)) (node (lf 3825639449) (lf 1008916280780783688) (lf 3825639449) (lf 3825639449)) (node (lf 1117015867253227720) (lf 9372026947921477763116) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 110620845065368920025317422) (lf 1062963868517138483) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 981886983952629915) (lf 3342685) (lf 8560280149878373056580) (lf 981886983952629915)) (node (lf 17114341567) (lf 8264898033328603856920) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862815) (lf 9372080998813587701818) (lf 140202833862815) (lf 140202833862815)) (node (lf 2056439) (lf 990869989521440782) (lf 2056439) (lf 2056439))) (node (node (lf 6510092321) (lf 878296495538143256) (lf 9445795942803289505896) (lf 6510092321)) (node (lf 14027399365) (lf 9371810766343270563868) (lf 14027399365) (lf 14027399365)) (node (lf 130307766132963) (lf 9298240002412830916708) (lf 130307766132963) (lf 130307766132963)) (node (lf 16846119099) (lf 936830091722571796) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4764917767) (lf 9482770506747171700928) (lf 8781587012478017601562) (lf 4764917767)) (node (lf 12953444521) (lf 1008913530592428078) (lf 12953444521) (lf 12953444521)) (node (lf 14295916741) (lf 8486511172588747358248) (lf 14295916741) (lf 14295916741)) (node (lf 1925227) (lf 1062937480976498720) (lf 1925227) (lf 1925227))) (node (node (lf 86321931657363) (lf 3506487) (lf 990899676335603754) (lf 86321931657363)) (node (lf 16711622809) (lf 1144030866671910996) (lf 16711622809) (lf 16711622809)) (node (lf 14832853203) (lf 9298239972726016966702) (lf 14832853203) (lf 14832853203)) (node (lf 9372026984762365821102) (lf 1112518865231642718) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 121506840682651) (lf 3178857) (lf 8560226107782356140102) (lf 121506840682651)) (node (lf 17248559265) (lf 7379481339386699038744) (lf 17248559265) (lf 17248559265)) (node (lf 70925010313297) (lf 8855473088855513284672) (lf 70925010313297) (lf 70925010313297)) (node (lf 8389566565) (lf 8191246159524894654478) (lf 8389566565) (lf 8389566565))) (node (node (lf 352291) (lf 878296495806578716) (lf 352291) (lf 352291)) (node (lf 1695939) (lf 8855220868584682405918) (lf 1695939) (lf 1695939)) (node (lf 61029808136231) (lf 720654013691068430) (lf 61029808136231) (lf 61029808136231)) (node (lf 9445872513900345131228) (lf 8117459186528457113620) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 221195) (lf 3211529) (lf 9445804907121590779930) (lf 221195)) (node (lf 417811) (lf 1116999922052169780) (lf 417811) (lf 417811)) (node (lf 12618104422856248672326) (lf 9298275998224501112872) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68726792478765) (lf 130853897093162) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5838725143) (lf 3260741) (lf 1062963868517138474) (lf 5838725143)) (node (lf 3959857181) (lf 1144037463741677664) (lf 3959857181) (lf 3959857181)) (node (lf 105180088500219139439820828) (lf 9298113875234985246772) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 13577312605488510992464) (lf 7305577264003856629774) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 88521357615247) (lf 3441009) (lf 9445795924111591833670) (lf 88521357615247)) (node (lf 11953940565911115702338) (lf 8412616101106624823320) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 123710025113761) (lf 9371972920119112007752) (lf 123710025113761) (lf 123710025113761)) (node (lf 974951) (lf 8560289127390813863950) (lf 974951) (lf 974951))) (node (node (lf 1315106070263595048) (lf 878297595452440606) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 7449747535) (lf 8265006123018195828766) (lf 7449747535) (lf 7449747535)) (node (lf 62129454243941) (lf 1112477078823108628) (lf 62129454243941) (lf 62129454243941)) (node (lf 140204578824415) (lf 9445723839029763080212) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 113260302033030) (lf 3326229) (lf 8781532972581023940640) (lf 113260302033030)) (node (lf 1564857) (lf 1144021520219095098) (lf 1564857) (lf 1564857)) (node (lf 15101255881) (lf 9297996777246626889772) (lf 15101255881) (lf 15101255881)) (node (lf 139104396091565) (lf 1071964475467087940) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10805780629) (lf 3211601) (lf 1153051255569743914) (lf 10805780629)) (node (lf 11658900732827557789724) (lf 1135043458626453624) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 1135030266232471708) (lf 9298023806540972556346) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17248952557) (lf 8707556835206096961550) (lf 17248952557) (lf 17248952557))) (node (node (lf 8191210140627843104910) (lf 3187075) (lf 8560289170271767347292) (lf 8191210140627843104910)) (node (lf 44535120453701) (lf 9372026936926361485336) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789603) (lf 8486529217773582450784) (lf 15369789603) (lf 15369789603)) (node (lf 141303956185273) (lf 8559982885914686996500) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 860201) (lf 878300894658461736) (lf 860201) (lf 860201)) (node (lf 14966972559) (lf 6862963506918730334248) (lf 14966972559) (lf 14966972559)) (node (lf 66528037642313) (lf 882803943590625306) (lf 66528037642313) (lf 66528037642313)) (node (lf 70927023743073) (lf 8191075029336124031002) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1335431) (lf 141304358969537) (lf 8781532969282489057306) (lf 1335431)) (node (lf 11142328850567594819598) (lf 1008913530458210348) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430150867) (lf 9150449844055423057960) (lf 14430150867) (lf 14430150867)) (node (lf 136904835899593) (lf 1112497970349654048) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7748434236364146507923) (lf 3162411) (lf 8560289137286418513952) (lf 7748434236364146507923)) (node (lf 8120705081) (lf 1080973874818842696) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867253129368) (lf 8264979110216524578862) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 140203907735783) (lf 1071971067906097203) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 18143888236565) (lf 3293535) (lf 8560289157077627813956) (lf 18143888236565)) (node (lf 12819226783) (lf 9150341748868272947224) (lf 12819226783) (lf 12819226783)) (node (lf 8265145767599913156766) (lf 9298059838636526469184) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2056419) (lf 1071934784022069262) (lf 2056419) (lf 2056419))) (node (node (lf 123705863954589) (lf 878307490654584856) (lf 123705863954589) (lf 123705863954589)) (node (lf 1044949476249747652) (lf 8412670146501176623132) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 130307766132933) (lf 9372081021903331885156) (lf 130307766132933) (lf 130307766132933)) (node (lf 70926889492573) (lf 1062930883167993876) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 13355901063) (lf 9482761497348356702400) (lf 8707854079378573721626) (lf 13355901063)) (node (lf 16174653609) (lf 1135014320159031342) (lf 16174653609) (lf 16174653609)) (node (lf 14832804037) (lf 9371954888128416448552) (lf 14832804037) (lf 14832804037)) (node (lf 7449960491) (lf 107764152565802) (lf 7449960491) (lf 7449960491))) (node (node (lf 99516339658901) (lf 3277117) (lf 1071964470836232234) (lf 99516339658901)) (node (lf 3959775259) (lf 1117010368419266646) (lf 3959775259) (lf 3959775259)) (node (lf 16846151899) (lf 8855274923874838855732) (lf 16846151899) (lf 16846151899)) (node (lf 62129856946281) (lf 1153057309863182440) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 121506840682645) (lf 3178861) (lf 8191345269503022563398) (lf 121506840682645)) (node (lf 581699) (lf 8855247886883911794712) (lf 581699) (lf 581699)) (node (lf 12987084341976450695248) (lf 9298239982621621616704) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 16712114405) (lf 9445624756539425865742) (lf 16712114405) (lf 16712114405))) (node (node (lf 3557105699) (lf 837755297094647836) (lf 3557105699) (lf 3557105699)) (node (lf 1925315) (lf 7084360459103108497438) (lf 1925315) (lf 1925315)) (node (lf 128108608643271) (lf 882803942785318926) (lf 128108608643271) (lf 128108608643271)) (node (lf 1139548161054703836) (lf 8781541973183208931348) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1278084) (lf 3162383) (lf 990879885126090784) (lf 1278084)) (node (lf 1466515) (lf 878307492936286266) (lf 1466515) (lf 1466515)) (node (lf 14967038163) (lf 7379508371979579588652) (lf 14967038163) (lf 14967038163)) (node (lf 68726792429613) (lf 1112497972765573188) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10671546503) (lf 3211591) (lf 1044956066809085994) (lf 10671546503)) (node (lf 8389091357) (lf 1135032458745249859) (lf 8389091357) (lf 8389091357)) (node (lf 105181121531399715324264476) (lf 8855446060660679245876) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 141303419363565) (lf 8559955861018387841038) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 122606352326807) (lf 3391859) (lf 8781641085360360095824) (lf 122606352326807)) (node (lf 1026937276495052932) (lf 8855392002071987912728) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15101304993) (lf 9371981927318366765128) (lf 15101304993) (lf 15101304993)) (node (lf 2023655) (lf 8707908115977032499214) (lf 2023655) (lf 2023655))) (node (node (lf 6912598055) (lf 900827138461597726) (lf 6912598055) (lf 6912598055)) (node (lf 5302181903) (lf 9150449838557864919070) (lf 5302181903) (lf 5302181903)) (node (lf 66528037642343) (lf 936847138716516372) (lf 66528037642343) (lf 66528037642343)) (node (lf 9445881521099734106302) (lf 9445732846229017837588) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 270351) (lf 3490073) (lf 8191246169420499304480) (lf 270351)) (node (lf 1564851) (lf 1008911876090257472) (lf 1564851) (lf 1564851)) (node (lf 14430052505) (lf 9298023798844391161900) (lf 14430052505) (lf 14430052505)) (node (lf 1135039063399415980) (lf 1112503470458011718) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1269787) (lf 3391829) (lf 8191246189211708604484) (lf 1269787)) (node (lf 4362592303) (lf 6641530511643681980440) (lf 4362592303) (lf 4362592303)) (node (lf 53332690001951) (lf 9150548933142830039098) (lf 53332690001951) (lf 53332690001951)) (node (lf 16175145169) (lf 7231844330904412749838) (lf 16175145169) (lf 16175145169))) (node (node (lf 35736342749213) (lf 3383707) (lf 8707908158857985982556) (lf 35736342749213)) (node (lf 5436416071) (lf 6641602571436743295004) (lf 5436416071) (lf 5436416071)) (node (lf 1876069) (lf 9298194964217533874272) (lf 1876069) (lf 1876069)) (node (lf 2056315) (lf 720657307058569236) (lf 2056315) (lf 2056315))) (node (node (lf 32438747504683) (lf 954870334661230632) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583965263) (lf 9150359772062875484200) (lf 7583965263) (lf 7583965263)) (node (lf 108807456308923179341512744) (lf 1112503467505221658) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 70926889590881) (lf 9445453626350655242266) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 873787397950718084) (lf 141304224751841) (lf 8191246166121964421146) (lf 873787397950718084)) (node (lf 16040583343) (lf 1135014320024813612) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 8486403086197690269736) (lf 1744981) (lf 1744981)) (node (lf 136905372803241) (lf 1112503467907874848) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 46731190509587) (lf 3309867) (lf 8707908125872637149216) (lf 46731190509587)) (node (lf 12416622761) (lf 1144024269602144328) (lf 12416622761) (lf 12416622761)) (node (lf 6241869907) (lf 8486367060699206123566) (lf 6241869907) (lf 6241869907)) (node (lf 140203773485287) (lf 1153035865829670992) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 51129237069845) (lf 3490145) (lf 8707908145663846449220) (lf 51129237069845)) (node (lf 8657575969) (lf 6862963498122637312024) (lf 8657575969) (lf 8657575969)) (node (lf 9371950412022486253726) (lf 9150593972437638709312) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 1859763) (lf 8117450176030667472910) (lf 1859763) (lf 1859763))) (node (node (lf 106113677893785) (lf 1008913529116033048) (lf 106113677893785) (lf 106113677893785)) (node (lf 630795) (lf 6862945487022662680606) (lf 630795) (lf 630795)) (node (lf 1099008067021611234) (lf 9372063014101892137072) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 8389501021) (lf 7674728321559367811092) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 598023) (lf 3260675) (lf 8707863086577828479002) (lf 598023)) (node (lf 131953073684648) (lf 878307492533633076) (lf 131953073684648) (lf 131953073684648)) (node (lf 14295802005) (lf 9298185926231953539112) (lf 14295802005) (lf 14295802005)) (node (lf 15906726115) (lf 114357195898922) (lf 15906726115) (lf 15906726115))) (node (node (lf 6641530511650192507012) (lf 3375425) (lf 999907975236206634) (lf 6641530511650192507012)) (node (lf 137451705688242) (lf 1035951072684589152) (lf 137451705688242) (lf 137451705688242)) (node (lf 9224371956933029675162) (lf 8265006135112823734324) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 62129856913489) (lf 1153051258992459884) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302559) (lf 3309933) (lf 9445723866517553774662) (lf 1302559)) (node (lf 1859779) (lf 7379535382582227583000) (lf 1859779) (lf 1859779)) (node (lf 15101321437) (lf 9372081002112122585152) (lf 15101321437) (lf 15101321437)) (node (lf 16980549845) (lf 8707800029585975410702) (lf 16980549845) (lf 16980549845))) (node (node (lf 3557138473) (lf 963877533110681628) (lf 3557138473) (lf 3557138473)) (node (lf 6241787981) (lf 9150395795362336374814) (lf 6241787981) (lf 6241787981)) (node (lf 131407143526599) (lf 936847138313863182) (lf 131407143526599) (lf 131407143526599)) (node (lf 115457138711704186634747966) (lf 8560226080294565445652) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1171471) (lf 3326223) (lf 1071944679626719264) (lf 1171471)) (node (lf 101167217918100) (lf 1008908577555374138) (lf 101167217918100) (lf 101167217918100)) (node (lf 14430036119) (lf 8855247897879028072492) (lf 14430036119) (lf 14430036119)) (node (lf 110016824881924623630434348) (lf 1112503470323793988) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1253401) (lf 3342663) (lf 1044957166320730154) (lf 1253401)) (node (lf 4362444829) (lf 1080990367493259366) (lf 4362444829) (lf 4362444829)) (node (lf 139103322218709) (lf 8855464075059188760628) (lf 139103322218709) (lf 139103322218709)) (node (lf 132507192074449) (lf 5903651735997144842254) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 87421577519247) (lf 3252619) (lf 8781650092559614853200) (lf 87421577519247)) (node (lf 98531217785703672605851654) (lf 9150593950447406153752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17248821457) (lf 9372081006510169096264) (lf 17248821457) (lf 17248821457)) (node (lf 13872528070710259515496) (lf 9445804900524521013262) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 15503532199) (lf 1035935127282958366) (lf 15503532199) (lf 15503532199)) (node (lf 14027448519) (lf 9150593953745941037086) (lf 14027448519) (lf 14027448519)) (node (lf 66527500754985) (lf 1062947928283119636) (lf 66527500754985) (lf 66527500754985)) (node (lf 2105473) (lf 8781713109969049321492) (lf 2105473) (lf 2105473)))) (node (node (node (lf 149538950348814) (lf 3244315) (lf 9445624766435030515744) (lf 149538950348814)) (node (lf 1564823) (lf 1080971125838446656) (lf 1564823) (lf 1564823)) (node (lf 15101239449) (lf 9371900847131911159852) (lf 15101239449) (lf 15101239449)) (node (lf 62129856929895) (lf 1062958375723958342) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 85232590957989897477251082) (lf 3424599) (lf 9445624786226239815748) (lf 85232590957989897477251082)) (node (lf 4228341791) (lf 6198817661073102192664) (lf 4228341791) (lf 4228341791)) (node (lf 105784551419033653416149022) (lf 9298167921729048674362) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 958547) (lf 8191075022739054264334) (lf 958547) (lf 958547))) (node (node (lf 53328528793625) (lf 3506559) (lf 9445795936206219739228) (lf 53328528793625)) (node (lf 7047028805) (lf 7084360458003596869660) (lf 7047028805) (lf 7047028805)) (node (lf 6778806341) (lf 9372026976508780085344) (lf 6778806341) (lf 6778806341)) (node (lf 17114833147) (lf 8117288049742616723476) (lf 17114833147) (lf 17114833147))) (node (node (lf 90068884532266470469812234) (lf 1035935127954047016) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7584096337) (lf 7084360464600666636328) (lf 7584096337) (lf 7584096337)) (node (lf 136904835916005) (lf 1044933530176258074) (lf 136904835916005) (lf 136904835916005)) (node (lf 70926889394241) (lf 990876586591207450) (lf 70926889394241) (lf 70926889394241)))))))
set_option maxRecDepth 524288 in
private def p43725 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b4c08e8ee8a34f094c8d3531f94f22a143f58a809217242c4a488cea63b12b4274531b8f121f6298cc79f0cbd4c5e1c7840aa62b0e542085313989e30d43f58c50a5cb3f64212911e912f4b9444b53118f96089435742c184a60c4c16052ad87460e841cc879f25594c3e38b86450b8e1aca986c53309a54c2e12982c0a6130adc82e53078f321e7c7a642bf84a60afa982c7990f3e425243dc87b015225bc4325303822a015a494c96712514c0620b8722a56b14fc95a52ff831e134a956d2ad0cbd4b862a492e092af255c38152f5874a0e8497a52fd804204c404780c4a5f740c415b90d2a5f3044c00a806ea5ef2f640bd8b4aa5eb0bb407f91b311654bce08c81231ed14bc600c83baa5df133c976c90711dd24e649c897111dd219e427897110cd4bae19c92eb09cd10ce221843325b94bae221843325bd21a64af8868a5d3259448e52e790f64b964b788c891ff259c47f52e388d2145a970c6dd0eda20b293ec4ad24f9222645e8888a5bf0eec96ec6450c861c8a954d2a9056e227444080fea5b74b6489983d922594b661e783cd22894b5e04280a6a5ab156c205410f8972043a949c55125254b4e3e9851aa5a31c2438b87b6a59f483463652cd89ba0eea965c7350f6d4b263c282bea58f0cfc39152c5825a015a961cc0b058a300a960c0f303554afe44b896f11654af629284d2a5530e941d192a8a577478449b46e38aca1b8a95cc565081d4ade20f80c2916f252445b52b5887613a2959c6dd0f8a1aba483c971120d4ac695092af801e01ba956c93d2557476426952a9856e07f2953c73f0f614a9609384d2a547023c25c810ca54304e402b529f8eb21d5428f529d8eb21d5428a529b84f21c7c2e252998dc21ab249ac58503de24d41a55297844201c2440c94911014a5637286aea5271f2428d52918cbe4a3e28e890ca51b095c12a801ea517056c28b528980220172943c15502b20a2249fc1d52329147648c893e8a3314741d88518a50b0ecc1dc85168d371a6c34a83baa45b1d5418a922c8fb31d543ec52838f0a1ec2130c25304c14a063bc874d0fc61a1c3df426384a202dc1508262857b094c15e46e38dc6103a93fc6f3081d49f62a284ea91d723ac1d6524d919623ba15ec313057921464af885092eb49344ba527b92e224e293cc61f24e549de139826f02d149d645f897792ee25d2939c753055a1dd2938c4a7029a03f2465c971119548e630a9238a4df1824936c1df0b8d49ae198827f01e949a62c78722a4cf033c20a8452a4cb1d5428487d904fe1192931c7530c321dd2914c753245149862168722a4bf03bc05f525d83b6089a92dc753055a1cd430f8774a4b3187c91852578e321eca92ac3190d5948f639e923c817702ec27452538e961cac8d6876511f7493447d52518eaa1dfc3ea48f792e623da927c251053a1d0413148a784d61d94453924d92ee2582925c66f0f694926460896592ce2592923c73d0f65491603088a2a487211c4b5426784a2099a920c77f0f6148fe128829d04c548f633587b082df0c6c0b4416b82d609fc0b7523b9fe23f9c1b88fe8a4731cf4335859d0e2e1eba91bcfef056e4162462c7410f65212642488c490eb259c43a523581320392495c953125548ce3a98737245e09c43ba52318ea61cec1518774a45f15ac2e3522d8f161f62425c84b114e09aa492c977124946e613591b910e148ae0f186990b9148a639a877492a3254c4a852278efe1c8a912c75506321f643ed871b04360a22911c77f0f6548861ca840c90ef0e5437b840c908f211c43b521f84a61d543c58722a43b0944130426584a2099290dc97711f548663bf87d6a42f233c435c94910d51ee6259810c84bf094412f47b58f721c1c3da521584a61e141615213852e0a445ff52118e7a1edc907c7170b3d483612982bca4171cfc3db520985ee0c8c13591b9117d169e3ab81e10ae617122d0c5a10e12169a60dcc1b181e1fac60b52079a4635fc4018d82a40b09bc13e81f4a40734d46ce87e71b3d480609c91ff8046015a8fec7430b3947ee40d830f0fb147e609a91f4a3ef02e48fac02100ad47ce1958327051147c622d8364926b23442fb8843908624d28f7c93b119b257c46644558ea211528f6c0210276015a8f5c02306a9228e10b826b1146259c455436786760d9a8f4c02300b1479e17b8305169947960ef85c8a3c7078c2b585c483f701440fd51e192de225a8efc335078a16041a551dd878a160432e51db853a0cc28ecc9491215475e19a83c50b160d2a8eac73d0e45227e421889ea3a71bc420751d1866a0d2c0e691cf91a2224e48c8892a39b12d439151cb87c60f9411351c9862e0a2244cc971113146c68d88898a38f0f9420651c589720eea8e1c3e30dbe10328e0c70311fa46fe4b98956a37b222c46ac96f11a946ee4468971109d46e64bb88a6a36f1b648dac3e3081902d618d877f0169215e4b78856a36725bc43d51b192e22162447c95f111d46be1f28070923f248448f51ad882a114205ac7550a1e20443ec40af815e02d400f51ab87da1ac28d4c75703be0a228d3c3150f160b028d2c2f9030a0c8a352c7550d4a468e0f185caa343467c6cc85e71889467e2e785d5189146762e785d31ab1466e0ef85c4a33307cc0f88288a32f00dc1b551958ad216c23afc74b0ebd2ce614682951671) (q (ReplayFast.packedGroup 6 0x16f41b453fb90d221fa9fcc0bf0e8e03029fbc44b0b520daa94bc3f1252d4fd632093f38c7e1c8a9f8c0bf01821d1c90e53ef8e8a099a9f6c6ef0f5619da9f5c89926a718dc0d79352a7d312c4391864107754f9e31b88e0a7cb238448953e386720eea9cbc3d5272d4f8621b8350a7bf03cc0d653dd89761c8a9edd2710442088c0ac8155250e46641948242a6471eb43d284b126461c8a9ecc31111c94f5e44f886ca79b0f0c9e653d587d601c29e9c42501514f461b893cf8b0a0d2a9e6c42506914f2e10691e8a7931db42b18836a78f0e4c1aa53c5906e20d49e1c77f0fb94f0618a878b0fb949a62ca9268a77f15ac2e253bd901a1eca9ddc3b30ce94ee6943806f00e600c410e8288a76f01bc0188288a76b10fc1ab53b38c7a1b6c33a53b18dda168a0ddc373108a0d240dd93af919e21ac05553ad840647a29d5c88107594ea62bb8674908b0cd40158373108a234c1a453a78c7a1b5433a53a5894e23ac44280fc887b10bc21e8722a747128c08053a1893a133a9cfc83d10fe03ea9cec35d27360d229cbc58506e24e5a9cdc8d511914e662c2837f06954e5e1a585ab119223541af53958e7e1eca426c8d510994dee9bd9388a727162c0d78661257607ea9c8c54b0a35106620c8096a71f15dc9c6c38523d54e2e3e48514a713021408f80fca70f162c04283c5066a013c31981af075a23ac4718881112a233407e81cd014a0d3a9c2c0d301ae007a9c1c08501f946c603391b103f54e0609c805aa6ff008402a464f8e861122326c425078e193c326937d89aa242c988537ba5ce4c429bcc1af03f54dde2dc8362a6eb232425188aca6e704548ff537184b24bf28e2c3ed23894dbe3a1859ea6db116c1b1536b8c6606bc42288eaa6d303043a282a124394d9e1b98348a5030cd42c5837325014d969ae81faa6c7241426753618cba47bc988535f90de25029aec8a111d54d6e08a805aa6b30e341b3535787721aa29aac7dd105d4d4e10a81faa6a3128c07f534f865e1b94121534d804a0d5a9a5c5bb0d594d261d584d2a3e304ac8f849678972259a988c425069d4c3e3e48832a5c7252c34752d9a366128c96c80fca5b746cc251810125b3002445652d389464b260428100a58316ac1af52b392962372949c08f021949fe012844506ad03b68cc824281cf06b407380ed051149c611083f100e5499e1f5803500e947c604780c083cf16ec0f351ad8b720d9a8cfc3eb006a01ba8cec329258146561f792e2930b1c3c987493586fe24d2371c3e30dc525ce1f8931092e3157c93f496f8c8a4aca4b3c3ed2525257e1f692d292bb1d44933495b809e49c249fc74f127d25661f391f083f301440fc41ff80a207fa4abc74f232916ce3a785b28b631d3c2d84349866a0d22100c051040107f602881fc869b0cd41a6434f866a0d3a1a3c335068d0d2e19a834a889f1d4422744518ea211423e0c75123591d8e3a587628ecf1d2c3b347618e961d823b2c74b0ec9114e3a884528e9b1d343e047c38e9a1f0a3dfc74d0f7d0d8619b83608207013c08140fb809e03ea080c04f020103fe02780fe86bf0cdc1af49538ba2467a490c5d1233903f602780fc80cf0134033435d866e0d72472c2532591231e96d83cb25b1229646388a490f3231c43c48bd92ce2392454c9671151211645e8844917722f445d48a1917a228244ac8bd1129221645e888490df22f4437485f917a217a470c97111c120ee4b8883a911b25c444649019242240247cc92111f1218e4a98862928725cc4ab49199232261245cc919117120f64af883c9267257c49948d992be2362456c96f115920e64b78838922325bc4a148e992de2442381c95d0e05239e4ad870291cb256438143ad91ce0eb2471c8e50759238647183ac915f23a41d648ad91c20eb2135c8af04d522ae456826a915322ac135483f915209aa006c83f001920ee41d800c908b211400648419082003241ec83d001920e641c800ca6770cd41bf929b8b024a061e2933aa4df0c14940526d8eae49b2931c75724dd48663aa9218a4670ab4931522b8eae48aa2ffc5ff246548be3ab922ea3f71d548fd52138532484a8f1c75723c547963ab91e4a3bf0dfc8ef436b86760daa1b1c33b06c5465e19d91968fab1d543ea4b39852e2ce2161c25305851f763aa87dc8faf1d543eb441d867a10723bac7530ee91f6e3aa87da812f095c04b45c78eae171a8d1c7572345172e3ab85ca8b871d5c2e1519b8eae466a2e2c7570b8917263ab85c886d30cec1b4436586760d921a8c33906a10d5e19c835686ab0ce41aa41b584aa06d2232c75908c9088e1f882228e2b1c5494d525b903a496a8f5c33923d54d1e34885011293251c48ac94912294cbe1f483ba896312c4997528b87de12b49455345876213a29a1c2190511252e48c894aa6831ef434841b7836e029a99fc3f104421ab299ec6310d214cee1a59339a3de197242ac8bd10a94cde39e87b0a66b156420752a98f3e134a8dfc26b0e0646fc45443a5874a0e8495442238066088c03853338e7a1eda998c15f05114cbe2578722a5b74b6c1e983d522bd4cb60ad92b0a6574a3c3305329913e220a458c26b118e22c2965c833259620d243ec97110f94c9e9938121024e3faa993d0810232409a992c2b718d50d4e19c8352a6470cf41dd5321a64204840948ec6a643) (ReplayFast.packedGroup 6 0xa9c198558984b616140f78c00ab0f0f84205526b854e49aaac2c5570359560e1eb953eab030474abfc08512b555f63958762aaf7143c637c31b0fb52dee5bd85850b163d5a5bdcf250b063c8a169c2df05ca0b4c6584b7996f2319c5bb82c516f5319e5bc82c9059e31525bccb7918a60b6c6334c63aaf631dc63182c518dd55eeabd8c6705a23152abdc2cb05ba314aabcc0cf24a5198e452892c8cb7196c1ce8662aacf0e04ab35577910223caabac25b1d9955ce36b94fcaae3224c0e3556f8696473e8e781ceaadb1d643a98492aad7035400f4935866a24d2ab4c4f50f8148260e99208aacf0dfc1bc90f2983b440c0a68f1c8be717cc60e54618e5a5182ab2c965129d558e1dc83b12ac31d5c3aa86a89ab300dc1b34c23823a2dd2610c601245d17ce6108c230be6179461e4c23984231242f68d8c984317bc2fa85e91875307660e8c211a9217ac6ac4c218bce17c46a54c1d9842308c2f18c1caabf004400780dcaabb18c41e788aca52b1f2494a555b806a2562aacc8cb2799555e24e83cd11c15556016835eaaa71e141605551a3b2135a2cdc1630b360064037554f920a134aaa6c4b30266015c275801129b30444a6c810caa970f9420555498f7a1402aa3c883113e07f2aa2c01100ad550e15581f4aa8304bc3dc553f805a0d72a9ec561082154ee25c81530a2d54e696980ab05a21352a9bc79f09a954d60118352a713128c9c443f587ea0fdc95655338ac254c61ef840aaa5f242c26a406580ca018c1d2552d9176243a97fc883236622e448292ff05d954ae442890eaa530adc47588a103f9549e1a4890b099d54961de8348aa4718cc0ff552180560d72a8fc015096604cc08887b929b213aaa8ec22d00b5546e0f185c4a3f71dfc28491faa3931c6c38781e323911e0e3c08783077551060129440aa330c143df55178ba2255a112c2252a2b05640395513893a0efc4575511827213a2a87c55b081d54363968764aa170c24985550983460cc29eac03527a9541e833879720d9541640783190d3a4862a81c72b01ca490c3b1469b8d361f5aa80c0a301c90b0608382c0a9ff53fc6118c1f0ba23072a7fd4ff0bd6177c6a354ff9aa617546a554fd8c7a19daa7dc77f0fb153e60078366a9ef1bac20452bd893a4af2a7ac4ad07da0eeaa79c6db07e21ab2a53c337294d53c62918400a3571f248d554ef8bee210c46e54ed86361f72a75c52f0d821002a74c41d27e5528e2aa94a2a9cf18bc3c98676a743148c9d054e5841a521aa71c20d29c304cc02d44ef89d213bc24d8793115a537e49b865ea9bb0ecca25d2850a2a0c6c3eb41b38366075c0fd5293a8964a4aa6dc11109da536618988e4a9af056c0d553db8dc24f6aa6ac3b90ce9534e25984e8a9a300c48f954cf8a864e2aa66c02102760172a65c42d08724fd2a64c4b9298f04c494954c582724ff2a61c4b30221530607980eb05114e2e1f6938aa97f0eb48ec84cc825704ac0a99292a97b1d4c31353f38cf619d43c093f2a977165c9d354b987de056c037459b87de166aa5bc20f00e552d60a981a8a9670cbc0d654b1865e0912a57c8ad11d952b604284a326d552ae10383c10d8a18cc2c1865d294252a644a8940a94f4b043189474a94b1f2428c54a38f56139aa50c1af0391527e46c88f0a93b128c47053a5810a4e92a4dc15b24e14b7e19d92dea933225c8eb5497897205c2a14d42907754a8e0b192a2a6d3008c9b454958e8a4872971d2e3115d524e9d58100a76b00849da54918f0a4c2aa47c43f07260d4aa46c57723d5522e8e781c8a9130bf4451548780420162a42c1e9047d4f9e1ea93e6a9074d0c0b2c16500dd52062b58722a8ff1474457547d87de01baa3dc4b7077551e62c5834ea8ef18cc456547591b2238aa39c45f06c951c6010813100ad4ad6256813b25694da6047936925f951be3e486a8a8db04c48ff5441887e510296fc3e925bd51ae31981faa8cb0f0ca328348a8d304cc02b5467878610949e69465921650b2a31c7970a66135aa30c2910ec1517e44b834aa8b712b422d945b077651762b8836aa8b7116ca2885c506d551664748904a8af13ac274873f0f021c8aa2ac38d2359514e256845b0a7e0dac34f8514a8a30cec1c68958a89f0214a0d544d8f160c543eb48e7923e239aa25c313022151261068058a88f08548d84593897a12ec2c954278672166e0b184b900de01cc1dd8015043a509c08945938b26166c3915445a3b20eb242ec94b10b9510e21b9441870a0d4aa1fc13323fd50f646c887ea877220400654398a7e139a9b1c4a32836149c8d99362a86f129ca1ac3d911594d0e037934300e150ce437890ea8630c4415f542f82ca059c1445343862e4d0aa16c527274150ae0478110a8530444a13c78d057d509625684e6a847118420e542186a60d542c8843ca83f0a243b9862ca83b09bc0b6541b828e506625380fca82f155427341b7836e20e2a0ac63703f54cc6018803305114b061ea92c091f3058499844ab8222058447244a9895212ac21588f911cd504e20a8451085623dc47e5411862a1e2c15f540f887e0d4a359c6af0bfa1acaa06c0f101d20a22997c33b265d502e01c8288a8130214054540788ae1072a02c6310d0a1972a01c63d238946b61f491aca803149426653ff913e2102997c63d265d4ff6106805a86d3))) (q (ReplayFast.packedGroup 6 0x42d431b8051040608b49ea806d21f6053c0d78337005647e480a8fa7010a0adc41e889b03fd066e20291070336446429495db224e444419781390359066e0ad94d707de08cc03940538bf2447c37a9127080a441c03e906d16a6066c02981390f6a444485a82050f3631f20cdc05b080a441c03c8f2500fa41b45a9800f033617e488f86e1224a1bd489394b922321ef40108fa7047206940a7957b202a04745ca419b83360684a8e806c96a7101488388db00fa41b42fc911f0dea449c95087b522221e6c612804316a6251e0d080568bf3101488385f9125f01e479248df80fa41b22fcc5cd080a441c03e906d0ac61bec11083f100e201cc007807d20da065c02b44058d6a1bdc37c86e7223e449c89285f9125e101446f820f04662fec792821d216a18dc6178521224a449c2b095c10aa641b488c87db22220f643de849d0d2234644a381812bd930be290837921f600d4ae08553223244441ec87bd185d2fee49780770ac241b246fc92f080a17e437391250df21bdc88f88db17f6345446f82392bc641b40d1805a9a2b0f541ee90fb2bba3c925fdc37921f657742b08b519e4a01dc83648df847a080c892911f11be43ecaee8f2500522fec68a885927d642d246fd125224e447c1ac85ab005657c446f885f16a23c9468a8bfb80c207bc5fd4d1580ce085485a4b51a35e01cc019957b0b92307c68a8d5700861f9c3f68b511aaa354c1579228985f12749a3492f8bf21b9c89286f9224e1ad437b892f0f7a561c88c492faa6243ec892911f06f20f542d595f111ba252caf745f98dce449437b911f0d6a0db41c490fb07aa16acaf888dd129657bc46d86f70dce1be489384070bf2447c1c4912521f616ac20187eb0fc224bc2f58c2f157e35dc6b78783247930be2e187090e2e15ac3d88d74925f447c89290fb0b5630bc4fd8c350b861e0c38487b08bf31b9c89286f7223e17e42d595e68bf30db437391250dee447c35a81ef0bf224bc46a95e72be30f5498b55efa16a18dc34655e7871243eaaf2c68f129b22844a655338ad6170a46dc8db06da579c88386f7223e579483683792a6643eaaf5c5610815236e46d8f252bd64444af391070dce449437b911f2bca41b411d823703d200a402c805b004204540968fa7202a021412d84a310ce037c2b081ab027e03f443f88d9258243ecad6c3df2b59219e0258867014d236eaf591112bce441c37391250df2449c37b911f2bca41b411883e5235e5774039815b004e43ec09f911925820f54aed849d0f7a236caf6c9150a0157aeaf2906d046e4e02426c84d0095579eaf2906d046e579caf4c3bf27024442af3c23700b608c403c8f2527aa43ec015837707965794836823b046e07a435a8115270204b409a9111216a40547d382b725a621fc440885111e6012c20080df0a42576ca6b9118abcb579403e9106abcb08dc11895e380ee3c94af0d1af2bbf003c02c55dd806a46baaedc5230a4a441c37c9126abb3158c89355d7874e00241d495d1056e575644195d3913e07faae8c2b702420402ae7c29f04bd573601a91acab3718dcacd534780de01c409f820f268d572e1f588f511da252c474850109fa04fc225807506d6083c2d48692ab93065c8cf55c7879e0f3488d48b1879e0ef49e6924d29d50bfe12582ff11614a661f8822125315716375840cab87013c3198209056e0eb44578881113e04040039522ab83151cac355bf8946046c07e55b1824e149c954c49d078e4aa2a5bd1b323c203fc0fc813f296d54961be9524a7c30e4c9f041b38366255a204c553081156961ef85532b594c5e015835e873356947e195b10aa60e64ad28fc307924c5a8cac54108150e66ad28fc32b620f242a983992b5a3eda1ccd5a51f8656c42a98fa907920e641eb83d31db63f54256840b081e0db41ca8fdb2b7e107c8ca846909020d240b3851511a214747ed86b51f5256947e183c907460e6437c86f11fc61f5c7ef87170f0e16048fe83bb0cb22b543fb8abcab7f56947e195b10792103c35a83d31faa12b41d1839909ce1e4c3788fdf23be1604adc55bd8692242c26655bba98206aaad8d5a51f860f24ad88fb707a63f542a3840b071e3ea41ca8fdb081e1ad41b68fcd07460e6437c86f10b0a3f8c7ef91d70f2e56e6468851d0cb156de2af8410ab6356c47ea83db1db600d4ad28fc3079256dc1c4836508ce102aadbd5b11faa0f6c76d8035079256947e1838906ce01c4adb8fa906a210348f1c5fd23c556dead88fd507b63b6c1e4803500e256947e1838906ce56947e183c9081610342af86f12b720dfcadb55b99f9a3f8c7ef879703c656947e186f71fb6478c2e285810e121c5c3d78d4cab6f1bdc7ed55b5829e467aad9c38306a556c6ad28fc30a8e0e24ad28fc30792102aad7c095083956b61c4840aab57056c8cf55a986760e144ac55a587a23b6c1e58fb707e60f34ad2919f02b601f47c34347919a0d1aad3c20300b1528e25694a2a91352240ff55a59f7a0f3c7ea5501851e5402ad1c0cf0f815686148876286d300e41b4540b806e502aacfc31b0225534e09994d2ab3b0f7c1f08464ab371ef43465599857246faacbc4ad07ce1452acac02306ad0d761ea835cab2717a43b2442b882a10aaac8c30d02da09cc1984af784b62bdaac7c569237d563601a83eb06c94dde1f49376ab17) (q (ReplayFast.packedGroup 6 0x57c9a1569191ca0442b47c6ed0ce55a361f7816300dd5a2e2a984eaa7bb12f49ee568987be0e24206568788b21c8ab42c3ef02b601cab41c08f02255a0618488e4a9e71c1c38b85a2a76f4a1c9db51a984420fc431e94f3252e1abc11f824100e6035c18d82a5235159fe3ac80d9051152f63ab94bcacfb057c8cc567b847e090415281f4a6830f649a04d9b8b561af43de8d9aacf31cf42d15677893a553eb16954eaceb223c0e6567381a24d0aacdc5770f2619ea617c121185d48261499208a8430e4ca105393840e4e4a9b0c3c726c14b6602792d8a95f0f14a574c6787b2566a169c2d318cd55761e0955caa070a6ca815369a6d25652a89c3cd2a254f9e02893e6a9d70f3ca75536382364d8aa29c3e728a5509e1f794268c9b0eac326553f87ae54faae8c4a32ba157f63fa95fcabaf002caeb55938e52564a99ac6f92669542614e9508a9e70884a794199861a0662b08c5cf2c2155561eb9554abb70c04aed548f804a523aa3cc3c528f15436148950c844b0fc41125407896a501a4b3c15312cd4b4e08f92d2927f175449f5339878a4ce41a556718e82098a919c737246559be1d98676acdb18dc0ff566b86e24b02b33c38b2ccd59a61b9834aaccf0f7cae256658aa61042b31c3e123a559861f0854f23a5597e49b8660acbb127427f565b8a4a5522b2cc7d90d5d256619d8958a747093c12593a2a4ab4954354415182a20c940d456578ad6180c8cd5655804a503a006c86b0019594e011805caca3038c053564fa7ae029ab26c3cb06ee4c5ab25c5532a9550e62569438ac9349342005467824a519ab23c541081d59161f383baac870dbc8eb5641821a0ec4037563f911e226ab1ec3952b8958ee8cc8244a6ef116c1c69376ac7312742695637806a5142963c33d258d58d602c95dd87ca0e24aee822d0819536e09984b307ca015ca14c01100261ee40b09428a98f04ec04784b329b6531aa27c117289d4a8e09892a2a813045ca04563387561972b18c0352b5158be1079484a36b1b9c8da562d866e12741e988acac571ab4355831b0c8a58a628787d8a9570e3c8f554a786f2529a1a8c57706a14f860f794aa825712e409545978b2e4f82b13c6d9071e46d2b12c3910b2e0d52b11c49d09a958861c1961f87be1032b0ec6f10819522ea45834aaa7f0dcca9f561b804610dc1a9449188b61242b0cc3e1081d585e24e9434a5370cd494d437586ea4b02b0ac379258135be31886b70cb91ac61f08d6e83330664ac546ab8d620ecc3555493809e0adc31b9492a553148caae890525511a9e047810a8d471a8c35383baac2713dcad1561183ae1a144ab560f8e5217acb06c2990ec1582e14c85f10ecd582618b8226ac0f19f43df55cb8602572ab02d2750e99580e2b0840eac03033407255ef8e5a57baaffc893108157f639385f10ec157ee14e921d8e824872afccef5056e3b7aad0c72d2b4157de34387f10efa5462afac3190fb51de63bc874cabe70c4435755efa4925682af6d1e1236607f40fc83ab000e0402af4c2951302579e4248322abc70a0c11355db8efa1d32ae5c77d09f21d32ac3c30d0661556e1518264aaaf0a8c39d921caa6306bc0e3551d8dce543a91fc747017a48faa57c2070c6e08549c953f786964fae46688e28d271a4c4a484fc90bf217c48d536d88b614529a3c035003d4cb639192dd067e53d2976c4a3056e574400394b6a5b70cecaad528b87d600d48cf8365027e112c27f4d6f8a9e102a68cc3ef2659237e41281ac91b70a8412f4405827e56fa029c053080a441c46d837721f5236e20291070676014c1b688df006a256488c83eb06ca117c46d8e6b1cda0e0488f86e10dea449489387bd008e011403e806f268641b40ac80f30fb62c6a63ec03511ea572c4a583ab0d19237e202892f220d17e61f3936c8337116cacb4053880a441c49790b500a2237c4778405220e01f48368d192222014c94b94b9224a446431b819b1aae0cdc87d40538bf210148838d1922220efc03e906d216a237c4768c7d00a6003c01a8055072e045409686e1202a30bc89245f9880a441c68c9111077e01f483690b500a2237c477889900a6080c11685f927aa005487d8397035e0cdc37091250c6e4f9c6ab81ff0936128c88c82b3202a056c0894d19880a441c03e906d1a324e026abc3bf2aad066e85a819b11be23b447488f5129610148838c7d0d6a4f541f5919f006a083c1168221027e053c9c09125202a444431b84a30d1e4fdc27f419b880a441c6ab8f2500fa41b40cd93d52b5608b488c93812bb644426abc40500f2441a68ac02d2581237e2029107125e101488388df1a2a10148838c7d0d6a066c20083bf2bd2444468cd2a1001e17e20cdc0530a42066c2908405220e0e5c23b86f5224e14bc29491112516446268ac405220e31f435a93d5006a08b403e906d29724e04af491192222576c2004c7d879e0f441e591251e4a2a3487d4c2f809e0adc31b92da983f03ec0be82ea97f74bb42694b95a1f64494546c22127a9014e2029107125e236c202910700fa41b40298a8d001e00d401992a121f62e5437a86e5223e44942e481ef0b56307a5cad111224e1ed43cd852f1a852a3685a8051080a441c03e906d00a61ad494b94b9224a571c88c86370bf24e04af491112bb612745468b53a95e10022fcd297224a) (ReplayFast.packedGroup 6 0xf8c35756658dee0e54b325809a33208fac03c1ef294160162a9840eb0071bdc1f29220a83f4664a0f561fa932417a379c3950de50e2e1c5961eb0030e54bffc5470821470e1ca91c2affb0e2420457fb8abe103abc1c2512f055fe62a4938aaf331bd4bcc57f7856e548c00380faafeb1e6418f82f0afe7034407a57f186fa0dcc89a57ef86fe452abf6c58b2df258fca50571d8e0a1c3c3aa971cafd712349e257e99d6a3adc94357e78c62160435b9338afcb12fc1dd57e3912e5052bf0c32f0df20902befc37f06e64302be7c6e72c055c963ef97cf0d864592a6bc7992e49056eb42821d0a96056cbb194b900660fbca6093b70652535abeec58b2ea95f6e2948400a2970dcc8a557d982a65e72bebc58b0cb95f561ed88acafa71e5cb9257d1919e21ac05657cf8d6e1ae48b357cd84b62ddabe5c15d0a2d5f2638c87ae86cb00541b257c78e220a229bad3752799118ea05846306d55f163c997c0af8718c435c8658af83156c27557bf8c621adc32c57bd8f32196abddc7550d555ee624e84ccaf6f101c37d551d87c65472bdac13f01f55ece1d8840cad230044b4857b18dee54f61ca953caf5f162cb8991d6ae4b1ae4b9257ad8b165bde35c96f6af571d4c3aa8834af4f5e9c0d657a9a8162562addc1572b755e9e06881a88acb1be42b257978c621adc99d51dd8c664772bcac6f507d216e4bcb8d592f2a4662bd2c6310d76197abd1c6310d761972bcbc6f52f2d4f769ee81128acb159420857a18eda4f12bcfc8e5282220cabcec45b07ce145abcdd7930e7a18b2bccc76d0c595e5e1f485b9235a18ac6ac80390ede0a24bcac21f0f961aaabc9c62d0c5615ac2d257918b161982bc7c3af081d498621c9260a61b1e5c98646f38de656da3e6c7cd106950962a09424af1b1aecb7b578b8b16421ab1cc5272c715e2615b95ecaf0f18c435b91dc8953128c25457318eda158c41a5537884a1274a9b5623884a588a046c08d2e615e161e996a0aabf096c63254a591f2499a31ac5492949129631a84a51159117622e955eaef31cf42d256ff879e5de236ec6dd0eda5bfabc1c29d05115e062c2948aa5371b1494d577f8ee6125a9bdc4a326f55906b2092c4aefb0f64b50577baece54ac9c457798c621a3a947d28f0cb55dde35d9706aeeb23248eb57738f6a1b1c2978d7caee34f344859766aedf04fc8cf5641801e00440a7812d2c815db620f85212c925492bb0d1d70b16082cbb0576b986a010c5b05769826a06b2bb3c4a3084a047c267576592721002bb1c7590eaa1462bb0c79f2e255d7e4708944aebb083cb42547780a251da9acc3eb26b153c61e694f0aeb7204c90c57598946570ababc753092d317662e95cf17e55d46071825b02465d448e852d78232038c12d92d6aeab0f141a59753a3de1982b0bc6312c2d5d4600380a6ae9f18041b5574d8c620f54456574b8c620f544705749a79a485c9e957478aaa13aaba2c38d251510c618787da812310c4048552daa5a0bc2ba1c03102d94cb63d187a926594bb609092ecae831b14104933aae7f08241d2573d8c6658b2aa8d3cd084a0494aa888ceae771e3416157398b820daab9bc1192e6b0adcb4c5733823a4b22b98c08f02d902460489406ae5f0adc07f54538676514aa1ac05128695cb622b938aae571ea4273555d809e5572970c79325c15ca62d49727806a116c1b557258c62197ab91c7cf0f215c8609d84eca8a7514ca7a542b826250aa493c943124e24fab8fc52108015c763db882eae37129cae1571991a2227cb7c5499a9325be2b8bc163233d5c5602784a727ca13faaaec4a32ab95c4e468851d0cb55c4602793a4ae1f162ca45570d893a4aa2b85c4a729254e4e3199392ae13162c99c57078b165bdaaa3d54701f55c16244848309cd5c0e0c7818b168d5c063cf8ad8adff1f242a48834adfb4b7435756fb81a20a22b7cc633040e4de2b7bc63126715bd625181212b855bce25196daade3062468e56bf87d65afa9e9c11b01c602149e952f987de058c97c56ef8f32197a9c1c11727055bb631994a12dd752a433048bb91762502b74c3732261531e21d94c6adcf034404987b8adcb58b4b71c9052b614b863e492e0adc3024c08956df826612cc276487b81c6513c08b808510f55b7628e866089ff051c25384fea52356c43cf9290adb70464ae156d5824a5b52b6cc7bd1a715b5e047813101815b56212942cad43013cb50568389725a0ab69c37d06fe0dcc89746a782621a9ab68c3b109da11ec27556cf843a01cc1868240ad9b41548658f8f28ce4322b65d1a307161712a1bd05920be50dc7f2416580620592b64d157282a4322b63c3b90ced4ee69dc82832d8b00cc9a156c3843a01cab60c035233e05549a156bf8eae1d6401a836aad7b31b41ff8c6a82b308740ac806cad774f349739388ad730f3c1e69172ad6f0ca40f98244a3530884b4282250c7a0fc436d86af2352090438d832f0fb15ad67bd93cd20e95ace1e783cb20f95ac6287851309255abe854852921355ab6291852f21395aae3ab836aa82b06bca0a56a98ce60ee427356a7a0c214a482c56a5879e1afc20056a387aa5482b50c4a7115950d624e863728695a7e015966aad3b0f3c1e5913cad37128c24e9028ad33129c0a380fead2f095c1298110ad2b0f3c1cc452b8a5614d48ba569380de)))) (q (q (ReplayFast.packedGroup 6 0xdcc19b9397010e083402d805902660044b178c6b06962344467889f10d64b5c7c7969f840a6262635c1150aee59f47c78fbf040a0adc376987b0cf622743c9921509c622dc176818f18d559f602780e304b6021443381b9001958be015939706e63da48158ffd1bea096c37681af040a4744a6d857711ba19ecb5187ad09ca112ca6a4087a3da3a3c7488e931f82458c86780e30246096c02881af040a00348e88081010a16342bf902d096604cc3dc808702220c4c44d88e510d213b420f80ac983f096c04282b730f6226c44e8869110222dc60f9880a9df128c15b88eb114261ea41fc3730b0a16ac0f794ef2d3d0ae612d858d0afe0d140438211a7ae02b2043c25b040a61eca0a82b3056a0ae41088086801b0034c4040878102021c04181131286057c0b0883f23320a2c0f6825f01ea2c1aa02c4ab066e441c832802b041a42b402d805900a206bc00780211f3e501488090651f3e038c42691050dda04540d78e5b027a096c102968d220639a4a6d886d015a1324ad3820f282a226c44e888f116e071c17881e9063a0912ad3c241047e01b4186967ca9b706bc449889f038e58bca0a4e69893a18dc02883d5066e62549b28793041e39a2a02c133201a4b5c042800c9cd359bc03844ab9cd212ac1ea94db07ca0dccc4d91d71192235498b802110ee569ca0258a18df2103ac4fc79f312962760d786310a3a224c44f8661039a0b44c3d5899856e61eaa6dce690b160f14255863107aa19f48f6820b06e6475cbaa88d111921e7c28e889f11aa536cb6457d3926e1972a56c187101539a62558e6907aa52b41f291ed004247d443b80590262080cbe983c7221e16ac35b837903de160ca779316afa70f5419b97d33132013c25194a72db642caa53c02b07aa529ac4cd0131ff207bc2c1879f2dd95f4e318910f215e1adc2c19891300d5e2e3cc983eade70f1cbe954ad87aa0cdc8f690ad22020f1c093879f312a440c95196f3201912ae25594ad2f160dccc4d83e507aa475c46488d5262e21dca02820720b55e2e1b9978aa95b6264a56589ba3be4e6cb4f589987ca0f141ea887706e600ac8eb93971192235498b9405040e5d447ca5405a3ae234428e858b078a18c499c96f7280a1ad4a4c840f0abe43aac41c7972f8556660038200a9b7501498b5429a8d212cc0999428a95b4b041b99898a5830dccba844ab895639a683283e510ee39968358e5d8b561adc1bc81ef0b0653bcaf844ab89560f9443b8e5d1f163e94015837903de160c96091bd30e939761f28877066e399401580e3109a443c1e390b3024608143cf8e5d312a166c88b484d86f22132732c3372c960db41ca94db0056038c42690b3040a3972426c02b03de21349604e5d9cd23994859901304264b5a45dd7f51176196a255c3371f3e00acc4184aa9cb3127410793648b130f1c02894ac895712ac88083c7024a42b472e8e590f3e084cc4a92d7220640342bec3ef0b3512ae85680e31cba3964091825b0426620496b80ad0102403420f84b3026613b425587b88427096c0d7805110da2194449889f107207340e396f92cda021c041857d0b1207ac0f682132b31625e3cf84d6af170f14324978b23ae2344464989720a95d468eb88cf10d6162c1e2820b2ea162661e2858b23ae3e3c46888c9312f5264103851d11aa5014af85895a86a2414b1c58938e82099ac48d4a90cb9623e12d82b716f9623625183c72db55c7e47a971eb117096c15b8cb69237221448d5889ad1a3faaaf2c6372bca50529f6c3b327d9621e2c18bf2b10b282c0e18a18b107081c856588182466202640cc5b17e2070c640588184b6029ac3fc89d010a0adc44080fab0fb22ecbfa587b835e59b2c3cc4a7023a0adc0d78637040a5754964587784b60732c3ac207294161ce10497f6b0e30f641e1849d010a524a6f0cde11bbe0a22c37c58522ed61b609e854102d905961f78164b0d74264848852330d31094c33c49d2a4d5fb610397ecb0cb1c442d15863867e0edc33b96790ce9618643e89130a01517ea2f9414b0bf0734c2ec0ad191721ac4484c898d82335a5f9cc8917e6177c645585b8cee19ec31f85a2a39f4f3c2c291cea7e303449f84eb99d723aec14458598d925f6a92bc70b24ad19e626e8678b0af1dbc15882670e0e1d049aa5855865e15740d658539c5a38c41445851a92a487433d406b876201ac089584f92961a32bf1d7e3279d14ae298852ab09b14cc8a8584ba0aa42048419435211161263d898478e12191ac22c3b1268a4a9c2755843875607fac20c06126a160fe18f82eca92f525c088583d835e3c52c1dc1bf0bf560e6216841cb06f12b4bce58358a8e598ab5ec2b72d7960ce8d1862a86cb1eb433a93f5071a11641b294d48083071c0008041014d60b6138982cb0630adc1d0582fa346189ac16c26f044d60ae3bf87350f6560a61c6849087430e841d181018202001c0ff54f7872a0f842a394f6b04f21e407258258f364af2248c54b0921608e0a38ee6b0430f3c7a9581f8612090ac0ec1471ddd53a63cd84d6a63b150498e54d5a9aa53a2c0dc7a10e45606637693baaa930f74253814d2a9130c66188c370fe2303ac0bc30f0d5d603e10d980eb02b18cc318905eb0271d5c3a9862ab0231be4adb580f843e0a22c06c3e50dce6012b39d67300dd5ff61ef97fcb017) (q (ReplayFast.packedGroup 6 0x3a3615c839f068a00ac189837700b604cc10281af077a4e5c19b83590cfa096c04391d11fe63fc42bb86ed1d2619ec62f84e307fe316a189c37700560f5419b8203041a41740288637035e021c7f9857d21320c4c83691ff026642441df8523093a355c9b288d711de5934342840086270ef41899091025261aa189c3bd026651a42598011021a0444746831311ca1b042758555214d0d1615c83c1073e0cdc0158377068a39749f1905b1f0641ac028820723fe008c08a80871fe251a4a13908f2e1a425a1a2c377078218c419b93e3068a3de47bb91ff00a2081cb8f8f7f027a1e7ca1397a524123e02b8fc37727c60d347bc434586ee4f8c01583372e3e47a48288207068a5db68f4805b02665cd2b8fc37727c60f0435d82032e3e0d14828905723fe1e7c09e97a5284e147482c88f529e10d161bb93e300560cdc1a281af1c1b096c7068e118aee2d6a706c3c12f4652a40e64345835e01441e08e0d1c22419c12d812912721e7cbd28937127624f48f08839111e22dcb7c808306895c7eb8f834d20a15c7e101837700560f0435d83d5066e5db48ff80572e6a004425981110f720acc189987b11ca227cb8f84eaaedb080c015833702660d34b9ac0871fcd4f8e1059776a4131474a894e8d896604443dc831311ca13b4bb684ea9d070efc6ab88ef29e115feb46813c895316342bf84a898d70cac41b4b578aaa316a5aac20528bd0e7e03e82b9873e0ae45aa8dd91f7e397404093cb1f812d56635839f05720cdc0718b5723fe47a408a820d027a509c42690cd22c6454c5aa915a98d70e7c15c83370056038c63591ff23d204cc101884d219a021c8154c6b873e038c15c8b5781022134746439f87aa0cdc7be8e191c3a387c82a802b0102014431b81af23fe008c8f4811504060834843825b010e3faca1394692106420424e83c70f3e5d349b2936b126e222c45980832de60d160e3920905e1021e0d78051010d0ae619b82b91bb202041cf834506da586a1cfd1e9041a3f048ff81151f1e3eec09e83c70f3e509cc4a8fbc868b0ae46ec808123d208347e0820323fe04540118f8f1bae04cc7b482b730f6226c44e88d9110222dcb51973508963ef41a2978b1f890d1625683ef27c6150c28a878728410ae615c834506da038c1b98e6923fe47a4a9a91eb022a080c106841f0aee04f4a13839f219e096c0d7985e873f096c056886d10d2224c48481cd035e4324ad890ca868b0db41b9961b1cd10ae615c83451cd247fc8f481150406083409e942701c62d5c867825b035e2d6c2bb81cd112221ac1cf4b5b872647aa5abc0e304b62d6c1e38e8316ae43225adc33704b6038c5ad90c921961e7c24e9639120a2424ba68869000a029a5adc33704b6038c0158051035e00341278b57873e00ac1ea833710ca084c46a874f262d2d561e3989e868b0d045aa84ab06892d561a080e305721bb40408757050e09d438287130eaa3a1c07a8449084a1e965aa8b5b0d062d5a15cc2b91cd20d3621b834c873f02b420f834d872654d215cd82f0f4a0d14106805b02660e7c1cd8123069a0ae23d2d82f068a083402d982f068a083402c800f01c600ac2e6833702661e941f78071041e60e46fb8e41040a31aca2f5839868202023d2c133041a016400780110dda0d04c2598390dda00ac1d898192cde15dc2c785950f4a13941a588c911a6235442a96a30096112c0f4841d047e091410e833104ea09b4391584b841a0164007834127da60e6b67806f02da0a1c04043459d2a0d12c17c34109555b36be88348ad930254c1c544b876614fc22b944aa9070fbca4156758dde59d2b54c549278153ae02181c6a99715543d596a9299619ca49cc3c129d624e4b79567d8eda1892b3ac7ab0cf558560159614ac5f051ca2784a730c122ee091825b04161e6445d4e9384ce1d147495405855a07d2749d55704ce097c14f86270e1209c42e54e8f9296319a734ce5f010312aca028081068a0084a24870387aa0cdc8aa90cf0786014431b820528e253bc816434581020dcc19b867d068a421c7be908120aa08341e18425279a01440d78059108a232400780853112612a1a2c08106e61c0c106805b00b2003c08a83730cfa04f4b4696cd035e081473483c31f763a14071825b109a454c37695a729b6083c43696c9015a226c1a296749cd308140d7968d00560dcc1ac93971d1e3eec7de8fbf0dda39a2747c205035e19f4071825b23a215dc74788d1119e536c43586ed015a10948a94e8fa79a3a148a986ed3032569c33a96930c7e07cc3b9982e8e073f048aa80e3024a10949e688cf10d610a612d80ac810300ac19b91ed0102421c7be9055041a01440d7820500b604cc7f58087810a0adc41e889b30f502068f6808707360e7c040820d00b6016408a8133001e0ae41a68f8f040a0adcc3d889d110203fcb9a813f28fa3ef21a6c02b06e60cdc071825b25ae0214b3e886510d6219c00691b311aa233c0f581ed049a06bc0d892c927065a8c1a68e3f0576050417f8429082a1c0a15cc02b06e63da47fe80e304b606bc102884d20561bb4a6d885310da012c05681e9068a08fc0e6820f11164784a0a4081810e0e7c8f6802b066e3a3c7488e931f82433c071812304b606bc102884d001a458c0408085205a12cc09982b902220734159888b23c261ea043d1ed0056) (ReplayFast.packedGroup 6 0x3302a07c38f281d5b261e196d4abd70e3caf556c180721c0a350c6a103c61c0ab53c7ab2e8d5a8e2328492ad3315dcaca5653ab2a594c33884eca69f08849a756958ad610f2b22c4b906765912b48c00f00724efc1aa519587c24652ab9c1630a355206908920b06ad4c3e2a8930e8daf12d425b83b907da1f2436b95730cea1aa43d39480886754d421995a6a6931b642074b8383c215cc2e34b7da69219825bcc8290c221dd2493c5f128c110663a78569124d0b4e5bc82d308322df41638b7e88330b641668b8281a7034c20c8d1f0fe2360a20cc7ef100e34f2069c80310021fa469140b181a604140588418ab4f0ce4a7a551380e20c5c037450d8a1a14141dd441b8f5655ca06ac3eb2d81025e20d80d5012d4ebe09984b30aae4a8427581512d2146a62a98ea587ca103a080c88511420402725c1fb1cb5380618783090f21377e01a83eb06cd369600792968573569c464424780f21c8438681fb1bbe497c7008e4b0892544c19a824706fa5a647528da71b4a37446e5820d2352378cb4a82b89d4b3a946f58e431d5b021412d811d084a4ebc9e64ea59d4a3ab2b4cc1fb1d7304b49fe4ead84a237e4106820504b631662128c589d4b094c128820504b60adc1068c529c9753140fd4e0183f6377c92f9513077a0cd413c827704da09ec6e396411c02392c1be81af1bc20214b4c8ea5254234640078ead252e04741e6970b1d715a66042804f084a5aec422813f233e39fa92fc021026a497a6efc1fb2d324f2c8fc8ddead334f2c0fd8079251a48048ff8dc7004e00d4752812d1cfe380472583372cef013c04281af107a21fcae855a7a3666104af6543b835e0adc04295d728764b4aa89ce6b03f601e46db91f92c82544c9fe820d298a38dc6e98def022a46a473080851cde0efcaeb84a3079e524aa89c2051c6d497e128825724bd4d1e46a95549cd30e342dc862a84ab095412b833b268d04be0978e68a7d318f4a7a53e3856e314a020c0852ba1000e00180409c671f744164e2d858a299a712c02d23612e2e33885a495f30cdc1e5858882f305e40bf8175171505e65a2817915f107ee0fd807927c507ee1f9826d04f6094471293e900fa38b4a24820d001e00840d792971b9a03d471980810c6e38549ea820f040a096c0fd8b1d1136010ca77c88f038d536e04293ffa7fe548a712d3e9040e06bc3198051078201f4a6a8e0f251a47fc0118027006a045470a8337079638946f395c3056e128ca918e21113647b441e80851b99389601a8e150782094c74694691c4a3884291879f2ced535610381af0c660f041be858b286f475cbaa91d111a2227c9f9c2d12a454fa603e8e08a7c701f46d6528d8672008c94653ab835e61da97cc25b040a315a904c37d06ee39528ded5d731193a4e0998e689d1b12e497c4e6989665a5a72cc25304a239647348cff058a336a734c25304a20b2c16e8cb29cb3094c1288cbf19d60b4469040c581820a840624e2fa7e61eb433d4e2b8b2a4fa2644d1b3078e0824c188c2e98f756c43cf820b26552d5e09398968f030adc85647038ae217122bfd1590a4e45821cfc4592d9106ee8f993c4810306ec010944923da0c4c1ea8337010247fc8f4946d022a080c2bf87030782523c9da85772f4624dc46a9615073e423a2bfd087212241747f983bf0afd1c0e82a90811fd60f1cbac439fa0b65d647f8408181020ddc0dd802128920c4c04c83d5066e0e7c8368e2f1c564174a3882b91fe50e7e0408377037647b418983c1073e1c0c3cf820b2f491c0e8f6839f07821aec19b89370a3a557447a94f10e064a8c9f18fe68e074f8c834439fa7c6419a040c3131c3e0202189c1bb23da0084a248703062647a4a3693b5040615dc03e8781219e0e7c8b1478187aa0cdc3c08e5d219a623481547819cba454a381c1bb291e0c4a2bfc0510c6e53ba189c07d062639a2255c20526f112a6c2788dc873f58548de9806868b2354b0a431380fa06ec0109449068206ec8f684ab0e050ae610283bd0c6e014415b987b1136227c46688af2a4a12a41a541bd894e4eacb4c41bb868a0e7c15c81bb1f0a08348f48f79077a00ac9cb8f830dda0164007801100b63ddc0d7863700a237346e783d5066e08140de8f7f027a15fcad38e591f0106f610283bd1b9a373c1bb81331ec20adcc3d889b119a2364a92834b2d46107c2bb844b0cf61eb4a6a41bb85720e7c1a2837700560cdc18981bb00b2003c8f490510c6e014412d82052eda5cd4833968d077e41a4a898d5729b623bc35a94f083770ae41cf834506260ddc01583590cfa0ef49cb878120ba416c376805900b6003c0de8e9304b606ea0dec115077a415c2bf842520b2148cc3341bb80b6045402c80130022382470583bd06ee00ac0998fe5009e02145ab81bb083e06f41f784ad2872501c1dd87ad27e906f61de83d5066e19f40de862f0cee138c3d596a7191241820decfe520b2129c027943711c6232441e81bd06952d5e62f86c107fe2d5c8304781840a3a3415c839f068a0c4c3c0813d00b51e0612d8e8d05720ef41cf834500564e5c18991e906ee0d643c08397211e315c21282670e8e31ea3c0c377035e0ef48e8857706260d6433e920930321bb402c859b1d26536c62f867b0cea003c46e878100de5934a76868318c9482684893cd1162234485386f529b5))) (q (ReplayFast.packedGroup 6 0x2ebc5d6881317662eac3428bd297ab2d3411a8bb30bae178c6924bb397aa01846504bad87ba01345d690df21ae2ecc8734c09981a47b40109449175248443da86f931820164101947123f21c5c3bf8c090456209c11a840f07920f941ef816b0b862d3461d8c99809a325c5d690df21ae439c8748bb3a1820f1cb714bad975e01345d6918d188645e25d6c21517592ebe0a4814320792eb65d98bad0d062eba64bd09f212e3fc482d90a120f218cc0a681af192708547124c43a37a0f1c81e90472dc6408261dcf011e8e3c4c77691bd1ead2d365a68c93187617446214c938bd6177c6c34c098efe47b401094490eb63022606d1ed004251243da8bc78df22f161f197fa9787484c5e18d271986070c60a4bc3977a17c42f18c10977b62b43b04b4d8be2175c2f18c38965b2d345968b4923ce63125ddd83304852ee6180877d12f915362a68ba9a3da0084a2488c38de61ed22a6c54d0eb60c748f6802128921ed437c88c30f6e1dfc5e548c38a9a1d6c18e91ed004251243da86f90e0e230cb0c840f106a0f8c3ee93c3173f09f413781f50485230e010944923da157c3da48638b061614836454da3da0084a2487b50df21f7ca38921500ae045402c820323f22ef42a687b70e2e1ddc3bf8c93103e555cb0c840f08220f8c1f283df319e218c461818117522e7c66e84fb08ea33425d4ceff20b23fbc91b80612bda22cc1774b9f8eda009423a8b9f09f213dc66a4b9fa0ee426484d90693136425a461d1f900420164a38921523da51243da87df0f6e1c5c3bb877f103e1be4b0c8411081e0f8c1f283df319e218c0b5955707e62f0c5da8bb906021db42e18bbb0b9e632a431c16b10c60b141468bc7178a2f340c782fb064622fc4bb87bf03861a1c5cf82291751218e14683f305f2060419182c5117e230c4bb886300fe018464b8d05193608a40e18c0c992f1efc3a6868309f2325cb658cf899271dfc18e91ed00425124604c7b50df22f2e2af8834977f0f940b5454da42a1ed438587070e7a1cd43a08bbf197234042a6818f0abe33f22a6c28d063a1ed437c87df07e6324c9658d0d0a9a0bec19188c310c601fc0e1805f181205ac1148bcb00c23262649c8112c32103c67e83e307ca1f749e194ed04fe32645e5959d00c2338c67b4bbf8e821cd4383870b0f6a1be41628cd7102258642078cd907c60f940c787dd278653b413f8c93177e56740308cd319c713dc77f4cd7863a1be42af92ca996f3fcc0a6909897930f7c1dd4bbd8f6a1be490a8bbd0e6a1d0468382c519c52ef63da855f0f6e1dfc3bb831d0f6a1be490a9619081e20d41f2955702d62f2465b8ce719ae2ef40c784f9246d2f2637c87df051a0b145e48d0b19f60be48d284f92c09633e3db871724220e442d258cd8c1a49b2c65c68312f963264be98c78cfa468ac62c68712fb1efc368895112f9630e8ec889cb03f412415b90ea8ae74834188981e83c307842b981b4b1831534b0c5829804a449abe5c10112811106080890e8123116c1f380ef0a9602441c69451305217e424b84410b6e1dcc391940b096e5f2ac5fc6af0d52078c2e34b938f3e2e4ab1ac0212c695b8e24e974d2dc55f662a584b92fb162f69c4891b2cb962ee1c795c0b173008cc2f83ed28f5569e96e95a6b16f081c9a958b58ac256b2c59c6eb2a794dee2c5937ab16310e4a1c58af805a1622a3dc33928f65082b87c3c52e1d24a6494894eb15b559436858ab853e4872c54d18f0b16448ac53d061056e3fda9e1c31927854efe30093be902b2054ba34cb185ce0b5465858a590361f6ab86c2c705c20b6465d5203ae3e480cb868d38aef70f0cbbd432d8ac60cb2b8fc7bb2e3d5c2e3f6970aa6930f8c9a45883878e620ac31c3712fcd0c4e0b98312af4b0ce4c3157258d8e5c92bc2c3372f095d9e1e19766af470f04bd1577187825e92b56c3c32ee153c61df94f08a6314c4b5656cb83c65b2a06ad6bf01a94da60989368a7cf0cdc9f3537b87864deac4bc545312d2de61548b78a527023c949439f89760e7ab23c3e12c8d4d6601a9358b147003ca3455fd853257f2988c3c32621386e0fd8e1a9d23091c74852a9877e4aa297fc12725fd516e1f3945aa6d701449b5536580a24d92349c3d90d2531f61ec8c7ca8af0ee4a2b55dfabbe4a5aa3ac63728ea5852747d6150b563a3c46e58998f0e0eea996c3e32f9d478e1ef93d51bbe478c206445788ae4cb228fc4730a3d5da60779768b12f12b4a8851f181de00848f853578b52112c3e4938b07da4d5ac44c54f2c314f7e1f88223044a4eda196c32d27bd5bfe35d96feb0d723a494558678ac20e24aa5574d866e5d3294ac3ed252938ae2c78e2ab0c30d2c48584d2b0bf1914a10584f871a5e52c04d2970062088437096cf30114dfe09a937ea9a34a5c11194d0b0970df4bbb5841825a47fac1cc71d0b3d60c63549255263558960119624b05f1b7ca9e51bb809646ecc03540f87c6103a012c025281d5e2e20f84eeac970e54b25576d871e586a8f1c69923c54ace23383628d1f345495986b70b5618c41ea868eae8f1a7418c87d6ae6b5c349018da3ae1a368ab8fd73524065c34b8f57358fd21fc43f18d3a9b471ff46d1570d90061fb4b86571f8fd21f8469b570d8ff23682b85c7e10fd63482b6ac893039133066608d2b05b23382660c2e105ce) (q (ReplayFast.packedGroup 6 0x1534031802100ae51c402c91ed289247e42c58baf00ee2dec1f29635011a08e4115840f081a01cc8d7855f08f6122418680152a12030a046c3e50aea0af45d58547081e1be4373822d235e00cc2e4808d183234cc69085d5315214cc8bb457587ca01cc2ba822d081e12242064bab857a01a437c86e7045a46bc06b803302da172418d8bb3080e023460c8ca51a7e2eac699408d831e0c7c61a8cff011a35da5d9cc251a2e33d46aa831f011b1754c0f406987ca103c206824309120c5c10c8069011a06d400f8a83031226a25d7c341046e08a4902807716f60f9403991af081e035c2a3816c92a71534010944906821684031947123da47e45d7834312a62ec603b8b7a92a70db4031802100b20f942068237008a2ec44a981c316312ec606f91f712a6070c6144baf86da0164a248baf07ca103411b8047187d2ebeae0820302d62f940c0818302f634ac6ba8b67047208ac11a848b081a32b42f983c900c230ea5d6cd2b03022f925d5c68b0baa46322a6c6f7300215325d0d32926a12d6603b8f24965b0f148eb97dd119e0eac95549e580ee3c3a2a6c54d00c6008402b811528e201648f6944923f22792581c1af26c9230e38387170b4915d646192f6836b00740da871d0e2e15d4bf249e58dee0e2c10186f3004a21dc1ca83c907c60f940b58b03165a27945d08bab0f7a2d6435c8be71b4206043ed830f1a6d2d6618f8b59029260725d5c31f17561ae47a8903f042a050c5d84bab9a6e356c11a804718952e865d090bf21c2435480083370c625bcc1e384a3009e51fa5d0c7bd17420c7c5ac4ba18292051c7704b5997d610c45ec49e58406279403b8f1693cb27948be904b2312449415b9737093a0f0c97f49e593ca45cc8de904093cb18cc4f290172072162c1e18c7a93cb051c25389e52db662341e29112965b2cb484d90a520be41f47fa9093094e0cdc1e395c2965b05ac5968fe51dea416482e814d0d722f9a596c16b165a3bdc77f8efd1dbe3c0c19a83c32e352cb610a8bb1195e1ae465b4b0382d62c0c85490711e0e4184a5790a696072c0c596805116b23d747948f551e6e3d341e196e296b308545d881490286410a596d0b91e3243bc87290c721ba0f0c02696e29607413c8789193237a4602461c18103122c0a2a6c6f700c651c4010805923f208a42b9854d1186555c3b6887730020e541f183e52bea05ac5ac8ba1165a0b140238cf4974332ec5e08181314d2d665ac8ce50fe233a25accb590fe20b146874b59858a3422596c2c51815230e0108059045208ac46149538042015c4a98ccf016e2d624a9c02100ae47dc05e8b3a8a9b008402c822904561534461c3950dee0e2c8da862d177615ac315454d80c6008402c822b04523064aab8cc50a9a191e0238d168a9b185c0e18d2a80c70084a38805923da51248fc87b50df263042a6864711861bcc02f816b25a21ed437c82032422018c4a98b2d081e0f241f183df0b862eac409823510422e848d08d8897572f4c0308c9e965b209c40f8bac92a71ed4968921100c61be42d48c090b521ed4968921100c61be41018b2d1026209c11a8821081e0f241ef8ba112a62eaa5d0c05f02d63262596d21100be05ac3da86f917662e842e78b2d175b328c0308bd6965b017c0b587b50fbe0fcc406881f081e104496595ad091a0f243bb8b2d192e062c5d78bce974332740308bd080c71be43ef921504060fcc1158229175a4f0c0318bb9103e555c20783c907be2e846068d270baa30525d0c05f02d62e8464b4bb99a6a34f46768c0d17712eb63ef83f30cfa0f8c207881f102234d469e8ced182e34a43be83010bce25f2031c05f02d6546c6988d2f182634945e9881f0bce2ebc031840f07be325a461c021289247b496886470a9a1ed437c98c100b2080ca3891f9175a08ac11488c324222f2c6218bd52a3634c46098d25103e179c20783e517912f5637c83e30442086c2078bd50b8e207c6984c438f6a1be49088bcb181a310c1108bd518763cc41e98f4e98871ed43ef921507e64f0c5e483e5081e207c69e8ced17731a0c5dc4bc9a4221ed45ea8bc8981b176c2e78c1097974b443da8d351a4e305440f840f08220f8c1f283df2d962f242ea8d2e975b191c2a691ed004251244618021289247b496887b50df26304a3891f924222f2c5d68bd5181a503c2e14c0d8df2209c408824324da47942b8980a975b0084a2491ed0f6a1be490891f928e263045e58bd5175a30261f186ab1022103a5eac3df2c42103c5bd8827103e34a25e5c6f907ca01cc8d7840f01ae209c5cf816c975b47b4010944924221ed437c98c100b2080ca3891f902d62f245d6802516f52eb65d5880d1042207c6968c9d17a2349c68d868703063c125d5cd8d1a52362411a8ba98bb630f2323c54d23da0084a2487b50df2630402c820328e247e41f98ba92422303460487b729021c2c39287090e8212fc3238bb70b862eac5d68bc316f62f245a682351a4e175c6924bc99e6230ec1ea8f5897870f9497891ae975b1d6c37c822b27862f2a5d5d2110f6a1f7c02f816b175608ac1148bad169a2f0c84f8bc920b52eae02f816b24222f545d5909f20b642845e4d4af20d52ede19d8bc897572f540268203175646348c2917921d20f6c6214bad845608a45a68ba1975e2e845e881c3176d2eae3da820317aa) (ReplayFast.packedGroup 6 0xe8e86e81f922e90a2e0a0806301161e7c3cc91f9004251248f6947100b2080c02b81150d1e0a2c1d19635226e630489f43a38df208b49ea913e8517080caee90bd03f30adcb9b8145835e4ca4a91414180c6022c3cf879923f20084a2491ed28e201641018057022a1a3c7ff903b0df2630481981410aea3ba20a0c1af07b60524bfd83e307be40e45dc901c811747e4010944923da51c402c820300ae0454031868f1686022c81b879b14d64132045c021289247b4a388057022a018c8fc805904061a3c5a18bad074618ec045917104060adc0a0917d30f6226c46c961510ee45da0a0c6e709fd035e31b9446811706bc15b82030f36128c3ce8795011603fc441887f113e2364c3d81f903fe18e4107862f081a0db406b8bcb2aaa16a435691933182462206bc40f00e62f0c8d780d70a0e05b48c489732315022e15b8203027e050c0a08145179601cc0379271041e08b410e8219006207e4206840f113622741b688d9110257449d1808b0abe3b047618ebf23260a24af8828b0b5a16bc8df463b975a080c4bc863b027e050c5e0879b179601cc8cf822d229e63048a14bcb9ea22ecc7ae4bc1a276467c7a44979835e0adc101839b0756126c25181ff2276226c5db88cd2e7625e437c86e7045a08e48bf917d27aa0c7c7a48215192925e6206962107160db488893cf22ed18ee0d782b701fe220c44f987b03f207fc107862f0c7644ec8b8917d176e1b9c3578505081d18ee3cd8639081a13fc1c491428c731be4373919289ff151c20743a3804251248f6947100ae045403191f900b2080c3478b43175a0adcb9b888310fe227c4668bc12e6e21f448991b3120a220c44f84a7028e0adc0d7987b03f207fc1d1839d0c7218ec5e5879b0f3a149ca1684ff0a021d4420a951914d625e475e8942979744ec8be8bc9871246d25e0cbc1035e009443b81ff222245dc1ce93d097831e6c535982910ee0f0c9e8918e975b43643cd8a6b21dd2d0e10183e5168601dc78a4b43835e0f941f08bad17822d0c0a18f50978340fc0a48eee975b0f7c1f283e307922eb4811904b1dde2ee631b8c92975b0f941f083e3056e2d0c8b891891ea24d44994935296870adc1f283e32e6e220c44f966d00ee3d6a347c68f1fe6417484881af0f36429c37c98c1213229ac1e483e307ca0f7c8528f0320f618dc0168ad7842a05348d84a6b8df25fea347c79f260a415c7f686f9318218cc0d782b7211a07fc253889d110203fc0a68efd0aeb0f94bfd454d8722471a046c2150d1d01a6139827f0661018e01091f9289247b402c947100c615340468ad714d62eb4012855f0a8e218c5a185752b2201a411492052e8646ba2bac3e500e608ac2ba4bad94d62b5c046854d004251248fc840f07ca2d0e0128bac94d72d0c5358ad7011a1534010947128920094029858321660adc8094bb1976234840c08be09763063c0c18bd896872b5c2bb808d0a9a0084a38944923f25cec90682c306221e3c5e18b43175b2ec44314b4385861e3c906973b067247ac1dd9205080615ca535cad7011a1534010944923f229ac012886390c641aa535cad70aee02342a680630042015c08a8059040651c48f69449175a56545e08d091772302c11a8cef0312063c5a18cff091234245358cf5081a17941e4911f2166443cc469012978308e411b8cef181606245a180b7038632ea5dcc5e7223e42cc0dc81c32a464afc1774bad8042015c8fb80bd168632ec0c48cef046a070c6054ad78a9a018c010947128922b5c5e08bb917592f16383920e975b340c90682bd06122eb25e0cad7011a1534031802100ae045402c947123da51240128bc1201e0adc8574bc18b42080c5e09013202a3fe41e3863318f640445e28d8f31821b0c80c4bc58df208e480c831f1a552f0625182b7216a0f1c5e2893d23b256c4269930d216214845e090b8978b42cc32d97bf0d6a1b0c85b8bc521712f0637c9618977f336c1628d2097771c7438b84be96fb241c93d8b7c95af1534010944915ae2ee601285a097671be4c604baf8c6606bc33092bb03fd2b5e031802100ae0454a3891ed289247e456b8bb91a065cec90682c3057a0c443c78be5195a2f0c5d780611dfa0f1c5d94bb9811a018c010805728e201648fc89532b2a47dc05e8b6719c2010c1628c3f046a34aa4a9cfe7056e414243ad3091fe502368fc8021289215340468bab0682168419a806300ae0454a38805910ea2f945d783c51766340c4a98cad00c257e41f2807292a708b41158d8f1a56254c04c80bd016e555c6b28b671b26032c401950297672b64b9d920d05860c443c78cad07762f0c03083c907c23bfc76f971b1de92ebe7f9905d056e340cb9d920d05860c443c78cad178601847814bab8682162c431909e90eb0084a3882bd0a9a51241a085a100c6016402b91f91a0621d45d98239046e30fc5d58d2b016e254e1628ce090eb15340109449068216840319471057a340c04691f907e602642a3816b00be58d403f886110ea254c6a6923b056e5f7a4a9c48708de12246c98d6b16ce05ee14d9600811b1534010944906821684031947100b247e44a9808d1a9a05ec5f28baf187e08dc11a8bb31a5612240c48b6682f7060c0bd8d7509122d9a5d7cbaf1aea063c5d982391a552ece2079619177d2ebe2448bab80862d9a046c9530682))))) (q (q (q (ReplayFast.packedGroup 6 0x48241cb81fb2d0a1f746808d4f1a8e1a2c6534bf98c92301c38d870d04a609445fc86fb23d2306c0fd9381065e1edc6314c1b9a1a396a5fcc3f323d217825f9c71f0e1a09e413d8bf3251a00ec5fc86f7070647ac378859e97f32fc45fc8dbf17e638f49a981af1136223c03b8e1b23f234146eb857730ed2fce5fc8bf10d6a178437686f71b7e396c7488631078a162c32e893723c24d4c71e45e1980e1c7c38d870d04f209dc13687150bc2396c73386f10df2167473587d70eea39c40fa98870bea07bc11c84071a11178660387150e3e1c3413c826d1a1a1dd466b81f50bc21bc41068e8b0b0a2fca2f0c27904da07d43868d0d0eea09dc38d8c070fae1c545f886b50df6018c68785850bc217d45f997e7080e08e475f87b103de306a687ceb11bba18c42c5936126723a8c1b995a51cf934365f886f90dde3a2cbcb8e9097f32fc435a8bf91a1a01e46db4d0d848e18c42c5824706fa4ce2682c27904f64a349c6803a97f3091c5f883cf078207ec5fb920123fe04b49c685772f4624dc03c8db31b8630bc6d44bf784f209ec01d928c97e3301c5f88e99048e0f040fd86b517ee3724b208d051c9e380c9f081af056e3acca9186f523c23b1449b96ee97ef301c5f880791d312fc660386f90dee09b438687750de23acc38a871f17e25edc5fb859f0be92fde37b827904da07d25f8c6f704da09e40fa8c070dee3acc0f78c070df23b1437b826d0e1a1dd413b871b0fae1bc4686823917e22fe43f58bf69a1b3b1413b871b0fae1c34684c7b11837306c98987e70ff21ffc6c14c178f7a14b45f14c0d982e3032683c3891bbd077622481dc9a0b18cc3188e4e980b23044b2876697ff094c1288bff05a230125fec25304a24b0c129825105960b745fe4d018b16160c7334cfd866e0f5cc574c078dca301a67dd5d72eb130461f195ea980f301c67d86e10d6a1c7c38d870d04f209b437386db1d163a4474f8e3d1b7e18cc03b933b1c36396c90087af1d0a07d42cf87970b0607bc61f4c0799f61b84136870d0eea1c7c13c825304a21b9c36d92971d163a4401a81f50b3e171c2c1988703de08e46008c07058a304267dc6e119f6091c03c8dc527c236ca67dc2470c921c3438d81fb0f62526c94b9271001e016402b8239032e396412386490e1a1c7c2cf827904da07d43ba8cfb0b064f840f78c111ca230fc3fc8c3c99f73ad42948eaa99f30f0472a8e711c6e37bc9048e63066e0f2c02886330a52129c5a94cf78a260c6c06c87d90e32119267ac3030196212a07cc0f92a4533b635687d699d31bdc98a4ce38de259bc8e94cddb0b6168266cd7930b41335e9d885a499ab0d4c2d14cd3840e3fca668c30f0fb1330e98884252fa130e6ab38c389973258c3b24cb78f7a2e9a657c14d2ef50a1614296c4995b1d7c974853a9383270400f4ca59376007a651c6872a3117962f8960c8bb317942ec4ca19942049c0908ff29943424408c9036993f04a40908f68993b0dac313839699370c340b64c9980720fa4b9c4c97898e504a274c3b509d1325627d95a2992746643164c4580f23d1a621c7530eaa20b261dc79b0f32444261cd6d321f20ddc8824c298cd6167260bc7eb0fee365a60ac19f01e9302603083ff03063bea490c0b701e9179649085e51aa6178c6a84ba98aee30245d44c138fc230da2fad4ff0bc317842e985ed0bd231122f0c5f50bba178461e45f5987217d46c445d9982617646c385ef1b1117662ee85d91b19304e6a58d470bae35222f2c5e50bd23662606cd951b261f946b9410ba92e042a604c5eb0bc628025d4ca0315ce179c56a406d969a46846c68ba91b1100ce019821900d92e663c2950a83bb1e7c0948425173107660ee81d897cf5b544204be5835e57fca504be1aaba24dcbd14bd9870656cc270840a97af0f1ca314bd5ae9a24da5e9c6690f692f2e32283ba97871e5c95e45438b0a07bca454445895a0ce409d927f088a594c27497210a861e0c99b436988b62564bce815d06d12f06212952697730e24ae04bad87ca543a326c20326b619325a1c67f262d29ae101865a93cb154c9a4497987ca474a4b9c63d026612cc10686db2512536433b436986d2502c46cd4c12efd1b7619786dc83b3076400f487d8e52178c3b0479d8f0e1f523cac6332ba51b7e19a83c328691a3e36f980087471ba41d1463b84b6073a2d7c38323c647aa2c7c53f095a116c4ac979d2b2e05be01b816e8a0f138c3da43a387464fd43d385950cf50e8e33a86770b2a163cc0d428b8b16160c88741418abe56b2045c87d11325fda031d1f9004251248f6805928e2015c101811500c61a3c04587990f3e0504145850713ca016410182b7035e548c44d888f119a0e8c2d786f90dee45ec31cc583300d16be1f098c1081a44fc1b683830c710e8e15b81af2a46226c46681f9226e0e8c1ef86f9081a58841b6863a8a0f0a2c0a0806301161e7c3cc91f9004251248f6947100b2080c02b81150d1e16bc28398c10f2a0a2ca3891f9004247b402c82032892015c08a80630d1e022c3cf89e48f2b07e403b8f448c77475c886450787460f842834639a3ae44522d7c6f90dce43747a69181035e050c1eb8bb885170504031808b0f3e1e648fc8021289247b4a3880590406015c08a868f07ca0a2c28386f90dce1bdc8c08e5d22f5141e20785470abe) (q (ReplayFast.packedGroup 6 0x7bc6008c2701462c4212bc5e102162ed401d8d0100c6377412b8eb307c64cb420798051c52151c75194671d55095e2f096891cfa0f141a588c904ee09ec12982570c6224e4c60855f1d56103cbc283b107ca37fc0899697025a05c249cceb504165bda2f9c5e1236a24e4adb8d490be63ad435c8eb2976f17841b6837f06e65ecc2068e7d07662eda5dac10b0bc20e2c5da836d238e0dcc6dd953d00ee38525dac10b0bc20e2c031827704f6094c12b8bb52a7a0e54ae084112f6605c42a98113187a01dc6d38dc32e9236a261ece151b9a36b47048de719fa38825dad8030215077631883dd11d5042e61e864900761c7c38d870d0e42094c12885a50b16042c92f8dd704b632d471e82b71bea3a4c09687b703ba3a12085cc3d0c92082c2c5803b0e3e1c342d2833518823a6471e8c2d06da0dcc1bf8e731d1657349bb8dbf02163a241ed8bb4988330f46208e3d18af08246164c418c62386c61e83c504ee09ec1b683731ce6162c62092db233e3a240b68c7b1d263a12620cc3d0b1600ec38f870d0c92169419a8dbf02160f745da8e3c987b306ca6a803b0e3e1c3432481fb0b4a497c2f082511c9e37441be858b0416096c8eb8cdf11a21b1c03c88931ca236cc0e781e9269d30b60d7858b0c660f14a1b4c1b8416612a5f8c207309524e62f0870d04da24e2085c1fb0c921c6c38682770e4209ec12982571d26042c74287b702621e7c6eb844917e1301e2f083f497ff16a4b7f4bf78a924db22cfc5ab2bc90fd61c791c680770fd401d42558f7a58ba01dc5e104ee09ec129825700464a3412a8bf72796018c02b859f007613842b0838f2b8204f420697b307ca05c4089403b8bc209e413d840f07ca00ea2cfc71f0e1a0d5c1a983910b3d2ff62b0838f08212fde011871b0e1a094c1288bf7279648048fc80571d223a143db8dd71c7a04b43cf825b1bea2fe615b8cba97ef095473980231c362fdc8f480812892015c71e82031d323a4408a9271035e04fc5fc8df5056e548c44d889d10d2220496b93511bae47b47424bf99d22386c38d870d04da09ec1288e9328da3a143db8dd701ea1e7c071825b16752fde12a8bf6976b36fc70d827704f6094c1288df502d2050cc4682b71d0a2ed48f6825b1bad09565fc802304aa1784b108dbf00ee386a5fcc02304aa178438f871b0e1a09448f493cb240247e4682962104063a443db8e851bae15dc2cf8e3d078e0e1c3cf825b2dda011c66643f58e3e1c340fd82470c922fe48f48023240247e402b8203022a04b41fa8bfd271a15dc2cf83872a6a107c5ff80791b852ffe12383c117fe01e46d94bff8f3e18cc330893b127a223c8ec84d509464eac6e54bfd848e0f0471c8dbb1cf237cc1e88cfa87eb07ec0118057022a47a41019201048e095460d83f51cf12fe60118bf903f60f2c19b82470c920f0438d870d23d2590495091f900ae080c3db8115180e1aec5ff81e9046a08a4b428bfd1c8637e4b8d8ea097fb04540fd9641048e094c1288c2d17fa37447278e4704b61e7c93885231976065c5df4c2d848e0f046e58deb1bfa096c0288633035e58b444581c6980f1c6c38682470c921edc2f08251180e30f45fe8c2d1b9530f62f082511ba230b612d879f19c9301e2f0825304a2390c6ed988b1bf12ffe12381fb0d761b1c5ff8c0717fa3aa49a78ea6980f380c9a78e0697ff393c9a78e5097fb128c1e58337048e0f04ae14bf986b22fda5fac3e52c052fceb8f97351a7d24e6adb87748e2b0e548db45e18bc2082c49c86f70de21c3438f859f0bc2080c8f4827904da07d437c877504ee1c6c37387d70e2a3ac475f805303de17d42c28c3d080e31043f58c2c9273178449c8649048e081471e4bf1884a359249cce91041617862f08bf1180e1c7c13c826d18ae172c49c8bf30dee1bc45fc8eb103ea07bc2d58bfd17ea311c11c8bfe97e717841238bf317e21ad413c826d1d22020437686ef1d1607d474f8e3d03de3a3c2d58e8917ea08b4b424c578bc22fcc38d870d04a6094419d83eb27aa08cc1168c6305a62fe474886ef0cca4b343d94bf98e361c3437886f90f6124e62f082471ce61bc473f45e197e62fc45fc89390bc20f3c0fd8377183517865fc85e10dee2fcc5f88c57010239cc011825498af2fcc2f086f717f22fc4946964123f2480471e80271bea375c74295d7010d24e65fc8bf117e6178437b86f518ae24e4739802b066e0204b2091f91c7a37d40438dd6927307ec1e789391835315e5fc8bf30bc2094c128838727aa08cc1168c6918ae0b146384c1b80464a34b2091f9240209540138df31baa39e471c95d70b1124e60fd8337127200acb2091f91ca2381c0438de492730cdc0fd8939183600acb2091f91c8637e40438dda983748040fd4bf98bc21bdc37a8bf317e21ad45fc8c1b0102329c72d8e71241224e4b208e611a3233e2653c3732eee5eb474f4c1b9ce63954904977697f32fcc2f086f527aa08cc11686490e361c3412982510f62318a418c3eb006a5634303836a8bc3192441883f30e3e1c342f0859f295520c65f98bf9045a4f545f888311d16397473948319836192460386fb17e62fe411682390e3609dc0fd96850fba1c7c38d870d004648042cf835506ae1edc24085631061306e3248c070df62fcc5fc822d27aa1c545f8871f0e361c3413b859d1836) (ReplayFast.packedGroup 6 0x382617b83229c0f0a5c191924910f924a6342961112521b425bcc73716f1380e25684ea9bff502c1b54dfd8ea209ac48084548d37626434d4ccda66201d2282c505199933d63a781d719e937e606582fe9be7543492180e49bdf1aa40f186ae97072e0c2e3833f003d37ae29994e89bd30e3caa54de7851644426f2d6bb1fbd378e3ac97569bc30ec42054ddd89460484105928f09a5376e03b83648ef3076c3bc4dd59af635f43fc8d1c9ba31bac20841e58b9248ac0f291ae89531ef41ec85ab095258526c1c7590eae0d8a1b4c557095a0da2691cd831b0a1fe46914dcd8db653f26e5c27304de05c2490c2a112413726105825b2f464d7c0554dc78c66081c32e4dc5841a19d26e1c37314e136ee1068da88f431e843d392c69b67121c5384dad8612476a6d3c3391dee36a46d68da7041a3c0a6d6c3391dee0cec1b98ef89b53004c02c4da7840630b477a4d99919e4764468851d02521e7c26a83ab0cb1365624e8797280136263a082649b0f02142518425279a232446791b310d64764a9c4d738f064a9a6b5c3c30cee19d43c9857730c135962c294a09ab70f041e39152816f02dc46d4d53861a05c22c7c53f0b1e547ca284d5186f64a6a6a7c425066a133c4828909115a233431793a92621238648388e129ce134a67dc49d19f5352e1df8523093a2d4a6a3c133096651a400894d92d1534ce290978a975b0f949508bad270234c60078d2f845a01c2696c3c70f2e4a3c5e1454d8dee15321a8c41f06a134ae40b87d69a534b4c9739310812b02549ee45c1aa2605b21b3c0390b820d9a692c3bf25de1002669c3e52c7913ce279840098d318cc104931889b7138426d84e525d50d966348feb1fca0d947f3802328923fcc9f08ff123fe334c1a68fec99a71304a47813c86cb31a47f5837d06ca3fcc7f28cd3185934161f8980886cb34141068c691fd60df41de8de91bce3f940d785431fe21bb403c8edf2892003c01092971ec23fd40408fe907d64f54107941528be226c2bb88cd0cf654949e6841f06ca3fb2682c2051fc931a66928ff118d20e3c6828fe69a4f04f48ff4d25872a31a66938fe918d23fcc6948ff10dee34947f383c506e6475c46491b5081a10448e38ff507c23b7c3188fef009a58b42a98fec9a4b34a47f886f700c654d48ff8d25082134a66938fe918d23fcc72e91b51fe9349e6348ff307be5a2435a86e70dee3fd47f8863100c60e242058d0f1fce54d48ff8d2589c204f2687c3df078a4cec49a82030b5253e402c4d0598d23fcc2c583c503de4e64468889330ea3f92634cc6927963f9a634cd0f07be3fa41b983e11fde018c106805b1ec204546828fed07864f34212849d119e47646344d058de2343c2f9820d2cde1cf40318f6107c23fbc6828ff518f6099c7fb8c7104b63f9468dc7bd1a2f08146324d0fa3a658741b680632796083402d8f611fce045429085530a8e3fb47f78d0d878661a2684c02b272d341668287151fe1341668285cd0c7a0f8c37893cb1fce018c1068f6100b6474ca7e97a5022a148427183bb1fda126c5e0c3c3178134161f1836d2c390e461c883549a031b14b2491de99f70134bea4cf9a486568247dc72b192a23ec3b14cdf85521dd2666c30f263525fe395841512851de618b96fa89f712dc28a430789f60c1c64a8779120225fa65ac1070579329e39d955a81b7036cab54c7ba7da4cd2638c79d24a219da634c4d5099e31063c9852119c530f63cf9770984f0814c3d4bb7883e5a621c5c6f707152c968d9895a825f042c01d8c27021600ec592812f1bde094c1288139023a623c71b4b258076042c7308b250e361c343db8bb7184f497c6e94c01865e4c3a5dbc10b00762c94735879f021600ec5db8e5b164a39ac2f0825104b6339436383ff1ce2158c66d4bb7821600ec5928e6b0bc21c7c38d870d04a2018c6e985a504b62edc73087b70f3e3384a9e8d00976f2c942f0871b0ab604e4a878411308a4d142419854964b042c01d8649048e396c71b8063041a4ff46e9812d164a37ba49cc373262d095e028863707aa23aa085c10b048e095c7488e3d041a512402d80211bae24e46fa8b2584a60944102825b27c524e612b810b048e375c71e803b0e1a09b4390827b1d2604b474284491c3603d421280e3040a2c9212bc5e104ae1584a9e810b0076178438f870d04f209dc136827b04a2018c2d181f5081e17cc75895891bc117ce10693ba84af042c01d85e10e3e1c3413c827704da09ec49c82570be6614c10685a3277517ce12b83e5127217cc03b8dc48be7095c1f28939021600ec38f870d04f209b42d181f50be601dc6e342578bc2095c5a6c5472c31095e38f893904f22d341c485c700761784386826d176e38a420785a303ea095a5dbc71f04f20e242e3836d00761784386826d00c6103cc0285a303ea121c0368eab1d46519c6ee4bb58d7a3a3a5a6c5e1081924e62f08395238e042c13c827704da09ec5a6893904ee178413c826d2396083412086f306612d361ca810b2c3a09e413b826d04f624e66e3807730a517ce2f0871f04f20834b4493bb0b8e474cb0e8257890e01b2085c10b00c60f1401d8bb51a022edc1a588d1108609e413681f50e3e1c3432485a50bc20944b4485c70be6095c0368b4d090e1204246840f07c624e435b97e73076337a49cc2511bc6))) (q (ReplayFast.packedGroup 6 0x50dc00c86c30d7a449494b932d16a1177e6d4822b146648ac11a833f06720cec96194070b8649fc2ef8adea58736ec616833900264a843da8c3b15d1177e96185df15a61cdc66f5407876e0cfc1d7833b259a1ab4a038330a86f50dc36186c7220950de88f86c9220d503e5028ad90386294aa04cad30cae2ba28e5cba92395501e13885c6a8031fa456a53ed949a293c3f48a548d330cfc19d869923454f962458049132d1e063c0900ca7c7010c4cb53ddb10a06fc0e08a48a7a329e41ad847114e94ec600981a300ad4e8e53893a30c2e46fa9d4d3a3237e185c54b53a38c26184491d5395985a1fe41659333282229a29c6d1cf15394df69be8af30fe62b229bec7ff0fce2b3a9b6c7ff100a2bba98cd31915de2014564535fa41e4d6c3f982c514dd4d6e1628a60a6672bc43f38aeea4330c6c90c5309a6624c24502533194020a9453f53198ff21ffc5615315934e1fe44cb530f987229c2984c7f514054c1634b85c2a5ff0cfc19d8a7d24da27ca97bc33906760e5a978c407072d4bbe19f833b15a249b44fe52e9872e2a72973cae10bc62b42966c3b7067e0ebc19d8ea89feb010c4d245df9fea177c57352c38b9e175450052bf8eaa1dfc96352ab9502174453d52a79cd6289a94dd25f14093fce19f83391fe54a3e1cb8a92a51b0e5c4fa5047a08e2b9c56f85df8bbe280293fd12121660854791527b876e19dc11591be84db09b43868774a4934924571525f93e61fe4501524995c21fe453e524386b643e291dca7115321fe454e4e01876e0ed41548e01066148de5748a4d05a20b745338a7f0612393a8dfd1bf15d22b9c3fc8a7ea45700641d7822b00e148a690e8ac315921fd4560521da43a2ba44008aeea43b1fec3fb8ae6a4272a3c54e87fb152d483e52387f314a9392e0978e4a9443288450d87e9143947968f287f110062bc2904d2090fe21ff4579520995da1f9c57451e7809226928f2ca850fd22a028e7c049135146fe8de8a830fea2a028dec8030ffa2bba863c803158505febb3940902fe4e2228fc3b5075e147c28d50478b9a0cfc19c904713fe179c2f88ad11fe62b82823c33f0672175c2ed85cf14063fcc4fe4ff58bae176c5014ff38e6e168a697c1df0b9534a600c83af1a5d30b66948ff31b7645ac19d91bd0026016410190d32fe230b2694c01300b208346948ff5237a0ce400983af237e016402b85a1218e162c10182392f1e1034c02850706da5c048234d299fea46f46948013214e018c8df80591fc2431c8c780e3046a49ac0f7898c9feb3fd48dfc3af10ed452e3a382669feb46f4009833b00c6016402b82031fea452c8e74ff586721684694833b0b0a3fd48538fe1031246fc05b89a09feb0f14bf781ef185a3fd28f1c2d114ad431e19c85a1218e29ea8e7d18f185a43aa8e5cad313fa17c456a51bf84b6161452451bd86723fcc88591bd1e52004c00c833b21fe0ebc94b944910ee44a48938e5d224546f619c8d2900ee41c27f9c013289234a419c801300b2080c8d8807d1fe6429c6169060a36301f483851a184160814877504fa09e0b1c1658a1ea09f283c16a8a8294170b1c1628a0aa033274c530817f13293fce6948339067641fc1b790709ca7001c0e34d2986760ce469490ff00563fcc88583cb0666004c95091f900ae512488a8fab025a449c80c8589217134a67f9833900260cec694904f1ca651241cb83390b422a44863c5853151411e8bf8c2d21b9394e694904f23f2004c02b812d2542394c03c90469ca7004c00c83af00e2394c744c22d00b1394e6dd8019075e01c4107806f02aa34a4827812f1d12431c76194991ca5431e00c83af00e2086419f833b252e172ca89934323321dcc3134e899b7604bc19f83390b4a00641d78071043201bc0aa95130e0a1d1439b934323320ca4a6082b09a533fcc0b98013254247e402b944922b23f14744916b25f640c42c58d28a09f3fcc19c833b2fe20ddc87f4ff5a39e096c7cd4ff3875e158420786b508160e541b68ff30672004c19d904f23a64b149508059040616847fa504f875e5f3a823cedd1e9a3ab47794ff7858a29b23afc72b0ebd3fd67fa90472e0e3fdc8a75047a09e3ab48c04ff7ae0e20fc8c74ff5802647e49508fdd1f9e3f843da85812e013fce19c91f91f56004c02c8203258a406419d90ff00560ccc99690b9010e44a27f8c9b914ae0b5c5414bcb87de12dc5e54fef840e5bb27f6c153021d3fae29794e89fd300b4b354fe78786127429295bc9fcb0f34bed4f61879a616276fc3c32b793b161e195509d8337bc91786a89d7f148c6b54ebd87864df275ac82119bd3ace93094069d630f941f583969d572034914826f24313aa613e85c724a93a9eaab80c29d470f1ca9a91eb083e15dc94784d49d4310941e1837f2a4d3a7e19a83bd11d53a3e93b95869d1304b48454e858cde20743da477985561de273fc77f0e6a20343d84305860a631273ec4e5272939e6148887c9c1f04bc085803b1c1d39c63c287b69cd728dc3fc8a3498a31fe43f68c509cc712e41f79572868f0d1c4714e618c0254ca72cc30d061601ca728c72b0ec9393e1548330992f13dc64b4829905249e2723c18300c23bea280d3e50a01390e06695009c73138c411924a9c6f19c49994e29abce25b2712c2a124393886ad0896d1092382270ac4e52415) (q (ReplayFast.packedGroup 6 0xb2c52c8045132954e618d9628aa3304dc616931515461844a87c3431579542e09b92330c3e539e569834315514ea63a38448a71b4df45428a830fca29e29afc657150a1fbc53f533393522a7498fc04914094c5698a8ae9100e2b2298ac7fd0ffe2b0292fc741257d4906a85931e82230ed400d8111260a04327fbd3330ff21fb45794e6b822a5202507c33f06721cdc308859c8caf4d7c40387f1159d10260248a00826f283caab8a0f081239aca4081371b7630b400986570ff23a9c9c680589d4f3a9c6164657941e102473594811b7630b432b8ea789c61d04920950a8caf30b46dd813715de10245079481016e4c5432b804324bd195e19c91bf00a62bbc0f493a90cae5462507c1371b7630b419c8ea729ce46fc0298a0f0f322bba507cea7141e15dca7394811cd630b4204931909c21d2419f833d0ff21fb45298ff715e5539e75384091cd6520461684e329ce431ea8790c71581543e403880515cd539e61684091d4e520473584e3141e543c4028a4f03860714a739519846e2872a87ca472a1e070c4fd550f85b208dc50b550baa162b3c3f68ac2aa1720143f98af0a9cf27ec4028a02a6bf2bb43f98ac09d4f3a9c39a94811cd6138c2048dbb185a4d7c38d87b0a6bf1cd43a992c71cfe1e149af52438fe629ba753ca0f0aee3a9c529940f081230b419f833d27a248249218ff7a43e3fda753c4091b7630b419c8ea70ffa50de16e8a4ca7a308dc6d44a0f881239aca4081371b7630b419f83390026006c19d91bd141e4ea491b8ad9149227f43fe87ff15a62af493184e1090e11c4568848b154a2a4455989a10186539a9d4c339237e4a6c9d48ad90ff22b529d4c6150b4146f619f833909c646f4bbc8abd100a2b528ded237157a1fcc73f8adc941f10246168a0f15b21fe43ff8ad5157a121c0238a90941f102409b8dbb185a0ce42d09237237a011c9d44409826e36ec616833f067210242d285a1246e1cf49d191bf0c2a011c4f944099cd6520409b8a7b08124f4454184e314f2542c4f99437147e071411b8a0eaa1704dc53d8137290239ac9e88a8309c629e4a1b81c3147d50de09b8dbb185a1d04aab87b115021dfc3f58a84a7a336ec19c840900a61e6461644099cd6520409b8dbb185a0ce419d8a7f2a162a0c8df865121f610244f981c32aae28fa204c137185a29fc3fd8a791b760ce41d793d1090e1024a1b550b89c629e43f78801150a39fc5404ea78f32014a735ce6b026e3a9c9108a82a7a3187c306862314fe29f453887fb27a139ae7358ea7867230b46dd8c3a9cd748847538e6b2901540e8278a6ca9f355ec4f34e6b802639ac02c536d867e0ce40df81c114a62b643a285a49cd730b409b91bf046e30b457787ed15e64db45648137237e53e44d481a129fe08b473585df13ce0c6c068850f02e153fe00c83af00de01c434e957aa9f3010c502538da37e02dc11b946314093a9e9109557185a0ce4009801b0676294c9c6924324e649e4306862315d22b8c54e88071592122c23e847113523a9c5568ab929cf028c1ad8f9ca48736ec91b8ad90672004c00d8739155a490c4d48ea701463e9c2c187691f49490e19f833906761da4246847924da2a7455c8ae30ba6490a9c6ca531b7648dc56c81c3140948de19f8339246d4c26243938ca46f1cdc2d252219b761ed23d7c7350efe1eba727c48b0036004c23e8b598182329a2efc1811c9d15ce4ca804313e104de2b993b1026d079e5738aed0fc22ba209bcb59026e4884a038dbb185a0ce43da8c3b15d22b243f78af2826f0ebca0385732902103c0cf819502e6177c2e68dbb185a48a43da813709ca493c98481e71586291c4cf89db246e2a8aa50c0cb1be5079e19c8801149e269c0f38aaaa61327844d28ae71552293491bc0cb052237ce0518df2a4430ebca0385732902103c0ca8dbb185a0ed419c8e7f244252842188ae90a2e30ec23584e6a44315cc0978dbb1cfe0aa418783af280e5204207819f032a177c61683b50672004c00d955701ba11ac27380c318762ba45298ac913522ab40f3c3ff01463e7a06ec755076a007400c83af0036145c06e9225051246640f35019808628025acc57300264a822b9c01300b22d64a0385732032555c91b5019a80e2d642b98ae9046a28046168ae70fc22bb4187958b1fe915ce6dd87b516b2501c1158a33245608d46168013075e015c8f694690a0e15cc7478ac1081e49ac4f093090a6a393e0308da696b3501c2ef83af2442501c6dd8c2d06725284a748e4f280e30b46dd8339294253a41d783b716b21ed4ac58da904561abca7d877f0f621cfcb58853f0672004ca3488e526121b1c8369015216a0adc80c5309867241943c0901896b3177c1d78877185a2d64a038dbb06725284a7494e70bbe0c74198958b03e61e649849463808626a25accdbb067241b4a31922b16b1518ea038c2d1b760ce4a739463040a42d2a74c3b7075e0c2cc0b54e7a80e36ec61683390552539ca508da9076e0ebc198822b302d539ea0385df075e4882a50d4a10d8e1ae488454a1a20e1b048925497861e0cc250cc651143152060098056a8c7287c50e87f51435501e11c8da8a60b143c91645df8026177c11c8058a5870cfc19d93048bbf30b46dd83390bbe50dc00992c3223e1ae4890932d280e511e1158058a58730b46dd83390bbe) (ReplayFast.packedGroup 6 0x13b4265848b137229cc009801b0676265c06080a11f5e121c6e140dda762044415481e7026e30b41da833900260ebc19d83250216501c3f19481027251240cf81952f1e1e44909839708ea03723f1caed0ff62b3a3c8c79b0f320dcc89d40dd8a2e03742184111985a04449d885b3a80e48a2088c18d0b6630b43fb8a790222265c3c88a57237e010c4f98237209d1e460f3818d0fc62a12088cc2d0b661fdc0c68a7903ce2a140d08111234e1e423f1c54b24591e460c68ff08e7726ac0218a068c3f40644d245b3831a2a0461694810346067c91489a7047610260218a0285cf010c4d341e7831a30b43dd82e70812079c2d987e1280e2a02285c50b02d917a60a390068b6730b417387bb0812079c0c69407150510263f487e315dd0b9e61682e70b6611f42f48409026e121c2458a9d13520d0c56c9233263d102661687e305ce16cc23e8137090e122c54b89a529ce48cc20445e9955a1f8c55445b38b661f8c3f28ac08b672ba43f78ac885cf1eec61683b500260ebc00d82e70b661234243861d090226a423a8ac924622ab42738ab90a2a294c06184f5019a028c14787c11f8e240c29998268b6718441738ad9026e2a741a18dfd155a187c242933285cf18442f085b30f7630b43f282e7157a11f42f4848b0c2229242438a9108fa004c00d89a101861cec30f804913f91cee23e8aa51342028c5488137067611c4559804925de0d6c1bf8fb285cf30b43f287bb026e0ed419c8013075e006c173848d090e1874240899f08ea48c455184e70a2a291c06180a30b0a3f447e487bd0f2e4b9436d8fda85cf30b43f285b305ce1a7439d8aa3090a1ce44cf8829009227ea39dc5b3091611f4ade823b13ed1a76547847d150d0b9e61687e50bc216cc3dd8137083e0d0c54782e70c3e27d42f4866d838629022f4c753076e0ed4009801b09161cec9638791061254245ac42e7826e0d0c9188a41026e0d0c1738239142116ce3dd818d026e30b4541938d0fc611f453f8a7308cf18442438a7b03ab0d0c538418d826e30b418e818d0f761f9c9c68ff72412121c23e8611153a2ab41a18ad8831b0c7461689af15e606348df8aef0b662b640ea85cd0ba24b0c92441d5935e2bcc616818d063a2bbc14b85b315b21ca40ea8699124a25843b241d5935e2bcc616818d26320c7457782970b662b64233923b08de2ae4394874b2af651344f38a6d05f2092c06788a7185a46fc19f833b03a207542e5929b0cda4922233caef026e30b42f48343155a564c4b0896d124a486c34c957b13ce5134536869d08ce2ae234ec74b019e0bfc616833f067607442e5924903ae0d6c953845509e257d234cd1bf0cfa1a7434b92a72492075c4ab45b3985a0c740c689af15e64c645778297102a16cc94d8047247507568df81d503a6492434c92a68b6730b48df833f0676498c92485b30cdb075c11892a68b672bbc616923b237e0cfc19d9263249227042d9866d155916ce2ee872b0eca2584492921b08e62ae41ad85b312ba19f4a7c49c195de30b491d91bf067e0cec93192490bba1d2c4d4866d155a39444b684950676142467b922d13ce37e4536466d8c2a0cfc19c833d0e8647f490f866d2a0520560c68c2d26320c748df83390676184c978418d935e30b40c692330c22281498a848b261106364d78137185a2b640c68815262906364d78ad9026e06345648815890e2a741a1847d155906364d78ad9026e063430f861d140a2a741a189c1155906364d78af3154e2b8c3a7923114a609241468dfd153a1204556940f24f211d42468707157226a440a80cd031a28dca8082f703ae46e26fed23115b204dc1a18aad0e7249e4a074aa78c0a4b0a4e0c485239d099639c8264935f30b43ff9395135e27049be93152e8e1c1c93c951884cb0a8c05e8264938326bc9ca813708fa270473584870d32568c23883190d3a5d1cabd87db0e0e1ddc3c584f1091649e4982958905f255444fb8aa713362a846fe8a5aaaa30d0c4fe8ad113422acc5318dfd85260754066835b049637f2982c9f5150e2a444cc8a8914b22a4c14981d50e6203343a8841504960bd4ac74e6b938230b43fe81371377539c4dd49c1985a1ff419f833d0e6e18447359208935f4e5461687fd026e26bc4e0847d2b6e4c1490484870c22568a982cc2d0ffa04dc1db83af067611c4982957b2a721ddc24584872aa217fc30886acaaa319f4aa88a9713ea2a1c5488a8914b21a5c3988415049610645495551abba0d0caa889fcabbb27dcadec049133556de09b9233090e568ca9c870724f249cca858a96ab472a7c56e8343155d270661687ff138126be9ca8c2d0ffe26bc4e0d315138254664fd95192b46184455e5519985a4c5430e8a8f2a321214024899eab4727ec918956b8386291a4e0cc2d0ffe496416e8a46935f270417089aeaaa301244d046118c223fca4e0d395185a1ff419f833d241211f455489c115a61cdc735d21f141f0b2c53349c1985a1ff409b83431377121c54b49af9cd64e5409b801d0026006400d84872aa226bc4dd8a0f13820d0c23e89bcaaa34e5424395512ad5283e3368a0eaad755cc245956aab1327741a189d8aae700641d780751452177c4eb556b80320ebc03a95730bbe55aaab9c045132155ae022898aaaa34e5424381a12aa2556e4d58045153d554624381a12822)))) (q (q (ReplayFast.packedGroup 6 0x179e56985db15a117560508049076e0cfc19c8013075e0cec2e385c303c61abc1218817239616cea2485a08a130edc19f83af067617542f685e70a122ea456f85c70b86078c35788170485142619f833906761b9437c85c3251d02860508aef140a16cc2469462814328141db8019075e255c05087df0a1201c451b8a6d15d2090c2f8832b065e5254529892712d225440238043153a26a455c86010d5a2b8c34286d11c0301e466bc07d1e092ae619c83af067616841cb848923a529b619c8a6c8a1302844ab83390a1229b637786f50b411426050875b0a1208ac41b8a050086011c4d484891539142650283b7143e19dc9b640a1940a1d6c616818d15060284119822b24f64db450f40a1831a2a0c0f38af3061e255c19f833901421f5c3838cd7146e079c57980a1289a29b417e824b031a2a0c18787d70e0e1f6c50281d3185a255c14c874b0eb60cfc19c922915d255ec28485a313ce2ae403080cf11461a140238ae30c022a724abca0515b2070c0218a53135202dca4044af895e255a495c1211255118e1dc94dc84f709ec23148ab825222aa6fec52126bd206640c94fe9bf31cac2154d95878e3652634c3c718d130063728c0084af0cdc12b4cb187ca62825e1c3c717850b861708cb090531fc44144dc3878a4e4a695c30f1a55368e29f983699ab0084b6b4507904e141a65cc30f314932260858e4a983f1cd475a4505903614121b3c3e906cd2d66187975a80931e4c0244213840e084a5abc26f30ad2b260289474955b0ec4b014087840a021a553c117183d06f602781bc954b0f0c9ba4a11832e61b24f5c2053139270624e92a8937346cc976497fa8a6516a4aec207270d255e38c944a9257478464449018786549a231c27308c522ae1e39536914f0f1c94848298d6a368a3f1c3c716ad1ce63a9971c894b0f64252426b878e4c320e0c3372e9502860248a050142063454181e715e60c3ca4081a32b16518a050c049031a2a0c0508c2d15924874135822f0456070439b85b30c2e337a2d9c5b31409070650f8a0503822b62135c049014230b40248ac9243a0edc1d786ad0d320cec2ff867315d25e3c1354699867e0cecc66426b80920ffc19d85ff15b228142f3826b0c1616ce0238a9c84d704dc2c5916281430ce419d86e10dce30e49744049985a012413580a10b65102620489a68ad327ec021899e81bb070c56e40a1814230b40f3826b0ad2012406e830f06621a6461681e704d615a43fa8049053a2934168941114cd1a661358699009236a411a873914051e4600c83af054e59ca39cc0430912269a34cc26b0d320124009873914061e2e11a80588e731a64135804715311a66050804901ba30b40f3826b0ad20c3c0c687f5152e0cc415391e7266115a657887f515d9143e0218047133109ae135847d00920aa43a980dd03ce04dc700833104ee0c3c96387370997121cad14467a7ba27f44f781c513d509ae02482a901ba079c61680a1292e1f8a050d4070093063409b8c2d014209ac53c87fb14fe18444d78a7b132e01241a18a730e7249e44144049831a0284616826b14f21fec53f89af00920ed4538848109ce255a135c0a1031a36cc0c6847d14e604dc1a18a7b24664f944f9426588fa29cc2338136814306340248a3f03ce2a14050922d23c5098e0228996822305341b240a1831a30b454087f714f2012451f82910492079c54284f10a12143c53a89d523c6033c0c68a810e9630b48df81e7150a0cfc19e878b243e5134ba3867d0d2e4a9c924830303ae22ac135892b1202545c3e08a7b0e8629ca024c1e7031a2a14616833f067a044454087270fee29e402480a1243e3fc2050c18d01ba04445408727185a1fdc53c8049137246fc0f38a85026e0ed438387470e8a54e453984ed14f6275426583432476101c237856714ea13c424480cf282602844cb4049831a2a0461691bf03ce2a140ea8a73009248ec2378a7504c61c1c3a2953914f6275406785692586492424492ab132e0a6c1328e508ad306345408c2d237e079c54285cd0c424a6c14c876504cb494c4b084f1124a1a643ea4263950248ec2378a750e9646fc1288755067e0cf4963921f0eee295c12582630b9a4e8c310860714f64a6c9248569053225fc65c4263a37e101c97b4049831a07545398137067e004c1b68343009229ec3a28cd483ab0ce419e80bd09c24ea2024c18d026e0d0c53d87450092098c4cb4049985a46fc30a8049253504460c68137185a04440ea8a7f0ff629e423e848b090e29cc4cb8a71068629ec919882883ab48c409b86110c3a09940ea8a7a822306349188c2d1c9e29e43fd8a7f0c3a29c40c689af24b220a44cb40dd831a30b41da811101ba1e4453c87fb14fe26bc4cb895d09d6255c91892590c3a229a4aec18d01ba0444616879114f21fec53f861114f604dc4ae923104ca18740eac1d514e525760c6811101ba30b43c88a790ff629fc4d7895d12ad26be3088a7b026e12145398343091a29c24abca3f185a1fec53f861114f604dc009801b132e255c53980c3098e0d0c0518a710c3a16147e449578e7212044ab495d831a03740888c2d0f2229e43fd8a7f076a139c24287390902265c4abd279114f29c4414c04913e51e460c680dd02221e440d08997090e20560228a708f2303740c6811108fa29cc09b83b51372) (q (ReplayFast.packedGroup 6 0x2b7c2ee81e7831a2a5a0e8c13706760cfc05080b70b9a49b41db8339075e06342068c39152e2a4c2eb85cf15322a440e88737045219dc2ce41d195262a5c1d7840d076e0ce400c80710d5a28a434284772211063619c833b0bcd02de05083b700320ebc05b81e703e206340e88235045201c418381370fbe0bfc2b98ae914fe28cc39785d50d5a25bc34c8ae70a120a5c3b0896d109238240c0818713c20b044e245d5814202dc0f381f1031a074411a8229075e0064038830705fe15cc09b833f0676172cb3e8623105e2ba431188372d5214222b9c1370fbe0edc19c83af0ca22a0c51b86530d5a2b8c494868508ef01e479342ff826e1f7c1db8673075e2b645698a7b146211dc33e86ad0d32183c17f8ad50baa2a4223bcad3026e0cfc19c83af0676172c56886851e4e01e403b9109257241ba183c0b7031a0c1c23b4509941e29fa23bc58b15b10c1e05b818d03a2079c050823500920c1c3288a7f05961db44ab8a66860f012453d876d105e5044183418d8142079c0f883b7016e19cc19c801300320ebc02c8235045201c40c684770a121ab4792860f00f21034883418d876e19cc1d78ae915b22a0c51b818d0fbe194c356857315c5194e0c687df067e0cec34c85cb0c1e2bbc33e8a9d0e52175614b85b387fa2ef2284c3b7016e19cc0098059014208a411a805703ce0ebc02484770d5a1abc34c860f282220dc206850905ba0b2c51e8a5914c607541a18a5a8a130cec53f8a7107fa5ba223bc0a10026016411a8229076e02dc339847700921f7c1d7801900e2079c0f8833f0676172c2848a7f14fa29ec2b9c685125201e47ad450986760cfc05081e703e2172c0098059046a08a41db80b70ce611dc02487df075e006403882f705961db4417941114ce298c5348a650d0a24a4703807b1eb511de0248a2705ba0b2c5118a252aae255a0f3c3b7016e19cc05081e9067e00641d7833b24da36a41018235045201c435681e71eae46348738215035e505451b8a2711360b74a7741e7875e0edc19d833f014249b46d482290d5a006403880b70672079c5698a330b1649fa0f3c3af076e0cec19f80a124da36a411486ad003201c411a80b703ce2b645688a7b14621a147ac806113ba004c02b8cb5060f0b2c53141e786760cfc050926d067219445718a370d0a162c89041d183a2287c50c8a1a83a3502432a865315b102de05083b7067e0ce41d7833b016e1f7c0c6804903ce2a0c5798235045e0c3c33b81d124da167435687070fad07461db8339075e180c4618cec816f11dc05b8ae90142004c0f98059046a5254a1b8a7e816f30b4050833f0672004c00c83af016e175423b86190c06186c06381d100e2512402c85a50e4a0c1c1fe908700ee3cfa23bc339002616ca183ca99152608d41148a7114520a5c34287612aca1b3205bcc2d016e074600980a10452016205bc64901420cfc19c80130b4a1d1402c8235016e28dc51382dd1445031e19793c8816f0ebc00c80710c9202841db833f067208d42d085a5118648dc41793c9106e180c30d88770e8a15542a486ad278253b405b8a830bbe279a05bc81b07fa1e7c35280611e71028600983af0142012428486f5105615cc195832f064e1db443b8307105a02dc02c922b045650440e88043134a269c4ca89910e960a64afe824b05fa074c4b0884b05a2031c4c9816928e2097a0e8c22b24560cbc37a804303a10bfe19f83390e4a1cbc39385a515a907464d2899f132230244c540b7867214241d78877191215cc05080490eda1bd44158307105a1d543c88327065e0cac2e687df076a004c023944900ae0164a0880b704561cc44ba80b928e203a440d816923e611dc0e886a505fe2b045738ab51552131c27b81830e4e32b24bac0f5027a0344b7047318eda1bd41da8339282e5c1421c8cd92f310bfe009805701ea026405c947102d2206c23b86a512ea1cc417f497595463024515481b94b20b4452042ff8d4a0bfc5588c0914591a964e982d113a10bfe06782ff192e2b0a17fc0cf0ea20a64afe925312da13dc17f8a60860f0ce41d788771912012419786f50fbe206c2a48975091211cc23f98130f221a940238a9f15122a1c18389d692eb012440d876d0dea010c00989a5134e26acafe896112ee49bca238990924f08ac51746a581a2354a315c6490b4915ce49385090142012437a833b067e090c41786a50c5620dc41584892822010c4cb82cb0ae5249e05080490eda1422415c0a10092142437a8dbb105627cc493882f28220b2c4f849278eda0122415c0490dea28042e687df002626a4415881b1406281c3938059124e08ac4c689ed053649bc4ba876093532804bc789fb1b5201241ff8327065e0cac3ef8013045627b402b89a913de0b444f882bf28221ddc1828a0693530ffca4a80b713fa2634328818b210d255ea08882e924f01243ef801300ae016405b822b13de27b4a30897524dd142605080490a12249c37c85ec924f14240508049102f17542f6c339067630e494645098026512405085ed0a1201242ea83390b420cec61c839715222a5c32881c322c6290403e850f213e0a848fc825e8bdb36a419c85a101420124009833b0df234a411c822d18720e5c5488a7114522dec03089d700ae32d41658a588bcf0e5c2eac55f2f1d142605080490a1217542f38ff3208d) (ReplayFast.packedGroup 6 0x48fc3a092bf155d032e0248195033e05cc06e828f0fbe204c4108a55019633e4578428f809203741478a4305362952147c04901ba0a3c20ccaa915da0a6e3bf8e7c851f30b40d18195033e05cc02480dd076a0ebc1ff8801053621e4065877f061e53ec73e851713362aac23a8045150d032e55789e913561cfc12580cb051e48d214dc137032a067c0b980dd0092240c491829b155e2bc44f489ab08d612040658abb153e13dc1b9845485371dfc18794fb1cfa13c455585390e6a13043d9424b86720cf42728448837f010c4fb40dd81ba57ec02440dd8026015c06e829b009206fca0380dd05363fd4153819f03320cc4187851f049506fe19f8339104a29340df81c308322b4a125c30f061609f41d7801900de092c06e833f067628cc4f094e915da2b04bc781830b961a2cb578e4684970c14a4041bf83d20cfc19c84670e7a16943358a4d037e286a06ec29b0496037424584870a1d0c160248dbb0a0d0376024829b0496209c09b810b060a17344138c2d0d6a0cfc19c95fb0c16037439e85a5257e19c49f681bf1441182e19f8339149e070c0df8ad5143a106639e8b8a860b0a6c024824b104e04dc0858c2d0d6a07a460f82c12bf60c1439e860b01bb57ec4138c2d0d6a0a643f480dd061e53ec05a91fb09e210640e189dd2af22aca20cc9d12af2291206ec0dd27d90c1635a833f06724afc2d193ed0386500456e42c1867e0cf482391cb0eae142439e9226831b0634549424b8d6a012414d83392f1e322420c862904961a5c19f95fb2cf230b435a8047031a19b4548424b85361064395804906721ad4bc78c890c521a5c2f2896912a217c419f82c107fe1b4c32497790672092c02486b5053610642f8978f191218a434b872b0bca25a44a882c107fe1b4c32481e92f360db4afd8299177a18c433e8c2d0f260cfc00c83af0676189c9ee91a3040601c4bee8f1d065e01dc83242c185361064395804906721ad4bc78c89049618a434b85e512d225444b089770be207a419f8acf0c2e1a6439382c1157e1a0c31586cc85831ad419f833d06761d5c73091a30e460b04517877706091c9e35a83b7075e19f435486d10c020b0234cc6b5067e0cf419d94bd0c4e1c8c3bb87851946298451783012c0e468a30bc29b00921cf43a086168d2f1fa44008ace8c53204c95f8c2d0e7a1d044008617aad62af220cc24b05360ce435a978f1912012420c92bf0e7a1d04305c60b15a910661258ac307fe0a6c19c86b52f1e32240f48049067e0cf457887ef185a10643ab85090b9a185c2ff91d50c59142619f833b0a12170a30bc29b06721ad4bc78c8904962b0c57887ef185a01240f483ff08321d5c19f833d0b9a180456a85ff0e461d04305c1c3149d17fe19f833b0eee1e141828a69146a0c04c64441995e20ce464486b500920edc19f83af0d52411c57086831d3a45943d097790c4d092e14d83390d6a5e3c644804910421cd461692bf04961fbc20c8a9f091a010c4d54419808e0a6a125c6b50672322439a92bf1042307c2ff8753067e0cf439187850eee2b3c55f8a610d06092c20c8617008e2a3a20ccabf183e07a43148abd08ea1ccc20c8415156117fe09b8c2d083e0cec2ff860b2b461fbca878a8e85371a9414d468b8d0e1a2c56f429b8d32012419f833d0e4e281c3aa877f16b20a6c39885e10d2e1cbc39189ff124a1cf439a874112c227f450189ef0ba25432398c9fb00920ce4500978f1002280c39a8c89257d1cbe33e877f0eaa0cfc19e85e12a0a1a5c39189ed13fe1cf439a81d713fa545c501429b80921c9c503830f0d321f7ca7d854700921c9c50380b5139a47ec4fc80cf061e1a643ef94fb09e21cbc2f685cd0912121c4c68a030536494a397c0490e4e281c18786990fbe53ec3bf813713ea0d0c29f924713f91c9e34c80490e4e27eca038a010fd2280c245898d090e01144fa46ff826e184424386ff13f91c9e3ef81370fd61fbc5018a010c22307c4fe861d0dff0d0c4fa46558caa13e44e64699809230b441386990d4a27ec4108a030b9a1d7c4b48951104a28041ff8813140e1bfc4ff86830da11bfe616882713f62084501875f12d225444128a0107fe204c503833f06761b4433e8687234627b2352c0130f151a660248c2d104a209cbc788211026004c3c5833b067e14242e18a01140e27ec82389ff0d060ffc8b2465589e213d40e889f88ca7011c538465186720cec1cb930e8bcf29cc0c389bc8bbb266c0c48a728bab28d454085df13c5174e18482be8ae70cfc19c85a28a130edc0098019075e006c19d8def17061aa21fdd26d07f50c1e1838ae707f70c1c56f85d115a50c1e97385cf0bae2b52160c2c115820fec54b42c187fa0ffc54741f1867e0cec69741df83be183c2e340b7819a21c443c921b12da114437f80b683cf29e451785df13b5074619e833b01b2119205bc29b0ec502860508189031629e2050c997031e267a024c04927a20282024c0a1067e0cec05b85cd24da07440f382c10b9a0bfc0f885d71532012457742ff875e0cec17f42c183ce074419d833f014202dc2e6926d075e3fcc16082ff86da1034b6942c18b9a07c42e78a9100922b620f8cae3152601260c6804883cf0cec19f80a1016e17349368ae915be01240f88ae71fe62b4c2e981e683e32ba4024833b067e028405b85cd24da))) (q (q (ReplayFast.packedGroup 6 0x32c05082950b9655f402180b9185a0124017801300b262ac5018e850eda205a0e0c049005e004c02b9671019662ac23a40b9805e0944009805900921f7c92580dc805f004ca24840909e2032c05c80490026016402b82e7150a0c54540877f1c6e1d5451f8a790f6a38543db87df101e29cc38695a12f1e29fc4b0896912d60ffc492921b12a2247c29e85370142060c26284c313aa144c53a84150f82113c017848f14fe29ec54085e30da627544c3833900320ebc1b686d107aa070446b835f0b52584451387791939102606580b900260164024805705ce2a143bf8e3714f60c5454084190f6a203c53f85e314f20ffc70a8a730fbe28fc204896112d2486c4a8862b0cfa1b4220cc0cb017228fc024801300b20b9c542831515020a443bf8e3714f629e4324866f14fe0ffc28f8c2d0bc621f4314896904ee25443ee867d0d950c563bf873527790b9e06580b90026016402487bb05ce19bc2358c2d083220d2173c0cb01720b9c52b8a3f14f201243da87df05ea25ec4b283150833012400980591d0a5e3c065876d0ca1102602487b50fbe032c3db8735062b568454042f58efa0c043dd95cb0e9a10244ea42e7819629e4024801300ae00641d787852aa64f6403789d5144e060c0308da7025a0b0a05cc0490026016402b80b9148e0a3417382f51d0a2b0c396876312da21241628a612aa64f644ed8a2f0302382217ad35b05ce30b46dd804901961e1417a92ca85cf012400987df28921ed205cc0490026016405c87df0fe62014403924b15da60ac57340b9831e01240098057185a36ec05c877f101e1edc173828d05ea0b14024801300b2015c6168dbb0efe1edc3928e371c2a203c406818f14d2299c52d8a6307fe55f42f18e0712d62ef417b891f0cfa289429e84f127850bd6024880f01960c54bcf42e78092187c17c82f513a2554c51e40b9809202e417387070eee1e141258687167219b434b896112ee10641628a550e9a572c27884f513a20744522441994de1d3427884f909ea10644e946878d0e012405c82e70f0a092c3bb818f002601647428699051a012400980591d0a092c0c7833f06760c8c16288bf14ce29bc4bb868b0f7d1a664c995e90cad1a1e02480b905ce1e141258777031e004c02c86991d0a1a1c4c98a230cae0a5493a8e088d0f0a34162868724ea299c5378ca31449195e32b8a4c8d33012417387850e0e02e40c78b390cda1a1c46089650d2f1d8cad087670e5217342b98a488d0f382451182c514490b9e05c8c2d1b760124009805901961edc96587250e6a2ce40c782e727b2092c19188c112ca1d8c33642e796721a5c46082e7046e1a1a34bc3231c120bec51c42e7967225943b182e68d0f27b44f78e21140519b65278269858a29a205ccdbb0cda01240098057017230b40c780cb067e0cec3bb878504961a1c41a8269051a0b145338a6f064622fc4bb8ca30f7e2894345c67d0d06468c5324269831e29345218a550caa25ec4c088ff10920c8c134956908f22912343c0490026016402b8e850d0e1a2c1628a4e8d171e14125818f052e38a430b46878092004c02c8e850f0a063c5348a3d14de0a5c2e595a08cdb01240098057019600641d787b70e6a19b452782c514d2554c9ec806f0baa04b490a466d8e4a063c14b876312da2124336867184960c8a336c297031e012400980570ec625b44248e092aa64f648d289ce8537032c53c85e100920cfc19e92bf159e0bec14d87230f0a4d6a14dca79067e0ce43ab8753051e2afc5618c2d052e1bbc37a83230b3a230455e89650535195e52a8655867e0cec65187bf144619f434191a3149518ae19e833b0fba53b413f89d508ca584c53a40dd8196012423580dd0a3d18a606580492f561e8230fc0490e7a1cd43a08a49149e381c5264617817256843b185d18e56290a125c2fb05ea29ba05ec0bd0495172e17d8e288a3f431c53c8a81100229fa283c9af08eb4f8c4f9446b9bfa195c53c44678cfa1a0c8d18a7c8833074452e440989e207440cf43058bc25e3c70d429b8e5217443b0428f8ea61d54920419f94ea13d454240cb8026032c02b40dd8e6a4afa065c305033e032c02480dd15461394910419f8196012406e87df104a204c4138821064e2b045678aa3158648fc52395a112c225dc0cf88e514c1067e3be82cd1946249c50b40b981720a3a065c0490026016423591ed28e2032c91f91f70e7e501c14d8b990d4a067c39d429b9026488a0cfc61f00921fbc61688210fde067c4bd894f08120a6c4f886552bb50a6e1ff87ef0be21b443438043045626420cfc96508125684b0589ee8197004c02c85210196012406e819f05361f7c41288212f1e2aa455583ff08ce106411a897b13ee2594b0544678f7614841da83af08cd11ae29080cb01ba01241da83af249e0a3c521819f0f760a6c3ef882510425e3c5548aab07fe56844b089770832119e4ec851b030613e48414419aaa6296caed84f109ea0744550429b81ba30b4a03829a833f012406e8aaf102630b4a038dbb0832200473f8aaa8197012406e80130346067c0ca805923f24a84096828f1546266c2338aaf0196204c925446793b22a8c1da8339075e1eec28d84f908ce209495c804515520ffc881915120523ab47de4467985a492c14dc7ef15510a3e39f824a8197037402480cb04a2) (ReplayFast.packedGroup 6 0x1cac0c48a4308fe264a0e0c0a105f6063405c802f0092208c3ef877d058a293432a829712f626044b28849058a0c8c52681890bae264c3b0847f0ba10636050802f0092207c0c68a4f04d202840178049103e0634527828d10222bc417d80b910462b9c34185a90fbe0cfc19e82530f0a4f6451a81d703821c8c39e830715aa24a4b08892d10922294191807b042d063601780491022207c57880b910462b9c34180a10fbe0cfc19e82510e82063453487850e46070614082be831b0bec3be87bf130221240ea82933156280a05cc0a1005e0124408881f10461f7c19f833b01722b9c5788ae105f614242e681c10eee1e142ff8a6907fa0b1454c8a4f0c1e280c149818d03ab0c8c1648189138e59c44d341c1805e012440f80b915c21d5c19f833d0382293c12887410e4507060178049103e02e405082c514d24f6405c802f0092207c4118ae11022032c1db83af0d5e07c4121418d917e25dcafb87bf318e28d205cc02f0092208c05c8adf031a01240178823149a204405083b7075e0b1453393d90d5e07c40f3418d809200bc41188110a1217340508aed05f61d5c14b87df067e0cf412887410e461e14533876712da212405dc323059206244e29671134902e6050802f0092204441187df0172063405d81c103aa0a3c52a89ef05f60a6c524960f1c0e25840c3818112ee26d44e886572aa61df451e429b93de18040238a40851f075405087df28c225b4424872d052e00bc0248811067e0cec0f391a327b219f41258bbd00fa0c8a0f3c02f0092208c065824283ab070401780491022208c1db83af03e2183c301867d0d5e028414b87df00924f640e88a4914821ca42d941d1852e1cb41628bbd07fa29620e0c02f0092204405087570e820cfc19e82510e461e1412582970fbe03744b0896d12ee212419187570e820cfc19e82510e461e1412587770676061c0c48181038259c44d58ca30f7e631c4c841c18eee272c4c489ad19460a8406891c9136106fe0ea847f1311067e06580490bce59c42ee40dd814202f614b80bc817702e40508297005e012440887df15ca0bec05d8a4b01ba3014191418d8172028414b802f0092204441187df0a122b9417d80bb149602f44b68849064603760c38189138659c44d140bd8fbe1d9a05dc29728c225b416d82c51092270c53283232aa606044ef40b9805e012440888230b9a17bc284818c814300bc024881f1046032c53f8a81014217342eb85f125fd028606587df009200bc4118a7f10222a14050881f150202ec19f833d017a1c8c3c28a57017225ec4b2801328c228fc3af8a7303aa015a05ec0cb005e01244088a85103e2a044118a7f0fbe1cf43a08a7b147e39e44b0892512ee02e452b80bd14fa58449ec8a26817b032c0248741147e1cf453d81c1009200bc411881101961f7c53f8a85103e2a043a08a3f0e7a29ec73c896112ee02e452b83b7075e07c49ec86ae817709441298a3f14ae0a4439680b912f625942f287610b9a175c97f40b98efa0c0419f833b19461efc2338a268143032c017804910222a144118a7f076e0ebc3ab956114fa1a0c2b1855f1c6a01f474e402f8196012405080bb185a00bc40e80b9150100be024802f017630b43d187a90196028453c833f06720cf4bc78a7f2f560ffc391810b1cb502e606580a1017630b405c8a3f0e5a0a44024802f0f461ea453c84c1076a0cfc19e83af067617844078723150a1d643ab929d14ea067c53e8e7b017a1d8c1ad896112d629c44bb891f09060bd429d84e914ae060caa989d48177032c05080490fbe03742f081bf24821dfc95f923d0e8229ec51f80bb0383070c4f940bb8142032c3ef8137009203742f081bf24824afc39f8a73067e00bc3bf923d14f60d0c5388741147e2a04a828a27017629e4260833b24c6188453e92ab03ae54344b0896b124a247ca8b867d2432494437d89d509e20fcc0c18538837f03743ef81be81bb1f7c09b810b01b906fe06580a10092496c28340bb805e032c02483b7067e0ebc3d58c2d026e0a3c08593228143004c02b833f076e00bc06580a1051e0ebc024831f1c1e4c8c06e87df026e004c02c92a1045a34a48de80bb175606fc37092412432175440281e6837f0cfc1db802f0196028414783af00920c7c707932301ba0cf439a8e7f0e46483c3c282c524860a6a05dd5571d4d02860178049067e004c19e8c2d0f521e8c0df8723017602820dfc3390bc25e3c64440a1805e13a461680b900921d643a987550142291c5518acf15622b0c14688fb13b6554c9ad40a1985a1d543ac80a1017200bc2608049031e06fc14b861712d625b448f88490a76070455d82fb064507060c784f509ee27a4aa98670837f0ed41d7929d0eaa1d4c140875900362bc455b866d09ea554ca4895411c4d028605080bd817a55b2050c0bd01960284024802f0f461ea41da833f067a1c8ca888304817b00bc02480130177139402b40b9809200bc3d187a9067e0cf4128872304ea362405c843b2ad902e61da9671017500be024801300ae00bc12887412ce262ac95f873b005e012400980572ce262ac2b480490026015c0178741017207046dd8251257e39c4125967101960284c5580bd03a20b9c0df41d1932a26341498323117e25dcae595db131613c427a81d113390b9e024801300ae00bc05c81c12ce2)) (q (ReplayFast.packedGroup 6 0x269c3f689aa814b107c05d80a1026e30b405280bd2b460d0c3f68a98833f02840178049067a0cec3bf9264831b02ec05c85e1014230b4024873d257e01140c4ca990fda2a7a072c0b900921cf42b986150bc24afc0238a06817b02ec14a841f017217840508137185a00bc024833906762b5454881890fda30e4ad185cd016a4afc4ee94a101790376051841f017202840178049092a033692d850f0dfd02964cc83431341028e05d802f090e11bc24480a3052a0a5c4d340a3817602e40508c2d005e012405180a50e7a02f456a89a1156609240c487ed019a390c56e8df310e202d4a8285cd13ba28c49618cf515a1029605d80b9014230b4024833f067202943f68ad50cd6184c2ce40a58172178402492bf014a184c56e40bd8e7a1d0452440a58172178402492bf0ae62b72051c3390676028c2e68396814702ec05c802f009202f406e80a50146262471c82d9131d037605e809900920374c498a4e81bb02ec0508c2d0fda03940508c2d01761fb406e40e581721784024899324be26aa06ec0b906720cec1cb8621008602e42f0804913de497c50340bd8e6602ec05c85e1009202f406e876512d6211c0c692bf0e8229140728992831b028461680bb0fda2aec4d580e5831205ea06ec0bb01721784050802f0092293c55b89a70e82062406692bf01ca2bc44388873243623dc3e08c95085613c44f184c10ace065c4e3924b05be287205ec0b90092096405e81c50c16287411b8a02817b1ccc05d80b9014230b401780490eca258c4b588f7108e0b6418f82db017a26fc71c8a12817b02e405080491bf2390c260924b131d02ee05c80a1026e00bc065804904ca2a0405d80bd0e4a1cfc39e874114e629ec51f8343052229c4203846f09121d9453a899712c6033405188f724a637cc6fc84f102e613042b340bd819602e4050802f04ca2a0406e80bd0c2629ec394862113e60a643038a7d0bc2012495f8a85017630b423d846f09121d945398a75132e2584066892524a61ef449f40bd81ba032c05c80a1005e04dc538818d13e6185405e8a7a831b032c32940dd81ba032c05c802f080e194206ec0cb0ae629ec0508137005e29c405ec34314e611fc13140bb8172032c050802f04ca012419f83390b9a02ec39e8c288177173454092ab14f617ac97f40b9819602f453f8049017202ec05e8ae701ba028409b8c2d0fda2bb408592be81bb173419f833b0e1a1cf41fd82c0817b02ec05c85cd014204dc61680cb00920cfc19d91e502164afc160873d24da0c1a05dc0b90b9a028409b802f00920ebc39a848704da49cc20692bf05fe17b42848a970bb62a4a05cc0a1026e00bc06580dd031a29ec05c847d14e60d0c6d940b9819602e40c68a3f0492037453d80bb014204dc616802f00920edc1d791e515021dfc05a874b052202f44ea8a73068629c42378a75019e494c278950d24a21f644b082f306324b3492a884b144e183c0e989f2831b037405d80b9014204dc616802f0092200c085818d0efe02d495f80bd0e6a2aac5278ad513c60d0c124828d05f22a642378ab70ea2033c0cf81bd15c206fc51a93d904d106fe0eb8685248906f619f833b03bd067e05d80a1185a200c02480b901ba063409b810b257e1cd456a8a4f0386280a0c6c0a1185a1fc409b802f0196479423e84ca81bb02ec0508137185a00bc06580490e7a042c95f91e5091648cc23a87f10e7502ee0508c2d005e032c0248a7f01762b9c3f68aed016a27840c080dd0e7a383c95f40dd819629fc024802f014230b405d8ae70fda2bb405a89e10efe02e4526828d026e02f455494e7152e11bc55a80cf24a613c49168e2c817b028401780490e7e137c3d940bb814204dc017847d137600bc24589a5014248cc80c40b9814230b401780cb009209443a092bf017229fc57687ed15ce11f42459231090e269454b950b203102e6024874104a24afc0508c2d005e032c8f2848b090e02e43f8955a817300bc24580cb102a265a050c049005e208c40f80b903821d040e882510142063414b83af076e20442d486a90fbe0cfc1998013067a037417d80bd0646061c0c481bf033e1cac3b0896112d225dc4a880bb0d061efc3e18bbd0d9a1ddc3be877b07ee0fe439181bd0c921edca348e0481770c8c05d81e683a316a419f83390b9a168c18340bd9182259405080bd031903760e080a1031a0a5c017804910221f7c0e880dd12da212419181870312272cb3889aa81bb063405c802f009220444118aed0bae03720e8c049014200bc408801305f2092c4f4955300ad07060c680b9014200bc024881110461f7c0e08aed14aa175c1628a6f03a20be44f4955305b6272a0e8d46112da21241628a6f052e0c8c16d81811396554c4f441c181420bec0c682970172012401788230fbe07040ea81d112f626044b2884928c20c8c2eb81e783ce299a0e8c0a105f6063414b802f0092208c3ef81d114ce079caf7832283cf061c0c089c52aa627820e8c18d01420bec14b80b90fbe004c34185d70f7e5184380896112da249442485b10646075c0c4818100ae02840c687df0172175c017804903ce0744244899483cf554c9ec89ce83ab02840c68297017200bc024881110461f7c5268a3d0bae075432b86fd0ec225b44248323030e06044da955313a1075614b897b1302259442487610646) (ReplayFast.packedGroup 6 0x92c7c341cba0be18cc02883c107960cdc3cf975906ca509c84d819f893a148caa7418983be01e40c6802b06ee0cdc0c48f031e020834a2491e900423bdc0f78ec9077a4f3c2c288d11192234c449885500963bd402881af013720e404d81ca8313063401583370312067c94b800f289207c20cfc01303120fc40ef818d07960ddc19b929724e2003ca24905d213e42440cf8051035e07bc13291e923fe080c131942728da042484c8f850776127412d862f038e22544754265a13e07bc0d7906d040a5e02131c365027a26e49da888b0aee601a0c4c1df031a0ddc0bc90a52142417c10681ef035e08148f4818920dd077e0098079031a00ac1bb833703be3c0c106944923d2016c0108ef7022a3b241de82631e0a4e9c6e685770f263bd41a58051035e2324467883923b202141b2813328063bf4b118efe84c701e4a2480211d92083402d802b066e098c0998365010e3bd2131c07928920084764820d00b604548f48ef71b620ddc0fd8efd1162109478383a304c63bfc24e85231201098e03c820d23d23bdca2480211d923bf420984f11dea0ddc9e688c911aa59342d683cb2a4210941de80791b5636bc19b8051035e18dc42288ad0106128422888fd1286096c102858d23a1077e0c6802b07960ddc19b81fb03be0fc411195df0dc2088494b92710406083400a800f006238c482e81f12122067c1328263049a41b2132c19f212238c411086e104460fc40fd83f32132148c132816111f2466412194d1054e429c2b387b50f365daa132d0912132127482e8051027e0d94650887502da03fc18d88810d5e18bc1d642639c62058c0b3942f06ca466475689b904863e14464829d054e4adc1a441df831a00ac1bb833702f2429482f820d0dda512402881af23d2016c010906f1f0e0ef40ef909302660d94102825b010a0adc8e888410aee227c33a862f03fd077e0bc820d23d241bc1de944900423e1c02d8115001e417c028818d03be1094467884523b202141b2968d2742426a130c63709460adc080825684b33bdc129cc571de909463ab97ba849b07ec0be424b86ca0adca6d41f187e249c48f6942920ba04fc7c2836510ea01440d7811d010a4e7a0f3c2052755077e106818d06ee05e48378059279a00847c341d5841a52ea0e8c30f102653ea0e1c4ad299d070621b9594837b06bc103863329125be20cfc3bf078242420c6c18d20f2067c03c8ef9252e414c00793e1289241ea0c6c19f1c2e07ec03c8ef9031a05f483141a18f3e0f0432f92ad2ec906360c6907b06fa06820bec0130046617c11083f102fa0eea0d2c66127e607320d0cc5720a506360cf8e1703f60834682818c833f41f40bc818d80f23be20bec023072650848f587890d6504ee24c813b092d05e61f9808102f241e41c0817d20a606bc0f793e120f608348f4906303130ef4bc0417987e602040be905302f2418c8f4820d20f638440d797a3126e24ec8f0888f30f661dc15b8f7b030b51c41b2417982fa0fcc040837d02f20834c25907a82f30ef40bc83f301020614bbb907a830b414ca2486ed001e08fc0d7807103d2522c2bb85f282fb0fcc040820520a505e60bc83f30102414c107820502fa47a4831837d077a5054c25945f2fc6226c83d857720f22334a2486ed00b6008433d95532d6a04cc27196bd06c905f61f9808123d2418c1be83bd3096517cbf1907b0aee41e4a249819255d05e61f9808120a618dc11096b3041e080c116822b041a41eca0a83c10d76612c8f0889920c624dc4a291ff2f46535cbb88c690d2215dc83f879320ea1eecaca84e1106505de126824f107105c60bc818502fa05dc57d413b8e864c02068c13b0966034207cc3c50c6606bc8eb88d11192227c45680f9107104de1e38b7c81cb1e7c6ee40dd823e361a068c08f004250ac086929302e2372c06893f904c202fa066cdcb27e205c2065c60d24e502f6009931b31321f6205dcd450862344205cc03527aa0fac1078bff06d502961c4958c814708844b740a18f8e49a2024c395183d00be7b881211f9500761be83732259006e1e1989480330dcc1be9130802702ec05c85e1014230b401780cb00920064009848708f6122455587ed155e02d4a828819257e276451587410bbe152c0d2922d1c72282c52d4013803200bc290801308fa122c34e80451335004e00c80bb01720284616802f0092004c00d8aab0fda2abc05a95051032067c4ec8a2b037a125200dc0b90bc200bc024873f08fe4afc00d8045017602840c48c2c803702ec05080bd1859006605d80b9014230b401780490672006420385610aa6006c308923901ba02e42f080490e7a4afc072401b805e02e4203841f0176028409b80490036568c05a9505103255cc1a195890bbe28c200dc0a1026e00bc05c8407017630b402487ed0036122c0664019883e02ec0508137185a00bc05180a50916063400c95a30fda006e54c834315a900660518049005e029405d80b90bc200740098019003602d4a8292bf0e820704ab98a4103420b6c65241c1805e02e440c80492a0a02d420f80a1026e028c052848b031a02ec00983432b1228c40dec9470bbd063605c85e100921cf495f818d01cb039454f418d8172012439e85730c2a02ec0508c2d01bb1fb454c80471405029605180bb014230b401780dd08e2067c052818d017b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72c7758ead1da918567748f0f0a223b4a309c3371e3a3b44773860d80560dcc306460b84b6182a308c07d0115182e09484250c1518360278ead05724322288c05105710c8e212825b1ca602aa177c41f12010a5e03c8296857306bc15b82050a1a021428842b580ee420214bc02d07ae1b54324867d05720834a24805b2766373401081150b2a1e4c13385eb0bda15dc2e6825b040a4eac62f888b11221b3c42b88b712aa0bbc1788849056a0c741208245041e18640338c610302200c14b83228bdb01dc82a42b9805a1b5419b863d23f208340ea93fd298a17c49d98dcd022a04b42bb873d0c0e0fdc016833705721834b4d85ec8c1b409c864860122a10ae67dd8f691f1e0f0c1b982b7040a0ae41a5460ba79a5b3446880432ae1181e8808f9f201a59dc8564601894e14322ffc3f12ac24f6a2f8c03b191113b613387470f5a13b2088c149022117be0ae895e8bdb109436a94fd274e1e4c2bb8ebc8bd701dc7be45e7a15a3ff47568f8e8bcb53cc25fcbbb097e1c2c2d145df811e007a0bfd3cd119e476443588c923661094a33817f1e760cec77345dda7f64e222edc42506e20f0ca9793cc84fb09f491792548bab190493045d1a82220d22e5c7cf130916ce21e87cf09f516c61df85232f7116b6aac88d689d31904274459f91ae4c5a2cec11b094609aa22ec5632965055e042811d015503ae075815708b9166619387cc8b230cbc2b197a08b1b1b84110825127b515ce19b88ad11aa2d0a0d8c1b1117915a644981ce8a77401c62b90168a734a84900800f252e3b8462b8ee28a6f3c2468c90b08a3f315c7884513a98a3e5a288c8410756574a287cf1321d2526c86f450d823a021402781af056e20f443f92c88a133bcc0ad90428a0f4f347b144f9856e52da1fbc3ed085a0fdc3d985b528dd13d67878c571e3d10b61f6842c89d312dc17a44dfa16e5bd480b44db98ae3c5a265d11318ae436a130c12104c102861f780a0898b1b948d544c389725fe2216c4b70c8a0bd2143cbb70fc50a06143828102d24a7a050c53f095a4a7417a8451014210b2258d8a3252d122e12d96cc88eb12b429f943927164cda238c4ad07de0bd2235c287050205a4bb14467929a4d02228c7ad316110b625793f4814314fc3d594a30dd21db4621882d085a0284a65444f853a097a221c633041210aa219c3ab0cbd06f6003987682ef01440bb81bc88571e7c011953506aa107c2bb932b0fc510761058c3c8833088412844158f3e05f2209c79f254910261f6956325390ff68be80811e910fde1f6830507ed0fee10695de87f3049c6f543f787da55848e682f48777049ca969638876f078400f43b599aa389497e43af809e52721d4c37b279d0e8e08e836486bf0c1425f401380262f2a1a1c0130d350cfe0098d72867b004c9c240db8026036a0ecc01303b10cee00994028673004c286433380264fa218ac0131c550c1e00986a2860b004c3c142ff802653d217dc01312fd0be600991c485eb004c1dd40af802602ba00fc013003d0b9e28880bc85bf14c484a42c1840a4d4a14dd3cf2f0223242ed9346853358fca9142958aee05f6319820502f90a4e10380f88403001c450820084db1e7c105826c851f1274692428d842a167a136cb2d07fe5eba134c1011d3d099622185992b29072600583a931220722131d4330155096621284ce849b1e7c751424b856e0214aa341fba65203fa0efc78f0585072e24e852309a5067e47994f0831b575cb7a4189911647840ff417991025ed2045c18900f206340158337011605e401191e904063bd402881af033e3bf48f694691d920d94afc94da833f01e40bc8ef527c23c0431991e90406008c1e083cb066e5bd43cf836528da3b249e3857702fb5bac9d5417b921221a4056417980f20ddc12c40b780f23bd2045c1890782063401583cb066e07ec0bc81cb07e24a5c9388015001e04fc0ef91e923fe080c08a80b723da51a41b2804f02fa4f840d795c301160adc25388d727fe593404285a91f06373c7c084db086605ecaca417d831a06240bc81cb252e003c05b946906ca077c8f491ff07e247b408a820324e204fc00a8223078207ec7058f7709b6096c04295952a6a15dc610817b20b61b140f781cf1116223c8d9893b2c6603f20bdc2210dc216442cc861b25321aac25892dd0486191420e94d10a26334205bc1df23fe04548f48203031a06240bc81cb07820f2c19b80b700a218cc9f0817b2dea1e7c1b2942702fa067c84b417d84421b84128824c82f707ec711817d211d02de1e0802b07960ddc82b879f0496416c362858303de196c49b893b0a3a2354428888f126623d4a90804b039e17ec20094f104b605ec29780b68497382c12641df831a06240bc81cb252e003c015833703be47b4a34805900ae0d941018115009e092c0d78263056e536c7bc424b87820ddc8288f772c86162c12d8085119e55bc43581f18086029a0efc18d031205e40e59297006249c411083c107960ddc19b81fb03be080c0f880510c664f84125826320d6384c37096f506ca058c0b090692332352c12186c729a246c2131c37718ad092e62b906683e30ddc82890572c861e7c46497af2fba235435a862f2c9a16a499f41df831a06240bc95df039700ac1bb833720be014410381af18ae41bc01191ff022a072c84991ed28d2) (q (ReplayFast.packedGroup 6 0xf3424e8bc11ad63dcc7cc862f009e0adc10282688e97444c1df90b72c8247e49fe90171f52045415b92d32a566092233c637042a119c16046c99afe10c468e449582fe53149fe91f9041a045409684950d920cd43a5915f1e763ef481490cb0052021a3a5c17f0e961d7c19a8f391da23b9cc388f0c8ebf0f6402680290c023e3c7b481af0c6e081456b4601866a180424e85250e4d1806813860121911d2e8ab874b1e8240bc6578fc28d931b248818f1d221242b48068029042a1d8224ac7df02fe083463893fd025a47e4a6284950ebe1d941be80791e8a22c476a4765877a45cc7ea904106fa03723afc7df02fe083463893fd022a47e4a6285290eca01e47a5875f1db51d8e24e8726892b1cd424a87630ecb1b043de8d7f191e068c1228d392b9e0b6467347639e4e444c85b8fa9202e00a424e82052bae14323afc37d0c25034e12f9557053a034a24ac0791e410ea664782450ebe34e21bdc37b092a0ea23b0c3dd029a552442f80668ebf0b64c558ce68eb30f740d78637042a08149b242cd81a60b343ac88050fe6367a3acc2cd01a634e43f58d348a570e3429586b286c711641b1474d9a8234443f88d448e97455c292915e8e77441435e91088e6b14bc294910c8e6714acb43836a8d331a6417a47318fb61f5413787070ee91cbe2a4972c8e5b5afca5246a5ae761a92173c3b105cd09661e182588b970fb42e54413878e104a0c6c3c703191c861e396f48e1b1c843864701877a1c022c7c38d0b1d1bfe1ea86fe8dd3013c374472b87ce2fda1d4c3bd0751031e37a80c6850b09e4142427b87ce09ea25ac4b5284517fe32285fe8d170fac345421b8796086a393c3c31a9d1c960288be48e1b1c4c7594369871a0da2072c3c701c91c261e38d988e030dfc680458fa5b6163a37fc33715911bf61028aa68dd30cd455246db877e3faa36bc207175d077602681dc8a870dfc2a146d58a423032142c28305091b4e5d5886281af0f7406b41f9840e07e2368c21b225a0f6c79546cf8a9656ea366c7090e2e1eca29ad22d06221aaa298c08b20e511966438c730fce321206dc0db08c907560ea85310a6a613484146cb8222608c77d46a98d523c84834814320211aa60888ef7028e3b8a2bfc7fb0d5107560ea857f211514d62968525210114c629a85310a524232364d1010a4a440a359d40b28e60a22354c801100e34ea352d4112be64832327cdd50c9e36044018d208c9f1ff43fd87f51a3d186e9898c13186517fe25b97228b27348cb858d810fce347a295c7592d5512fe25f8bbf19fd12fe25f82dd05a233aa25fccb3059632fa20dc0350836377a18bc31b062e1aba16fc7c90aa220d2166c0d3240e35ec3f68d1c848f091c63182e1198a0b3467742b9ae3e2fcc90188290fea34f2123c31d2e1a318a0eac52b05bd05fe12381d502fe0ae41fd8f2b00ee5314839433386da586cab342b9848e07540bf912b21760fec795833302fe091c0ea90bb20360144795802922560814aeb82b91f5a0adc739820d1b9a17fc8fc9215225a05ac0888ba48667091c0ea817f040a08349d98dcd00ba1cf47d682670252096c5bb812d00ee41ca0bfc17f0be20cca0bfc3e902fe16e436a863d24aa55842f88036856b0dfc9e6417f8be20fa41068dcd060a4ecc99785ff02fe47a425f417f8be24ff412383fb041a4ecc6e6873d07d218f436d9561265e12ec2c9812d00ba193c133817f0bda17ac15a8077040a096c62c906482ff091c79e8f1d1e723b4477d837f02fd091e30d82470d475314308469d8046510a20dc46906d5091e32482470c360cce99783e9066618f436d820d1b9a558420d93230b7e60c234dc1250c3d1a663c782be8c37192412381d50c360fec2ff863d00f23cb479793cb27fa1b6c106849d0a463c6c08a837d1ad517fe31e83ed05ea10b436d820d2ac217fa34bd4112be60afa345c0351bbe11bc1b5451982ba1f4c28c45ff8bfe1a2a348c89310d2000a335c66b181d1a2e33a92472d8d0176010813100b91a1e0948bc08ce306bc337c2050c1519b688781291f49186e324824727fa04541f4863d0db65584106932f2d8e0c1433a873d0f6617fc1fd849b00f201f48f4866d025a52c425f861b2f2919b677b8efd1dfe0df475f41cb877e072a335cc350fce30da0c4c1af1aca0adc0c44653889613f201bd455006e194a32bc129304919562518121052d194ea0591990ee639a22e0c5c100dd187e1e1861e8ca307841b5462b9b96561a314c0512875187e988890b04b118662128ebc84370f341e88f2e83ab0fec0ea821b0c320d6431e86db2892083401080230cea373461c83970e7a099c30f8ed125f23c3230fc5ed25f217aa30cc3590c21185e10f83250481184e2928d0c892b49347b0421ba3f207541ac93cb072e17c436d820d298a4ecc6e694f307ee1cf43d985a3065e52c438e82410c9e086c0fa954304e60ab42ff8465092917fe31e83ed0dae0bd22cac14d27110fde382986484fb53cc13e87d91d810a5e1df879b17f614bc364840083ab0fdc1ac8611289200840ea83fb07ee0a5c19b8efb1e1a3c74768802b00a20dcc0bf82b91e7225cc77343f78be20a5c36a83370c7a17fc10681d527fa47e4a6293b30cee045409685770b2a1e4c1fb861306ee00ac30a86171e123b34b3b8ee28c2f0efc1a588cf23b2) (ReplayFast.packedGroup 6 0x174eb5f8e568ba3174c2e84681883e1e4cb8994788cff0db4a78465398720e5c6a444178932105c24b462b9156242c9e6460d8f3e3fba303c837061e20b220bc41701b518068f59595083e0db469245e7866e5c6a2bcc25b1f9113b612d8fba89c3160c07244a58e1660e223ec6a106d5114e27091fe8853048c57b4423884a1c249e643a98b06445a172c56b26dd073ea5481ce837b06f4c4042d5815650cc26a42a3927623348ef42598eae1d4c31241e3841a19ea0d1c47d090e54d20ced3d50c2105d614293b681774f2c03dc07b033a02ec10694cd02ea3ef4a70908302fe457c81486fd219505d603e80bb041a01ec0ce87df02fe426c1d480791dfd02ee03d819d0fbe075410680bb00fa440c8a883c302ea01747de8125084a038c1fc890910d210a20bad69b2052034ca728fbc81a7046c12c943327a502ee0ce87df0ace075403d817f2136420c8469069079e1b04045837d116235047c0838d00ba425c32a836480f702ec069852d00f606743ef817f03460c7c10694cd05aa1ef41ec81e30102512402d800f026605d47d6962f2035078e0bf820d18e253340f184b302664a2427687b91b96561c5c78c7905ca331a0f1c17f25e61b2c0b582a303c50b56a6683351f86016c86881330ee90a8e6388ba716e2138c33b8beb2e760b545e641e38d9605ac0f18431179d078e365816b17c5068e05d80d30a5a01ec0bf91090f7a0f6410694cd1f3e58bca70900c81770a8c069807b033a1f7c2b3852d02fe083405d91570f7a068c10290c8817708343ef817f18e20cd418f852d078612740939825120a108c3de83d90d922b2c456862f0cfe1a0433a8d791956078cb2b93bf186e011c05d44238f360c7c0bf944921a200841028fc304b60eea151c0d300f606743ef85670a5a05fc88487bd041a068c10290ac83030e34ac640d3833a01ec832817f21121ef43ef80d3041a108c3b340d3830205fc84487bd0fbe0834a668c711efa0a8c29080d304b63194211c20520a90a8e3ef817f2112083415183a9810214c402d8035026605d2151c7df02fe08346388efb20aa00a410694cd1efa05fc84487bd042a1d841b284b3026613b4102955e834731c46434181a10212743ef856703aa05fc84483d90f7a08346388acb041a512402d8021022a1c9c7be40e18f3a1f543c482f480f701ec0ce87df01c20834a24805b001e04cc308817587d64f548cf85c10432564413980d9232e0914ac6860f03e903860c082a300f606743ef817f041a53346388e010f7a038418f83a91a72051c0a4926b16de05d45ce813301c63b1a070c5290f7a35fc575820d299a0ef419a808b06b201e46d58daf1d920df47f28d5d11de23b4243838d091211ec23788cb094a367c7808b6f1ace35b41a587290af2038421191c108a506060bf819d00f6068c3de82a30fbe06041068c71191e016c09984e30cee3684b9d82d51a15125603c8ef687532fa43158d38854701ec0ce817f0d82068c0bf86c100fa0cd4045820d299a3e1c03c8f0507d6417ca14875f06c901ee0ce87df02fe159c151807b030201f41e685290fbe022c1d487bd0ef235fa0c0c52900fa1f7c24a906e80f714a43ef807b1c021ef46bf86c90fb610c4928831b0c9e2f74398818101160e341be8d4080f714a43ef807b092b1ef43bb8d7e854706740bf82a30d820f34294807d0753424c106944900b6417c010811500a21d8c7c342a38d82068e03e906e80f73c9c03d906e833b531424a9641033a05fc0d1910322be454481483c32d361e6c09091f91f7a432c212969f318613520d1c17f092a067415183a90d82068c819820d2892435400782b7040a056496741a382fe067415183a9079e1b04297879b034640040278121094647e47c9820d0e4d068e8fc820527fa08346418c8d0346485463a824518da573c1628c5e875347e43b242a3ab8e446c39a910d20220efc3cd84a3024242c42698c2f12090676a62819d025e0ea43a584950546180486490bb2c8247e42f34601ac820cd417186070c020f0c8fc912b204e18347dd4607ad36129c81346018c6e01441ec88af075a227c8ec98252d3e409a171c11527f90a8e8798607215a2ed4882419d85c604bc3a58495006a1ef43ef817f01aa56d40ac83290fb634e4906819d1a160b3416282a319cd0b8ea62865307521d2c24a82e307b21a1489590c92c8247e49fe820d00a200ac7dd81150c011a161e1964123f2327cc1289050dbe42ec2f3c3730bcd167e0d782050c6e4d949f386850b3d0b8e329874b0d7a04bc1d483d9092a0b8c8a9964123f20834292902b193e3efc02787628ca704bc1d4849502fe1ceca62860785c643cc19b802b2c8247e430342e381aa0834b5b42c987d600d4360852907b21ef447a88ed18fa252c47485a926820dac1d58652833b57249ea919f173a067469c82e3059236849ec8d0a8ef357d49ea43a9892a1d2c3de85290d821f7c0bf83a90eef10c4afa820d04810ea66bf93fd041a51240cb81a3001e01bc1d4966e8ecf31c4647474b892a05fc3a59109066a1d9c86847758ebe40ba3b3c17f2c8247e48178fc30ebf096c10284a70a1a0adc08e92c911061a4443f474b892a53140bf874b077a0dec294837d2c8247e49fe820d289204540078159241a1d7c86d917920723f3410296b7056e096cc288c528ebf))) (q (ReplayFast.packedGroup 6 0x40fc8708381866e144214bd271032a065c08a8381029e4a5c0138a8d07e605fc1e68523093a0a5c25f850d2b9e4d3a2d8c3051c2a4844aca450da29e3f84877904d066e1432248d1492306439c82291f9066e12742868fd888830f9c2a595a908b6003c942947a86cf0fb41b383851b0502de05b80f288271e7c094820b0f390d9e1c2836707d2152c22d85f90a3216fca6085b30921086e2208412816f0fcc2f880b7279647a4c2091f9040647fc08a821b00f20f422c4c62921850f467778ed91e2a128c04295d12bae096c441887f0d22143210dd1ff022a47a410191f930824f2c03c821a831b06348624263a71e05f210dc79104363b6c765880f27c20f2c76b83b51d9d086e251821b1e2e575c407875f0a1a0f2c1e880272b523cd210dc4c10f9a1f8c042821b066e0f2c01585891b6a3c4c3cf825b072662e4a9a8f11083e098c2d8421b9b7a3c2c798880f3172086a3f1c6c50b0607bc3cf81cf84b6073a3e6c3b50d970fa41c291eb2a6a360c252874326de1c843654791877e3b1c770879f27c205f47088eec816f0fcc05b807d00f20aca05bc0b700f2335c3c8807d0116510476447918c22047c1f985f1076a01f46d88f01070a0e043629535083e1c8477f83cd051d1c861c2953523d617e42169694876b0fa401183870dc216e46c1803730be495205bc0b7076919fe778817f1ddd0ed603c83f300fa0ace781817f1e0902de159807d016d05ee092817b0fc50ace159807d06c90ace15982cf80fa01e4a368ec8858f4ddc39042b38c221e7c1df807d00f24f840be8f01070e52320e5c5d32b1903ce079867d07e617c41da82b32c820b3c7fc8121039642d48fc820d27fa51247c5800f02b252e490690b10a460b1c33f86b50d821afc85c8591216519fe29184a3009e0f3c1df867f21560ddc3f394f1216623bc37688e08cff148c8cf813f271262f4440844b11e619fcac642c7866e42ac8cf95c9032a285453b82c714bd072e0e5815b2161072e3cf86310242013c1e783bf1382072c19b890521565dbc96c42cf85660f3c1df8637059e1e443d0c4a30c6e0144b4f8205113e575c457479180a259041df9015041a47e49fe9449035e08147b2800f04b652e48088523093a1e8447593650f22225410786b5290a071a3d0c337142a57248054791893a0efc4758e83112a1e42167c2b32c820f3c407863700a20efc20e893723c25be410793d52d0a402cb16901085670acc16780791e110b3e1e783bf00f23b8c8fc81211dc63b3425182050f410ace09693fd125e04b435d80790f3e082c20e8937127624f428e91e1111e476447a8f0900f206bc61382b31fda3c840e594f1059e1e4602381c6876b03cc1e784c107e617c41da807d06ca414423b880f20d9174e1f5803508be116c2e04477841a512402d802102790ed61e783bf09820fcc1da84950102174c03e808b20da414401a83eb27aa083431b968d2d26083c02e90691ef206bc291849d040a096c9b28a09142a573c14e85670dde09121dac49500fa022c82893d5035e081c20e820f257651aa079c3f30be203cc1da847687730814aeb43b587e617c4079817f125e0ee41f985f101e601e41da472187d2087c32ac38d1b05137e09683ed021f054c25c810f28224e421dac5350caa3c841e687211e360ed426f8ee2876b0ddc19b849d0a460f341df8f090f3e01443199477297e3a0c482841f0d8e072c3e68129076a3b32390cf21079a3c24390880f1dc51c866dc821e8cab4ddc78d833707960ddc37086551dc6128c02783bf0dba3ca429786c716a618cc784465587e605fc26089671e52152c29786c70f2114d679193e11e110ee61f985f101e6125210fc6e10b720fa4a2a8037309e005410f853524aa1aac1dc959e88830adc22044df901e3c2224ac07d09290ab648281ca81e71ff4b2080f3293656aca5c90fd004e0cdc40840f3ac820fcc40684df0e420cdc1e58377005620440bf9271252e088411180531cda405488c9287001e005c9ed852306520e5c88f824301e60ab432a95d9082d204685b901723f214447d44721a1fa05fc5ca44df901a590426f822110220cdc1e5872127b61b8412847218e4242cc8588ff90f3e082c09085230f851c869f087212025204685590f72016081c1e6818c89bf0efc87e95c7066e137a406d64106b22a3485b911b2b8e405c291880d172a203e103818c901b59045469017216e467c10693fd196a572410293248ffb01f48378a8d01151f9eb0a949f2d491f360638f288f8f1e4c06347c387021b143ce47c188b6130a3c7c78f05e90eae3cf83c30b1651e418688d107565b72186c3c32a5e51e2184c309061a5a0a147c523051d1806291849d0c011efe058801e8f73162cbde47a99046237a3d1c58b2add1c4e3828713089255b23d0c0852bae524a3cec3c103424ab41d58bfb08011e463ef8c3b0f6a35f23c5c3c52b724c423c4c58b0b42363a3c1c5810c311de631886e88eef3bc406e8eda8eeb3bb406e8ed68ecf55549ab95828ec71e7c12d8cce8e5f1cbc96e474b8946127480f436f8a4612741b78bc08e770cd428843d187a2608239ac523093a1a1a303c6071c651ca61b893cd27363452384d1eb2a6a33243a182668d972eec96f432da33e0cb4943456984b615a444146c9a8ee2322342d00b023a3e720e7c1cf0cb5) (q (ReplayFast.packedGroup 6 0xfcc248850d07f916269eb969e87fb4f2c02f913b21b20cdc01583fd308247e481b85111f951246286861123fe04548f4820307e617c4c2091f902b612440d793e12d3a0f042c480a72072383481a45899f5e3dac2f38fc689230f0486d90bd1ffe43543188e5d2f0a435c49b8393291a5e8a053c25b035e021415b9523113621a444794eb014d069e0bc801f006a0fac9ea951304320ab40d391ed28520934248858905f61704139825f0b6601f47bc836512a641a4300c25b14761d7a2d9c07d20a116268f694c51a3204e480a90b51f4e446415b811d136e1d7a248c17907e617c400f82ad034e0faca1491ed233e04fc9ea820f00fa12447bc905106ca0474c3f96f889234f5410c803507d6544cb5f80d502720ca4a609584834f00d41f59513215e069c888820d289200847d0807d20ce5904ad5900f221a093415b875f040a28320d3d0af22264f5410786bb079e081caf293e10b524d648874179803e069c0bc84910a1b4804308449180f210767968337005601f48ff808b025a04d430a41a7803e10740bcc46100f23c9c24a855702724ebc8fc8ee31d9a04742488f09010a037cb4f82b7034e05e444e439f826612cc1cf83e708b614fcb22951f253a5174a2b428187ce116c25682811b46066c2c782f524ee0c6c6ff816905061c0a20ec023288610741c291eb0aee008c1a9841f2886510403c8f4b0a1a01f477e450d9da66104774808526423722267c89f2d3d124676693af1dc604740428f0904b6593cb4f446180f23c7a0d0c079034111060f782ce883b01e49e58f48882b01e47a4441380fa01e477e440184b62c7218ac3eb006a0c54230974f2b190f462ae832f0dea00d4ad580d502b21dbc9e2419b8a7e066a1dfc6f52e6106ee37781ba86cf082ca6b43458966138ca6c42cf810a047412d88668437046c25182090435067639e934c81e7049c0908364816350d4482403986ce00e200fc0f3003e02c40ce82ad870a06d214bc78d0f1d098e3818674849b0afc3c68698833b01e405883cf077e0674131807d0499098e0588079052e06741df807d059e3bd43cf8262852f06740d0428f9dde1e8478a424d86ca1e8477a41a180fa4f2c781419d804661048f493cb23f2080c02b811507a21aec3c884a3070a093201cc039070a56a4b4885f8816f481492e4039870e0f9cad4845b0a96360c01c844102ba236435940b18c2202c40118057022a47a4101819d07e617c405b828f052e056c0d08e5d21bd06861bb86bb0c62148c0d04297851e0ddc19b9841016206741f985f1016e1aec31883cf00a23a0c0ad8c69101e24dc1a2903c851f610405891e9040606741f985f1016e1aec1df841d126e478414790c11ff6160c0f781c92ab906761f985f1016202dc0ce833701020ddc8f48203308247e435d8631077e0e4c0ad91eb052e15dc7418be1200210547b642978c92130454a86f50f6a1e7c54d419d8c2202c41f985f1016e1aec0ce428f8046015c08a828f2eba5be2147c3cf0e960a3c407901e851f1aec1e783bf0a4618042bb97a3126e1474a3b88f50392011c200419db082008c02b811523d2080c1c9815b031b1d2c12640b787e6063405b8081279661040ad802b06ee0f3c1df84910fce148c14740b7879e0efc05b8610831b06740c6421184b608420cec3f301020f3c1df839302b6008c9e591f93082015ca9a8115083e0674147d0e10f4240fa0cec02b06ee0f3c1df8523093a0a3c26786c1120a14342b98563151506361c9818d01164dcc9e5965523d654d48618fb50aee107c071825b30ba079a0c6c3cf077e02de9e5984121861e8481140b1816218441e78079016e0cdcc2091f90f22557449b841c816f6104772880f1e1502c630883bf016201e49e591e93082080c77782611e2902c69e58f33005247a4c2091f90406408c2c48fb4803f03cc05b801f016206340ce807d036a417c1c393e12141067603e819c836b377c01a80232a6a015c0f087bf233d06769e590a4831b03cc0c680b6816303cc05880b6831b007c30840b18442007c0ce409783de427a00fc4c107e617c414b85b3031a4f5410c95b5233e56ac1f58035004647e48ff81b5003e025c058958d06d64efcaca418d831a610415683cb0826203c0ad90e28827056c82042ad82b645120c6c3cd0a4647a48fc984123fe080c08a818d066e0ddc156880f1f32104c12d86c50d8e43a487883930ac61c22156c49d079a0efc80394770f3e0ab20c6c18d204916ce2d995ab0f864f2c8c447c3ab6a47a49e591f90406412c8768fdf0d23575c3af45b3ac8216cc01583372796412c87691f90a223f7a2d9d3cb2299143e1e685232cb90a5e1f985f1052e1634938949b07e205fc260850f23d247fc1018115032e06542d8879d0b661e7c3e1852f27c243922d9c5230f3e1f0a287c3f30be20a5c2c69271029e4a5c013949b044a2a341f8817f00be13048f491f923fe080c08a8197032606542d8879d0b66450481e8fd115f2143a2d9c3bf079a148c24e85b30b7e0ddc348479d84461b949a79405106d1a4605e879f101e34843ce8d850fe243aa2dfc80f218116ce7b7902120061e7c19b80510c664dac5b0809d297d0a5e2c69271029e4a5c013949b151a0fcc0bf849124e2053c94b802729362a341f883f302fe13048fc91ff196a16c414b91431fa6) (ReplayFast.packedGroup 6 0x9b6090826c88270cd41ff94f11d0623bc02788cb0a0d0ffe7c98ead20010da6101970685d34f541078a8d06fa306ca4c90da843718c419a90d51ffe5df4bba40f381e62a34a4d808a81e703cc0ad808a81e70df401a95ab27aa467cb46820f027e03cc1b482e9214a539410d42e986fa0d94b5d83bd066a0f3c17484771f090ba61b280212892328443a905d17420ba21b4c0f3006a5a34ad58477212103cead580352d1a0d948cf813f27aa083c1b483ff20be03ccb9f880e87ff56ac01a968d06ca128c02793d5041e0fbc1de8335079e18c435d972925c50da69ea820f2b560cf61be949920ad04ae1f580352d7e0084087812b2d250b7e1c6986a856745c486c903730f23f2a10dc3652d763e1a109c6ed2c750786319821a82570fac01a80210262023c06285df03c2106a087c03507d6467c2e080d90ca20cf206ec01f06fa0ef41f985f1025619f40bf807d00f2043c7a482b304263d5c20e8ed901ba1cd47a840dda79a233c8ec842507e605fc33e83bd0252037436d867f12ce3d72109c3f300f201f40bf837d04263d44291849d05be1a1c76c42df87e619f48fc82b284271b841f9807900fa19f4159817f06fa137c33f82131d5a3b62109c3f30cfa19fc1f6817f026a048478a86a5056e2e242a583ff170d043e03c807d08c2084c230836900f2043c1de837d06820fcc0bf833516f6147c1a583cd0a461274464870128ee3c4a087c46106d201e41f9817f08ba0fb416f812d021d0b7e1de837d06820fcc0bf8b7b0696234428e85a109e2152c2098c010eea0b7c3c986c514d5104e3cf87b5082614bc6ba42df8dca0cbc16f87392962185c120877103b61b3cc07445d80f20d049bf813516f616842a580ef08ba06b43cf87b504721e241ff8d7488c30da403c807d06fa0cd423084cf1dfe36c40458ef500a218cc74186c7309e3c1a267c46106d247e403c837d0a3e148c24e879f1dbe109424acc571d9511861b4807d08c2137c03e849509e21b8403c83f302fe0df42a586dd08261e7cbb94495a3f211869bb808a86d301e41be8368883b4dfc101983d0a85104e2848ead1db90f06251947686d30d0427a412b803e0df41b4807d00f204ac78283bd07820dde26d8f5a825701e403e837d02560ddc2098ec91dfe4f3446486df1de9104e03e807902560ddc209837d18363d4476c93cd11921b7c78a4377804251248fc828e825701e403e837d077a04ac1bb84131d9219c477a4413841a016c03c837d077a04b42098ec70ce23b82209c3cf077a104c31b8ead1d95104e251804f066a1ba445784cf1d950dde03e807902560f3c1be83771e063b2404586310d7622c49e686e91e0e23441b2894b09721cac3dd868d0b5217e41c68f0107fb1604211437786fa306c76c88b11eba3ab4197855106ee3bba086c12d02a612e4aa2810c82570df4010944902560a3e60d8f0282570f3c1de937f0256080cbbb828e87834ff48fc812d0eed0dde09694b486d3007c209837d077a01e47a583771e8e0da47a493fd025a4f3c77488d1099e3c3a1bbc07906fa0cd41bb8f49041a4ff48fc86ed025a3b4cb5b86151e1e097c01592f9071a3cb21bbc07906d3612c1038f0e85d318dc2518121056e5664a49419f893a0f3c48291d90ae6067a0ddc27104e6158c3b881ba85030ba40e641a786d2163a0d0c39f050105e659b8b49058a2d0207ec085029a03f448d9548803f007c1f985f102f205fc0d081a706ee444403e807901163c946d292a086ef0ff41e0841d066e0ddc015807d00f2022c95093af0a72003c94b8ecd0a223c2220ecf9d215601e478d84b120161a1410380a6882b0bfc216853f0c864984a6943c1878243d42308fa1066e0f2c03e90af20ce5904a4d900f221a0474b8d43fda3da0fcc0bf90f508c20ddc938807d215e419cb20858d201e0af41cb85a11bce0adc67941a787e605fc1fe81a70a1a44ec7e58337005601f404590d93082144481b43fd87e617c40d380790a1a10741fe849106ee105403e98410115105620a83f302fe47a41f891ff0b6204541019271027e349ca4d8195032e1e7424a903527c23ffa24ac085078212549f090d521ba5064abb8f60892b029c86b4491a17a4f8489c44159f924f847c843fd8b1a184216bc73d178a1ec20d3d1f90c2106861f9817902fe007c54681a1125e007c0bc81a1034e2a3403c8534834f007c0bc81a1034e2a3424a8a8d25424e048fc800f04064ebc8d6836d00f214e478486991d99069e54684608343069c16b9201151a068216bca8d07e605fc20a41a787e617c4546869d034d084e78093e11de9069e1da81a727c231120d3c0791e1d05e600f8179034e0ff410984910c2247b4a62964121f642d48928fa7202a0cdc015808684271244308805f1a3259049c082032b8e04e48f685370c66014410195c70782179c12d8699201637b480b8df120220cdc01586bb0426155c277841f0872099c35984f32e9a22bc49b889f2ee20b5c61344f38d760ddc1e0849b09d61e4cbb889370a3a235447a84f32a411ace0568b8101be08e40d64699823a029a2f3c0511f523e747b28fa3066e16ceb4f84a726b914de09c83c1216e42ac29b8ff91f1618c435d833706ee5e14253804f010a047412d886516a634cc0554491a22643d41f980812c82403c0158337215e47e42888fa087fb)))) (q (q (ReplayFast.packedGroup 6 0x50a401a9513233e5afc54691ed06fa0cd41f980b90312086c0b6959106ca09cc0dd852b03ea162c37d824501e6080cbc6421b82724e04a608557045606b20f8d19318ae43c20cfcc1b209903ceb0f90a481734f5410c820f07d650a454691ed06fa0ef41a08335033e03cc0f883650da6174c0dd80b9069507c6b5f8139065903ce9ea821907d600d4a89919f07a203cc0b640b991a2252c05c961e83773e1484c875f20b9067e9ea8219031300d417d41758d425c9a0b7c21d2a29055629f8451095e4a749fa412b8b0a4112079c2730a55022e15b8209074101e6017801f011601e4079807d298a3bfc10694cd1d920cd402d813306ca1d7c77a40f380f2022c017801f00fa0df4079820302aa05bc19a91f9275e0df40958175077a475cc2588cf06ee21ac29c8085023a096c0f887a282eb3c543af8eee82df147c7a8412b892a3b62079d38106fa0552045c02f003e0fcc2f880f3025601f41f9817f0342022a0aac2531e0504ae03c83f30be2007c01780f302aa01f40458f05073e04aa0aac0f300fa0a3a095c53f095a5e74a29816f033503ce1be94c50272625c02d927d083e4ebc10187932a4a234428e889f00f2039c1bb97711dde5a7c78a40e7827249f4c4b873f0a8a12b41f682ff253a1cbc19f40dd83de082c12d87a281ab01442539528810f07bc1028188805f007c1be834107e617c406e807d01e603540459641010e039c095817523f2067c291849d02aa05fc938858d072e0af43438f71005e0adc5c2819719e1055624e8523079a06ec825902502aa3dca0ddc05106fa0ef4b568fdf041a4ff408a81af040a0adc2a182691fb618bc3768d6a833f59041f9876502fe49c47e9813f099d05d6b20837d07e60dac0bf9271252e088c726900521c204fc00a800f250e128c291977b1f2e04d4062812105dd04ae03e808b2c820df41de8335079e04ac028863723f205d424e86df1d0623249e683cf033e167c7b3419f879e1e820bac1af0f4219bc7b6412bac820df41ff91f9025640147fd8f6302ab4ff408a836e82570ef41be83ff23f2148c33e804f2d5a3e347cb8d09033e51249fe8f95001e04543768159304a16447cd40e7a9aa01f4045964102560df407383cd0a461c04b2081550b1a09b4801415584da401a073d64102560df480090e3217e392493882230b1a08941e593df027e437c19496bb0e023e4c290813501cd04ae5f886bb0c620df40958412810f01f406a808b2c8203cc1de833507e6055404381750376086c0bf858d206e45dc149875f1f950a4e9bf820304c706bc2a1421bac820b220ddd17302fe45c20bad0d902fe436a043c07d01e6035404581552c820df41de833507e606ec8fc80871bf640dc80e8f6b041a512468481af001e40d40ac820504b61bb48e896b70aee60640ba40878c6e014403e808b010e0f3c2d941bb8cfa0d0486c90bd2892342400790d702b21bb403d859121b9021e86a9033226e47e401580871f8d05560aa81bb043618cc1e6964106fa0ef4131858d0922162c1a5820911923544bc2903484c7014419a913d207200ac149421b82aa06ec1e6834107e6436c72292970446163411293df001e005c1cb90d70e02148429490dd29821dc420b41bba2e643542c686332e8245ba0aad64117e20df41de821a82574dfc101977681ab01f4079837d151a5afc01a83eb27aa467c10780d502aa06ec09590a521360834a248523093a016c010811517823e1a095c37d01e6055454696bf006a0fac8cf93d5041e06ec1318051066a0f3c31b812b0566148c24e86df1d06355c46486bf12264f34ba28f8285673e049e688d1113e12aa131d05d20b20834a248523093a016c010811517823dda0ddc13f2a260ef41a0833507e65ae4848908d2126415c106944900a218dc02d8021022a3dfc9d2836502be5a4c10297e3211e1bb4109807b065642520aad3d5041e2a34079837d02aa587c9ea820f06fa52641e786bb06fa4164291849d29e21c0447682df20b505569ea820f067903568cf813f07d600d4a8996bf151a01f4079837d077a59040aa80d506520ba4159826323f2106c291849d083a08349fe8213022a2f040dd8fdb06f63f8a20ecde52095106e82096bb1fa90dae8fc841c84c70acc06a8329233e055409f93d504320fac01a95132d7e2a341be83bd066a0f3c20d80510c6e1184291849d0dbe3a0c6ab88c90d6a1afc489834b279a143c945857708960dac8fc84db041a084c13144db871a3f62230c0d50652467c0aa964107d600d4a8996bf08c1133eb5d903e88c31e8481f820d042606bc81e845d840a150a20dd641233e04fc1be83ff0a46127422e91f908351176b5d8bc105c6401220dc0d50652467c0aa83eb006a544cb5f8a8d077a3e5c10682131f2a06ec1bd8f9a87ff59048fc83fe85675904546833508360acc8b982c9a07247e43af8fcc8567106c19a83bd01aa0ca48cf815527aa083c1f580352a265afc1be845d0c6e2a34b5c93d5041e47e406a8329233e0554b20813f07d600d4a8996bf056608349fe8213022a06ec230903b206a0b247b0446180a2129c1d688812e5d11768b8820d042645bc10297e288370ef454680d50652467c0aa83eb006a544cb5f90d921aa083410990d703760dec86e42e9ac822a341be82e91836106a20ecf991d5a401a20dc3410a76) (q (ReplayFast.packedGroup 6 0x82cba94895a7961a6a43ec58310f307bc7f747898a1e203c2fe471989461692386c78f062a1dba19fc3e1067d0c8e1a08788860704a419140f9840e03e20dfc303037d087e9bb821e89af0f1426b43ab84160eaa20ace930829034e25180d28567155415940bb89e202ea142c7190e1909c6138828484f709fc13d44bb897656ba43ad34902fd21ce8db817e8db31b640bf4177a3c205da305c3c30c1503e602780f8837f1d3c0df413b9bc604ea1a3c335068d00de370803690e30f1cb724867878e077226bc33507ba013431884d690c720d49e1883685cb0f7c1c195b308160d5417292b290bf0ec48e9485d805a21461e19396839318c41ee804d0b061adc0f78661039251fa26bd3eb28f1134626b839b09a1212e08886ce90671ae43de883290930f8c0bf4429826610a43a0c2670e821d1cb6f484796522c841658b1e908b05242ae463984164d4c44d888f0c7121062bb8390906703845b7482d8a82380a415c20b2e0d0a361ee86b7040e0a32414c0631efe008c1c8857704d2415a06bc1af040a035a413c57704d10cfe2a0931d067e380a229c4532a69209601191ed28d21944284851106c9035e0a680d689db16fcc3c851e86ef0ddc28b41a98ab65f0490c8b590351007e00f84ec9043007cb4d45ed803e17b22f5c01f0bd5207e00f92f28f03007c3c0481d803e327a40dc01f12f9206600f8c1c902f007c9934815803e4bea409c01f1d35204600f9168901b007c8b247fd803e3a2a3f3c01f1bed1f8e00f8e948f9b007c74347c3803e39d23dfc01f21111ee600f8dd68f57007c71e47a3803e3a623d0c01f1d2d1e7600f8e188f23007c70e478f803e3efa3c6c01f1d391dde00f8e1e8eeb007c6e0407f803e01fa29ec01f0a791dbe00f91628ecf007c8984765803e433a3abc01f22b91cd600f916a8e5f007c843472b803e3f02388c01f22a91c2600f91528e03007c8ac46e9803e454236dc01f22c11b3e00f90828d8f007c88346c5803e43ca360c01f22011afe00f91028d77007c88546b3803e4412351c01f20c91a8600f8f1c8d37007c7cf468d803e397a342c01f1f1d19fe00f8fbc8cf3007c7e14671803e3eea337c01f1f89195600f8dd88ca3007c7be4627803e442230bc01f22bd185600f91568c23007c8b645fd803e40aa2f3c01f2115177e00f90808bab007c72045bf803e40322d9c01f1ed1169600f8ffc8b3f007c7734591803e40b22c7c01f205d15ce00f8df48abb007c8144551803e409a2a2c01f206114ee00f901a8a73007c8ad4537803e421229ac01f22cd14be00f8e3a8a53007c8644523803e42ea28fc01f2159144e00f90ca8a1f007c866450d803e434a284c01f20a9141e00f8f0c89eb007c86844f3803e38fa275c01f2265139e00f912c89b7007c7d644cf803e44ba25ac01f225512be00f8e76892b007c89a4491803e3b4223ec01f1e81118600f8efa88a3007c79d441d803e3cf220dc01f1e71104e00f8dbe87ff007c79543f3803e3cfa1e8c01f1e850f3e2c083350c620f148ef88d11192147445697bf09365f121e6c3e7095a0bd21e5c245016e09021dec6f925710e867bc8ef704d241421cfc37f01bb0f1406e4175878a05d21bec3df00462f648ff437b803e160c134905486ef486428a4375803e4f2ca62906486df1bbca58436b8b0a09a219ed21702ad0b2625982c88123129c048432d893a1a6a195c14d2e210c56105842502520eaa0e7c20b039d0bee0eb88a885df1b943b3417b84b605ea174c58b0f150b7e10491dc859304cc27542b388725caa149c27f2bc50a3e10587b884db52a46e34269858258fc0f34253a27216fc810422b8bfa4d62114c6e101d90896160821bac7e07c62c581e68377217499e419f8dbe24120c4c6df120a5b220bac20b2fad05b6464931082b318cca3b965e8173566c26a4091829a257203ec3ef09d2058c746943100e501e61f7803508b658dc23e9266805f0f9c32a8090803f007c1f985f1005e01e403e86a301710556256847107de0552079c6ef0f5659d42aa86772d8e310c273856d0ba902e61f985f1003e00bc03c807d01e6184405c91ed066a4a8409c9641001e4a5c0ac87db02da155c0ba8071268a107ca9288d1119a227c478818906fa0ef40cf86c11fca4384b4f903e833f067cb4f90ee82eb155c950800f02b24e0410c822d0456086c3a982cd1d8505b6950800f252e4e04101813906fa05b41d88557268a13ac20f87932a4a234428e977103e21b1cbd7416da542003c0ac80b9252e1f6c9c08341256201c410c822d045208ac2ab821b0eae09d438287110ea61694166862700da5fa2079c3f30be2007c017807900fa18441f985f1003e00bc03c80b900fa47b419a92a1027259049c0855d065e003cc2a8203252e056406f80f307624d14275841f0f265494468851d090a4f1435a86f502da05d40c4d1891fbe43b43af904a82eb549446488d511a2227c1be83bd02ea408c822802b06e905d6b4f8513023a122a0b6c58b0cb503ce0ac832f00e208b4bd593c5055e4ee205cc07d1a32184203eca8d006a0fac9ea919f2a2650a410c807d041a531402d80b902da03648cb958d277e59d4ac880f30d4219e417a40f38dda183c12240b9a8920044106805b27aa0fac23881752d7e0c543768e2f0cf6139425a407d80fa4f5410c820f07d6) (ReplayFast.packedGroup 6 0xcd4014804d06c61c449e688d11192234c44988550eca16140f781af0136012a01bc1c30e5622a43ab83db1d221f8c19a80290dc20d8c38883c307821d9c1f485b9006e087c92a85910c5e047c19543c180520cd41b1871106e61d940d782050c150d8e9d78765068f14442c841c3868e0bbc0e1834706c61e3c8ef858111a2224c46c868486c74ddc26d83d700524ddc26d8373066a18ac4aa4349878a250c1a441c3868e0bbc0e1427b8f2e1b0c13d864d0cb50bbe2a384d883870d8c1a383ed03860bbc22d8c990782152cbec8519082a125c26084231d5a152c1f685450dca1f2419784fb2595125e9e688cf23b210941e285fd0946047cb5d84d5027e1e5c31a8534882b5f642a5845b06da0dfc6c189590ffa17f4a60940b0946047c24b87710a6a1e5c2c586188783116c4af80770a6e10541b284a3023e5aec3c1813f0f2e18d42f342ef868e0d8c0e18c390782152c17781531d5a14ea0a9c3ed0972054c09685ef0a363fb43e782be85df4f3446488d507da54fc225953b09864f3446488d508463ab4177854488471604361842289873ab42fe43c1a79a232446a8077078a0cd4298853707ae54fc22583c1082b0f149e688d10a3a160426185e704f618cc28441c3838610542bd870923be1604468889311b214a220ac58700be05a61f6853f095a4a7422d82ff082a05a20e1c1c3128a15ee08580e6838715ec2c381c312ad161e03b85de83872354a9f844b072e30e41f684ad0a7e070c28a80770a6e179c17f85810d86168434a8d488af7232403b91df0a6d127e2c3857b093d12863cb849486c70d1c3478363068e128426f842526ee1b74325853b092a128c312464b86e63ab449644a1a6ee255c1e2833507ae0dcc03b93cd11922354a9f844b0a1218cca3b849b2ff2179c3cb88ea86c70d1c347834706c64ddc25a837311e50d8e085834701ce0d1c29f93772a9a01dc19a80290a6214241b283d701f30dcc07c4347878a0d8c1a384a111e23f441bf91b507123e4c14d8fb089430d1c1b188bf11e21284996849d07b60f1419a91b50b160db41a588c928ee01dc7bb44a19f92477c2c088d1112623647c8449f89a2135429e84a1093e239a1a3c8bf06c60d1c478864b265a1b9c21291b50b42162c03b909707c6103c5e3909d08f61b0c6b0464ba2de477c2c088d11126236486a434787b60d8c45f804d11e21a5c212849d07c60f1437391b5081e16842c5836d0a420d1c76f864b08f6358234bc3e30dce46d4207807706da15841c48697211d23c68e18363917e0f1419a83630cfe19c41ed849d11e21e3c8ef88c928ee1a12478c3630cfe22fc33883db0c561b262d9880f0d0918ae3dc82c709b60dcc62b868486c722fc1b183150dd1189608f879706190d8e45f83630c4a0dfc31588f08c4b0f6c384849d078a0cd42c593110d92143a1b1c8bf02160d8c31588f286c71b841e2833506da0dcc4a783e90b72360c163803706c6495431792dd0ed218942bb809119f605b2048c3db0aa20244294494f862a12d2322c3e90b7235641b18d830dc200dcc27826f24aa159c07a86450c864b743b4813b0c4922fe4a58953078a253c26d80770ca24a849c0800f040622fca2a85430f1d253e4a9810b066a00a44a7895d275e1574288851292bb01dc367494f878a253c95093af001e2574a2a839f0bfa002c287495d8a76002c291494f92ba01dc4a7495d92ba257e1bf80770a6d25762f683c512ba002c6ed495d858e255e03b853092a7252c1b983d7066a00a44a980770ca24ebc4aac5b301f21a124a9c37307ae0cd4014895300ee1b3c9d7855d01f2144a4a9c37300ee253c9d78c5723ae16944a8c8c9010a0474592494f98ae14224a6c93704f5252e37383e3300924963cf83c71249251e3199477126e19624a2c3c5096a1c241b8829b0a510f0628483c106c9212e29c870928ce14da422c84510950e8e09183a29287242c5eb493f99fa13d2366c615062a19e219dc17f07c61b6431e833b0d9a62fc75494fa9267096c66d4629a3d2080c314876492070f1c85c8903224524beb9d81df05e924b662b85a49253007c2a88bf90a51249e18a8684924b1a6c359858302f90196032880e92471ba429c8513123f0f1c481491b8aa217f42d289038f3e21f247ec7990f3e1c0247dc7971fcd23de2c585830d6523d635f851f0b7e0f6c40748f38d8223c662b852891df1b9cc44470b8e165f223e9c4950a8a1f4c28648eda3b22f0a3cac58303de081c8dd400b856e129c10483db010a04744ad95c31106002c3ca48eb840e5f723e9c3d7101d1a5e82b909120ea0f1414d427b8f2e1b0c32c4185878e160c3cf817d0dae194415b818482d312b41f6929d2b2e145c3e9869f04f605a226cc6e72c310ea631e817f07c60bd426c887486bf0d7c17a433b82fe0f8c36c863d04fa19ca066c63d02fe0f8c17a84bd06761b6404781310d2e1a9c18b80cc850f162c1d44137920e1e7c143813691cb204430b84f503f2163a222c3ed08892386342872b0b6607e433f48df8b0623661039806853718cc2c08207035e0a6c99c48c183c216fa45fc1af0d0921767bd8f8310ba3de2422c143108922f635a8ea291634114b0a9022915f45dcb0a913a915301dc39748a5a7de099c3a39594912b43dc7d190b107024042276c89509da1afa450c58b28f2))) (q (q (ReplayFast.packedGroup 6 0xee49e688c911aa3ab445843b99fb220fc7da415d87ba1ac41b683c3066a0134318815d0946238c46691d682bb04348fc815d1ece626c7b7415d8c620f7408686b106da622435a83e107860cd402693cd11922354456849b0772560c22583bd0a2e14540ae834287730ff4810436786ce62ec1b383b9078e0194278802323f261048f4881d04061e7c326857b07ba18c43c4839323d60d4c2bb841f0cc224dc49e91e123b262dc38c84d48af715ec33c893f0b1d19363cf83c70c9a21f427a464d89820f1c2e6891b09461e7c0e444fba79620421dcc03b00724f2c8fc984109f506ee1ee81bb00cd0d9e1dc83e123f2152c03298890d6262d41ca810d2cc61304029863509460d9c7d49121077a16843da825b0f3e160c0f78ce12b9e30fa1b3c3c7009a0d9c87c864b8f3e082c0e44367a94e5d3449b83bd06ce448a31ad0172026397480543b9a3f21a6c08685bf0052147c1dc85108c5759fc3b98c928c53042c7374625a8b2182e24e965a84ab14b412a45f980ca41f201bc03720dd17be2129311121613422f2d07b0e5241b22dcc6f10dee45da2b6c56d087916b635c934086c31d3c3a883610f8516560f7880c8af713ac30b87a3007115be01b86268ad717e44ac96c1079915a61b993cc895318c435b84a88a370e548bc40fd8a4a03f205cc8c9120a02e41a74519acd60dc42d644ff902202043b342618cf2136c130868489f716443958767005618a20fdc8110eca164425182b703f65a7a23ac8c10a3d10be3df80810a610c4e36786170626139a216c7570a26203c2ae4199824a0662204c80f09e90e1e28f86851d5a16920dac387036903c6014851080cb00dc0788c1101e247e40bf80650e5610b40bf80650b2203c401b8029240218a4388408b886e625a032c42d02fe03c401b803b01160fb401c8409240247a48ff892f23f2229410181150b62300447e8929078e1f4c261891b00ca143c361825b03de339411b8c02881300dc01d80f10116152c37084093171022e01b803b085a05fc23a84fb0d9603c48fc808b09f611d401b842d23d2080c21783c70f121e7c0f789231236130c2c1814d0ad24e2227dc0f1240200da23ac0370726595423a4159840e056223ac037085a00ec1a683b5072610bc41083c723d254d48f5881d0406107c2bb879f09aa2434482851d2366198431985a50a26115e2ca8684885f154433886e9096a0cdc3af8528885b00dcc2080f081b7008c1ac953523d610bc9b792110ad615bc6128c4701b60d6c61543d78c6651dcbe9435f8c6651dca6f40f1806e03c427d817f007601dc39787770e4214c41eb84ff06ca0d7c216802309f605fc01d843728720d5c23a8457266d13fe27d803b0eee62e429b817f0e5e50fc2ef891f0a1113ee1c786e72ffd137e905821e89871a1443e878e865704a47c240f181e200dc1c791b481e305fc01b80f1065610fca20808b26d201dc1b2872f06bf125c2ef432b81e20caa19dc13d00ad0cae03b85df02fe1cbc1e38651006e1e7c2f6887d02fa384429b421f80460d4c1ab83932421066608d85b2820f041c0cc84be81e300dc34e8037005201dc41283370a6103a607480f1281a603c9a5408b80be0f5c3684037806e47e404540cd8aa214a42c584228117022c0bf8153011605fc01b805f019a087c38a835e843f47b401b408b806e018c045821f006e1b1c8f6947111ea1b02045c33b07da022c0bf86d909fd022e19d803700c622a4195803700c64ad4261807706ca177c29b91df11a2232444f91b3102e1424045880e8987018c95a937700ee0d942ef853107ae125e407850888470adc36b433b806e017c19d80cd084647b41afc63d02fe0f8c17a86d90bca19cc1af8bc724ad108e38a817e867701dc01b832b06ca0cd403186cf0e5e0f1428484a707b6570c8f68816819b0084066432ba8e200da04dccfb129900de01b832b013600dc0bf86d910e62f1cb448395067509f60bf83e30db218f48da820d072a0e245e3827d2765026e04d80368657054c0bf42ef86da1484b5641538a8e21d204dc9e502fd00de01b809b0d8e0f8c029805f2c062d4204dc09b006e054c177869a82a700dc04d821f0a96136401b851f006e026c10f80771c1e039c360832b02a61acc1e3887c86571e4c3cb8c010d75087e03b82ef0d45054e2a581530b7e4ddc3628cfd0a3d026e01b821f0d360f8cbe7809a843f026c996809b043e00dc20a86c1006e249428f409b806e087c04d86e707c660145e3807720e2419c83586d320a2541c1e38878843f00dc10f869b00ee60bc7bc421f865600dcc1784150d821afc24e83c707b6392c34686e1043e241421186bb309e158c19786c52e620cdc3e5851f035e081c3198cfd26ca16fc107812d2f4e08a210fc6bf009a017c8d9821f0b7e20649c4421f878e392c346821f0d8a5cf428f4423878e195a20ad3af270216fc10186990a3d0cae01b91c3013701dc351403781360bbc01b41c380ee41ea04dc0370386026c03b932d1f09026e04d803703864cb419543c186fe0dcc8a4432b87c61b9c8da836d300a103c5e385a108f6121c195807721310cae03b90911756429c2128d611ac61fd47f3409ba38600de0e1872b006e0cac3b7837f01350cae39593770032026e74880770e5e039c26f87111d5a164201bc1c30e5622a401b876f06fe) (ReplayFast.packedGroup 6 0x1864620861e80cf018401280ab00c64f2c9fe983510ba0454033906b2c2a235c44c82c120a1019e01483dd009a0f0c28c8373084a425c9e6939d093a23245e0885711aa58b427b89390d12019a030c45501560e54012806307161bccae082e900c20cd41a083c3065618c42c5803799f624dc4649883006d0cae055806307fa41ec85383730656184a030c49d0156018c02680610aee47ac83690711ef2418c1e3974d120a195a030c0ab00c2115c1fe40618f3e0f1c24e83dd00c241fc19b815920c1115e134905c80c30f741e397c3126e23a4488806085d3426484e8f81078e18c43cb86b905d241a401183550aee05f482c445581560e54012962529ee1bacae2966708220ecc290806327fa08342f981150cee15dc3c9845520d217bc7c04455893a02ac9fe8115041a018c02f83a10c3e35ac1b98f7a806f41c49888f88804b019482f8025006e0194055804d00c63e1c22a90a527fa60d410686f1022a426cb4483db093a17e439385210822338c1ca87930bb6428222ac0650156018c7c381af004a00dc1e18335093e162c319820726c223242a186b519f64284c00909a804b01940558023004a0e3c1aa8f870aee4f2cc0890a52152417c1e3879702f90ff60318f8486cf0cd419b906285470a8c1b343bf930620221d3c905126e620c1a88d9483bb2b349288ac680c3182c03081858c6216b20aec5630eda1bd4197886281bf0cbc1df40ab815606141d38335078605749fe812d01be1d6400c882081bf037c0c280190a25037e0ae8185074e4ff409683fd07860cd4055849d01be1d64212825b08aa16920aec1dd02ba1d5c24e83a707860cd405587590ec911560a685dd02ad0ff68fc8184874f06148fc818501560e9c9fe93cb025a006427643a783ba0614055872b02ba1b1c3ab98410eca61e42c841dd830a00643cf81dd015618c41e383dd009a0e9c24e8408874f52bc28941dd830a47e41d383c7030a02ac0ee98410a3e00643ac849d035507761d383c70c92061405583dd0032208421681dd0eb2221422b85a4874f06148fc80ab07ba061419283350f3e006434d825b02520e9c09688f4874f2724c4989b2864b61048fc881d114a1b24168c79f074e00241e386490982096c16a8a51083e087a0c2c4c107fa061403b82d11a4e1a8a168c0ab064a01dc0ae82d1030a0d94251842509ad095e2a48256864b0ff419285ea865315740c485be864b01dc05585ed042a061442283dd06ca4e24440885b06510b461fe85ea811b0234bf386c4830b01dc0c241ab8d7e0c5433f418583561a8c1fe865101564f2c397850905a2061429b42d187260c920d5c3fd0ca204a405583dd009a0f0c21281ab0d9e12740a1872f041a115432b85e70dde0b4405c4455920a0b4636f8508828712741e183350c62050a0d5c3fd0ca21e743c8850902ba1e7c2788425025202ac10481ab05a20db49e643fda9ca02ac1ee80770e5e1e7c1fe849706c9102619a947f02950ff6098872f0a1247fca5786a286cf1604bdf4143a88a22aa055c0650286204403b87bf01563ae42c7414380ca13d403280ab0b1e51c41b340ab80ca115430b83db0156102440840ab815603dc26091f908ed02ae0328679023e02140a1861712b621fc43483fd0c4e109405543fd80ca13ec032836709e9050e0328679094603dc26083fd02ba1efc0a1938310fe233424f8d270add127e2c5931088ab019400c80a886cf019433c83c709821b343cf817d0ade15dc2c191eb0726203212bc76d0dea16620d5c07707ba08540d5885906ce006412b865086cf532409f83298052019a12bc01904ae1a8c192c82723d5095e0ae842504ad0b4631883c711a2233c28e91d92de6127c3304257a8f2225cc5b41ab842a057444c96f882bb057400c88a882bb05740d54201878659a20d5c0190bd9057600c8065279602a400c9449001e00842f5815d00ee0064351853128a20dac29b415d80ee1a8c1b993cd11a2227c16040a980ee1efa00cd1f9003204341fe836702ba16cc05485912892003c2d2836b040a4d4c2fe889b28a223342b4853a815305741b38019021a0c542d940198032128c2a583fd06ce05741e1833501525da406f414b84165e4206fc7590d0902a68fc81210032128c1fe8367021605741e1832f0cde195419283290152136c1f3845b01be37fc1c685a90f1e1af449a40a9866a1a141ee82150c6e095ca4982b70401006625183fd07ba0d9c085815d009a047c756836d01520ca4192832f0032037e1f38d832f51006621283c3066a5b4cbf8879b09aa18644828577115a18bc31880190dda3712054c36702ba152c2128ead023e021404c84a307fa0f741e1833502e613c4026857b0356037c054886510d621a443791b3115a233c484886725a64e2431793112ece13540a585770f260b2c168879b0a7a247447f845500325a3cb69445589e20d6422d845511b632f22bdc367084a047c042813f271221fc43480ab84b602aa1fec36702ba01941fe84eb23f219e41b9810d1d5a163a1fec15d00ca0d9c1fe91f90cf10ff6bec858f07fa20341bf8eac87fb02642609451001e5124366881082bb0d9c2a580650d6262d41ca810d0d620db40ae83fd2cc60eae2128ead02520eac82543fd8d620db4c4486b523f25984bb08fde82bb0434358836d31120574b3186b523f2)) (q (ReplayFast.packedGroup 6 0x52bc294415d80320572076c01901da05769d798410d8103b62788563025a0a6c030806500324ebc197810b2f4e054430a87cd0c6203b4384933b040e14a2076c32f02ba1bd4076429b825a018403280190d6a4ebc19786150d6e158c38481512f4106f64a4850281e315dc0de40d78a5a13c460b843124a21cc45e78bb10ff22f7a06ac29b01aa035cbb680f081ab0a6c03082c10d360cd41e280d50bd50b0690085ea8537006414d867081ab018403286790c620f6c9c093af0d0a080c06a85b281af035c146806081af01841e280650aa6569467480d71f6d03c62a9806100ca03c47d4429b853601dc7bf429b803201840328fcd316a5ec47d78e5d1f910a36bb685532b4a33a4105828d1cba3e941b98c571f290a367ce97971f6503c667495a51f4a3e741468f8a81af3f6c1b8829a80c301dc03080d7298a383c030836300be03c433e80d700d3154c18591ed2eda08349fe86f123a603cc67193bb07961eb42728cdf24d6168c249871d00d25672078c06101ae03c403294c520bd03c603083630aa65db403280d723da5694aa694c51f0e0d9c0788364831b17cc0c6966e80c301dc06b836300be01840e18065006d070e00c80652125018602f80190cfa00a406b836300c2415c10686f1042a60d4a24908d0022070c1ca95c519d21bccbd993bb2cde148484a818d0ec20d920e1c01900be01841b180d70de25a2483a9835211a083482b867d211e044c5da8ce30abe4252030c67d01ae01841b140d786c6006403280d707c2151cb0c98bb10ee56b435a805302560cac0e180772149070e00c806506c6035c1f088770a8e56b4b0c86b53176014c095832b038620fc1aa412ba2fa44ec41f917681af01941b1801906de62d4bd880d722fa22bc46b88990582436206bc36306de5ec4c5a806500c65db49d7836b01ae45347ef904b21da00a41c040d7825600a47cb80d71ee104ae09590b52186439c8028fe9023a50f4abf412bb0f209a4095901486d746247e9918322320dac870436f80320dbc03b909086df0d8cbb6855319d2019403b90a507fa41b484f836b20b90d8e00c836306de161c00c836f0a5208348fc91e927fa19c4360812d00520cd4288855086df0834a6294cd00ee194401493fd02660d941ba873b0a110d8e01480190e2201dc397920123f21b1c395833506c50d5603b909e865712b42a383e10d62622409c9897105a11a424187a906ed0c2e1ca8dd085cb18c41438fd1230e445c35c87970f150a0e89190b9224e0a3487f4113a8920044378820d306a0f2cb40847705ca08fcb3d82a5240a0a0c08942e5b06a0a4cc16830b0227354c19881130abe217a00dc3350035063692387850226372cac38241048a076cb0440d5842a035207ec3c30c621e7c20440db8b0622ea05bc02306aa15b4a9a40ab88c6009428a401980ee0062033d5cf04be0a741224025896e1e1c17a40198156009400c91f9316a02dc03380db031a03f417291431f6a43ec1bf93cd11921b7c86142e5805247e4b0a88d711320b9428c82c121690b964288fa681fb173405598b5003201942608023071e0d545fe91ff258a15dca9986b5022a0cac07e83790b56355437c87b481fb02ac8fc91431f6a408c3a580fd05c90cae055879b05ca0de4b0a85ab11ba210c0f785f685cb15948a7418d81b602acc5a8019078e18c435b82e500460e3c1aa91e923fe4b142bb8203022a197449b88d52c2a0632172c3c705ca0ba63cf82a285cb0f1c72e90f7093a192a06dc06705ca17348fc806501b647a48928fa90b4207bc2c1825b0416317206dc01900ca036c871891f2311036e05582e5316a47e400c806501b63f7c8a690ed224a0cdc3af98412095036e2e698b509821e7c48f90c5216e0e3c5fe81ef046e036a172c37f078601940558585068217342d098b523f204a47ef8fb705370a6c7cc41298ac204a421283ab025a016c5c88b97090606b457e823500862dd2129c1dd2ebd02de01291f90032019c05b82e504a63f4418a81290416445cc20903d014e437a129c0ab078e62d48fc8065093a094c7ed8fb3066e1d647ca425381560194c5a820b0f3e12741ed84c1062a04a412982e922420e3c45e8bfc84a743e4c20825285d318c4055831504161e7c24e83c7009a0cdcba68759126e197c35a8bfd21650b96bd880aa82db0dccbd640b7815662d400c80652f6200a48a4918d23060cdc24e90e723f23f642888759208a0f0cc20911e80cf02ac03284c100c3017c01bd8b30ac24f2c10686f123a64eec671873d29e61ecc1b780b72fc10096012806700c202ac0318037071e0e2442e83150137399483140378156018c033864900c2009403298112b820ba40b683df01c200dc04d81c980460b9204dc631078e192483886d30b4241ac3de8adb013500de05580630c620f1c324833506822eac01b416d8156192403182e90c620f1c0e483350682162c67d816d10b90726055864900c60ba431883c7009a072483c906b214658b41d341c98f3e072472e9062839302ac324806305d212741e391e904060722033c061004a02ac033909f07fa0cac2f28023071e0d542bb8456865702ac0338063004a0e240a096892b820ba485386b508ce4172033c0ab00ce0f7c1c4961c80cf018401280ab00ce41e403193cb27fa60d4106885d20c6045483b8585093a) (ReplayFast.packedGroup 6 0x18406e80df01521aec1a6853481bf0064160869a81bb082c1ac816d0cde5fc4ba840db80be00941ac802f00c2019432485cd0d6e1bec06d808d0b42194a046c01900c21924011843706ae0b5ca1c405f804a017c06d8019256a00bc030820b011a0b043c798630d35036e00c806101af15dc0e088f6811b00bc134802f00c23974287405f803214fc030802f0c62017c1a6808d0eaa1a3406f82c908d502362f8808d0eda1bd412b8019069a12b415980da811b00641a68025005a0cdc29f92b500c200bc318804d00ee1a8c32883c506e6162c105825b0592475cab791d1074623244678043000e21ac0db402580320094046966512ae023401280192cca035c24a876d0dea12b41598257095e17c41a680db8a7e018432492a101d6036c8cc979281af009400c808d2cca0d3436280610f32148c01794af00c102360128019095a14fc03080650c9202344ab808b87c22ecc8ca82f5015611a40459424815702ac17a408d804a0064017806100ca0cac90093810a46133c61c82030119009600c84ad0a7e019402f83e708b6066c1e6929d004a118c5d985f10342069c06d856a81531ae445d408b860a612201cc6f7300100be00c802f2b4a00e401780190016019402f85f10c2e14fc25683e703420f3422d819b0ad6036c0128462807300bc00c800b00ca0d341c586290c2e1e340d3402f80320194017834d2cca13ac2b7806100ca0dcc62b84f4805f0064005806100ca00bc30b9145230a5db488d837118ae438a017c01900ca4ad40178679101a13ac01c8627011602a201cc06100ca0f141b885810696234444981e709e900be00c80612eda351c032832b256a46541b681a90b160f1425683e105ea18bc29f96190d6a2ecc02f97090696234428e86590f26509421c846904ce145c4978e8f05c100660058065003200bc30a917300c6151cc5d95c12b5a3f341b680dd0a3500be03b80190222383c2ef81410e1200a4030800b0dd204342a8820b005e12d419b80390d82523c33885110a5100e603086310032162c1b996f72eaa1f1c380402f8032044470785df02821c24030800b0dd200e41c6802f0d820d5406b41418032002c37480610c621adc1058e5d267612d401c86c08223002c030801902224234bd898b522de397489b411180c218c400c83e10a8e62ecae088772c3256b41b686b50516443c105970881af002c00c8fc72b8219c206ac3c50b165d4ca3c400b8016018c06a8019001647e42c340d5a3da002e0a080d51a8e002a06ac00b0282035c2ac86f908220db499a83df0762035403086492eda33a403b80db06ca1b4c08883c512a20d2a088c061013606a206dc13930aa120ca8840d78282002c27880610c92017c0a680d70682351c0b5811101b6154c674858b0b422f6c0c7818b17a249ac58040db829a01840329815029a044406a80d700c20f1419a83db0615035e0a0800b2cca036c0a68141001613c4030805f0aa65db4bfe954d02d606a40a480d7013506a6032807720dd036e0a681410016035435a81a903765db4030806520de44a406d91208377002c0a080610c9206a40a684f100be154cbb695a52a9a05ac0a480d70da60e820a4c0610c920a0a06bc14900ca035a0d4c6f7001505360a0800b01aa05340dd97b1240204e40308065316a06a49c086490b4244849d782370b0607bc61186348353018403291290ab6192420784112a7a2ab49a285a1224206a424085830d8636346c887eb1ae106ee0a6814100164e0410181390ab60f6c030806503861ad40dd863303920db48eb88d10a3a0a3c87841c98b16156c96a8de1268a1a04be041c38282002c9c082032542004409c855b00c21924207841107624d141b697c123ae1e4c39f928311925f74a6191b30c66053406a80652b02401a0a6c14100164e0410181390ab60f6c0308631029a06ec35a840f08225b441b687932fb906ee030858b078a0cd402681c309dd0536005805f316a00a40a0920100c2019432497b1275e18d4141814d0f7a1ae40dd821524fe397485541c3883e19748f794788283002c06a81c3028260441b6838f03920376030806500320a2c06e91128517018400c8e5d0d6e20ac87a41c9b0220e3c379806100ca00648bc828b04d2435a0e1c0d5001601dc278806100ca192400c81c906ce070c84a908f0f7a1ae4414838b0dee0e5483390750b160dcc6a48d5d11861f521b3c019001601dc06a81c900c20194bd8917b22f21ae423390d683930184032801903de160c0e491810d86073a0e4c0610b0607bc2e68649003218c472e86b706ce62d41c48d0f0392419a1b3c061003244fc0e7c799039d0d8ea54865a8123082c31d400b80320244005858686ab162c13485288123002c03280a900c2002c03b80910bce1ae42338508812301dc03086310aaa024400580d500c20b2403083c5066a0f6c278884506170d941d1971085930f14a6982c901db107c3c988a081230354005807700c201943df86a3069a0dec29b400b81aa0184048800b24021052005c06101da0354032858b0016163c13485a4801701841e2833507b601940a6811d00165c4414dc63109e905761e2971081230064076855101aa018404886c123fe47a408a8203014e14a2048c0d501da0064048806081db03b40ae93af05364ebc47e80608537006403080650c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x10148cf4183815e109419a83c30052031426d86850c6e03dc043878e81ef58dc1c6867f2b1a149c1ec844b2e2903161b9974901020e82057c0af083e1a8c06286c1024e03dc12d80e3015a21b44328869113e46cc44389090a3e063c10281af027e4e242df81c50d7e149ca16819109a20e7416581fe81ef1a8c06286c1024e1a6c01094490a3e063c3638205035e04fc07b9523113a22048ec93512b6216fc0e286be81ef51c43c040c5815e107c351851f23da063c34d813f0246096c07180ad10da219444f91b3018a1b1cc3985bf085211fcaa640c5a3da1a6c28f817f29c6189c37e85be815f147c10284930d46147c0c780c50d3602bc35f80f7041a1b1c0fc85bf02c2057c0c186c129a65b7ca3480110689060e12d863300a21a3472583c70f3e21c443e817d07761b143598577063e0e348cc851481ef1a8c0c78493018a1a6c09180e3015e1afc07b85bf02be53843608527030632d412d82bd163a624c12f829d108d0af6bf9892105560a9c62d8245048e208c2b341838d362bd446d97cc81ef063c28f80c50d3602bc35f80f7056e0af4506875e818b1a8c01080af0d7e1a347258493031e51248f6851f0d8e1b04028863310e2149c362847507d600d4098808f02be03149a140af8306521c057869a83ef4ca496940af8d46038c249851f038a16fc08b8085031e04fc0578a8d27aa189c107863703ee1e04aa341f7840a147a057c493031e059c0e2851f07de09c40c1868d1c961b140408627044234142e580af18720e5c9858b23165e07dc59f418f892649c48cf818e838b124c0b1971724e2063e36280810c4d060e35184930406060c0e2869a8307124c95185bf04061a8c8f686c108ee046c36387810a3e1e7c23a880f0306063c97a41c5841a1b1c28f8123014e15f42df40af838a124c1f7868d1c9609c405786c50102189c1108073285e0aac153823c815f124c1f782710d1a392c01a9727151a5c5ca4195130b8a169c15082a70e2e02bc98582d2838b1acc24983ef0d461a6c28f816504e203d415582a7047a091410782210d6a189c04086c525b65c9c8cf971706da16a4381813f0b7e11c408b80850d8207bcadf888310fe227c4218869282a17dc0e296508a2f18cc63484a32f951456bcc86ba8017002caba450780164c1a0bbc00b02ed140e00595f889f7002c5bd44ef8016228a272c00b1e91135e005877480ff002c03f42178016085a262c00b1e6512de0058f24892f002c781449380161a82248c00b1b6d11f60058edc88d7002c76c446780163b4a231c00b1da911860058ec688b7002c764445780163cd222ac00b1dc511460058ee08877002c778443980163b9220ec00b0b3d106e0058eec882b002c784441380163c3a208c00b0a0d10260058ece87ff002c79643f380163c1a1f3c00b1ded0f7e0058eee87bb002c7a343db80163d321e8c00b1d990f3e0058ed6879b002c76d43a1801612421c0c00b1ea50dee0058f5e86ef002c78b437580163c121b7c00b1e950dae005847c86d3002c77e4367801611821aac00b1e510d3e0058f26867b002c789432b80163bd2194c00b1e150c460058eca8617002c79742e180163bfa16bc00b1e210b2600584508583002c7a7429580163c82147c00b1ea10a2e0058f548507002c78d426980163cc212bc00b1df108960058f36842b002c7ad41f3801610720e5c00b1e3107260058f588387002c79141bb80163c020dbc00b1eb906a60058f14834f002c7ab41a580163c7a0cdc00b0835066600584128303002c1ff416d80160fca0a6c00b07a1052696d861682831ef41ec852d2c5d044600586330a0d03b631981af0349037e00591ed08361e7c1e3842328e2167a06ec00b0aee162c8f586a081b7002c1e3879f062a1a848f582950a0d02362c780810a75022e2e9818080ef1cac26d817f010219e2032c31100e5018600a800f017d017e11183ef04421b942628a8d29a201cc94a8571048650bc0f985c6809b51dc2d2402f8be200940b98d27005e0f0c02686850cfe50b4a32890506da0dcc1bf86df09b61e3c3228678809b05cc026855d2e920db40e5801c809b2084293887b28ca3a842fe85a506520db41b9858f2b9a14ea017c6bf0d3621ec2df40298016124421286a0804b06642a881170ce100665b687e116d5002e012801900ee019421b80610016022c14395a51a8e10ec20f802f07ba0134014805f112a04e41e2834f079e23444f590de8117006403b8065086e107c012802f0016018429c86bf078a16041a788d10a3a5e1c101938112b901de0128019001659942898025001600641a696650d7e00bc03091ed044a19fa032c0250032002c03285570aa62572032c0250032002ca698065076201dc29c8025005e002c03086390a2501de0128019005e002c030976d00c65694205840f06da1ad4014805f27020da444a406580325444032976d2b4a017e03b805e80cb0094005895c80bf0094017800b00c241a484b989b20ed009600c806100ca192429f84ad01160092016c25b067a51e2012c05f004a00b419b8019256a018404680db0b16037c03b86a3275e16fc288851e81b7017c046802500324ad4030802f0c62082c06d80dd01d605b42f340eb878a04e4c4b80ed24f9037601780df04d2147a046c019069a023206dc0db00be009400c92b5005e) (q (ReplayFast.packedGroup 6 0x55c9fe81152796018c10683d108b60c442338205035e0f0c2a183cf071610240f3983508c5079e1b986f10a4e12746b583b310ed073658d8b130d062c520bec2b703ee5a7a0abc1b901b605b4106817d23f2016c9e583a1025a00a420e825b02ae1624208417d81b605b4106948701b605f40b641b981b605b40cd94c5041a53340bed3cb001903ae8f6819a81b700b431880db092605f41d081b9083a07140cd800d082261e407582c8838b0e8418a8492837300b40be83a101b6124c0dc8315033506e69d7800d801a0d9a0bec02d082218c401680db09260f140be819b0f3e052c49d888f0416035420f89370b1606bc49581cd26e210720bec02125424ad4a6383670592037620e81f90821036e01680db0336008c1a6944302f9036e01681b9074203740f781f30726036a06ec02d0c6207141c980dd03ce61d420841e781ba0f1c447893b0f3e082c33041c5805a0f1c0f98583038a223c49d93ad1add071601681f311be10420dcd48f037105f60be81f2837307cca20817d9cba0602086d1ff092500b60168009078e18c4031810d000a0f44c5d91e90622118c10180510a4e21c42158383081100160168009021a038c09283c70f3e082c12d800502fa2eccc5d835530fa5bca0bec29500460b5c0be887d0aee0e441604005ab622414484800510d26202086c009062a162c0318009078e18c43cf820b05465d541e7837307161022016c02d021a008c9628009078e1e7c031845b065605f443e8577072206ea086c10d0372018c22d41b9821a0f9c18a8008821b00241e38649021a0c5420a879f037205f2086c02d021a47e400483c707a2118c188858b066a0f6424e879f02b106e6bd884fa805b00240f381c50f3e47e4318820b005a0f440dc97dc805b00240f381c5062a00b472e97b1038507160f38009038a128c1e3863107ce018c19a845b023e109424f830d11921e5cbbe83f317660b820f3c009038a13040f381ff80c6349a0f3c0090f3e0f1c31891e90406079c32f86b517f9079e00481210f3e008c251804f078e24dc49e892b2e9a476426a841f2b660ca20e2c3c7038a0c543cf84550046114443e817d1082106a0e2c36523f211820dcd1f9316a0dcc204402d850662d41f340098416079c0e281b92f2e00241ee97b106d100261059797078a0cd403185532b4a351cb32828d00120214016841f037609a4a8883d500560cf424d936a83cf018c0e281e708ce5694b3284091cba0f3a0f3c58b2ea202a41b6981107b65694b3297ee838b06e40d295a52cca0a0c72e81c2837347a41018063071e5db4c0894ab0826141c1ed84670aee1ae41b181e68013115421c9863083500161e38009000a585a0d5c77118d506863b8876d03e9033638883c511fa03320c7c5b30b224b0429d4169840a54c2043c17f0c6e5a7c37e8087113a1ee43c7888101425cdc33f413382fe19c42a885290dfa1852069d6bf095d01e621f80ae801b0e84091807503360e84071800d026612cc214874104b65b9c07a82a7055e0aac5bf8b73063e07bc0a681f30aaa5a9c15986f529a6120cbc9400d815e01d40cd83a1083a003443f886925ad00361d0944f0592021402780e303320cd496b886b119e034c964839b00f206041b9802b069600340dc82ce81a70adc208407982d2068203ac0af00ea00a41d08411035e038c09283c304b6081405696cd1986150c436886906da15dc0f988931212071c1fc81e92f32053203ac02f004a02bc03a8079093a149c1ec81892d92519c482836d06e623a4945852280f302bc012802f00ea01e404080d32e2e4f543ab8513041e5c6424f40d3862a1d9a03cc0e3015e1094092867d00fa0c4c28993d50c6e083c10884aa80eb01d433f83ef0972058c17a80790102136a03ac6850786127429386df119218dc19a805107b20eb448a93990f1e0204ba284da805f02bc01786790d0a0e840bf818f0e5500be01280af005e01d40bf80d302da06041b9818b98ae1042069c17f04420fc494b8073001e058c21281250786016410180c5285a519c4868909008e224c4348302818b06ac3ab407586d613ac1b994670afa185a017c0af004a00bc1b58035024a01d407b849d0a4e187c2bb836b06da377c1bf880d0b7a563422f803507d61e8c3c6804727aa467ca89820f0c5613d437697ed102101d61b594672d1a185a017ca8d02fe05b40578425024a00bc0f9837f28ce0d2416487c1029900be0cc82c6804b13040578025005e031403a83a100520dac069887b2e920b241b6837f26ee062a03ac0750cf205fc3958685031f2a340c1c4db02930dcc62b4075818a130401283c3084a02149b180d327a65d241f5803510ca46cc9c4813f00ea088407bc36d0291034e21283c3010a4d8c25193d32e92034c43483732da60074299890909d65fc497084d4818b1304012841d0b66163c2b987e7084a05fc2c880c50a760dcca3383490aba017c2a240c5951a1072017c0af018a10742d9842501ee17f40c1853b2c6e1074260802e8307020420e40f7818a02bc1e185a5035e1172062c4c1004a02bc062818301ee21ec9e9974910ca0db40c7852308224b6c289418fa36601020c5c1f325b614e207bc0af018a128c1e183350742136c342863701ee1e3c1bf890103161e3c1d0837f07864e640f788c911a646cc42a804b0002) (ReplayFast.packedGroup 6 0xd9a08fc15500820fc41f580f2808300940aa8041059205b420883c70c66014406d836b07d20604b1688c901b60dac1f48181078e0f248fc811f092600a49b3411fa3fe04b4407841c808300940aa83c907d6047c0e580412c8210b20e5c767066e00ac8fc9641068e1caa020c04102870fc41e491f92c82014440785b30b1e050c2df404187d60f240209641101e14ea020c633078e127402883f107920cdcb1683ad1102072c8fc9641008219e20e5c3c70c661bfc4828937078e0f24b2091ff23d20454101879f0f120e4c0e5411f87d60fc401281550792144c3b284f50a4647e4b20849d078e18c419b802b0d0a16941d7811f2f0a235cb888937120a13dc1ae836d06e6147c8f482030f3e072e26a83510cc1070e27385270a6103ce1898527085d000e0aa85250fbe13040e181d503961afc16483eb09ce0dcc0798617079247e4b2080030cfe15743bc87568397070c29282c907d6139c079861709821f7c0ea964123d24f2c2ae882104061d5c02796f3078e2f520e1c52501e60f940ddc381031b004406d828e82ab0fbc1f083ed0267055c1b540f387e20f8c16440c788ca31dc3f98c9081731b9c12140879fc23dd47e78f9b00d30adc28b403fa306450c4269188804b5394001c05d02fe4f2c0128069007e02bc3df83650a120e8c19a969f04b60814288889b10d2223c001403f80d201749e5825b007e147c2d2811d010a531429483870786128c21282d50f261e6c286837f018e143a01fd4c5007d01f619a875e807f00449e5817f00ba01a403e85f1035e081410693fd02b60454276803f0aa215741e18821084a1b7c2a180b90dda17f201fc33530f21444374803f1d5901f62f886270b1e0cd40ad875f0c2d0106020858e80d3009402e817f0ca219e434285b32d3e081444e888100ba16cc34282b700224f2c34d817f27fa531408a867107860984bb79350804b070c0bf805d041a063400893cb02e602bc012813300fa06ec40f80f300d2055404385a50a8a081418f8b20838705fc02e820d031a05cc0dd93cb004a04cc057881f0022236c079815500d2021c2d28545040a096c18f8c54810f02140bf92d710ca46cca0d8513010e185a034c17f00d106360bf805d02e606ec9e5802502660634079926a831b113c0bf805d00224f2c0b980af004a04cc03e81bb103e19240c680770d0a16cc1f582b7040a24bc58f418d80ba06342d28205080106360089449001e0174042831d02fe4b5c12d886510d22c748d98887040a506c2ea851307de13a40b2947d125e544c038827123e604fc59882330fae20540c88b370fde2cf203ec17f01c601a633c8685010e16ca02ed4e3002259040bf93cb041a51242f8805d00fa016c007802f07d65afc9ea919f2a2609c465a815f02120bd4320818d0386072c034856703aa01ec1198247194e164a0e5c6ef23e6019c12341c38c7e19042f8817f0cca01ec03491f30f4e0914109919b0e6506ee2b987b91c361e8c37e87aa82831274008820d00c64ff437891d32c3a09c4b3d81152d12580c290855f06da5b2c0a08bc102a50636a7687dd063201ca0b5cfa51f56366c7ce407586ca01d40a081532d76424c84790951b3641d20a9d06b20e2418c6cd906e82833e247c18f871b363dea03ad08d20d25ab47c0401980ea010c00c8b6e80eb313462487e1189500be017842f010201d425a40698bce01d4380402f8c2a00bc3df403780220f9410686f123a619d433b855f248d004601b81530022589c034403782a618f401b82f904f900de0a9863d0db200dc04c801100d2050417f9889027a4ff20a0c14102e64ff40a9803701320ea409e414182a6212431e82f50db200dc04c801100d205040ef960306ca0b8419585030c01054e008803702d60dd407181530132113c46d989304be099c1bb826f0e0e081415f820d108d05ae9fe8153002200dc04c812d02720ddc452843b06de08141a78ead2bae00fc2884153802200dc04c806904b608349fe86f102a60ddc149982d040a05ac0f48043048a305458e416b840a2fb41178c5518be076c1078169044e0f2c44582f3063217348f08c6509561fc43bd881a82a7004403493fd022a4f2c1a786f1041a00dc12d8241047e0ddc18e81e9040a05a44488893116e234417582f1056e1e4c21d867b1a8e15dc988836e82831b6431e989327de19ca01bc037002201a40a0806308c5051e03183d082830504008815300d1050600880690227018c1e64037822600dc9e583d0822700440318068806f004401b806982fe0daa01bc4f100c60d04008827d079900460ab820d0cfa00449c080368023055c3788063041a19f400894e32c8e31ec0b58c7100d2116c188846108c611f41028147196d01a600894e302ae1bc4b23820d18f6044c12d820500d1044e195845105ae05040e540698022538c0ab86f12c8e05ac031820d00ce4f2c33e8ba30d52042c034401183ce055c37893cb02260f9c07198352d120044141884d0385044e0ab811306560da40d782050786150c0dd98350021044e0f381570de2038c08998352d1200441ff884d07b9044e0f380e302ae1bc49e58063041a19f421281f700225a241e5811319c659bc33d8cdd0abe32e42068e610e8649ac3d2401182ae018c9fe813d28920044378820d0cfa21dc37983b1031907dec1a815683cf))) (q (ReplayFast.packedGroup 6 0x23e109801109820034b328009034d01f6ad2800c801700a414a83d1001a154caa68455289e21fc4348117010a002cb284029805a00342a084d8801b01f4099817f02da039c1b38029033647b420883a1001a0824091943f014e107203ec13300fa023c0f98029033603041a6800c80fb00a40cd82c923f24ebc90083a1083a124c03e8410818300a407540bf8b0609b446f408f811e0d9c014819b02fe05b416480bf01a2037205fc36703de00a40cd83a1001a038c0119443287e0604199841d00560b3a047c17f02da160c0f780290336023c449809123da0e82047c029033605fc0b688d123be480424940298052124c047813906cd023e0148493013205fc0b6879f078e066426b841100a218cc43e81f3076a060443898b9059100a604c817f02da1e7c089808f0052053404c819909ae613c0c0837302fe062c0b6408f83e60dfc2c081112ea900a6208809902fe05b401491ff0926037c0e24029813205fc0b682070052107405f836701ce0b2409a8691074100a605f8367025a043405f836701ce0b2404c817f02da0d0404788cf23b2365420f91f10051023e05f8367013205fc0b691df03e6162c24f947923ae08041d0841f06da060404780ef235a003c06040bf824e02640bf87df09821ed40b680bf0742044c094825b2fe904a6093809902fe05b41e3819909ae22e445b890d127a2f5c5e181f700520b24c5c81f2822705fc0b68209082102fe18f81270a6605cc04c817f02da1e5c3ef84c10042044c20e808f02622e6c5c6856709720c24a15958b1b5a02fa089c09902fe05b40f0841081b702f415c402d8132000c016813301ce0044004849709ca15048f695ad08d6131401cc0e3109900b604c8003037200b401c8011034d00b60168002813302648ff809923ea004400180db096e0f0c0ab846b084a044c9e6936706fe04a2089c0db00222324089849701ce063436f81a88227233c8ec842507860494a16811303190266008800301b6026409683df23f211ac073818d01b60044c3c81a88133004400180db02ae0264031846a8133000c06d8011092e04540ab8099096e044c0c6849d0a4e519c75083730253069c1c584c48227055c06d80112b822ee41ca84c5034e00ac28c40998006036c008849701c602640ab84c1071e54d4c5d9811114a06340db87b504b6149c3cd8b3b08fe336a001c21306de0dac0e4811300060d3c00883150429000e1b580032f620dd2001c36b072a54d420f948f079a004410a80e302f60dac0018533025107261b781c9002208541e3879f10fa0dda109c213079a0dacbb6834f00220854b32839f0391084e031836a84231c1cc2341f78f2e1b0c219826a83cf0a5c98541df8c82076e1f282f480cb09340b0806483a3016c2718246825f2414268412992e20dea073c1d12f620744b30854f07c2039c09786b109b20db409441d1825e104409c849303a2037e008816d0b16037a0e8c0e7025e00440e2816c827300440b68411308247fc8fc8209083a045405383a081cf0744073813907c20ef20e8c12f03a104e6097813903a3066c00884e5005a23bc1b74139825e004409c833f01cf04bc00881990372039c1b541c78f2e0d7a0dfc74f05f5056e6058c03058a3062097c12f02b50676905819d0f6d02ce05983b6819f0fbc25684372b4e4bac39e8356816b12843b3404980922c3c2038b15016a2c643fa81c6816b01245878407162a076c58d87df016a2bfc2438b1710062c240e88b5923f61414187854f06722c3418391db0d3e033c5828b071626092414881be83b71fa40e3c487162d01260e38b1b0fca1fac3f98b19162e012458441c7872a071c0ed81df0dce2c520efc801100e2c5c60f8b0883b73aac5ac8b17100a2c220e3c38f0a421f7c58c87f70ffe1fec58b8b09162a12045bc8cdf061e100c1a18b0b16221c1c05e82e7098e5d1c695943900e621d40d283dd0b021392056c5830b0a449a000c001213a1b6c14581db230e07bc0ef8fd707ca59048729043035e081408e825b056e071c44591e1308613e2000c1db230e07bc0ef8fd701c6048c12d90e502d22244449886b10a662040568001083e012c1b6837f2a6a44720edc28b0db6076c2a6911c83b71b6c0ed838b228d076e0f3909d05161b6c0ed964b22e9076e0ef8fd706e6038c0ed8125084a122a0f3d7b10db5077e03186da83b70f0c1e3911d2796462a0e5c035233e5634a8980d90a1506eeb788b5c835b3a34a268e6282cf4ff4a248197255d05560b396c282a30f942cd41478abe32c2085c49d078e5d341d3403b8bc22d340a3871f04f200ec085849104424f540a891c30b8d05460a3803b0216124411085e10e3609dc3558bc70fb1051e0a3810b007612420a3cc071c1e0f94314810b0bc2018c6e988772d12038c733884d1ca904a6af584fb0b4204a4002c147096e00141a74129a3f262d408f83c30252085468481a6825347e401681290799047e20484c5000a115a020c04107ca0044001c5210006055402083e507c6047c0a8837b042a15941c7834f23f20c541e6415182a200b40db41518aca1be41b6815123f2036c23583df1d5a06ea0a8c32f0df2159409681ad02a25faa0ddcbfd096d047e02083e502aa047c1f181ba823f01041f2801100820f9429383e306ea00b424b404182aa010408f82c90a4e) (q (ReplayFast.packedGroup 6 0x103475280bd2d12113c3da83310b4211bc23d848704ea0a943a4806d0976172411096fc817300dc88c918b06fe018c29980dd1fa5027e00184c1013e15d400183e50172058c2a38073044206b205cc003006e02b41f2918b081a3a9405e80b8813f1304278809f01a2037a075c3f50005037e0018037015a0f942068ea5017a1ed41c784870572449a068c003013e13c42608037015a0f941bf946700c6103475280bd1fc202e63da84870571027e2ba8002809347cc114403d80060f943de88330d72010c6264039800600c40af806e806f000c06880b9029e057c09f9835015a027c1f2961d06da25e429086f107f609c401d96890aa611bc23d838f0abe122424385c90976038406d8289007a0a94bc182e3006e18bc31f93f50072037cb3d820f00c604442bb9247021a012400080eb22e6426c7ea80dd8f363b12024c00300c60cd41f283fb12f2157c07082710de25a242e4961d090e12241c7855306da01240a083c328ce0d2c07788c901d650d47cd404983de044c07580dd0092038c7e64113a12a3f3c8c080e3039900663fa8018821b000c03183e504e21bc4b3d820f12f2154cb0e82e307f6157c070838f06da044c086811722f6435c8bc85791a35045e001806312f2157c1f2961d071e0db41fd814128ce1e6c7ee4113a2de461486f83c316a904463a4806d0f2604348b78117212d043600d810d22f2184c7ed410d82221ef486b85791a2d037e33386690e9100e600183e507f6038413885c92c3a1bc4060810d00da491c03180df1f5644a401c90fe81bf03ac7d480e301bd043600183e507f6038413885c90de243e48879123224242cc88b833700560f4c3de8051040a06bc305891300c6083441d816b1656027463f4037800625e42a9803701a3000c25e81de807b000c1f2983507f625e42af80e1013e09c437896890b925874243838f0aa602e40a7813f06da148406882b90f260b8c01e810d022645bc88b8063022f3b147e8411380060fec1f2961d06da25e4290811322f2448424e80630d0e3f6a089c7bd022e044408990b2822f435c089c205063e083463c411187b20f0c31292bc821b0304847909720b642841e1819f257900f600180b9029e25e42a983e52c3a157c24386f1306a0fec07080d105720b8c3c9809f04e25a242e4838f06da00f4060810d211a426c83b83c31a11043606e83c3257a242446693ce81bb41d46cd9092807b000c4bc855307ca5874244855f090e1bc4c1a83fb01c2034415c88c5248e0e3cb448065013e043400183fb07ca09c42e486f100c6083406e803d01c63f1c7d18fb110a23f52086c0030de225e41f2961d090e60d41fd855f01c203442a982b9248e231404f968909120e3c032806300060fec1f282710b921bc41068037063e59ec06e862f041e038c07786bd2db103be7db83991f523f347cc8337078612741028b0281a3000c4bc85530abe03bc4629247006e000c1f2827112f2154c2af8793306a000404f83fb0de25a242e4961d090e12241c780650172053c5e982d3022a006c06e803d00c603440718fab1f9e3f8c4288fb88037428c8bd919121d6006c89140ef800625e42af80b907ca09c401d80ad0de2027cc1a814f0aa658741c7848707f65a242e480db08de11ec25d806501de4fd4086874503c504363a48667048d03be00189790aa600da06dc2750e0a1c3c1fb833103ea1ecc03680db1d6d03ae35e801881bf07bc02440dd82f203742e785e316d103765938b3505b22d1a068d09520e23e2485190a90a3241fa060c15320d102e600183e500de003ca2440ad80060f9410e816100e5027e66980028137379c2c5986e813302b4c54407d80060fbc0738547001601f2047c6b5011e16e4a4c90d6811f04aca4c83c521b6342485e407d9d4a04f4016405b813641ba016c02d0005015e35a80532d760ee47ef40419ee63dbc7b88e5d1ecd00b602b8d3100b500460088002805309d407a87128023088405c400d881a0bbc207400b82a2000a002d58b0185000e00180630019000e002800d169a000a002c003005a1b9c00640038016010414a802905060f4c19b8003093a0f44002800d002212dc5e383c706aa14943cb802b00fa1334269809f26d6105203ec00b0006010414a802905060cdc1e98011096e0f1c24e890528ee1052020c029000600140208463061601f41608371279a234428e8011051e160400683c3178e09ec145407da3860032020c49d008210241e9801108d600341e18bc708fa1e5c03e91c3079d01f6008846b066a16043618947062101060068011084a0104262807d06da4f34a3388cf04ae47643718d95044901f68da800c80830034008837300fa2f1c020407da65a0032020c42528ce0fcc47d8496805300145e4800c8007002c00181a50052004427291df11a2224c46f84128053000c002800d23860f72005c00d071e46d400240098a420104205400580060264008800d06de0024272400380065db4006400380220014005800d0006547424b800d2a3a46d41b68c570655000e0028335005213040068d4700060634004846b07be1d7c0d440058016004400683e72a3a0012005c00d011e002c2a984c100fa1024060840f07c60044109800908d5030600686f70de21b9c1e7846b3136084a047c00d1296004403e80e3001a084c047884d023d) (ReplayFast.packedGroup 6 0x5c2a4800900ba17c48f98029043a4664144802f0c5a5e6c4619354805f1524244847b19aa2d5a014c0032c8200249ea8036802f000cb20800900ba17c404b80170eda00cc01d803f23e620d441b877f005200e443193c129da4f54353802e8073000c11087cb045100ce0019641001201742f88393036a008ca13942100660fc40514033800610bc0328033010212d429181c3078e110a019c003085e185427a83c701e6110a00bc0030012017404b96410be2005c15691e923fe509ca368203022a00cca688235062610bc023803900b615dc032806b0c2a13d42ca83c70c1901ae00186b70c62020445384b480cb13fc001405bab2a12048f54039808e016c2e1803900da2f14303405b8e2e4b443034047914a1e3c3b787090a1e20346ad82d1313d00e64528793242201b43c7876f0e12143c4068d5b05a26252019c003002e006ca1391ff0046002402e80972f3e00e41218047034200cc08281d8808f20d441b93c50f8a137a01cc003001217c411082190172024c03580388037000c10e8327173d005e001800900ba025c2f8801b007600fc00b91f3043a2e7a01fc0032c820024111827107d600da01dc0032c820024018815f252e467c01bd471005d005e00180090be247cc1448771035620d43bf802901724a5c5468221001e005c1219543082d00a600185d11d19006e00180090be20e5c75880352e2e2a3413880392a2602e2004c003028e0022008d0f5221e4434254911280170964a0f400980060f9401c8037015a00246f4838f295654d423f80f08013000c1f288772c8250a40318009007e002c1b680111f92423cba8910e8023000c005836d07ca50a401b87b5015a054405e88772c82002401f8011081e034404f84870572132c88a91a12f2d0046001800b06da00241f2942910ee00dc04d85a10f6a01940568151017a5904031803f007600e413886b50dce00b4203810d099600a408486310512076c10882670022037466084bf26761b5488a401199be0abc66084bf26765c0c833400b800600241f2942910ee00dc04d85a10f6a0194b208063007e09c48da840d08161ad4016810d0212076c317870304221a2c133800b002217d466f8cc1267643d472e9112802308dc11d824680173f248bd88bb211d0026001803f07ca00e401b80ad0982002c031964110ee00f405e879f0f6a002407a82ab24d60abc0088047091211fc239840d2a6a029401681e50b42016c08a85f500e203bc00d407185ca4612023c003007a37a4752954b2b5a0db402d403d828e000a004c00307ca019443b964100c61304005803f007200dc0568271017a1e7c3da80f1295600241b6838900b6103c04f84870b9201c4060803d008d01c62c583231b16340c6c98d970d060c043be85d70fd2206a01ec00300120f940568037007203c4a55836d0712016c207848709821ed400580bd10ee00fc01e82b9120500f60018071015a0f9443b84c1001600dc01c80f1295600241b6838900b6103c04f803f0f3e02f4b20806301a208d4336803d003501c600183e5007209c401d80ad2c8221dc260800b00120e2401b80f129560db402d840f013e172424380db05121ed401f879f017a0194031967b00ce091c068822f01be0264143858b007b00f4890405b8006130401b87b507ca019443b964100c6002c01f86b50dce00b408681150212076c317821104ce016c101807080b71e7c1e3865f2e1224f402d91d92c72011e0008287223602a47d14009800602b401b83e5007203c4a5584c10f6a00fc3cf806510ee018c00583c7236a103400486b5005a0454086810903b618bc10882670222080c11c82370cbe24f48ec84d3093a056c1438043008e2d3a088c00307ca1034038c059001e01c41198246821b000c1f2806f00e6003c74440f180060f9443b8063007609c42d093ef1bd20e3c8f480eb034654d411c823726de0ac4be340ef81de011c62787ed18a2011c6af40ef8c8e306206fc2a70f6a2d9c0218c3e812f1c1438787b7188500fe0018147000600fc01b83e500c60544a14964110ee3f648c190e722ee427c8c780e3024a0c7c3cd820504b60eec17883c3116a447c434888f01e252aa01fc003006e02b401f80df012e1b9c75240979a8e000c0568037007e037c04b8cb122fd025e0018037015a00fc06f8de922220dfc8be90d90fbe025c07787db212245c429687bd176a35141c4913a81bf000c2e685210a8e154c2af917121b245fc04f917d0d7a2ed43de83d92276341c052919f0b52112c09f81bd18cd02e614491f30ee24f1204fc00307ca09c43738a8d044201ccb1585c70e2e190cb2c4097800600ec01b80ad07ca09c4073814f2b6a1584938919d276e3b0c7408eaf1c9a2ed475d403f800617341f28039006e02b4138803f013e614c82e806307fa025c12d81691126234415a906d1bd20e3c8f488a501d654d40d18239046e11fc158409fac82000a01fc0030b9a00ec1f28039006e02b4138809f0df21b9c06f80ef0fb6018c0168115021a02e47e985af01c600fa086c00309821ed424e8527021a464c7f08ea101c6014c42685af229d04363cd831f1a7e1ef47ef8ebb01c60a240f78b4b05563062077c0030a8e06b206fc00301bb08e411995e0813f000c2ba84c102e6027c00580d1800603ac2e6803b006e02b41f2827100c6)))) (q (q (ReplayFast.packedGroup 6 0xc00b800901021ae424a40498006002418980171afe01ac3de803f81021252014c0030012017418e801703aa1ad41198239012e4f548f4803900ca01ac05783c701020cd424a8523016a50d43de89831015002e0018009002e07542b3802900161b84376803f00720c4c2178003001201944638017093a01ac1e380810c62125429180b50f7a01440ee8501312a04540b8403f800600242f883eb006a5afc9ac838d2b1a117c22c82ad26861824302849905621d1c22480210165002e0148009002e07542b3803300161b3c00480170db601743ab803f0c2e1ae40dd403f800600242f880488017000c00480330052005c2b385f1007e4d641c6958d08be16dc2de804b23320a24005877302761c1c001800900ba0ab466c404b800600242f8826f043a1cb201fc003001200cc00b85f1007e1254040861100930fc4110804a807f00240198029002e07542b385f1017600fc166864f24a21c2ca7d877f00aa09fc39f96a2807f000c00b8009017600cc2f8876900b648b401f87d50fb201540b0871d012900fe00180170f5e48b43b980090066159c25e8049244a00fc217803900ca31bc3cb8bb0807f000c3c380090be20fc499f87d10b7600fa02dc0170012159c01481d500b601c43a68623008630c2038c0170012159c0ea8029008a016e5ae8b450fe22d8a014c003002e00242b385f10052088410e82192bea016c019940d00e2024c30886150f7e13d433c82cd017601440928479091a20445e1958d078e18cc482962d09d5024e00180170012159c01482212bea016c038821d0be20864019940d010202642178039092a148c26d82cd0312121424680928133000c00b80090ace00a411095f500b601c410e85f1043200cca06838d2b1a11b423c82cd0e02179c286866f0312024ea9a80ae80e3000c00b80090db60c4c166838d08f2563202dc003001200a411080172bea086410e820f03aa159c376822d046201c404986db00b60c4a049c00300120204376801703aa159c1ec80930072125403280b50a4612743de83c70c62061402882528127000c1ec86ed0d6a005c00485f107d600d49ac838d2b1a467c115852b0b52112c09f82a101261274b2e869312261ef444c87352df21432049c7110a52081c6404071800600a437680090442005cafa81d50ace184430a861700d6016e9ac86050f6a164a014c003001200a437086ed012e016c30a93d500d7002440887bf09d60024030c4f500a218cc438405b8006002401486e10dda025c02d86b5002e07542b3808101a601ac04983d90f7a1274038883100c2019405a8621078e077411e852304060d7a04bc00327aa0c4a038c0030012020404983d90f7a01c2049c00327aa12d2038c0030896002400b81d5093a13f44898917120e24649ea80030012005c0ea842f00ca02d4a568bc280c3000c00480810dda1b8400b81d50ace20c424783130072019420f87bd0f2e0f1c6ca81dd0162148a02dc003001200a437086ed0d6a005c0ea85670ea61d6c302861d08f21da40359359062600e40328797078e1ed40308ac7158a1ef4b0b83be8053005c004803300d601c4242805b091a00a2038c1d50ace193c166925102fe1ed2035c0030012005c2f8806b0c220fc4025c04b24e20584114406b8006002400b808127aa1252014d53500510186001958d03aa159c30a87bf10221e8440986170c221e5c6548d211ad2350c275832105ee0d6c22684ef1aee074c0658c3480b7000c242847909760abc00480330be20fc402580f50ed24b7402a86af0fa203a200bc0170aaa553202ac0030e464b742da933e8097000c139827f02be3332024c00302be5b8201fc00311f2333201dc4f50102148a01cc0030c2a020425a401b8a6e02fc28440178006005c37a86e50036509c023401b8006005c37a86e500360024b2080af0d6a017401783c5006e477c468851d05be13d41748528806f1c34384402f8eca1c443b782050786098a00dc0032c82002402e80210262015411c822d0b424f542178065072e30e447b8d13030e2e4200bc0032c82002402e80170a9200bc01b8047007600fca388003015e14842a48039078a00cc2f891f30036168447b82890ee2012434593d52a361c5c3ee882f0f26130c025837f05461efc7628614809714dc384832d0a7101260578397187217242ec884b0f1d011e00196410012017415691e923fe51b4189842f00ca080c08a804700d6185448f84f4806f000c0049641006600bc00b85490a4201742f89297151a088c110927129a2009cb3d88f90486080c15581e9053e012c0248037099e12d43b3891f0a4501261cb8c390091012e098806080931684057803911ee0f146658d13003e0b7416d85ef098500e639787570e561c443b7849d024a3a8201bc003066e088c47c8771027e0fc4b20805d23fe51b42d88115021220bc17a87bb0f8a18bc32180b7087a0db401b872f0eae1cac3b2871107a61274071805104b6140459d84c9166500deaca8577006e194429b85090bbe1c943b1809d0f2900de01b86710e1214a40718794806f0f1c3cf81370986213c071804a8067000c069808108321e32017c00900ba00bc1c991e90066604c11a8738805f000c00485f1007600fc017822124e209440b08048805f000cb208009005e034c040878c805f000c01f803b0eda) (q (ReplayFast.packedGroup 6 0x4a5c0108023000200cc00388c7003a144c2d285230a3e0dcc0229774803b001c0108023041200d401d8039003a1afa01dc0010a7605242df4039856e129c0a29732806b060c34d4033902216443b2875730f21caa003c003233e04fc00792970042008c000800709ea144c2d286850a3e18c41ec811d066a0572003c00327aa083c8cf813f0042008c0008633041200cc00385b30b7e086cb7c40078c660adc25381fd11362274447888101fe040c08e80070d36370c2c582808067157433f811d0495001600185f10002001401c803307d600d4546919f04e21704a8980092cfe465cac6836d021e008c010838d000602bc00983c5066a09c4000870311ee0bd41a5849b11a2232444991b3002a239447083d9289e013200ac0150a1100ce0018039000a00cc2f88001007601942c887650e5e0fc49389297044606bc004803105125b3c18b82030c5e0adcaea97368077000c01c8005000200fc21788e5010200ea022c3c5066a129cb509477053500fe0018039000a00cc2f88001044249c494b8223001200c41448c9b0636090c35592050c0616a430791eb015e00ec1e98373262e235c46591d6807714c429181f90a7500e60018005006617c400087570a2600e4189822124e24a5c111800900620a2464d831b04861aac90286030c1e47ac057801d803a315a01cc0010033000c8cf83eb006a170406c958d06da4f541078513021e526401180ae800b00140098003003200ec01bc003006e10bc1058633035e0adca91889b23c221a4447893725ae237c01f80810cf220348f680390c2900fe26d84cf23da12d401cd48f078e1e7c0a580ae806f000c000808c8033000c105800127aa083c00c858f09ea1efc08c801f2f12203444588de8033006400f80370a6d006600080370032007c01785fc806f000c10597972c6202ba017c00302324f54107919f027e082c00f83a50dfa5e24407888b11be1e3c8f68708803f58dc0014019800600d4a28850e802b000c46f8537085e19440da81f1015d004e001800100ca20442c887650e5e467c08c86fd027e1cac0fd91ed0e21001600183ef04e200cc2f8815502ca00041109271252e2a3402f813f002a003c01380052bbe08a4101958b2f06002c98180130b221d943978767066e144403b91ed01861c4420f879b0a6626e409740138006000494b800f07de09c401985f102aa05941109303151a017c938813f004e0014aef8203001608a4bc1958b063a005400985090b4a006429491ed0d0a006e96b825b10da22e4bfa40198a1214cc2ce89051212243c8d988cd11124e240c88685008a030c8eb80788027000c1f78271006617c40aa816504420004546805f24e204fc94b8027000a577c101800b0f32003c98182292f06562c18e86a5002a18cc00b82b706ca004c3da85510bfe0064178825b0b66030c20f80d5015e111c21a805480330f1c3198799116622d445c88b723c2223c486893d17ae03b40a5841f0aee56540574013800600041b28a8d23da004c0c785b3015e038c12d82650f622cea00bc2ed116647840d795228017179c39a88150a1a12542a28119066e06bc28895230cde22748f6888126a21c02002c00307de09c401985f10442017c000967b0406001439a88150a1a14d40d7829911bd001600180330be2017c5468001000a02bc2d083971872002c8f680cd0f6a00bc3cf88f71a99002e0018a8d000a30e41cb80af006617c402f80010016033440b813d0f6a2e4c017400b80062a340028397006617c411083ef04e2172c94b801500be49c40aa816505120bfc32185c70d5658ac67b828525ba49843b5848e800b000c1f78271006617c40aa81650512088494b800f002a017c54692710002001469381c1094a14fc06740058006172c1f78445033a4ed491784a50d5a58ac96e873704ba111c002800a801309cca0e400180060024000801700ba590400c943f28da47fca1388a50f6a159c0ea803711fa336c00f83c70036130c071804716c2041c93840378e6a1c44395879b126500660019641001201740008017015e168401f88f700321ed447e80372546159c0ea8d748033000c00480012c8202bc01f88f700ba168400b942909620fac37d80390032194a01fc0032c82002402e8001005e50a425883eb00c900de05783c511fa00dc00d84c306fe5d42014c72b0cde19fc5e186708037179c29b86c300350066b9288110d7a1dba000c0032c82000c0048001003200a4217803f0dda012201fc003003200a401c8009085e00042f8803f0093019402484eb009650fc057404b80120dcca6397510cf101260018009003200a40328039085e0004040834d298e02bc26d858b015100fe00180a10b2e01ea01cc003002e002401f86108053000c00083eb2852000a00cc00309620002005c64f0afe002c3ff87f71a69002e2bf8d37100a3672000c0030afa000c0058017001217c402e802907e208843708251151a49c4aef82231cb223e411a87b5054e0aa405e800307e207542b386af0c5e006438085e70002125439a850d00a221c200cc61b00862d7c00c8b608053000c004805d0016005c2b385f1086200a4019803907d600d49ac838d2b1a117c156919f04e239649a185b70c560a9c15488c3027500e6001800900ba005c0ea8567062610bc01c80650092012c03084ea8097) (ReplayFast.packedGroup 6 0x1c00c401b80c6000419d4007800600040ff806300fa0f948d7806f041e04fcb7c889b113a223c466888111be006c43b800680374e24a27910c803300040318fa103c23d9200ac003040e06bc1f2800129325c3c10781e9235e090c03980311935004e001806307ca005400988771f29004e0018001002e07fc00a83e5002621dc85940138006000403191c706da3a94290801703fe5d440094017a352000a00ac0032352000c0f785830b9a018c8e38ea5091214841b6864907ca09c4000807d03fe1684009801501c63d8c7c88f931f16046c8eb855f119e23b47cd4015800617340008b6516221adc0fa800924e22c042f490e280270d947bb90572d5a4142005c003000a018c1f28001005a04f4001800b07ca00b408a86e70dee1be40318001002600547ca90eb20b6082c00d401580161b9c03180151f3239741058f8d2f2e0df47c5401583de160c00586f90d6a00540e79060802b000403186f90dee1b9c005801303de160c96b8c8b0121004e1b28f632012401c80185830151002e00186e70dee1ad40318649000218cc103800b00260d9400a88df2676222c8f09379041e46bc9ea8027008218d4071879506da114caa540158002004c1b2800b0dee1be435a80631ede412445d858b2eda404a009c00b2eda000c10381af021a04fc1f2802d022a1bdc37c86b500c6004c05f88df073613e444540138026220c00a8fa51fba0f142c587990845005604282b701f5004e10381af113e0adca91400b80060f940168063000204f2003cf6f206a127c80940058006000401280050d6a001c0098015102e082c00e801927aa00dc37286e124e24a5c47e813f004e002c00b8551078e246a00bc021056e005c2ef401d80061ad400085090b4a14a400e80af23d208b49ea8523010213d437286e10a1a143c29984e0803b000c294879f000216941e385090b165d8407283730a4e148c0198a8d01ed005e18f8016802b000c8f680130d6a000400a85a506ca16cc00c93d50a7600dc04086e1007e035c45d40198c661ad4107822d2df247a48f080af126e05d200ac00323da004c35a801d002a006434284f525ae18c4040886d0a4614749ea8175045a47a40574019800600541058001006e07e415b83eb27aa0064497822d0462007c017859517dd00568f68509002a1efc44591e12d3d00760018013041647b435a80010dca1b849389297151a04fc00780272606002c3cc80d70cb624dc8d991e1003a61cc284401d8f32082c18f88bb0d0a0adc00b4013800600042c8872f003a47b4395801301c61b8494b8a8d0ede009c3b38379088100760018765035e1cbc00085910e22046c2518013040a0adc1f886e5296e1cd4459879b307d001e01280070046000c0128007000a0004014802b006a148c8cf93d5027e08b49bf801c806b000c003802b01ce1ad40008207006a1ba42a886c1096a129c19a83c50b162a341eb83d90c2900d60018207000e00ac07386b500020f1c41080350b7e14ec2ae83350b162a341eb83d90b1d00d635a802182420082015c0030d6a00048ff91e9022a080c11693d5096a148c034853a8053009400380e7000a1ad40008337007618cc103802907aa3974940802b006a1544026879f078e208401c402b8d6a000435f86b30b7e1b0425386f500561aea003c0e7000e4a82015c3c7038d00a6002803b040e18cc07386b5000200a42ae8617006a1b8435f933b0a7100a6002803b040e00ac19b86b507a600a401f803501f2189c37286ba806b47fc90091f9022a008401a403f8002163c372854480530f4c002803b00560cdc1ac81730d6a009400087df007e01142bb858b0092012c482804723fe4804014811517861542023c0030be2011c47b402981ce47fc90091f9022a1444014404d8b7e2d6c2fe404b840e06bc31991e111aa4de4a9182fd262e075c0d98663042d012600185f106da47ac61c80478b1a189a022c3d3035e0144015833706b2000402289371276235441c888f06c261d40f581ed02ee022404191f90b65011610397bc807f081c0d7863300560cdc2c181ef06f2237c39287951116223403f824f0192478446a893110c24de4a9193170bf60bf43ae81be8077000c07386b500021694289803b09ea1b9437092970a1a143c0078583254214a429280e48077039c28983d300021694253804f066e18c472e850f0dea143401d851f078a162c1b993f68077039c28992010726042c29440338006000404082a30a46022c2874021841201a2002c003004a001407385f1000200849508023006616942ae855100a212741e3879f123616342c783d901fa16fc1c9832523d600e62bb81588067009400280212542008c07381730002013c01991ff23d247e408a8203114a00d41e388210f3e00e4279852f0d0a021412d82d505a2107c2138421043e56541a9857707260e1403f8bc50a1e148c43082c303de00ac65d8be7057606c201cc79f078e18cc15b81011282243c3308bb709a900d629480a70ce100ce012800500424a8401180e7006600d419a80390dd214a43af86708073249c001879f01ce03141e286330412050c4dc8937029500d636086bf0a3e1a6c1058690806700948fc80048047039c00085910eca1d5c38882052bae1d7c8fc872a804300140738006803b1694342851f26f614a2003c003001e))) (q (q (ReplayFast.packedGroup 4 0xf948d496030035003600183e520963f7c8d480eb22fa00348924009800604fc00291c706da1484008806309e2001c1f2827100020f648d49603007a21dc24380eb001203842e485a103ea01d40368fd9208a09548c74011800a0044b448003233e0f94000802d080e065c0e54011ab5a0012003c003000a0f9400395eb00060014003801d0c924cb407383e500321ad437c86f70fb60044119822d175a00b408687b5022a065c205836d30ce007c3cc820b018d007e32491a1004100460018005003246bc007801f002208dc02c401f800600141f28073000e065401640118006007c00291af0062009c1f2807327aa001c073801d265a006437c87db0dee1ad4000823d0406018c5d6802d2496284408a840b06da0084008858b2e0e5c2426586331a5a438a008c649000230ec44a80230a4a0042011cb61008619aa010c0630c92000404380210c6a42e4034911480431924b8383ab0995007e001800507ca01cc0038019032600b200ec00307ca05ba00cc003000a2fd400340158026091c12f914b284a0022009c00307ca0c1426e87b10422076a005d64700f9001e0018005001646a400180131d4a14848e3836d00c60f94000807d03fe005400d800f235e01bc107813f2df22274440800706ca3de49c49066800f006c007800103fe) (ReplayFast.packedGroup 3 0x1bc44bc93fd28920834006c167001e04f4497806700de4cd4ac881d08013000c0028063000e0f9400880091d4a32c420586b50dee00b4086836d022a04fc1c78053066a003402b8015004e007400c8bad02550076876875f1fbd00660278335000a018c00383b9010a506443f8869107a06bc96b905c802b000c002810d07ca00b437b8063000246bca89820f045a08cc0f3808f175a0052006c0012096408c41f90448013000c008800500c6001c1f280010a42002437b802d021a04540cb813f0aa6349c00d8053001e0f048d7820f011e12745e0805700810026001800500c6001c1f28001001a0024037800f0006)) (q (ReplayFast.packedGroup 2 0x1c002800100c6002c00680e7175a3f4c870903f231205f48b8400d800a002c0318009000e003403e8003000a002c1f29335002e00b40098541232a12b4a128469015500360008fd321c240fc8c486fd2131002e001806307ca0004378897927fa5124106800b00190026001800507ca000427880630012) (ReplayFast.packedGroup 0 0x1800500024a5c007932d301a006a000c0030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43725 : (runProg 6 (evenMask 217) (s43725,get4 s43725 0) p43725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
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
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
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
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h18 h30 h68 h70 h85 h88 h94 h102 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u4 (R u1 Z38 1) 4) 18)
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u82 := (R u18 Z883 18)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s43725 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3281,(R Z7327 u85 85),(R u1 Z9 1)⟩,⟨Z1068,Z4300,Z1068,Z1068⟩,⟨Z2032,Z5346,Z2032,Z2032⟩,⟨Z2676,Z6282,Z2676,Z2676⟩⟩,⟨⟨Z406,Z3446,Z7462,Z406⟩,⟨(R u91 Z1389 91),Z4544,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2263 108),Z5488,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z2810,Z6592,Z2810,Z2810⟩⟩,⟨⟨Z643,Z3722,Z7742,Z643⟩,⟨(R u27 Z1566 27),Z4931,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2406,Z5695,Z2406,Z2406⟩,⟨(R u57 Z2923 57),Z7078,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u8 Z785 8),Z3886,Z7842,(R u8 Z785 8)⟩,⟨(R u4 Z1837 4),Z5123,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2553,Z5850,Z2553,Z2553⟩,⟨(R u121 Z3136 121),Z7197,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3303,Z7366,(R u70 (R u65 Z66 65) 70)⟩,⟨(R u88 Z1184 88),Z4368,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2124,Z5378,Z2124,Z2124⟩,⟨Z2692,Z6326,Z2692,Z2692⟩⟩,⟨⟨Z472,Z3525,Z7484,Z472⟩,⟨(R u91 Z1423 91),Z4592,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2284 37),Z5538,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2845,Z6654,Z2845,Z2845⟩⟩,⟨⟨(R u30 Z681 30),Z3763,Z7764,(R u30 Z681 30)⟩,⟨Z1625,Z4955,Z1625,Z1625⟩,⟨Z2435,Z5736,Z2435,Z2435⟩,⟨(R u121 Z2944 121),Z7132,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z816,Z4100,Z816,Z816⟩,⟨(R u37 Z1879 37),Z5197,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2590 u82 82),Z5871,(R Z2590 u82 82),(R Z2590 u82 82)⟩,⟨Z3186,Z7251,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3325,Z7390,(R u4 Z149 4)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z4432,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u108 Z2159 108),Z5407,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u101 Z2734 101),(R Z6420 u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z507,Z3616,(R Z7601 u85 85),Z507⟩,⟨(R Z1496 u94 94),Z4660,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2329,Z5602,Z2329,Z2329⟩,⟨Z2867,Z6707,Z2867,Z2867⟩⟩,⟨⟨Z725,Z3817,Z7787,Z725⟩,⟨Z1712,Z4998,Z1712,Z1712⟩,⟨Z2463,Z5770,Z2463,Z2463⟩,⟨(R u121 Z2979 121),Z7150,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u18 Z896 18),Z4168,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u37 Z1908 37),Z5245,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2639,Z6140,Z2639,Z2639⟩,⟨Z3234,Z7269,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3394,(R Z7422 u85 85),(R u8 Z308 8)⟩,⟨(R (R Z1355 u82 82) u94 94),Z4488,(R (R Z1355 u82 82) u94 94),(R (R Z1355 u82 82) u94 94)⟩,⟨Z2207,Z5440,Z2207,Z2207⟩,⟨Z2778,Z6546,Z2778,Z2778⟩⟩,⟨⟨(R u4 Z567 4),Z3661,(R Z7624 u85 85),(R u4 Z567 4)⟩,⟨(R u30 Z1515 30),Z4700,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2368,Z5641,Z2368,Z2368⟩,⟨(R u88 Z2892 88),(R Z7055 u85 85),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z764,Z3858,Z7811,Z764⟩,⟨Z1791,Z5040,Z1791,Z1791⟩,⟨(R u108 Z2479 108),Z5803,(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3074,Z7173,Z3074,Z3074⟩⟩,⟨⟨(R u91 Z977 91),Z4240,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1986 101),Z5296,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2657,Z6224,Z2657,Z2657⟩,⟨Z3265,Z7291,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3285,(R Z7331 u85 85),(R u1 Z16 1)⟩,⟨(R u30 Z1104 30),Z4319,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R Z2058 u102 102),Z5360,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2680,(R Z6298 u85 85),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z417 1),Z3475,Z7466,(R u1 Z417 1)⟩,⟨(R u91 Z1393 91),Z4560,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2267 108),Z5494,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z2819,Z6610,Z2819,Z2819⟩⟩,⟨⟨Z648,Z3745,Z7746,Z648⟩,⟨(R u91 Z1580 91),Z4941,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2414,Z5703,Z2414,Z2414⟩,⟨(R u121 Z2932 121),(R Z7097 u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u8 Z794 8),Z4052,Z7846,(R u8 Z794 8)⟩,⟨(R u108 Z1849 108),Z5134,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u18 Z2559 18),Z5854,(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨(R u121 Z3143 121),Z7201,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3308,Z7372,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u88 Z1228 88),Z4384,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2137,Z5388,Z2137,Z2137⟩,⟨Z2696,Z6334,Z2696,Z2696⟩⟩,⟨⟨(R Z481 u2 2),Z3574,Z7488,(R Z481 u2 2)⟩,⟨(R u91 Z1427 91),Z4608,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2294 37),Z5570,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z2853,Z6670,Z2853,Z2853⟩⟩,⟨⟨(R u30 Z690 30),Z3787,Z7768,(R u30 Z690 30)⟩,⟨(R u88 Z1649 88),Z4964,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2443,Z5740,Z2443,Z2443⟩,⟨(R u57 Z2948 57),Z7136,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z827 u72 72),Z4116,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 Z1883 37),Z5223,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2594,Z6106,Z2594,Z2594⟩,⟨Z3196,Z7255,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3339,Z7394,(R u4 Z161 4)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4448,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2168,Z5412,Z2168,Z2168⟩,⟨Z2753,(R Z6432 u85 85),Z2753,Z2753⟩⟩,⟨⟨(R u27 Z515 27),Z3632,(R Z7606 u85 85),(R u27 Z515 27)⟩,⟨(R u30 Z1503 30),Z4668,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2346,Z5610,Z2346,Z2346⟩,⟨Z2876,Z7038,Z2876,Z2876⟩⟩,⟨⟨Z733,Z3823,Z7791,Z733⟩,⟨(R Z1734 u2 2),Z5008,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u108 Z2467 108),Z5775,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z2998,Z7160,Z2998,Z2998⟩⟩,⟨⟨(R u18 (R Z906 u2 2) 18),Z4183,(R u18 (R Z906 u2 2) 18),(R u18 (R Z906 u2 2) 18)⟩,⟨Z1958,Z5254,Z1958,Z1958⟩,⟨Z2645,Z6162,Z2645,Z2645⟩,⟨Z3245,Z7279,Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z343,Z3415,Z7448,Z343⟩,⟨(R u27 Z1365 27),Z4504,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2251 108),Z5444,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z2788,Z6555,Z2788,Z2788⟩⟩,⟨⟨(R u108 Z595 108),Z3668,(R Z7628 u85 85),(R u108 Z595 108)⟩,⟨(R u30 Z1519 30),Z4716,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2377 u102 102),Z5652,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z2896,Z7062,Z2896,Z2896⟩⟩,⟨⟨Z771,Z3862,Z7815,Z771⟩,⟨Z1815,Z5048,Z1815,Z1815⟩,⟨(R u57 Z2490 57),Z5821,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u108 Z3092 108),Z7180,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z989,Z4252,Z989,Z989⟩,⟨(R u101 Z1996 101),Z5309,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2661,Z6236,Z2661,Z2661⟩,⟨Z3269,Z7298,Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3293,Z7357,(R u65 Z21 65)⟩,⟨Z1161,Z4332,Z1161,Z1161⟩,⟨(R (R Z2063 u72 72) u102 102),Z5367,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨Z2684,Z6311,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z441 65),Z3493,Z7476,(R u65 Z441 65)⟩,⟨(R u27 Z1398 27),Z4568,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2271 108),Z5508,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2830,Z6618,Z2830,Z2830⟩⟩,⟨⟨(R Z669 u69 69),Z3750,Z7756,(R Z669 u69 69)⟩,⟨(R u91 Z1590 91),Z4946,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2424,Z5710,Z2424,Z2424⟩,⟨(R u121 Z2936 121),(R Z7102 u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z800,Z4068,Z7851,Z800⟩,⟨Z1856,Z5151,Z1856,Z1856⟩,⟨Z2570,Z5859,Z2570,Z2570⟩,⟨Z3155,(R Z7221 u85 85),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3313,Z7376,(R u65 Z125 65)⟩,⟨(R u88 Z1234 88),Z4400,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u108 Z2147 108),Z5399,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u37 Z2703 37),Z6340,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z492,Z3579,(R Z7592 u85 85),Z492⟩,⟨Z1446,Z4624,Z1446,Z1446⟩,⟨(R u101 Z2310 101),Z5587,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2857,Z6690,Z2857,Z2857⟩⟩,⟨⟨(R u70 Z702 70),Z3794,Z7773,(R u70 Z702 70)⟩,⟨(R Z1655 u94 94),Z4979,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2450,Z5744,Z2450,Z2450⟩,⟨(R u57 Z2952 57),Z7141,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4136,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u101 Z1895 101),Z5233,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2616,Z6112,Z2616,Z2616⟩,⟨(R Z3206 u94 94),Z7260,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3353,(R Z7413 u85 85),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4463,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2193 u44 44),Z5417,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2764,(R Z6446 u85 85),Z2764,Z2764⟩⟩,⟨⟨(R u91 Z544 91),Z3639,(R Z7610 u85 85),(R u91 Z544 91)⟩,⟨(R u30 Z1507 30),Z4676,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2352,Z5625,Z2352,Z2352⟩,⟨(R Z2884 u24 24),Z7045,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z753,Z3829,Z7803,Z753⟩,⟨(R Z1759 u102 102),Z5016,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2471,Z5779,Z2471,Z2471⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7164,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z936,Z4204,Z936,Z936⟩,⟨(R u37 Z1962 37),Z5262,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2649,(R Z6182 u85 85),Z2649,Z2649⟩,⟨Z3252,Z7283,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3432,Z7452,(R (R Z349 u69 69) u72 72)⟩,⟨(R u91 Z1380 91),Z4516,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2255 108),Z5454,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z2797,Z6566,Z2797,Z2797⟩⟩,⟨⟨(R u108 Z607 108),Z3691,(R Z7632 u85 85),(R u108 Z607 108)⟩,⟨(R u30 Z1526 30),Z4728,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2382,Z5665,Z2382,Z2382⟩,⟨(R u88 Z2901 88),Z7066,(R u88 Z2901 88),(R u88 Z2901 88)⟩⟩,⟨⟨Z775,Z3868,Z7834,Z775⟩,⟨Z1821,Z5072,Z1821,Z1821⟩,⟨(R u121 Z2525 121),Z5839,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u108 Z3097 108),Z7185,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u88 Z1022 88),Z4268,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u101 Z2000 101),Z5320,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2665,Z6255,Z2665,Z2665⟩,⟨Z3273,Z7303,Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3298,Z7361,(R u65 Z27 65)⟩,⟨(R u88 Z1180 88),Z4348,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u121 Z2100 121),Z5371,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2688,Z6317,Z2688,Z2688⟩⟩,⟨⟨Z459,Z3519,Z7480,Z459⟩,⟨(R u27 Z1403 27),Z4580,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2275 108),Z5529,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z2839,Z6622,Z2839,Z2839⟩⟩,⟨⟨(R u30 Z674 30),Z3756,Z7760,(R u30 Z674 30)⟩,⟨(R u91 Z1597 91),Z4950,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2431,Z5716,Z2431,Z2431⟩,⟨(R u121 Z2940 121),(R Z7106 u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z809,Z4084,Z809,Z809⟩,⟨(R u37 Z1873 37),Z5163,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2581,Z5863,Z2581,Z2581⟩,⟨(R u30 Z3173 30),(R Z7225 u85 85),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3317,Z7386,(R u65 Z130 65)⟩,⟨(R u88 Z1242 88),Z4420,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u108 Z2155 108),Z5403,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u37 Z2719 37),(R Z6414 u85 85),(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨Z498,Z3603,(R Z7596 u85 85),Z498⟩,⟨(R u30 Z1456 30),Z4644,(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨(R u101 Z2317 101),Z5595,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2861,Z6702,Z2861,Z2861⟩⟩,⟨⟨(R u70 Z712 70),Z3811,Z7783,(R u70 Z712 70)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4988,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2457 u44 44),Z5749,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨(R u121 Z2975 121),Z7146,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u18 Z887 18),Z4148,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u101 Z1901 101),Z5241,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2626,Z6132,Z2626,Z2626⟩,⟨(R Z3210 u94 94),Z7264,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),Z3384,(R Z7418 u85 85),(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102)⟩,⟨Z1307,Z4476,Z1307,Z1307⟩,⟨(R u108 Z2198 108),Z5434,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2774,Z6537,Z2774,Z2774⟩⟩,⟨⟨(R u91 Z557 91),Z3645,(R Z7620 u85 85),(R u91 Z557 91)⟩,⟨(R u30 Z1511 30),Z4688,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2359,Z5635,Z2359,Z2359⟩,⟨Z2888,Z7050,Z2888,Z2888⟩⟩,⟨⟨Z758,Z3837,Z7807,Z758⟩,⟨Z1765,Z5027,Z1765,Z1765⟩,⟨Z2475,Z5783,Z2475,Z2475⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7168,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z964 91),Z4220,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1972 37),Z5266,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2653,Z6204,Z2653,Z2653⟩,⟨Z3260,Z7287,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z360 4) 8),Z3439,Z7457,(R u8 (R u4 Z360 4) 8)⟩,⟨(R u91 Z1384 91),Z4528,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2259 108),Z5463,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R Z2804 u102 102),Z6578,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z637,Z3713,Z7737,Z637⟩,⟨(R u27 Z1559 27),Z4910,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2392,Z5688,Z2392,Z2392⟩,⟨(R u88 Z2905 88),Z7073,(R u88 Z2905 88),(R u88 Z2905 88)⟩⟩,⟨⟨Z781,Z3882,Z7838,Z781⟩,⟨(R u4 Z1828 4),Z5090,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2544,Z5846,Z2544,Z2544⟩,⟨(R u57 Z3106 57),Z7192,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z1063,Z4284,Z1063,Z1063⟩,⟨(R u8 Z2027 8),Z5326,(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨Z2672,Z6270,Z2672,Z2672⟩,⟨Z3277,(R Z7322 u85 85),Z3277,Z3277⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3282,(R Z7328 u85 85),(R u1 Z10 1)⟩,⟨Z1095,Z4304,Z1095,Z1095⟩,⟨Z2043,Z5350,Z2043,Z2043⟩,⟨Z2677,Z6286,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z408 1),Z3447,Z7463,(R u1 Z408 1)⟩,⟨(R u91 Z1390 91),Z4548,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2264 108),Z5490,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z2811,Z6605,Z2811,Z2811⟩⟩,⟨⟨Z644,Z3724,Z7743,Z644⟩,⟨(R u27 Z1570 27),Z4935,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2407,Z5696,Z2407,Z2407⟩,⟨(R u57 Z2929 57),Z7079,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u8 Z786 8),Z3887,Z7843,(R u8 Z786 8)⟩,⟨Z1845,Z5127,Z1845,Z1845⟩,⟨(R u18 Z2554 18),Z5851,(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨(R u121 Z3137 121),Z7198,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3304,Z7367,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1193,Z4372,Z1193,Z1193⟩,⟨Z2126,Z5379,Z2126,Z2126⟩,⟨Z2693,Z6328,Z2693,Z2693⟩⟩,⟨⟨Z475,Z3539,Z7485,Z475⟩,⟨(R u91 Z1424 91),Z4596,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2285 37),Z5539,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2847,Z6658,Z2847,Z2847⟩⟩,⟨⟨(R u30 Z683 30),Z3764,Z7765,(R u30 Z683 30)⟩,⟨(R Z1631 u24 24),Z4956,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2437,Z5737,Z2437,Z2437⟩,⟨(R u121 Z2945 121),Z7133,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z819,Z4104,Z819,Z819⟩,⟨(R u37 Z1880 37),Z5209,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2591 u82 82),Z5872,(R Z2591 u82 82),(R Z2591 u82 82)⟩,⟨Z3187,Z7252,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3326,Z7391,(R u8 (R u4 Z158 4) 8)⟩,⟨(R u88 (R Z1252 u72 72) 88),Z4436,(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨Z2160,Z5408,Z2160,Z2160⟩,⟨(R u101 Z2738 101),(R Z6426 u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z509,Z3617,(R Z7602 u85 85),Z509⟩,⟨(R (R Z1498 u85 85) u94 94),Z4664,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2330,Z5604,Z2330,Z2330⟩,⟨Z2870,Z6708,Z2870,Z2870⟩⟩,⟨⟨Z726,Z3818,Z7788,Z726⟩,⟨Z1726,Z5000,Z1726,Z1726⟩,⟨Z2464,Z5772,Z2464,Z2464⟩,⟨(R u121 Z2980 121),Z7151,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u18 Z898 18),Z4172,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u37 Z1910 37),Z5246,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2641,Z6146,Z2641,Z2641⟩,⟨Z3236,Z7270,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3395,Z7444,(R u8 Z309 8)⟩,⟨(R Z1356 u94 94),Z4492,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2214,Z5441,Z2214,Z2214⟩,⟨Z2779,Z6550,Z2779,Z2779⟩⟩,⟨⟨(R u4 Z576 4),Z3663,(R Z7625 u85 85),(R u4 Z576 4)⟩,⟨(R u30 Z1516 30),Z4704,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2371,Z5647,Z2371,Z2371⟩,⟨Z2893,Z7058,Z2893,Z2893⟩⟩,⟨⟨Z765,Z3859,Z7812,Z765⟩,⟨Z1812,Z5041,Z1812,Z1812⟩,⟨(R u108 Z2480 108),Z5804,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨(R Z3075 u44 44),(R Z7175 u85 85),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u91 Z980 91),Z4244,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1987 101),Z5297,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2658,Z6226,Z2658,Z2658⟩,⟨Z3266,Z7292,Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3288,Z7353,(R u1 Z17 1)⟩,⟨(R u30 (R u18 Z1113 18) 30),Z4320,(R u30 (R u18 Z1113 18) 30),(R u30 (R u18 Z1113 18) 30)⟩,⟨(R (R Z2059 u72 72) u102 102),Z5361,(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨Z2681,(R Z6300 u85 85),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z424 1),Z3488,Z7467,(R u1 Z424 1)⟩,⟨Z1394,Z4561,Z1394,Z1394⟩,⟨(R u108 Z2268 108),Z5496,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z2824,Z6614,Z2824,Z2824⟩⟩,⟨⟨(R Z665 u69 69),Z3746,Z7747,(R Z665 u69 69)⟩,⟨(R u91 Z1584 91),Z4943,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2415,Z5704,Z2415,Z2415⟩,⟨(R u121 Z2933 121),(R Z7098 u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u8 Z795 8),Z4056,Z7847,(R u8 Z795 8)⟩,⟨Z1850,Z5141,Z1850,Z1850⟩,⟨(R u18 Z2560 18),Z5855,(R u18 Z2560 18),(R u18 Z2560 18)⟩,⟨(R u121 Z3144 121),(R Z7217 u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3309,Z7373,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u88 Z1229 88),Z4388,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z2140 u44 44),Z5395,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2698,Z6337,Z2698,Z2698⟩⟩,⟨⟨(R Z484 u2 2),Z3575,(R Z7588 u85 85),(R Z484 u2 2)⟩,⟨(R u91 Z1428 91),Z4612,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2296 37),Z5571,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2854,Z6674,Z2854,Z2854⟩⟩,⟨⟨Z698,Z3789,Z7770,Z698⟩,⟨(R u88 Z1650 88),Z4965,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2444,Z5741,Z2444,Z2444⟩,⟨(R u57 Z2949 57),Z7137,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z828 u72 72),Z4120,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 Z1885 37),Z5224,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2600,Z6109,Z2600,Z2600⟩,⟨Z3198,Z7256,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u2 2) 4),Z3341,Z7395,(R u4 (R Z165 u2 2) 4)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4452,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2170,Z5413,Z2170,Z2170⟩,⟨Z2755,(R Z6438 u85 85),Z2755,Z2755⟩⟩,⟨⟨(R u27 Z518 27),Z3633,(R Z7607 u85 85),(R u27 Z518 27)⟩,⟨(R u30 Z1504 30),Z4669,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2348,Z5611,Z2348,Z2348⟩,⟨Z2880,(R Z7040 u85 85),Z2880,Z2880⟩⟩,⟨⟨Z735,Z3824,Z7793,Z735⟩,⟨(R Z1735 u2 2),Z5010,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R u108 Z2468 108),Z5776,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7161,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u18 (R Z907 u2 2) 18),Z4188,(R u18 (R Z907 u2 2) 18),(R u18 (R Z907 u2 2) 18)⟩,⟨(R u37 Z1959 37),Z5255,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2646,Z6170,Z2646,Z2646⟩,⟨Z3246,Z7280,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z346,Z3417,Z7449,Z346⟩,⟨(R u27 Z1377 27),Z4507,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2252 108),Z5447,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z2790,Z6558,Z2790,Z2790⟩⟩,⟨⟨(R u108 Z598 108),Z3670,(R Z7629 u85 85),(R u108 Z598 108)⟩,⟨(R u30 Z1521 30),Z4717,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R Z2379 u102 102),Z5656,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z2897,Z7063,Z2897,Z2897⟩⟩,⟨⟨Z772,Z3863,Z7816,Z772⟩,⟨Z1817,Z5051,Z1817,Z1817⟩,⟨(R u121 Z2516 121),Z5826,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u108 Z3094 108),Z7182,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u18 (R u4 Z992 4) 18),Z4256,(R u18 (R u4 Z992 4) 18),(R u18 (R u4 Z992 4) 18)⟩,⟨(R u101 Z1997 101),Z5312,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2662,(R Z6242 u85 85),Z2662,Z2662⟩,⟨Z3270,Z7299,Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3294,Z7358,(R u65 Z23 65)⟩,⟨Z1163,Z4340,Z1163,Z1163⟩,⟨Z2064,Z5368,Z2064,Z2064⟩,⟨Z2685,Z6312,Z2685,Z2685⟩⟩,⟨⟨(R u65 Z443 65),Z3495,Z7477,(R u65 Z443 65)⟩,⟨(R u27 Z1399 27),Z4572,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2272 108),Z5518,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z2831,Z6619,Z2831,Z2831⟩⟩,⟨⟨(R Z670 u69 69),Z3752,Z7757,(R Z670 u69 69)⟩,⟨(R u91 Z1591 91),Z4947,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2427,Z5711,Z2427,Z2427⟩,⟨(R u121 Z2937 121),(R Z7103 u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z804,Z4072,Z7852,Z804⟩,⟨(R u108 Z1858 108),Z5155,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2573,Z5860,Z2573,Z2573⟩,⟨Z3158,(R Z7222 u85 85),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3314,Z7383,(R u65 Z126 65)⟩,⟨(R u88 Z1236 88),Z4408,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2148,Z5400,Z2148,Z2148⟩,⟨(R u37 Z2710 37),Z6342,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z495,Z3598,(R Z7593 u85 85),Z495⟩,⟨Z1447,Z4628,Z1447,Z1447⟩,⟨(R u101 Z2311 101),Z5591,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2858,Z6694,Z2858,Z2858⟩⟩,⟨⟨(R u70 Z706 70),Z3795,Z7774,(R u70 Z706 70)⟩,⟨Z1659,Z4982,Z1659,Z1659⟩,⟨Z2451,Z5745,Z2451,Z2451⟩,⟨(R u57 Z2954 57),Z7142,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z842 1),Z4139,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u101 Z1896 101),Z5234,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2619,(R Z6118 u85 85),Z2619,Z2619⟩,⟨(R Z3207 u94 94),Z7261,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u70 Z290 70),Z3357,(R Z7414 u85 85),(R u70 Z290 70)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4464,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2194 u44 44),Z5431,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2766,(R Z6448 u85 85),Z2766,Z2766⟩⟩,⟨⟨(R u91 Z550 91),Z3641,(R Z7611 u85 85),(R u91 Z550 91)⟩,⟨(R u30 Z1508 30),Z4680,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2353,Z5629,Z2353,Z2353⟩,⟨(R Z2885 u24 24),Z7047,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z754,Z3830,Z7804,Z754⟩,⟨(R Z1760 u102 102),Z5019,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u108 Z2472 108),Z5780,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7165,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u27 Z941 27),Z4208,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1969 37),Z5263,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2650,Z6194,Z2650,Z2650⟩,⟨Z3257,Z7284,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3433,Z7453,(R (R Z350 u69 69) u72 72)⟩,⟨(R u91 Z1381 91),Z4520,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2256 108),Z5457,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R Z2800 u102 102),Z6570,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u108 Z610 108),Z3692,Z7733,(R u108 Z610 108)⟩,⟨Z1553,Z4732,Z1553,Z1553⟩,⟨Z2383,Z5666,Z2383,Z2383⟩,⟨Z2902,Z7067,Z2902,Z2902⟩⟩,⟨⟨Z777,Z3875,Z7835,Z777⟩,⟨(R u4 Z1822 4),Z5075,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 Z2529 121),Z5840,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u108 Z3098 108),Z7186,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨(R u88 Z1033 88),Z4272,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z2011,Z5321,Z2011,Z2011⟩,⟨Z2666,Z6258,Z2666,Z2666⟩,⟨Z3274,Z7304,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3300,Z7362,(R u65 Z32 65)⟩,⟨(R u88 Z1181 88),Z4356,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u121 Z2106 121),Z5372,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2689,Z6318,Z2689,Z2689⟩⟩,⟨⟨Z462,Z3521,Z7481,Z462⟩,⟨(R u27 Z1404 27),Z4581,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2276,Z5531,Z2276,Z2276⟩,⟨Z2840,Z6623,Z2840,Z2840⟩⟩,⟨⟨Z675,Z3757,Z7761,Z675⟩,⟨(R u91 Z1598 91),Z4951,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2432,Z5732,Z2432,Z2432⟩,⟨(R u121 Z2941 121),Z7128,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z810,Z4088,Z810,Z810⟩,⟨(R u37 Z1875 37),Z5176,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2584,Z5865,Z2584,Z2584⟩,⟨(R u30 Z3174 30),(R Z7226 u85 85),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3319,Z7387,(R Z139 u68 68)⟩,⟨(R u88 Z1245 88),Z4423,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u108 Z2156 108),Z5404,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u37 Z2720 37),(R Z6417 u85 85),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨Z501,Z3604,(R Z7597 u85 85),Z501⟩,⟨(R u30 Z1457 30),Z4648,(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨(R u101 Z2320 101),Z5596,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2862,Z6704,Z2862,Z2862⟩⟩,⟨⟨(R u70 Z715 70),Z3813,Z7784,(R u70 Z715 70)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4989,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2458 u44 44),Z5750,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨(R u121 Z2976 121),Z7147,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u18 Z888 18),Z4152,(R u18 Z888 18),(R u18 Z888 18)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z5242,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2627,Z6134,Z2627,Z2627⟩,⟨Z3211,Z7266,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),Z3386,(R Z7419 u85 85),(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102)⟩,⟨(R u30 (R u18 Z1324 18) 30),Z4480,(R u30 (R u18 Z1324 18) 30),(R u30 (R u18 Z1324 18) 30)⟩,⟨(R u108 Z2201 108),Z5436,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2775,Z6538,Z2775,Z2775⟩⟩,⟨⟨(R u91 Z558 91),Z3647,(R Z7621 u85 85),(R u91 Z558 91)⟩,⟨(R u30 Z1512 30),Z4691,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2362,Z5636,Z2362,Z2362⟩,⟨(R u88 Z2889 88),Z7051,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z759,Z3840,Z7808,Z759⟩,⟨Z1773,Z5028,Z1773,Z1773⟩,⟨Z2476,Z5784,Z2476,Z2476⟩,⟨Z3052,Z7170,Z3052,Z3052⟩⟩,⟨⟨(R u91 Z967 91),Z4228,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1973 37),Z5292,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2654,Z6210,Z2654,Z2654⟩,⟨Z3262,Z7288,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3441,Z7458,(R u8 Z362 8)⟩,⟨(R u91 Z1385 91),Z4532,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2260 108),Z5464,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R Z2805 u102 102),Z6584,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z639,Z3716,Z7738,Z639⟩,⟨(R u27 Z1560 27),Z4914,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2401,Z5689,Z2401,Z2401⟩,⟨Z2906,Z7074,Z2906,Z2906⟩⟩,⟨⟨(R u8 Z782 8),Z3883,Z7839,(R u8 Z782 8)⟩,⟨Z1830,Z5091,Z1830,Z1830⟩,⟨Z2547,Z5847,Z2547,Z2547⟩,⟨(R u57 Z3116 57),Z7193,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z1065,Z4288,Z1065,Z1065⟩,⟨(R u8 Z2029 8),Z5330,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2673,Z6272,Z2673,Z2673⟩,⟨Z3278,(R Z7323 u85 85),Z3278,Z3278⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3283,(R Z7329 u85 85),(R u1 Z12 1)⟩,⟨(R u30 (R u18 Z1100 18) 30),Z4308,(R u30 (R u18 Z1100 18) 30),(R u30 (R u18 Z1100 18) 30)⟩,⟨Z2045,Z5352,Z2045,Z2045⟩,⟨Z2678,Z6288,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z411 1),Z3449,Z7464,(R u1 Z411 1)⟩,⟨(R u91 Z1391 91),Z4552,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2265 108),Z5492,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z2813,Z6606,Z2813,Z2813⟩⟩,⟨⟨Z645,Z3742,Z7744,Z645⟩,⟨(R u27 Z1571 27),Z4938,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2411,Z5697,Z2411,Z2411⟩,⟨(R u121 Z2930 121),Z7080,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z787,Z3891,Z7844,Z787⟩,⟨(R u108 Z1846 108),Z5128,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u18 Z2557 18),Z5852,(R u18 Z2557 18),(R u18 Z2557 18)⟩,⟨(R u121 Z3138 121),Z7199,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3305,Z7368,(R u65 Z70 65)⟩,⟨Z1194,Z4376,Z1194,Z1194⟩,⟨Z2135,Z5380,Z2135,Z2135⟩,⟨Z2694,Z6330,Z2694,Z2694⟩⟩,⟨⟨Z478,Z3543,Z7486,Z478⟩,⟨(R u91 Z1425 91),Z4600,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2290 37),Z5540,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2850,Z6662,Z2850,Z2850⟩⟩,⟨⟨Z684,Z3784,Z7766,Z684⟩,⟨(R u88 Z1640 88),Z4957,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2438,Z5738,Z2438,Z2438⟩,⟨Z2946,Z7134,Z2946,Z2946⟩⟩,⟨⟨(R Z824 u72 72),Z4108,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u37 Z1881 37),Z5210,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2592 u82 82),Z5887,(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3192,Z7253,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3327,Z7392,(R u8 (R u4 Z159 4) 8)⟩,⟨(R u88 (R Z1253 u72 72) 88),Z4440,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨Z2161,Z5409,Z2161,Z2161⟩,⟨(R u101 Z2740 101),(R Z6428 u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z510,Z3619,(R Z7603 u85 85),Z510⟩,⟨(R u30 Z1501 30),Z4665,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2340,Z5606,Z2340,Z2340⟩,⟨Z2871,Z6710,Z2871,Z2871⟩⟩,⟨⟨Z727,Z3820,Z7789,Z727⟩,⟨Z1729,Z5005,Z1729,Z1729⟩,⟨Z2465,Z5773,Z2465,Z2465⟩,⟨(R u121 Z2981 121),Z7158,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u18 Z901 18),Z4176,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u37 Z1911 37),Z5251,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2642,Z6154,Z2642,Z2642⟩,⟨Z3239,Z7271,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3412,Z7445,(R u8 Z310 8)⟩,⟨(R Z1357 u82 82),Z4496,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2222,Z5442,Z2222,Z2222⟩,⟨Z2781,Z6553,Z2781,Z2781⟩⟩,⟨⟨(R Z588 u44 44),Z3665,(R Z7626 u85 85),(R Z588 u44 44)⟩,⟨(R u30 Z1517 30),Z4708,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2374,Z5648,Z2374,Z2374⟩,⟨(R u88 Z2894 88),Z7059,(R u88 Z2894 88),(R u88 Z2894 88)⟩⟩,⟨⟨Z768,Z3860,Z7813,Z768⟩,⟨Z1813,Z5043,Z1813,Z1813⟩,⟨Z2481,Z5805,Z2481,Z2481⟩,⟨(R Z3076 u44 44),Z7178,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u91 Z982 91),Z4247,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1988 101),Z5301,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2659,Z6230,Z2659,Z2659⟩,⟨Z3267,(R Z7294 u85 85),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3291,Z7354,(R (R u1 Z18 1) u2 2)⟩,⟨(R u88 (R u70 Z1137 70) 88),Z4323,(R u88 (R u70 Z1137 70) 88),(R u88 (R u70 Z1137 70) 88)⟩,⟨(R (R Z2060 u72 72) u102 102),Z5362,(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩,⟨Z2682,Z6309,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z434 65),Z3489,Z7474,(R u65 Z434 65)⟩,⟨(R u27 Z1395 27),Z4563,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2269 108),Z5504,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2827,Z6616,Z2827,Z2827⟩⟩,⟨⟨(R Z666 u69 69),Z3747,Z7754,(R Z666 u69 69)⟩,⟨(R u91 Z1585 91),Z4944,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2416,Z5706,Z2416,Z2416⟩,⟨(R u121 Z2934 121),(R Z7099 u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z796,Z4060,Z7849,Z796⟩,⟨(R u108 Z1852 108),Z5146,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u18 Z2561 18),Z5857,(R u18 Z2561 18),(R u18 Z2561 18)⟩,⟨(R u121 Z3149 121),(R Z7218 u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3311,Z7374,(R u1 Z101 1)⟩,⟨(R u88 Z1231 88),Z4392,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u108 Z2144 108),Z5397,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2699,Z6338,Z2699,Z2699⟩⟩,⟨⟨(R Z485 u2 2),Z3577,(R Z7589 u85 85),(R Z485 u2 2)⟩,⟨(R u91 Z1429 91),Z4616,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2304 101),Z5575,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2855,Z6678,Z2855,Z2855⟩⟩,⟨⟨(R u70 Z699 70),Z3792,Z7771,(R u70 Z699 70)⟩,⟨Z1651,Z4968,Z1651,Z1651⟩,⟨Z2445,Z5742,Z2445,Z2445⟩,⟨(R u57 Z2950 57),Z7139,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z829 u72 72),Z4124,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 Z1888 37),Z5230,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2606,Z6110,Z2606,Z2606⟩,⟨Z3201,Z7257,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3351,Z7396,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4456,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2188,Z5414,Z2188,Z2188⟩,⟨Z2760,(R Z6440 u85 85),Z2760,Z2760⟩⟩,⟨⟨(R u27 Z522 27),Z3635,(R Z7608 u85 85),(R u27 Z522 27)⟩,⟨(R u30 Z1505 30),Z4671,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2350,Z5615,Z2350,Z2350⟩,⟨(R Z2881 u24 24),Z7043,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z739,Z3825,Z7794,Z739⟩,⟨(R Z1736 u2 2),Z5011,(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨Z2469,Z5777,Z2469,Z2469⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7162,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u18 (R Z908 u2 2) 18),Z4192,(R u18 (R Z908 u2 2) 18),(R u18 (R Z908 u2 2) 18)⟩,⟨(R u37 Z1960 37),Z5257,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2647,Z6174,Z2647,Z2647⟩,⟨Z3247,Z7281,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3418,Z7450,(R (R Z347 u69 69) u72 72)⟩,⟨(R u91 Z1378 91),Z4508,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2253 108),Z5450,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2792,Z6560,Z2792,Z2792⟩⟩,⟨⟨Z603,Z3689,(R Z7630 u85 85),Z603⟩,⟨(R u30 Z1524 30),Z4720,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R Z2380 u102 102),Z5660,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u88 Z2898 88),Z7064,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z773,Z3864,Z7817,Z773⟩,⟨Z1818,Z5052,Z1818,Z1818⟩,⟨(R u121 Z2519 121),Z5834,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u108 Z3095 108),Z7183,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R u18 (R u4 Z1003 4) 18),Z4260,(R u18 (R u4 Z1003 4) 18),(R u18 (R u4 Z1003 4) 18)⟩,⟨(R u101 Z1998 101),Z5314,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2663,Z6253,Z2663,Z2663⟩,⟨Z3271,Z7301,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3295,Z7359,(R u65 Z25 65)⟩,⟨Z1164,Z4343,Z1164,Z1164⟩,⟨(R u57 Z2067 57),Z5369,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2686,Z6314,Z2686,Z2686⟩⟩,⟨⟨(R u65 Z450 65),Z3496,Z7478,(R u65 Z450 65)⟩,⟨(R u27 Z1400 27),Z4573,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2273 108),Z5521,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2834,Z6620,Z2834,Z2834⟩⟩,⟨⟨Z671,Z3754,Z7758,Z671⟩,⟨(R u91 Z1592 91),Z4948,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2429,Z5712,Z2429,Z2429⟩,⟨(R u121 Z2938 121),(R Z7104 u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z806,Z4076,Z806,Z806⟩,⟨(R u108 Z1861 108),Z5156,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2578,Z5861,Z2578,Z2578⟩,⟨(R u30 Z3168 30),(R Z7223 u85 85),(R u30 Z3168 30),(R u30 Z3168 30)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3315,Z7384,(R u65 Z127 65)⟩,⟨(R u88 Z1238 88),Z4412,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2152,Z5401,Z2152,Z2152⟩,⟨(R u37 Z2714 37),Z6344,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z496,Z3601,(R Z7594 u85 85),Z496⟩,⟨(R u30 Z1449 30),Z4636,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u101 Z2313 101),Z5592,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2859,Z6698,Z2859,Z2859⟩⟩,⟨⟨(R u70 Z708 70),Z3799,Z7775,(R u70 Z708 70)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z4985,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2455,Z5747,Z2455,Z2455⟩,⟨(R u121 Z2973 121),Z7143,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4140,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u101 Z1898 101),Z5235,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2621,(R Z6120 u85 85),Z2621,Z2621⟩,⟨(R Z3208 u94 94),Z7262,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),Z3359,(R Z7415 u85 85),(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4468,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2195 u44 44),Z5432,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2768,Z6534,Z2768,Z2768⟩⟩,⟨⟨(R u91 Z554 91),Z3642,(R Z7618 u85 85),(R u91 Z554 91)⟩,⟨(R u30 Z1509 30),Z4684,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2354,Z5631,Z2354,Z2354⟩,⟨Z2886,Z7048,Z2886,Z2886⟩⟩,⟨⟨Z755,Z3832,Z7805,Z755⟩,⟨(R Z1761 u102 102),Z5024,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u108 Z2473 108),Z5781,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7166,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u27 Z945 27),Z4212,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1970 37),Z5264,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2651,Z6198,Z2651,Z2651⟩,⟨Z3258,Z7285,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3434,Z7455,(R Z352 u69 69)⟩,⟨(R u91 Z1382 91),Z4524,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2257 108),Z5460,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R Z2802 u102 102),Z6571,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R Z612 u68 68),Z3694,Z7735,(R Z612 u68 68)⟩,⟨(R u27 Z1554 27),Z4906,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2388,Z5670,Z2388,Z2388⟩,⟨(R u88 Z2903 88),(R Z7069 u85 85),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z778,Z3880,Z7836,Z778⟩,⟨Z1824,Z5082,Z1824,Z1824⟩,⟨(R u121 Z2532 121),Z5841,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3100,Z7187,Z3100,Z3100⟩⟩,⟨⟨(R (R Z1039 u68 68) u82 82),Z4276,(R (R Z1039 u68 68) u82 82),(R (R Z1039 u68 68) u82 82)⟩,⟨(R u8 Z2020 8),Z5322,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2667,Z6262,Z2667,Z2667⟩,⟨Z3275,Z7305,Z3275,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3301,Z7364,(R u65 Z33 65)⟩,⟨(R u88 Z1182 88),Z4360,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2112,Z5376,Z2112,Z2112⟩,⟨Z2690,Z6319,Z2690,Z2690⟩⟩,⟨⟨Z463,Z3522,Z7482,Z463⟩,⟨(R u91 Z1421 91),Z4584,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2278 37),Z5536,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2841,Z6624,Z2841,Z2841⟩⟩,⟨⟨(R u30 Z677 30),Z3760,Z7762,(R u30 Z677 30)⟩,⟨Z1606,Z4953,Z1606,Z1606⟩,⟨Z2433,Z5734,Z2433,Z2433⟩,⟨(R u121 Z2942 121),Z7129,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z813,Z4092,Z813,Z813⟩,⟨(R u37 Z1876 37),Z5189,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2588,Z5869,Z2588,Z2588⟩,⟨(R u30 Z3177 30),Z7248,(R u30 Z3177 30),(R u30 Z3177 30)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z3321,Z7388,(R u8 (R u4 Z146 4) 8)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z4424,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u108 Z2157 108),Z5405,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u101 Z2729 101),(R Z6418 u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z504,Z3613,(R Z7599 u85 85),Z504⟩,⟨(R (R Z1494 u85 85) u94 94),Z4652,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u101 Z2322 101),Z5600,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2864,Z6705,Z2864,Z2864⟩⟩,⟨⟨(R Z720 u94 94),Z3814,Z7785,(R Z720 u94 94)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4990,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2460 u44 44),Z5751,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨(R u121 Z2977 121),Z7148,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u18 Z890 18),Z4156,(R u18 Z890 18),(R u18 Z890 18)⟩,⟨(R u37 Z1906 37),Z5243,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2630,Z6136,Z2630,Z2630⟩,⟨Z3219,Z7267,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z3388,(R Z7420 u85 85),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨Z1349,Z4484,Z1349,Z1349⟩,⟨(R u108 Z2203 108),Z5437,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z2776,Z6539,Z2776,Z2776⟩⟩,⟨⟨Z560,Z3649,(R Z7622 u85 85),Z560⟩,⟨(R u30 Z1513 30),Z4692,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2365,Z5637,Z2365,Z2365⟩,⟨Z2890,Z7052,Z2890,Z2890⟩⟩,⟨⟨Z760,Z3841,Z7809,Z760⟩,⟨Z1787,Z5038,Z1787,Z1787⟩,⟨Z2477,Z5785,Z2477,Z2477⟩,⟨Z3070,Z7171,Z3070,Z3070⟩⟩,⟨⟨(R u91 Z970 91),Z4232,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1974 37),Z5294,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2655,Z6218,Z2655,Z2655⟩,⟨Z3263,Z7289,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z371 4) 8),Z3443,Z7459,(R u8 (R u4 Z371 4) 8)⟩,⟨(R u91 Z1387 91),Z4536,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2261 108),Z5471,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z2806,Z6586,Z2806,Z2806⟩⟩,⟨⟨Z640,Z3718,Z7739,Z640⟩,⟨(R u27 Z1564 27),Z4915,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2403,Z5690,Z2403,Z2403⟩,⟨(R u57 Z2915 57),Z7076,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z783,Z3884,Z7840,Z783⟩,⟨(R u4 Z1831 4),Z5115,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u18 Z2548 18),Z5848,(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨(R u57 Z3118 57),Z7194,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z1066,Z4292,Z1066,Z1066⟩,⟨(R u8 Z2030 8),Z5340,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2674,Z6274,Z2674,Z2674⟩,⟨Z3279,(R Z7324 u85 85),Z3279,Z3279⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3284,(R Z7330 u85 85),(R u1 Z15 1)⟩,⟨(R u18 Z1102 18),Z4312,(R u18 Z1102 18),(R u18 Z1102 18)⟩,⟨Z2054,Z5357,Z2054,Z2054⟩,⟨Z2679,Z6290,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z415 1),Z3471,Z7465,(R u1 Z415 1)⟩,⟨(R u91 Z1392 91),Z4556,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2266 108),Z5493,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z2815,Z6608,Z2815,Z2815⟩⟩,⟨⟨Z647,Z3743,Z7745,Z647⟩,⟨(R u27 Z1572 27),Z4939,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2412,Z5702,Z2412,Z2412⟩,⟨(R u121 Z2931 121),Z7081,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u8 Z791 8),Z3930,Z7845,(R u8 Z791 8)⟩,⟨Z1847,Z5131,Z1847,Z1847⟩,⟨Z2558,Z5853,Z2558,Z2558⟩,⟨(R u121 Z3142 121),Z7200,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨Z88,Z3306,Z7371,Z88⟩,⟨(R Z1200 u85 85),Z4380,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2136,Z5384,Z2136,Z2136⟩,⟨Z2695,Z6332,Z2695,Z2695⟩⟩,⟨⟨(R Z480 u2 2),Z3572,Z7487,(R Z480 u2 2)⟩,⟨(R u91 Z1426 91),Z4604,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2291 37),Z5545,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2852,Z6666,Z2852,Z2852⟩⟩,⟨⟨(R u30 Z687 30),Z3786,Z7767,(R u30 Z687 30)⟩,⟨(R u88 Z1641 88),Z4960,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2439,Z5739,Z2439,Z2439⟩,⟨(R u57 Z2947 57),Z7135,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z825 u72 72),Z4112,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u37 Z1882 37),Z5221,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2593 u82 82),Z6102,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3195,Z7254,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3337,Z7393,(R u8 (R u4 Z160 4) 8)⟩,⟨Z1254,Z4444,Z1254,Z1254⟩,⟨Z2163,Z5410,Z2163,Z2163⟩,⟨(R Z2748 u85 85),(R Z6430 u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z512,Z3620,(R Z7604 u85 85),Z512⟩,⟨(R u30 Z1502 30),Z4667,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2341,Z5607,Z2341,Z2341⟩,⟨Z2873,Z7037,Z2873,Z2873⟩⟩,⟨⟨Z728,Z3822,Z7790,Z728⟩,⟨Z1733,Z5006,Z1733,Z1733⟩,⟨(R u108 Z2466 108),Z5774,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨(R u121 Z2982 121),Z7159,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u18 (R Z904 u2 2) 18),Z4180,(R u18 (R Z904 u2 2) 18),(R u18 (R Z904 u2 2) 18)⟩,⟨(R u37 Z1913 37),Z5252,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2644,Z6158,Z2644,Z2644⟩,⟨Z3240,Z7278,Z3240,Z3240⟩⟩⟩,⟨⟨⟨Z326,Z3413,Z7447,Z326⟩,⟨(R (R Z1358 u82 82) u94 94),Z4500,(R (R Z1358 u82 82) u94 94),(R (R Z1358 u82 82) u94 94)⟩,⟨(R u108 Z2250 108),Z5443,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z2786,Z6554,Z2786,Z2786⟩⟩,⟨⟨Z592,Z3666,(R Z7627 u85 85),Z592⟩,⟨(R u30 Z1518 30),Z4712,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R Z2376 u102 102),Z5649,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u88 Z2895 88),Z7060,(R u88 Z2895 88),(R u88 Z2895 88)⟩⟩,⟨⟨Z770,Z3861,Z7814,Z770⟩,⟨Z1814,Z5045,Z1814,Z1814⟩,⟨Z2485,Z5813,Z2485,Z2485⟩,⟨(R Z3077 u44 44),Z7179,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z985,Z4248,Z985,Z985⟩,⟨(R u101 Z1995 101),Z5308,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2660,Z6234,Z2660,Z2660⟩,⟨Z3268,Z7297,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3292,Z7356,(R u65 Z19 65)⟩,⟨Z1148,Z4328,Z1148,Z1148⟩,⟨(R (R Z2061 u72 72) u102 102),Z5366,(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,⟨Z2683,Z6310,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z437 65),Z3491,Z7475,(R u65 Z437 65)⟩,⟨(R u27 Z1397 27),Z4564,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2270 108),Z5505,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2829,Z6617,Z2829,Z2829⟩⟩,⟨⟨(R Z668 u69 69),Z3749,Z7755,(R Z668 u69 69)⟩,⟨(R u91 Z1586 91),Z4945,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2418,Z5707,Z2418,Z2418⟩,⟨(R u121 Z2935 121),(R Z7101 u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u8 Z797 8),Z4064,Z7850,(R u8 Z797 8)⟩,⟨(R u108 Z1855 108),Z5147,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2568,Z5858,Z2568,Z2568⟩,⟨(R u121 Z3150 121),(R Z7219 u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3312,Z7375,(R u1 Z103 1)⟩,⟨(R u88 Z1232 88),Z4396,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u108 Z2145 108),Z5398,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2700,Z6339,Z2700,Z2700⟩⟩,⟨⟨Z486,Z3578,(R Z7591 u85 85),Z486⟩,⟨(R u91 Z1430 91),Z4620,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2307 101),Z5582,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2856,Z6680,Z2856,Z2856⟩⟩,⟨⟨Z701,Z3793,Z7772,Z701⟩,⟨(R u88 Z1652 88),Z4969,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2449,Z5743,Z2449,Z2449⟩,⟨(R u57 Z2951 57),Z7140,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4132,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u101 Z1894 101),Z5231,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2613,Z6111,Z2613,Z2613⟩,⟨Z3205,Z7259,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3352,Z7397,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4460,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2191 u44 44),Z5415,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z2762,(R Z6442 u85 85),Z2762,Z2762⟩⟩,⟨⟨(R u27 Z531 27),Z3637,(R Z7609 u85 85),(R u27 Z531 27)⟩,⟨(R u30 Z1506 30),Z4672,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2351,Z5623,Z2351,Z2351⟩,⟨(R Z2882 u24 24),Z7044,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z752,Z3828,Z7795,Z752⟩,⟨(R Z1737 u2 2),Z5015,(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨Z2470,Z5778,Z2470,Z2470⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7163,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u18 (R Z909 u2 2) 18),Z4200,(R u18 (R Z909 u2 2) 18),(R u18 (R Z909 u2 2) 18)⟩,⟨(R u37 Z1961 37),Z5261,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2648,Z6176,Z2648,Z2648⟩,⟨Z3251,Z7282,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3420,Z7451,(R (R Z348 u69 69) u72 72)⟩,⟨(R u91 Z1379 91),Z4512,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2254 108),Z5452,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z2794,Z6562,Z2794,Z2794⟩⟩,⟨⟨(R u108 Z604 108),Z3690,(R Z7631 u85 85),(R u108 Z604 108)⟩,⟨(R u30 Z1525 30),Z4724,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R Z2381 u102 102),Z5661,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u88 Z2900 88),Z7065,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z774,Z3866,Z7833,Z774⟩,⟨Z1819,Z5053,Z1819,Z1819⟩,⟨(R u121 Z2523 121),Z5838,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3096,Z7184,Z3096,Z3096⟩⟩,⟨⟨(R u18 (R u4 Z1005 4) 18),Z4264,(R u18 (R u4 Z1005 4) 18),(R u18 (R u4 Z1005 4) 18)⟩,⟨(R u101 Z1999 101),Z5315,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2664,Z6254,Z2664,Z2664⟩,⟨Z3272,Z7302,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3297,Z7360,(R u65 Z26 65)⟩,⟨(R Z1173 u24 24),Z4344,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u121 Z2093 121),Z5370,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2687,Z6316,Z2687,Z2687⟩⟩,⟨⟨Z455,Z3517,Z7479,Z455⟩,⟨(R u27 Z1401 27),Z4576,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2274 108),Z5525,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2837,Z6621,Z2837,Z2837⟩⟩,⟨⟨Z672,Z3755,Z7759,Z672⟩,⟨(R u91 Z1596 91),Z4949,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2430,Z5715,Z2430,Z2430⟩,⟨(R u121 Z2939 121),(R Z7105 u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z807,Z4080,Z807,Z807⟩,⟨(R Z1867 u68 68),Z5159,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2579,Z5862,Z2579,Z2579⟩,⟨Z3172,(R Z7224 u85 85),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3316,Z7385,(R u65 Z129 65)⟩,⟨(R u88 Z1240 88),Z4416,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u108 Z2154 108),Z5402,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u37 Z2716 37),(R Z6410 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z497,Z3602,(R Z7595 u85 85),Z497⟩,⟨(R u30 Z1455 30),Z4640,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u101 Z2316 101),Z5594,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2860,Z6700,Z2860,Z2860⟩⟩,⟨⟨Z710,Z3810,Z7782,Z710⟩,⟨(R u37 (R u1 Z1672 1) 37),Z4987,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2456 u44 44),Z5748,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨(R u121 Z2974 121),Z7144,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u18 Z885 18),Z4143,(R u18 Z885 18),(R u18 Z885 18)⟩,⟨(R u101 Z1899 101),Z5236,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2623,Z6130,Z2623,Z2623⟩,⟨(R Z3209 u94 94),Z7263,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),Z3382,(R Z7417 u85 85),(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4472,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2197 108),Z5433,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2771,Z6536,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z555 91),Z3644,(R Z7619 u85 85),(R u91 Z555 91)⟩,⟨(R u30 Z1510 30),Z4687,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2355,Z5634,Z2355,Z2355⟩,⟨Z2887,Z7049,Z2887,Z2887⟩⟩,⟨⟨Z757,Z3835,Z7806,Z757⟩,⟨(R Z1763 u102 102),Z5025,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u108 Z2474 108),Z5782,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7167,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u27 Z954 27),Z4216,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1971 37),Z5265,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2652,Z6202,Z2652,Z2652⟩,⟨Z3259,Z7286,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z358 4) 8),Z3437,Z7456,(R u8 (R u4 Z358 4) 8)⟩,⟨(R u91 Z1383 91),Z4527,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2258 108),Z5462,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R Z2803 u102 102),Z6572,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z618,Z3708,Z7736,Z618⟩,⟨(R u27 Z1558 27),Z4908,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2389,Z5684,Z2389,Z2389⟩,⟨(R u88 Z2904 88),Z7072,(R u88 Z2904 88),(R u88 Z2904 88)⟩⟩,⟨⟨Z780,Z3881,Z7837,Z780⟩,⟨(R u4 Z1825 4),Z5089,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2541,Z5845,Z2541,Z2541⟩,⟨Z3105,(R Z7189 u85 85),Z3105,Z3105⟩⟩,⟨⟨Z1044,Z4280,Z1044,Z1044⟩,⟨(R u8 Z2021 8),Z5324,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2670,Z6264,Z2670,Z2670⟩,⟨Z3276,Z7306,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3302,Z7365,(R (R u65 Z34 65) u69 69)⟩,⟨(R u88 Z1183 88),Z4364,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2117,Z5377,Z2117,Z2117⟩,⟨Z2691,Z6320,Z2691,Z2691⟩⟩,⟨⟨Z466,Z3524,Z7483,Z466⟩,⟨(R u91 Z1422 91),Z4588,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2281 37),Z5537,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2843,Z6626,Z2843,Z2843⟩⟩,⟨⟨Z678,Z3762,Z7763,Z678⟩,⟨(R u30 Z1622 30),Z4954,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2434,Z5735,Z2434,Z2434⟩,⟨(R u121 Z2943 121),Z7131,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z815,Z4096,Z815,Z815⟩,⟨(R u37 Z1877 37),Z5196,(R u37 Z1877 37),(R u37 Z1877 37)⟩,⟨(R Z2589 u82 82),Z5870,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨(R u30 Z3178 30),Z7249,(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z148 4) 8),Z3323,Z7389,(R u8 (R u4 Z148 4) 8)⟩,⟨(R u88 (R Z1250 u72 72) 88),Z4428,(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨(R u108 Z2158 108),Z5406,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u101 Z2732 101),(R Z6419 u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z506,Z3614,(R Z7600 u85 85),Z506⟩,⟨(R (R Z1495 u85 85) u94 94),Z4656,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2325,Z5601,Z2325,Z2325⟩,⟨Z2865,Z6706,Z2865,Z2865⟩⟩,⟨⟨Z724,Z3816,Z7786,Z724⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4992,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u108 Z2462 108),Z5752,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R u121 Z2978 121),Z7149,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u18 Z894 18),Z4160,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u37 Z1907 37),Z5244,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2632,Z6138,Z2632,Z2632⟩,⟨Z3233,Z7268,Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z300,Z3390,(R Z7421 u85 85),Z300⟩,⟨(R (R Z1354 u82 82) u94 94),Z4487,(R (R Z1354 u82 82) u94 94),(R (R Z1354 u82 82) u94 94)⟩,⟨(R u108 Z2205 108),Z5439,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z2777,Z6540,Z2777,Z2777⟩⟩,⟨⟨Z565,Z3651,(R Z7623 u85 85),Z565⟩,⟨(R u30 Z1514 30),Z4696,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2367,Z5639,Z2367,Z2367⟩,⟨Z2891,Z7053,Z2891,Z2891⟩⟩,⟨⟨Z761,Z3854,Z7810,Z761⟩,⟨Z1788,Z5039,Z1788,Z1788⟩,⟨(R u108 Z2478 108),Z5788,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨(R Z3073 u44 44),Z7172,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u91 Z971 91),Z4236,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1985 101),Z5295,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2656,Z6222,Z2656,Z2656⟩,⟨Z3264,Z7290,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R u8 (R Z377 u6 6) 8) u24 24),Z3445,Z7460,(R (R u8 (R Z377 u6 6) 8) u24 24)⟩,⟨(R u91 Z1388 91),Z4540,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2262 108),Z5480,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z2807,Z6590,Z2807,Z2807⟩⟩,⟨⟨Z642,Z3719,Z7740,Z642⟩,⟨(R u27 Z1565 27),Z4921,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2404,Z5691,Z2404,Z2404⟩,⟨(R u57 Z2917 57),Z7077,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z784,Z3885,Z7841,Z784⟩,⟨(R u4 Z1834 4),Z5116,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u18 Z2551 18),Z5849,(R u18 Z2551 18),(R u18 Z2551 18)⟩,⟨(R u121 Z3132 121),Z7196,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z1067,Z4296,Z1067,Z1067⟩,⟨(R u8 Z2031 8),Z5341,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2675,Z6278,Z2675,Z2675⟩,⟨Z3280,(R Z7326 u85 85),Z3280,Z3280⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43725 ok43725)
