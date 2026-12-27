import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s38511 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162395) (lf 57349) (lf 57349)) (node (lf 95119098552453) (lf 9298023791147809767454) (lf 95119098552453) (lf 95119098552453)) (node (lf 96718788228421268288176160) (lf 135799081762828) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 66527500754985) (lf 720654009731645454) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5436088333) (lf 3408215) (lf 5436088333) (lf 5436088333)) (node (lf 7315234829) (lf 8265096202707324796972) (lf 7315234829) (lf 7315234829)) (node (lf 1613965) (lf 1112519965414375528) (lf 1613965) (lf 1613965)) (node (lf 139654017630382) (lf 8781650062872800903194) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10805780631) (lf 3309953) (lf 10805780631) (lf 10805780631)) (node (lf 105564995944616) (lf 1026922977138868282) (lf 105564995944616) (lf 105564995944616)) (node (lf 16711950537) (lf 122056528871456) (lf 16711950537) (lf 16711950537)) (node (lf 2040055) (lf 8191291226307494019142) (lf 2040055) (lf 2040055))) (node (node (lf 122606352326811) (lf 9150368772665060474908) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228358203) (lf 9298276031209849946212) (lf 4228358203) (lf 4228358203)) (node (lf 141302345490593) (lf 7305550241306580729868) (lf 141302345490593) (lf 141302345490593)) (lf 70927023808625))) (node (node (node (lf 1335443) (lf 3195179) (lf 1335443) (lf 1335443)) (node (lf 6912548903) (lf 8486340035802906968104) (lf 6912548903) (lf 6912548903)) (node (lf 565315) (lf 806229005626982420) (lf 565315) (lf 565315)) (node (lf 136904835915945) (lf 8560226076996030562318) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7748434236364146507923) (lf 3375457) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 129754184655012) (lf 9372062976718496792620) (lf 129754184655012) (lf 129754184655012)) (node (lf 6510223439) (lf 127552744914956) (lf 6510223439) (lf 6510223439)) (node (lf 70926084153425) (lf 8781587015776552484896) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 102815008776339) (lf 1008889886931681304) (lf 102815008776339) (lf 102815008776339)) (node (lf 134702322458773) (lf 1035933474928508992) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510305309) (lf 107763951239216) (lf 6510305309) (lf 6510305309)) (node (lf 8523849851) (lf 9445732879214366670928) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140627843104910) (lf 9297996768450533867548) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 33539064438813) (lf 16577036300) (lf 33539064438813) (lf 33539064438813)) (node (lf 59930430971941) (lf 7674539165976971395084) (lf 59930430971941) (lf 59930430971941)) (lf 116061638510497148122693696))) (node (node (node (lf 4764852231) (lf 3309885) (lf 4764852231) (lf 4764852231)) (node (lf 10920940896786848227366) (lf 9150593959243499175976) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 127008023060679) (lf 1062947929088426016) (lf 127008023060679) (lf 127008023060679)) (node (lf 1007723) (lf 7674728321559367811092) (lf 1007723) (lf 1007723))) (node (node (lf 117110136348821) (lf 3260783) (lf 117110136348821) (lf 117110136348821)) (node (lf 131404458762415) (lf 8264979113515059462196) (lf 131404458762415) (lf 131404458762415)) (node (lf 7852433429) (lf 130851414065166) (lf 7852433429) (lf 7852433429)) (node (lf 2056439) (lf 9445777891021384646692) (lf 2056439) (lf 2056439))) (node (node (lf 4093878299) (lf 6862945485923151052828) (lf 4093878299) (lf 4093878299)) (node (lf 2023609) (lf 9298185943824139583560) (lf 2023609) (lf 2023609)) (node (lf 69825498701855) (lf 108864805060676) (lf 69825498701855) (lf 69825498701855)) (lf 114852675792889672658419772)) (node (node (lf 88521357631641) (lf 9150539909450900865052) (lf 88521357631641) (lf 88521357631641)) (node (lf 95509714816837451367415836) (lf 12013928496) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 130307497435301) (lf 882782497342455820) (lf 130307497435301) (lf 130307497435301)) (lf 3162371))) (node (node (node (lf 3154370575) (lf 3227975) (lf 3154370575) (lf 3154370575)) (node (lf 7181033507) (lf 9297969755648862617644) (lf 7181033507) (lf 7181033507)) (node (lf 128107132035271) (lf 1112516664597741638) (lf 128107132035271) (lf 128107132035271)) (node (lf 1957999) (lf 7674584209669826576410) (lf 1957999) (lf 1957999))) (node (node (lf 10671546515) (lf 3424633) (lf 10671546515) (lf 10671546515)) (node (lf 7583703087) (lf 8265006138411358617658) (lf 7583703087) (lf 7583703087)) (node (lf 118211661586583) (lf 96767358402586) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564565) (lf 1153029265336860732) (lf 7852564565) (lf 7852564565))) (node (node (lf 87971467575436) (lf 7822194192156302082076) (lf 87971467575436) (lf 87971467575436)) (node (lf 8120705081) (lf 1008923971792142422) (lf 8120705081) (lf 8120705081)) (node (lf 1843297) (lf 130855843250256) (lf 1843297) (lf 1843297)) (lf 141304358887647)) (node (node (lf 811043) (lf 9150620974244193681436) (lf 811043) (lf 811043)) (node (lf 12819325087) (lf 15570108467) (lf 12819325087) (lf 12819325087)) (node (lf 131407143526567) (lf 8781587004781436207116) (lf 131407143526567) (lf 131407143526567)) (lf 3211535)))) (node (node (node (node (lf 155655) (lf 3293467) (lf 155655) (lf 155655)) (node (lf 125905424130181) (lf 9298113863140357341214) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197744817) (lf 1112503466565697548) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129454227497) (lf 8707583856803861233678) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1225023082331373582) (lf 3195229) (lf 1225023082331373582) (lf 1225023082331373582)) (node (lf 33538393350157) (lf 9371909854331165917228) (lf 33538393350157) (lf 33538393350157)) (node (lf 6376005711) (lf 1153057310265835630) (lf 6376005711) (lf 6376005711)) (node (lf 62129856946225) (lf 9445804907121590779930) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12416458905) (lf 1135001672419401772) (lf 12416458905) (lf 12416458905)) (node (lf 417827) (lf 1116994970223247418) (lf 417827) (lf 417827)) (node (lf 1117015867253227720) (lf 140748226822176) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 13872528070710259515496) (lf 9445669823322025230406) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 122606352326799) (lf 7084360458003596869660) (lf 122606352326799) (lf 122606352326799)) (node (lf 138001528610971) (lf 1144052852273938544) (lf 138001528610971) (lf 138001528610971)) (node (lf 141302345375905) (lf 8707502790911056789516) (lf 141302345375905) (lf 141302345375905)) (lf 70927023743041))) (node (node (node (lf 2483134469) (lf 3326251) (lf 2483134469) (lf 2483134469)) (node (lf 11342766215) (lf 8265006128515753967656) (lf 11342766215) (lf 11342766215)) (node (lf 11953940565910847266882) (lf 1112511164086730778) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1117020816129425608) (lf 8707908115977032499214) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 83417800140907063963435012) (lf 3391845) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1062946280693858444) (lf 9371846805035894243374) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7584096337) (lf 81373390077966) (lf 7584096337) (lf 7584096337)) (node (lf 111225898279995991999184944) (lf 8707908125872637149216) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 102265051635858) (lf 6862900449926877265948) (lf 102265051635858) (lf 102265051635858)) (node (lf 9002839869819446395028) (lf 9298276011418640646208) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389402709) (lf 127555160834096) (lf 8389402709) (lf 8389402709)) (node (lf 8523833403) (lf 8781713142954398154832) (lf 8523833403) (lf 8523833403))) (node (node (lf 2214846493) (lf 7822320292945868685340) (lf 2214846493) (lf 2214846493)) (node (lf 35738221977629) (lf 16577052686) (lf 35738221977629) (lf 35738221977629)) (node (lf 64328208785445) (lf 720652910220017676) (lf 64328208785445) (lf 64328208785445)) (lf 141304358969537))) (node (node (node (lf 13355835527) (lf 3440961) (lf 13355835527) (lf 13355835527)) (node (lf 101716705222821) (lf 1026913081534218280) (lf 101716705222821) (lf 101716705222821)) (node (lf 117661167575174) (lf 98417297031204) (lf 117661167575174) (lf 117661167575174)) (node (lf 68727060930661) (lf 8781587009179482718228) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7822230220957885309074) (lf 3375473) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 855780697969049742) (lf 9150422829054728552500) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16443416773) (lf 90169885884436) (lf 16443416773) (lf 16443416773)) (node (lf 2056371) (lf 7674737344151785357360) (lf 2056371) (lf 2056371))) (node (node (lf 2214830093) (lf 8264898035527627112476) (lf 2214830093) (lf 2214830093)) (node (lf 1564839) (lf 1117002666804641864) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424664186958) (lf 129755526299716) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 140754468946164)) (node (node (lf 123708011454623) (lf 9371909845535072895004) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592303) (lf 2023484) (lf 4362592303) (lf 4362592303)) (node (lf 9003056068993060733092) (lf 1071933684510588940) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3318163))) (node (node (node (lf 95668115988614) (lf 3195211) (lf 95668115988614) (lf 95668115988614)) (node (lf 1342130966965354530) (lf 837764096207568940) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 15638077641) (lf 1044949474772582480) (lf 15638077641) (lf 15638077641)) (node (lf 62129856897071) (lf 1044919782925107226) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14429642887) (lf 3539321) (lf 14429642887) (lf 14429642887)) (node (lf 4362477609) (lf 900822187572265018) (lf 4362477609) (lf 4362477609)) (node (lf 14430150857) (lf 114359544709146) (lf 14430150857) (lf 14430150857)) (node (lf 16712114405) (lf 1044957166320730172) (lf 16712114405) (lf 16712114405))) (node (node (lf 18144022454287) (lf 8486276978811053899804) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526453) (lf 9298185957018279116896) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329681) (lf 130856782774366) (lf 70925010329681) (lf 70925010329681)) (lf 140204578824383)) (node (node (lf 1351717) (lf 9298275991627431346204) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 15839158380) (lf 17114325151) (lf 17114325151)) (node (lf 9076843046387410583718) (lf 8781650055176219508748) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522833)))) (node (node (node (node (lf 548883) (lf 3178789) (lf 548883) (lf 548883)) (node (lf 6641602578041397330052) (lf 6862963506918730334248) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197695649) (lf 1071955127001006092) (lf 141300197695649) (lf 141300197695649)) (node (lf 66528037642313) (lf 8560081961807954444302) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5570207763) (lf 3342685) (lf 5570207763) (lf 5570207763)) (node (lf 59927477723173) (lf 8486529189186280128556) (lf 59927477723173) (lf 59927477723173)) (node (lf 7449731143) (lf 87970325725196) (lf 7449731143) (lf 7449731143)) (node (lf 70926084202545) (lf 1044923081459990560) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 32437539397651) (lf 9297861658262689251352) (lf 32437539397651) (lf 32437539397651)) (node (lf 1466531) (lf 900825486107148352) (lf 1466531) (lf 1466531)) (node (lf 1117015867253129368) (lf 108862657576996) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 13872528070710259417144) (lf 8707908146763358076998) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 105014032031887) (lf 9297969746852769595420) (lf 105014032031887) (lf 105014032031887)) (node (lf 137451504287898) (lf 135803645329459) (lf 137451504287898) (lf 137451504287898)) (node (lf 15504023779) (lf 7674512144379207122956) (lf 15504023779) (lf 15504023779)) (lf 70926889590849))) (node (node (node (lf 4630814725) (lf 3522871) (lf 4630814725) (lf 4630814725)) (node (lf 11745419399) (lf 900812291967615016) (lf 11745419399) (lf 11745419399)) (node (lf 13490495621) (lf 1112519960179884058) (lf 13490495621) (lf 13490495621)) (node (lf 1117020816129196200) (lf 8191048004439824875540) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 83418980840616371656237060) (lf 3195245) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 61026184060943) (lf 9298167915131978907694) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167571) (lf 96766553096206) (lf 5839167571) (lf 5839167571)) (node (lf 958547) (lf 8707655926492527198244) (lf 958547) (lf 958547))) (node (node (lf 18143888236557) (lf 8264852999531353325596) (lf 18143888236557) (lf 18143888236557)) (node (lf 516135) (lf 8412724213885960978504) (lf 516135) (lf 516135)) (node (lf 1567320846489043028) (lf 13153894460) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 139654890217658) (lf 9445777922907221852254) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 6509830175) (lf 8486403079600620503068) (lf 6509830175) (lf 6509830175)) (node (lf 68723839311901) (lf 16577151002) (lf 68723839311901) (lf 68723839311901)) (node (lf 130307497681061) (lf 8781370831999322030092) (lf 130307497681061) (lf 130307497681061)) (lf 141304224555201))) (node (node (node (lf 1155085) (lf 3178821) (lf 1155085) (lf 1155085)) (node (lf 828759099802173604) (lf 1116985074618597416) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1646665) (lf 127550328635443) (lf 1646665) (lf 1646665)) (node (lf 13429788193594314407980) (lf 9445804903823055896596) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1237015) (lf 3539313) (lf 1237015) (lf 1237015)) (node (lf 26941189365801) (lf 9298023803242437673012) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 108861583835156) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 8560226095687728234544) (lf 2007157) (lf 2007157))) (node (node (lf 4093878293) (lf 9150341751067296202780) (lf 4093878293) (lf 4093878293)) (node (lf 2023591) (lf 9372081006510169096264) (lf 2023591) (lf 2023591)) (node (lf 123710025162911) (lf 122059079008326) (lf 123710025162911) (lf 123710025162911)) (lf 2089087)) (node (node (lf 864779649745649816) (lf 9298167905236374257692) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8523341883) (lf 13289021510) (lf 8523341883) (lf 8523341883)) (node (lf 61029942616135) (lf 8707745985290935238668) (lf 61029942616135) (lf 61029942616135)) (lf 3383707))) (node (node (node (lf 95668115988614) (lf 3342667) (lf 95668115988614) (lf 95668115988614)) (node (lf 4094042157) (lf 864785693971841068) (lf 4094042157) (lf 4094042157)) (node (lf 745539) (lf 1071971067906097203) (lf 745539) (lf 745539)) (node (lf 110620845065368920025317422) (lf 8191246166121964421146) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 31338296188949) (lf 3416479) (lf 31338296188949) (lf 31338296188949)) (node (lf 97318524526761) (lf 8265096210403906191418) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711950551) (lf 130852219371546) (lf 16711950551) (lf 16711950551)) (node (lf 16980549813) (lf 8560181070686570725444) (lf 16980549813) (lf 16980549813))) (node (node (lf 52228882915351) (lf 9371720694350722990108) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953526441) (lf 1144037459111051360) (lf 12953526441) (lf 12953526441)) (node (lf 8657838113) (lf 140753058660456) (lf 8657838113) (lf 8657838113)) (lf 9445881521099733975230)) (node (node (lf 88255274414894044026257412) (lf 6420223629252828135454) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738221944865) (lf 15973376110) (lf 35738221944865) (lf 35738221944865)) (node (lf 62129454243941) (lf 9445804899425009385484) (lf 62129454243941) (lf 62129454243941)) (lf 3227925)))) (node (node (node (node (lf 1204357) (lf 3375401) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 774711502401011752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231119008) (lf 1044933529370951694) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136904835916005) (lf 7674737325460087685134) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403094675) (lf 3277151) (lf 10403094675) (lf 10403094675)) (node (lf 130304007577765) (lf 9150620983040286703660) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731087) (lf 107761535320076) (lf 7449731087) (lf 7449731087)) (node (lf 62129722695729) (lf 8560181050895361425440) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10404369013426366930962) (lf 864774698855563288) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 33538661720085) (lf 1008911877164236864) (lf 33538661720085) (lf 33538661720085)) (node (lf 1007707) (lf 129753378816036) (lf 1007707) (lf 1007707)) (node (lf 17249018041) (lf 9445795924111591833670) (lf 17249018041) (lf 17249018041))) (node (node (lf 122608365592719) (lf 8264979100320919928860) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311931) (lf 140754065293363) (lf 68723839311931) (lf 68723839311931)) (node (lf 57731139264581) (lf 5903651734897633214476) (lf 57731139264581) (lf 57731139264581)) (lf 70926621089857))) (node (node (node (lf 11074183301) (lf 3178813) (lf 11074183301) (lf 11074183301)) (node (lf 1384489) (lf 9298113868637915480104) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768226848834) (lf 891811143248035872) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449960547) (lf 7674584206371291693076) (lf 7449960547) (lf 7449960547))) (node (node (lf 117110136283283) (lf 3342701) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468943) (lf 1116988373153480750) (lf 7449468943) (lf 7449468943)) (node (lf 1744981) (lf 114358739402766) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 8560226089090658467876) (lf 2056437) (lf 2056437))) (node (node (lf 33537051025429) (lf 9297870667660967264284) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515699) (lf 9371954905720602493000) (lf 1515699) (lf 1515699)) (node (lf 1567320846488993820) (lf 15570108476) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 70926889492541)) (node (node (lf 4362346521) (lf 9371846795140289593372) (lf 4362346521) (lf 4362346521)) (node (lf 68723570745373) (lf 16577200160) (lf 68723570745373) (lf 68723570745373)) (node (lf 134705812644037) (lf 8707601870102859120652) (lf 134705812644037) (lf 134705812644037)) (lf 9482770506747171569856))) (node (node (node (lf 94568470126724) (lf 3293509) (lf 94568470126724) (lf 94568470126724)) (node (lf 1044936280432255140) (lf 7084360466799689891884) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 57729796874309) (lf 936856486645727300) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127590573) (lf 7674566195271317061658) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5838725143) (lf 3506547) (lf 5838725143) (lf 5838725143)) (node (lf 3288719401) (lf 9150593965840568942644) (lf 3288719401) (lf 3288719401)) (node (lf 14430134471) (lf 129752305074196) (lf 14430134471) (lf 14430134471)) (node (lf 8121131061) (lf 8707908134668730171440) (lf 8121131061) (lf 8121131061))) (node (node (lf 86322065875085) (lf 6641602571436743295004) (lf 86322065875085) (lf 86322065875085)) (node (lf 3825639465) (lf 9298185950421209350228) (lf 3825639465) (lf 3825639465)) (node (lf 123160269340830) (lf 140750776959046) (lf 123160269340830) (lf 123160269340830)) (lf 115457138711701987074490430)) (node (node (lf 1008911880453062808) (lf 9150611967044938924060) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12953575599) (lf 13959618640) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777095) (lf 8707754992490189996044) (lf 131407277777095) (lf 131407277777095)) (lf 3260685))) (node (node (node (lf 3288604687) (lf 3260753) (lf 3288604687) (lf 3288604687)) (node (lf 3020201997) (lf 8486403088396713525292) (lf 3020201997) (lf 3020201997)) (node (lf 1712325) (lf 1112516666208354398) (lf 1712325) (lf 1712325)) (node (lf 17047609574) (lf 8707800036183045177370) (lf 17047609574) (lf 17047609574))) (node (node (lf 1261038684137005078) (lf 3441023) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 864788446912544936) (lf 9150593969139103825978) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16711868569) (lf 10737909792) (lf 16711868569) (lf 16711868569)) (node (lf 991351) (lf 9445669822222513602628) (lf 991351) (lf 991351))) (node (node (lf 86441664369572614550765582) (lf 7895990175650529263644) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16711622825) (lf 9150621013826612281444) (lf 16711622825) (lf 16711622825)) (node (lf 17248821471) (lf 5460875833932270125068) (lf 17248821471) (lf 17248821471)) (lf 70927023841401)) (node (node (lf 125905424130211) (lf 9371720695450234617886) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862469153) (lf 806229005090111500) (lf 70922862469153) (lf 70922862469153)) (node (lf 66528037642343) (lf 5903651735997144842254) (lf 66528037642343) (lf 66528037642343)) (lf 3408153))))) (node (node (node (node (node (lf 155653) (lf 3195163) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 900806794409476126) (lf 125905692598437) (lf 125905692598437)) (node (lf 96718788228421268019740704) (lf 882803942651101196) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 57731273269289) (lf 7674566188674247294990) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 5436219405) (lf 3424599) (lf 5436219405) (lf 5436219405)) (node (lf 33538393350181) (lf 954857686519414828) (lf 33538393350181) (lf 33538393350181)) (node (lf 1941645) (lf 1153049059969204328) (lf 1941645) (lf 1941645)) (node (lf 62129856946281) (lf 8707908122574102265882) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101715631349909) (lf 810733699330375708) (lf 101715631349909) (lf 101715631349909)) (node (lf 1466419) (lf 9150611983537613340730) (lf 1466419) (lf 1466419)) (node (lf 15101141145) (lf 127554087092256) (lf 15101141145) (lf 15101141145)) (node (lf 2089207) (lf 8560226107782356140102) (lf 2089207) (lf 2089207))) (node (node (lf 88521357582479) (lf 9297942725255005323292) (lf 88521357582479) (lf 88521357582479)) (node (lf 4094124059) (lf 1117019159479058534) (lf 4094124059) (lf 4094124059)) (node (lf 17248821457) (lf 7674485122781442850828) (lf 17248821457) (lf 17248821457)) (lf 70927023808609))) (node (node (node (lf 89070240841860) (lf 3244331) (lf 89070240841860) (lf 89070240841860)) (node (lf 6912598055) (lf 837761897184313384) (lf 6912598055) (lf 6912598055)) (node (lf 581699) (lf 936847139119169562) (lf 581699) (lf 581699)) (node (lf 136904835899593) (lf 8781587005880947834894) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1220629) (lf 3440993) (lf 1220629) (lf 1220629)) (node (lf 1062946280693858444) (lf 8265042160611307880494) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7583965263) (lf 129751768203276) (lf 7583965263) (lf 7583965263)) (node (lf 70926084153393) (lf 9445669802431304302624) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 837756402579759250) (lf 1143997876692451352) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 828761849185206420) (lf 1116998268758130752) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8389353557) (lf 108863462883376) (lf 8389353557) (lf 8389353557)) (node (lf 8389615723) (lf 8707908152260916215888) (lf 8389615723) (lf 8389615723))) (node (node (lf 8191210140627843072142) (lf 9371783744745506291740) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570860077) (lf 9529876494) (lf 68723570860077) (lf 68723570860077)) (node (lf 57731139018789) (lf 8191048000041778364428) (lf 57731139018789) (lf 57731139018789)) (lf 141304359002361))) (node (node (node (lf 4764917767) (lf 3326269) (lf 4764917767) (lf 4764917767)) (node (lf 97318121824421) (lf 9298167911833444024360) (lf 97318121824421) (lf 97318121824421)) (node (lf 127007083520135) (lf 1071944679626792992) (lf 127007083520135) (lf 127007083520135)) (node (lf 1941613) (lf 8191291198819703324692) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283269) (lf 3285391) (lf 117110136283269) (lf 117110136283269)) (node (lf 131403519221903) (lf 8412553066105004310580) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327135043605) (lf 140747018862606) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023603) (lf 1062946276330930224) (lf 2023603) (lf 2023603))) (node (node (lf 18143888187405) (lf 7084306414808068325404) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564851) (lf 9371972920119112007752) (lf 1564851) (lf 1564851)) (node (lf 69825364451415) (lf 114362363281476) (lf 69825364451415) (lf 69825364451415)) (lf 141304224768237)) (node (node (lf 106113677910173) (lf 9298113862040845713436) (lf 106113677910173) (lf 106113677910173)) (node (lf 95509714830349899516968988) (lf 16577331248) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 134705543946405) (lf 891789696731414540) (lf 134705543946405) (lf 134705543946405)) (lf 3195139))) (node (node (node (lf 5301985295) (lf 3260743) (lf 5301985295) (lf 5301985295)) (node (lf 1342104577880981538) (lf 7084387488397454164012) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 15638012103) (lf 1071965574978715718) (lf 15638012103) (lf 15638012103)) (node (lf 62129856929895) (lf 7231916395095520575514) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14429642899) (lf 3449251) (lf 14429642899) (lf 14429642899)) (node (lf 3288703017) (lf 864793390553235514) (lf 3288703017) (lf 3288703017)) (node (lf 122609976533143) (lf 10335256602) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564533) (lf 999907975236206652) (lf 7852564533) (lf 7852564533))) (node (node (lf 86321998758028) (lf 7895981168451274506268) (lf 86321998758028) (lf 86321998758028)) (node (lf 3825541145) (lf 1144031961552912470) (lf 3825541145) (lf 3825541145)) (node (lf 6510338129) (lf 140751448047696) (lf 6510338129) (lf 6510338129)) (lf 141304358887615)) (node (node (lf 11208532131) (lf 1116978477548830748) (lf 11208532131) (lf 11208532131)) (node (lf 17114325179) (lf 15570722920) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 9445669791436188024844) (lf 131407143297191) (lf 131407143297191)) (lf 3244303)))) (node (node (node (node (lf 286727) (lf 3326235) (lf 286727) (lf 286727)) (node (lf 99517413499013) (lf 1008893185466564638) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744801) (lf 1112511163147206668) (lf 141300197744801) (lf 141300197744801)) (node (lf 66527500738633) (lf 7674584203072756809742) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1204243) (lf 3244381) (lf 1204243) (lf 1204243)) (node (lf 59927477755949) (lf 1008900882047959084) (lf 59927477755949) (lf 59927477755949)) (node (lf 7449747535) (lf 78074720927756) (lf 7449747535) (lf 7449747535)) (node (lf 70926084202601) (lf 7674584212968361459744) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 828750302635278484) (lf 139646433361987) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 417811) (lf 1135009369001164858) (lf 417811) (lf 417811)) (node (lf 1008923978503880856) (lf 96768029491236) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 113643749955258445950943288) (lf 8560289158177139441734) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 122608365609119) (lf 7379508363183486566428) (lf 122608365609119) (lf 122608365609119)) (node (lf 104466155454618) (lf 9372081032898448162936) (lf 104466155454618) (lf 104466155454618)) (node (lf 1153045214564843680) (lf 8781289767206029213708) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 70927023611969))) (node (node (node (lf 4630618117) (lf 3391797) (lf 4630618117) (lf 4630618117)) (node (lf 15503532199) (lf 8265042157312772997160) (lf 15503532199) (lf 15503532199)) (node (lf 11953868501719538221060) (lf 1112516661644951578) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1117020816129425576) (lf 8781695092272004923406) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 83418980732527781374738436) (lf 3424613) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 8486511175887282241582) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078771784) (lf 84671925010446) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 111225898279995991730552880) (lf 8781695102167609573408) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 102265185853586) (lf 7379409283991684235292) (lf 102265185853586) (lf 102265185853586)) (node (lf 1098977826827436180) (lf 9372062987713613070400) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510256157) (lf 129754184122416) (lf 6510256157) (lf 6510256157)) (node (lf 17114833147) (lf 9445795929609149972560) (lf 17114833147) (lf 17114833147))) (node (node (lf 2214846489) (lf 7896107269240841109532) (lf 2214846489) (lf 2214846489)) (node (lf 68723839311925) (lf 12013699092) (lf 68723839311925) (lf 68723839311925)) (node (lf 107598678076773038304280612) (lf 7674566187574735667212) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141304358772929))) (node (node (node (lf 13355901063) (lf 3506497) (lf 13355901063) (lf 13355901063)) (node (lf 128104984289445) (lf 9150611973642008690728) (lf 128104984289445) (lf 128104984289445)) (node (lf 126457260597382) (lf 1071955128611618852) (lf 126457260597382) (lf 126457260597382)) (node (lf 68726792429613) (lf 9445669795834234535956) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7822230218758660702340) (lf 3441009) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1071961176731410598) (lf 9297996781644673400884) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295802005) (lf 96766955749396) (lf 14295802005) (lf 14295802005)) (node (lf 1859763) (lf 8191246178216592326704) (lf 1859763) (lf 1859763))) (node (node (lf 4093911069) (lf 8412471988117571960860) (lf 4093911069) (lf 4093911069)) (node (lf 1564823) (lf 1135017065582559304) (lf 1564823) (lf 1564823)) (node (lf 105784551419033653416149022) (lf 130855037943876) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 140754468946156)) (node (node (lf 106113677893785) (lf 8412724189696705167388) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592287) (lf 13154803780) (lf 4362592287) (lf 4362592287)) (node (lf 9003074083391570215076) (lf 1152998479011217420) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326211))) (node (node (node (lf 10604372102) (lf 3244363) (lf 10604372102) (lf 10604372102)) (node (lf 1342130966965370914) (lf 9297996777246626889772) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1044949476249747652) (lf 1112516665268830288) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 69826572574767) (lf 1062934181703024666) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7895918115861830975622) (lf 3187075) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62126769446953) (lf 9150485882748046737466) (lf 62126769446953) (lf 62126769446953)) (node (lf 16711868629) (lf 122056126218266) (lf 16711868629) (lf 16711868629)) (node (lf 16712114357) (lf 1062977062656868412) (lf 16712114357) (lf 16712114357))) (node (node (lf 52229017165851) (lf 774704905331245084) (lf 52229017165851) (lf 52229017165851)) (node (lf 12416622761) (lf 1035951067114553440) (lf 12416622761) (lf 12416622761)) (node (lf 53332689952801) (lf 140752387571806) (lf 53332689952801) (lf 53332689952801)) (lf 140203773386943)) (node (node (lf 55528894341157) (lf 9372062967922403770396) (lf 55528894341157) (lf 55528894341157)) (node (lf 9371810785588751483038) (lf 15838666860) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9076870068535266164902) (lf 9445732841830971326476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490067)))) (node (node (node (node (lf 548899) (lf 3227941) (lf 548899) (lf 548899)) (node (lf 8412526040113757855906) (lf 7379472340983537303592) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197630113) (lf 1153019920293822476) (lf 141300197630113) (lf 141300197630113)) (node (lf 66528037642281) (lf 882783596854083598) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1812127763) (lf 3162463) (lf 1812127763) (lf 1812127763)) (node (lf 59926403915789) (lf 1026915280557473836) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302181903) (lf 90169349013516) (lf 5302181903) (lf 5302181903)) (node (lf 62129856716849) (lf 1071944679626866720) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10404224882845128286226) (lf 9297870665461944008728) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1466515) (lf 9150485886046581620800) (lf 1466515) (lf 1466515)) (node (lf 1117015867118911640) (lf 114360215797796) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16712114409) (lf 8781695123058330501190) (lf 16712114409) (lf 16712114409))) (node (node (lf 122606218076303) (lf 7084387479601361141788) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738222026805) (lf 135804584968243) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504007331) (lf 8191020978444014092300) (lf 15504007331) (lf 15504007331)) (lf 70926889525345))) (node (node (node (lf 10000375941) (lf 3359035) (lf 10000375941) (lf 10000375941)) (node (lf 15503581351) (lf 9150485872852442087464) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276696404100) (lf 792721498770374688) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1117020815994978472) (lf 720657308266528788) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 99516071190675) (lf 3244397) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 9371954891426951331886) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 9529950222) (lf 6107603027) (lf 6107603027)) (node (lf 1007699) (lf 1062939679261163556) (lf 1007699) (lf 1007699))) (node (node (lf 33537319477275) (lf 8412426952121298173980) (lf 33537319477275) (lf 33537319477275)) (node (lf 516119) (lf 1008916275210747976) (lf 516119) (lf 516119)) (node (lf 1567305452923551772) (lf 13288128572) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 2072701) (lf 8781713156148537688168) (lf 2072701) (lf 2072701))) (node (node (lf 53330676293663) (lf 900805694897848348) (lf 53330676293663) (lf 53330676293663)) (node (lf 33538661785629) (lf 10737836064) (lf 33538661785629) (lf 33538661785629)) (node (lf 125909316706469) (lf 6493992581253686394892) (lf 125909316706469) (lf 125909316706469)) (lf 141303956119745))) (node (node (node (lf 3020136461) (lf 3195205) (lf 3020136461) (lf 3020136461)) (node (lf 1044931881915957412) (lf 1134999473396514856) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 44535120453701) (lf 135805256138812) (lf 44535120453701) (lf 44535120453701)) (node (lf 13429788191944845590572) (lf 6493974574551758274586) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 2080579607) (lf 3359091) (lf 2080579607) (lf 2080579607)) (node (lf 35737416622125) (lf 9298059832039456702516) (lf 35737416622125) (lf 35737416622125)) (node (lf 12618104422856248672278) (lf 114359142055956) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389599349) (lf 8707800048277673082928) (lf 8389599349) (lf 8389599349))) (node (node (lf 4093878285) (lf 9297915703657241051164) (lf 4093878285) (lf 4093878285)) (node (lf 9076653869361316282518) (lf 8412724220483030745172) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862815) (lf 127556637229126) (lf 140202833862815) (lf 140202833862815)) (lf 70927023726687)) (node (node (lf 1008894837821505688) (lf 9371954881531346681884) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8523341871) (lf 16577511494) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563847118798886) (lf 9445615748240659480588) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178765))) (node (node (node (lf 2214715405) (lf 3178833) (lf 2214715405) (lf 2214715405)) (node (lf 3288702989) (lf 9298023798844391161900) (lf 3288702989) (lf 3288702989)) (node (lf 876611) (lf 1071971072536854608) (lf 876611) (lf 876611)) (node (lf 110621361578709332567638062) (lf 8560181047596826542106) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1261025489527685140) (lf 3539325) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 106114751783085) (lf 9298113878533520130106) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101255833) (lf 140747824168986) (lf 15101255833) (lf 15101255833)) (node (lf 16443547861) (lf 8191291225207982391364) (lf 16443547861) (lf 16443547861))) (node (node (lf 52228882915343) (lf 6862972507520915324956) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526425) (lf 9298276029010826690656) (lf 12953526425) (lf 12953526425)) (node (lf 70925010214945) (lf 130857722298476) (lf 70925010214945) (lf 70925010214945)) (lf 9445881518900173848766)) (node (node (lf 88255274414894044227608580) (lf 756691606333358110) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 70922862567473) (lf 16577839214) (lf 70922862567473) (lf 70922862567473)) (node (lf 66527500755045) (lf 5682263785514463297550) (lf 66527500755045) (lf 66527500755045)) (lf 3277077)))) (node (node (node (node (lf 1335429) (lf 3424553) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 9150359772062875484200) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1153027620231053472) (lf 1062947927880466446) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 128108608659657) (lf 8560181040999756775438) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14161191059) (lf 3293535) (lf 14161191059) (lf 14161191059)) (node (lf 130304007577741) (lf 1116987273641852972) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 108861046964236) (lf 1712209) (lf 1712209)) (node (lf 70926084186193) (lf 8191291205416773091360) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 87421711769747) (lf 9298023787849274884120) (lf 87421711769747) (lf 87421711769747)) (node (lf 93091568025198314593337380) (lf 9150593972437638709312) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 745499) (lf 130852890460196) (lf 745499) (lf 745499)) (node (lf 16712016057) (lf 8560289163674697580624) (lf 16712016057) (lf 16712016057))) (node (node (lf 7010483411371519295630) (lf 8412553052910864777244) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33539064504365) (lf 9395658764) (lf 33539064504365) (lf 33539064504365)) (node (lf 59930162520133) (lf 6493947545257412608012) (lf 59930162520133) (lf 59930162520133)) (lf 70926620958785))) (node (node (node (lf 13221666949) (lf 3195197) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128485) (lf 963862686750916648) (lf 57727649128485) (lf 57727649128485)) (node (lf 98530627489893313900199942) (lf 936836688792412192) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8255299691) (lf 7674638249566820237332) (lf 8255299691) (lf 8255299691))) (node (node (lf 99516339658901) (lf 3162479) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524477583) (lf 1135002771931398190) (lf 97318524477583) (lf 97318524477583)) (node (lf 5704933445) (lf 122055320911886) (lf 5704933445) (lf 5704933445)) (node (lf 2007267) (lf 8707800041680603316260) (lf 2007267) (lf 2007267))) (node (node (lf 1946378261) (lf 9371657643955939688476) (lf 1946378261) (lf 1946378261)) (node (lf 1564857) (lf 8486529204579442917448) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 15838576700) (lf 1826911) (lf 1826911)) (lf 8658067517)) (node (node (lf 6509830169) (lf 8265096193911231774748) (lf 6509830169) (lf 6509830169)) (node (lf 95507501207548606221221916) (lf 12013830180) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 134705812644005) (lf 7305703363693911605260) (lf 134705812644005) (lf 134705812644005)) (lf 1157564759124213952))) (node (node (node (lf 1171471) (lf 3342661) (lf 1171471) (lf 1171471)) (node (lf 3959808045) (lf 7379508371979579588652) (lf 3959808045) (lf 3959808045)) (node (lf 13490512069) (lf 936856482619195460) (lf 13490512069) (lf 13490512069)) (node (lf 15906676909) (lf 8191075029336124031002) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268893331) (lf 3539315) (lf 10268893331) (lf 10268893331)) (node (lf 62125695688745) (lf 9298167918430513791028) (lf 62125695688745) (lf 62125695688745)) (node (lf 14967038151) (lf 130851816718356) (lf 14967038151) (lf 14967038151)) (node (lf 8389566565) (lf 8781695110963702595632) (lf 8389566565) (lf 8389566565))) (node (node (lf 88521223348365) (lf 6862963500321660567580) (lf 88521223348365) (lf 88521223348365)) (node (lf 3825639449) (lf 1135023662652325972) (lf 3825639449) (lf 3825639449)) (node (lf 139653010940062) (lf 122059750096976) (lf 139653010940062) (lf 139653010940062)) (lf 141304358985967)) (node (node (lf 1335331) (lf 9298185919634883772444) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 16577593424) (lf 12953575583) (lf 12953575583)) (node (lf 131407277777063) (lf 9445624755439914237964) (lf 131407277777063) (lf 131407277777063)) (lf 3293453))) (node (node (node (lf 5436088335) (lf 3293521) (lf 5436088335) (lf 5436088335)) (node (lf 7315234853) (lf 900814490990870572) (lf 7315234853) (lf 7315234853)) (node (lf 1941713) (lf 1062977067421630568) (lf 1941713) (lf 1941713)) (node (lf 16040902830) (lf 8781587012478017601562) (lf 16040902830) (lf 16040902830))) (node (node (lf 1261038684137005076) (lf 3473791) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 97318457409704) (lf 9298167921729048674362) (lf 97318457409704) (lf 97318457409704)) (node (lf 15101239497) (lf 107762877497376) (lf 15101239497) (lf 15101239497)) (node (lf 1040503) (lf 9445732872617296904260) (lf 1040503) (lf 1040503))) (node (node (lf 88521357615255) (lf 8264925057125391384604) (lf 88521357615255) (lf 88521357615255)) (node (lf 16711622809) (lf 1117018059967430756) (lf 16711622809) (lf 16711622809)) (node (lf 15101321377) (lf 5682236762817187397644) (lf 15101321377) (lf 15101321377)) (lf 70927023841393)) (node (node (lf 99517413499043) (lf 8486285987109820284958) (lf 99517413499043) (lf 99517413499043)) (node (lf 96716463925156082222497824) (lf 1112473779751305228) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 62129454243913) (lf 693632411967373326) (lf 62129454243913) (lf 62129454243913)) (lf 3473689))))) (node (node (node (node (node (lf 286725) (lf 3244315) (lf 286725) (lf 286725)) (node (lf 99517145063557) (lf 9371846796239801221150) (lf 99517145063557) (lf 99517145063557)) (node (lf 96718788228420168508112928) (lf 891811141905858572) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 66528037642341) (lf 8191075022739054264334) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5436219425) (lf 3539287) (lf 5436219425) (lf 5436219425)) (node (lf 26941055082509) (lf 9298113870836938735660) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756332327052) (lf 1153057309863182440) (lf 129756332327052) (lf 129756332327052)) (node (lf 70926084202605) (lf 8781695098869074690074) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10805780629) (lf 1134992876326379548) (lf 10805780629) (lf 10805780629)) (node (lf 434227) (lf 1035930176393625658) (lf 434227) (lf 434227)) (node (lf 16711950489) (lf 129753110380576) (lf 16711950489) (lf 16711950489)) (node (lf 2023655) (lf 8707800060372300988486) (lf 2023655) (lf 2023655))) (node (node (lf 122606352326807) (lf 9371729701549977747484) (lf 122606352326807) (lf 122606352326807)) (node (lf 8254890043) (lf 1135043453861691504) (lf 8254890043) (lf 8254890043)) (node (lf 15101206689) (lf 8190993956846249820172) (lf 15101206689) (lf 15101206689)) (lf 70927023808577))) (node (node (node (lf 1089541) (lf 3260715) (lf 1089541) (lf 1089541)) (node (lf 11342766243) (lf 9150422822457658785832) (lf 11342766243) (lf 11342766243)) (node (lf 1613893) (lf 1112503467505221658) (lf 1613893) (lf 1613893)) (node (lf 136904835899561) (lf 9445669792535699652622) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46731190542357) (lf 3490145) (lf 46731190542357) (lf 46731190542357)) (node (lf 129754184654988) (lf 900815590502498350) (lf 129754184654988) (lf 129754184654988)) (node (lf 6510223433) (lf 130851279847436) (lf 6510223433) (lf 6510223433)) (node (lf 62129454063665) (lf 8560289137286418513952) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 86871888846994) (lf 6346391615862070296604) (lf 86871888846994) (lf 86871888846994)) (node (lf 1098979476296319140) (lf 1135012667536048192) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6107602973) (lf 114361021104176) (lf 6107602973) (lf 6107602973)) (node (lf 8389615675) (lf 8781695128555888640080) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140077751713934) (lf 864776897878818844) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570860061) (lf 12013649934) (lf 68723570860061) (lf 68723570860061)) (node (lf 64328745918533) (lf 8559982881516640485388) (lf 64328745918533) (lf 64328745918533)) (lf 141304359002337))) (node (node (node (lf 10134610055) (lf 3350935) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402149) (lf 9371954888128416448552) (lf 128104447402149) (lf 128104447402149)) (node (lf 127008023044231) (lf 1071955128343183392) (lf 127008023044231) (lf 127008023044231)) (node (lf 68726792478821) (lf 8560226080294565445652) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 6641530511650192507012) (lf 3309935) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 131403384938639) (lf 8486340042399976734772) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916741) (lf 84672327663636) (lf 14295916741) (lf 14295916741)) (node (lf 2056419) (lf 7305793455477668479024) (lf 2056419) (lf 2056419))) (node (node (lf 2214830101) (lf 7379454319987958022172) (lf 2214830101) (lf 2214830101)) (node (lf 1466535) (lf 1035937872975020104) (lf 1466535) (lf 1466535)) (node (lf 52232909938719) (lf 122058944790596) (lf 52232909938719) (lf 52232909938719)) (lf 141304224719085)) (node (node (lf 123705863954589) (lf 9371900838335818137628) (lf 123705863954589) (lf 123705863954589)) (node (lf 1564735) (lf 491571) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229124) (lf 1044912086343712780) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227907))) (node (node (node (lf 9961593105864873598982) (lf 3293511) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1342130966160048162) (lf 7379535393577343860780) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14027399365) (lf 999913478498795600) (lf 14027399365) (lf 14027399365)) (node (lf 69826572574827) (lf 7674638252865355120666) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10671546503) (lf 3473785) (lf 10671546503) (lf 10671546503)) (node (lf 4362477613) (lf 9298023806540972556346) (lf 4362477613) (lf 4362477613)) (node (lf 9076798001593970114710) (lf 107762474844186) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852433461) (lf 1044943972181000252) (lf 7852433461) (lf 7852433461))) (node (node (lf 87971467526284) (lf 8264916049926136627228) (lf 87971467526284) (lf 87971467526284)) (node (lf 8120639529) (lf 8486529217773582450784) (lf 8120639529) (lf 8120639529)) (node (lf 8657838175) (lf 127558247841886) (lf 8657838175) (lf 8657838175)) (lf 141304358756543)) (node (node (lf 15235063971) (lf 1134992876326748188) (lf 15235063971) (lf 15235063971)) (node (lf 12819226783) (lf 16577790056) (lf 12819226783) (lf 12819226783)) (node (lf 9076870068535266394310) (lf 8560289126291302236172) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3326223)))) (node (node (node (node (lf 548871) (lf 3359007) (lf 548871) (lf 548871)) (node (lf 125906229502117) (lf 9298167906335885885470) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115288670369) (lf 1112516660705427468) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500738601) (lf 7305703364793423233038) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1543675923) (lf 3277149) (lf 1543675923) (lf 1543675923)) (node (lf 59926672416781) (lf 9150593961442522431532) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465167) (lf 81373255860236) (lf 5436465167) (lf 5436465167)) (node (lf 62129856913489) (lf 7674638256163890004000) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269787) (lf 6346382606463792283672) (lf 1269787) (lf 1269787)) (node (lf 1482931) (lf 1144016568390123578) (lf 1482931) (lf 1482931)) (node (lf 1117015867253227672) (lf 11006345252) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 13872528070710259515448) (lf 8707863110767084290118) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 87421577519247) (lf 810733702350274588) (lf 87421577519247) (lf 87421577519247)) (node (lf 137451705688242) (lf 2023475) (lf 137451705688242) (lf 137451705688242)) (node (lf 6913040483) (lf 5682263784414951669772) (lf 6913040483) (lf 6913040483)) (lf 70926889590897))) (node (node (node (lf 2483200005) (lf 3359031) (lf 2483200005) (lf 2483200005)) (node (lf 11745419427) (lf 8412616109902717845544) (lf 11745419427) (lf 11745419427)) (node (lf 11953940559313576148996) (lf 1071941381091909658) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1049465172316979368) (lf 6493947549655459119124) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 83418980840616371656237074) (lf 3408231) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 3288719375) (lf 1008901981559586862) (lf 3288719375) (lf 3288719375)) (node (lf 15101206729) (lf 87970459942926) (lf 15101206729) (lf 15101206729)) (node (lf 111225898279994892218925104) (lf 7231916400593078714404) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1286173) (lf 7822131141761518780444) (lf 1286173) (lf 1286173)) (node (lf 516153) (lf 9372081002112122585152) (lf 516153) (lf 516153)) (node (lf 8389402653) (lf 130853695766576) (lf 8389402653) (lf 8389402653)) (node (lf 16980598971) (lf 9445804936808404729936) (lf 16980598971) (lf 16980598971))) (node (node (lf 53328528793625) (lf 8265042150715703230492) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738221912093) (lf 10335182874) (lf 35738221912093) (lf 35738221912093)) (node (lf 128108474425541) (lf 8191075021639542636556) (lf 128108474425541) (lf 128108474425541)) (lf 141304224751841))) (node (node (node (lf 13356032135) (lf 3522881) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160357) (lf 1035920280788975656) (lf 128105521160357) (lf 128105521160357)) (node (lf 1035945575462789254) (lf 936845484885434416) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13429788193594314408036) (lf 8781695095570539806740) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7822230220957683957892) (lf 3457393) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1071961176664227982) (lf 9371783757939645825076) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416725) (lf 9932603412) (lf 16443416725) (lf 16443416725)) (node (lf 1728691) (lf 8560181059691454447664) (lf 1728691) (lf 1728691))) (node (node (lf 33537050976269) (lf 8486258964412544385052) (lf 33537050976269) (lf 33537050976269)) (node (lf 2023615) (lf 1144024264971518024) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424664121374) (lf 140750642741316) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 139105000128748)) (node (node (lf 123708011454621) (lf 1008892085954936860) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228341807) (lf 16577495108) (lf 4228341807) (lf 4228341807)) (node (lf 9003074085041038983332) (lf 7674728317161321299980) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3514795))) (node (node (node (lf 11678113926) (lf 3260747) (lf 11678113926) (lf 11678113926)) (node (lf 1417261) (lf 7379562415175108132908) (lf 1417261) (lf 1417261)) (node (lf 745551) (lf 1062963873282097232) (lf 745551) (lf 745551)) (node (lf 69826438291503) (lf 7674728324857902694426) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (node (lf 7583703081) (lf 9298059835337991585850) (lf 7583703081) (lf 7583703081)) (node (lf 14430150809) (lf 127553684439066) (lf 14430150809) (lf 14430150809)) (node (lf 16980549861) (lf 1071984262045827132) (lf 16980549861) (lf 16980549861))) (node (node (lf 52229017165847) (lf 9150359765465805717532) (lf 52229017165847) (lf 52229017165847)) (node (lf 12416622745) (lf 1117015860944175200) (lf 12416622745) (lf 12416622745)) (node (lf 8657838161) (lf 129757942218856) (lf 8657838161) (lf 8657838161)) (lf 9445881521099734106334)) (node (node (lf 88253503491431971867082756) (lf 9372080982320913285148) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1581121) (lf 16577822828) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 8707908114877520871436) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522835)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309861) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 8264916056523206393896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 869299194036617376) (lf 1153057303689166860) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 62129453998121) (lf 1044913185855340558) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 82814444134824463330082835) (lf 3211615) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 59927477723149) (lf 9150611975841031946284) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449862223) (lf 96766418878476) (lf 7449862223) (lf 7449862223)) (node (lf 70926084186217) (lf 7674728328156437577760) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10404368998033204142098) (lf 6346436649659320827928) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1482805) (lf 9371846814931498893376) (lf 1482805) (lf 1482805)) (node (lf 778331) (lf 122056797306916) (lf 778331) (lf 778331)) (node (lf 17249018089) (lf 9445777909713082318918) (lf 17249018089) (lf 17249018089))) (node (node (lf 122608365592731) (lf 7379535384781250838556) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738222026797) (lf 135805256138803) (lf 35738222026797) (lf 35738222026797)) (node (lf 126459139874978) (lf 8559955859918876213260) (lf 126459139874978) (lf 126459139874978)) (lf 70926889525313))) (node (node (node (lf 11074117765) (lf 3391803) (lf 11074117765) (lf 11074117765)) (node (lf 15503515783) (lf 9371846801737359360040) (lf 15503515783) (lf 15503515783)) (node (lf 1630279) (lf 87964957171744) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 7674566191972782178324) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626131) (lf 3260781) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243471) (lf 1026916380069101614) (lf 4228243471) (lf 4228243471)) (node (lf 14430150867) (lf 107761669537806) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395718072385586) (lf 7674728330355460833316) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214830107) (lf 711654510547943452) (lf 2214830107) (lf 2214830107)) (node (lf 319511) (lf 9150593976835685220424) (lf 319511) (lf 319511)) (node (lf 1567320846489042972) (lf 13959299132) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 8389615677) (lf 9445795942803289505896) (lf 8389615677) (lf 8389615677))) (node (node (lf 6509830173) (lf 9150485866255372320796) (lf 6509830173) (lf 6509830173)) (node (lf 68723570810925) (lf 12013797408) (lf 68723570810925) (lf 68723570810925)) (node (lf 130307766132933) (lf 738667308729532428) (lf 130307766132933) (lf 130307766132933)) (lf 1157564759124410592))) (node (node (node (lf 1206988891270258692) (lf 3227973) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1044936279962468516) (lf 1144006672785473576) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259987013) (lf 130853897093180) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788193594314358828) (lf 720660606801412122) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5838675991) (lf 3391859) (lf 5838675991) (lf 5838675991)) (node (lf 3288719405) (lf 9371846808334429126708) (lf 3288719405) (lf 3288719405)) (node (lf 12618104419007622332438) (lf 122055723565076) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121131109) (lf 8781587024572645507120) (lf 8121131109) (lf 8121131109))) (node (node (lf 88521223397525) (lf 9371702679952213475356) (lf 88521223397525) (lf 88521223397525)) (node (lf 1515577) (lf 9150593983432754987092) (lf 1515577) (lf 1515577)) (node (lf 140202699579551) (lf 129755660517446) (lf 140202699579551) (lf 140202699579551)) (lf 115457138711704186634747966)) (node (node (lf 1008911880453079196) (lf 8486529180390187106332) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8523341855) (lf 13959299123) (lf 8523341855) (lf 8523341855)) (node (lf 131407277777123) (lf 7674737324360576057356) (lf 131407277777123) (lf 131407277777123)) (lf 3195149))) (node (node (node (lf 3288457229) (lf 3211601) (lf 3288457229) (lf 3288457229)) (node (lf 7315267629) (lf 8265042159511796252716) (lf 7315267629) (lf 7315267629)) (node (lf 876635) (lf 1112519963803762768) (lf 876635) (lf 876635)) (node (lf 110621361578709332299202606) (lf 8191291202118238208026) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10330428900450345598996) (lf 3359103) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106114751783081) (lf 8486511182484352008250) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711868617) (lf 90170691190816) (lf 16711868617) (lf 16711868617)) (node (lf 16443547829) (lf 8560226106682844512324) (lf 16443547829) (lf 16443547829))) (node (node (lf 86441664234464075638292494) (lf 7379481341585722294300) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 16711688377) (lf 9372063005305799114848) (lf 16711688377) (lf 16711688377)) (node (lf 12987084341976450596896) (lf 140753327095916) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 9408965512754617893054)) (node (node (lf 95119098552483) (lf 7895981169550786134046) (lf 95119098552483) (lf 95119098552483)) (node (lf 70922862567457) (lf 17181335680) (lf 70922862567457) (lf 70922862567457)) (node (lf 57731273498697) (lf 666610814203101198) (lf 57731273498697) (lf 57731273498697)) (lf 3326229)))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 9371720700947792756776) (lf 1368103) (lf 1368103)) (node (lf 9445602264933327044768) (lf 1153019920428040206) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108608659625) (lf 9445624756539425865742) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10403111059) (lf 3318163) (lf 10403111059) (lf 10403111059)) (node (lf 130303739076749) (lf 1135001672419770412) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 114358605185036) (lf 53331750412361) (lf 53331750412361)) (node (lf 70926084186161) (lf 8560226086891635212320) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 102815008792731) (lf 9298059816646293913624) (lf 102815008792731) (lf 102815008792731)) (node (lf 93091568007182266614972436) (lf 9298167925027583557696) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6376087579) (lf 140748495257636) (lf 6376087579) (lf 6376087579)) (node (lf 9445854497302812360888) (lf 8707863116264642429008) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8191075032088930599054) (lf 837755300114546716) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 33539064504349) (lf 12013633548) (lf 33539064504349) (lf 33539064504349)) (node (lf 55531981545509) (lf 693631312455745548) (lf 55531981545509) (lf 55531981545509)) (lf 70926084087873))) (node (node (node (lf 13221798021) (lf 3244349) (lf 13221798021) (lf 13221798021)) (node (lf 89464347826477860678582308) (lf 8486511172588747358248) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 98531217785703672605851654) (lf 936836691409895456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909419) (lf 1044916484390223892) (lf 909419) (lf 909419))) (node (node (lf 99516071190661) (lf 3211631) (lf 99516071190661) (lf 99516071190661)) (node (lf 131403519221927) (lf 7084387492795500675124) (lf 131403519221927) (lf 131403519221927)) (node (lf 7852433477) (lf 127552879132686) (lf 7852433477) (lf 7852433477)) (node (lf 2007251) (lf 9445669804630327558180) (lf 2007251) (lf 2007251))) (node (node (lf 33537051025421) (lf 6346436651858344083484) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515687) (lf 1026930673720262728) (lf 1515687) (lf 1515687)) (node (lf 69825498701911) (lf 15972810812) (lf 69825498701911) (lf 69825498701911)) (lf 8389566525)) (node (node (lf 53330676293657) (lf 8412670146501176623132) (lf 53330676293657) (lf 53330676293657)) (node (lf 95509714830349899919687708) (lf 16577232932) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 128108474179749) (lf 7674638245168773726220) (lf 128108474179749) (lf 128108474179749)) (lf 1157564758855778496))) (node (node (node (lf 2080497671) (lf 3162439) (lf 2080497671) (lf 2080497671)) (node (lf 3959791651) (lf 8412526040109193527340) (lf 3959791651) (lf 3959791651)) (node (lf 128106595147973) (lf 1112503470323793988) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980484269) (lf 8560009910810986151962) (lf 16980484269) (lf 16980484269))) (node (node (lf 10671562903) (lf 3252619) (lf 10671562903) (lf 10671562903)) (node (lf 4362477615) (lf 1026919678603984948) (lf 4362477615) (lf 4362477615)) (node (lf 14967038103) (lf 87971265249306) (lf 14967038103) (lf 14967038103)) (node (lf 8389566549) (lf 1044942872669356092) (lf 8389566549) (lf 8389566549))) (node (node (lf 720662262378037388) (lf 7084324429206577840156) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8120639541) (lf 1144030862041284692) (lf 8120639541) (lf 8120639541)) (node (lf 1144037465621446814) (lf 127557308317776) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304358985951)) (node (node (lf 303139) (lf 9371972895929856196636) (lf 303139) (lf 303139)) (node (lf 17114341567) (lf 14899634270) (lf 17114341567) (lf 17114341567)) (node (lf 128108608413863) (lf 8191291194421656813580) (lf 128108608413863) (lf 128108608413863)) (lf 3326221))) (node (node (node (lf 5436219407) (lf 3342673) (lf 5436219407) (lf 5436219407)) (node (lf 4094009357) (lf 9150485875051465343020) (lf 4094009357) (lf 4094009357)) (node (lf 1712269) (lf 1112518865902731368) (lf 1712269) (lf 1712269)) (node (lf 17047609518) (lf 9445669799132769419290) (lf 17047609518) (lf 17047609518))) (node (node (lf 88520954929301) (lf 3178881) (lf 88520954929301) (lf 88520954929301)) (node (lf 105564995961004) (lf 9371954898024021098554) (lf 105564995961004) (lf 105564995961004)) (node (lf 16711852233) (lf 108862389141536) (lf 16711852233) (lf 16711852233)) (node (lf 974951) (lf 9445777908613570691140) (lf 974951) (lf 974951))) (node (node (lf 88521357615247) (lf 8412499009715336232988) (lf 88521357615247) (lf 88521357615247)) (node (lf 9150449853405299277976) (lf 1135032458745348196) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 141302345490641) (lf 5903597691702104670220) (lf 141302345490641) (lf 141302345490641)) (lf 70927023841377)) (node (node (lf 125906229436579) (lf 783713204097630238) (lf 125906229436579) (lf 125906229436579)) (node (lf 96718788228421268288241712) (lf 806232303625043980) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 62129454243881) (lf 7674539167076483022862) (lf 62129454243881) (lf 62129454243881)) (lf 3490073))))) (node (node (node (node (node (lf 548869) (lf 3277083) (lf 548869) (lf 548869)) (node (lf 125906229469349) (lf 8265096195010743402526) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691323553) (lf 936847138179645452) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129454227529) (lf 8560009904213916385294) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1225005489071439884) (lf 3178845) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 59926672416805) (lf 8265105209906579554348) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465223) (lf 1153052358504087662) (lf 5436465223) (lf 5436465223)) (node (lf 62129856946257) (lf 9445777885523826507802) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12416393365) (lf 94565516730412) (lf 12416393365) (lf 12416393365)) (node (lf 483379) (lf 9150620990736868098106) (lf 483379) (lf 483379)) (node (lf 16711753881) (lf 130852622024736) (lf 16711753881) (lf 16711753881)) (node (lf 2023639) (lf 8781587036667273412678) (lf 2023639) (lf 2023639))) (node (node (lf 105014166282383) (lf 6862999529118679597084) (lf 105014166282383) (lf 105014166282383)) (node (lf 94905178124558541550665754) (lf 1144050653250650224) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248821409) (lf 8559928838321111941132) (lf 17248821409) (lf 17248821409)) (lf 70927023743073))) (node (node (node (lf 1409392645) (lf 3309867) (lf 1409392645) (lf 1409392645)) (node (lf 11745435815) (lf 9297996775047603634216) (lf 11745435815) (lf 11745435815)) (node (lf 55531042054213) (lf 999897533902471194) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835670185) (lf 8781650056275731136526) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 46732801155093) (lf 3514795) (lf 46732801155093) (lf 46732801155093)) (node (lf 129753983254668) (lf 9150485876150976970798) (lf 129753983254668) (lf 129753983254668)) (node (lf 7583965257) (lf 140746884644876) (lf 7583965257) (lf 7583965257)) (node (lf 70926083956785) (lf 9445732852826087604256) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 102265185861787) (lf 6420178592157042720796) (lf 102265185861787) (lf 102265185861787)) (node (lf 1098979476296319124) (lf 1144019866925006912) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8389353501) (lf 122057602613296) (lf 8389353501) (lf 8389353501)) (node (lf 8523833435) (lf 9445777915210640457808) (lf 8523833435) (lf 8523833435))) (node (node (lf 1318945) (lf 9298023790048298139676) (lf 1318945) (lf 1318945)) (node (lf 35738221977645) (lf 9530433550) (lf 35738221977645) (lf 35738221977645)) (node (lf 59930162274341) (lf 9445426597056309575692) (lf 59930162274341) (lf 59930162274341)) (lf 141304359002305))) (node (node (node (lf 11208351879) (lf 3408193) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289447) (lf 8486529186987256873000) (lf 128104984289447) (lf 128104984289447)) (node (lf 126458200129735) (lf 1153019921635999776) (lf 126458200129735) (lf 126458200129735)) (node (lf 68726792478765) (lf 8707800032884510294036) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7822122132367603810436) (lf 3342703) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 131404458745999) (lf 837768494254080052) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916693) (lf 87970862596116) (lf 14295916693) (lf 14295916693)) (node (lf 2056403) (lf 7674728336952530599984) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477261) (lf 7822176177757792567324) (lf 33537319477261) (lf 33537319477261)) (node (lf 1466519) (lf 9150620998433449492552) (lf 1466519) (lf 1466519)) (node (lf 69825364418591) (lf 127556503011396) (lf 69825364418591) (lf 69825364418591)) (lf 1153060609606975724)) (node (node (lf 106113677910169) (lf 8265105201110486532124) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592315) (lf 1466428) (lf 4362592315) (lf 4362592315)) (node (lf 8707908163813707907236) (lf 1062926485121630220) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3293443))) (node (node (node (lf 96217938911367) (lf 3162443) (lf 96217938911367) (lf 96217938911367)) (node (lf 1342130966965370924) (lf 8264979109117012951084) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 15638012101) (lf 1112511167710609488) (lf 15638012101) (lf 15638012101)) (node (lf 69826572574823) (lf 891797393312808986) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14429708439) (lf 3506553) (lf 14429708439) (lf 14429708439)) (node (lf 7583703085) (lf 8265042167208377647162) (lf 7583703085) (lf 7583703085)) (node (lf 15101255893) (lf 108861986488346) (lf 15101255893) (lf 15101255893)) (node (lf 16980582645) (lf 1062958370958917692) (lf 16980582645) (lf 16980582645))) (node (node (lf 1302559) (lf 8412490002516081475612) (lf 1302559) (lf 1302559)) (node (lf 8120639513) (lf 1026943867859796064) (lf 8120639513) (lf 8120639513)) (node (lf 6510338081) (lf 129757271130206) (lf 6510338081) (lf 6510338081)) (lf 140204578824415)) (node (node (lf 1017911383462019235) (lf 1144000075715706908) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114325167) (lf 15838576691) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394278) (lf 8707863078881247084556) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440913)))) (node (node (node (node (lf 286739) (lf 3490079) (lf 286739) (lf 286739)) (node (lf 125906229436549) (lf 1134993975838375966) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197695665) (lf 1062947927746248716) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731139051561) (lf 7674638246268285353998) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1812111379) (lf 3293533) (lf 1812111379) (lf 1812111379)) (node (lf 33538124849165) (lf 9371954890327439704108) (lf 33538124849165) (lf 33538124849165)) (node (lf 6375989319) (lf 84671790792716) (lf 6375989319) (lf 6375989319)) (node (lf 70926084202577) (lf 8560081971703559094304) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 32437673631771) (lf 702645112269930520) (lf 32437673631771) (lf 32437673631771)) (node (lf 1532083) (lf 8265042170506912530496) (lf 1532083) (lf 1532083)) (node (lf 1117010369560772760) (lf 107763145932836) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 13872496543863466164280) (lf 8781650087062056714310) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 122606218076311) (lf 9150395794262824747036) (lf 122606218076311) (lf 122606218076311)) (node (lf 1126004372998078618) (lf 16576380979) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181475939) (lf 666609714691473420) (lf 7181475939) (lf 7181475939)) (lf 70926889590881))) (node (node (node (lf 4630683653) (lf 3408183) (lf 4630683653) (lf 4630683653)) (node (lf 15503515811) (lf 8486403086197690269736) (lf 15503515811) (lf 15503515811)) (node (lf 11953940565910645915652) (lf 1071955127940530202) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9150634525732254580904) (lf 7674539170375017906196) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 83418980840616371454885892) (lf 3178861) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449485359) (lf 9150593962542034059310) (lf 7449485359) (lf 7449485359)) (node (lf 15034097864) (lf 90169483231246) (lf 15034097864) (lf 15034097864)) (node (lf 1007733) (lf 7674638258362913259556) (lf 1007733) (lf 1007733))) (node (node (lf 18143888236565) (lf 7895918118056491204636) (lf 18143888236565) (lf 18143888236565)) (node (lf 466967) (lf 9371900862525073948744) (lf 466967) (lf 466967)) (node (lf 8389304349) (lf 140749300564016) (lf 8389304349) (lf 8389304349)) (node (lf 17114816699) (lf 8781695136252470034526) (lf 17114816699) (lf 17114816699))) (node (node (lf 4362346527) (lf 8412616103305648078876) (lf 4362346527) (lf 4362346527)) (node (lf 68723839311917) (lf 12013748250) (lf 68723839311917) (lf 68723839311917)) (node (lf 128108474425509) (lf 8560009903114404757516) (lf 128108474425509) (lf 128108474425509)) (lf 141304224751809))) (node (node (node (lf 891803995751956615) (lf 3547567) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 128105521225897) (lf 9150620980841263448104) (lf 128105521225897) (lf 128105521225897)) (node (lf 126458200121478) (lf 135802839924796) (lf 126458200121478) (lf 126458200121478)) (node (lf 13429734148749317144620) (lf 9445777882225291624468) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7822230220957885309060) (lf 3482023) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1450033) (lf 8265006135112823734324) (lf 1450033) (lf 1450033)) (node (lf 1098995421161226388) (lf 107762072190996) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9224480056518695862450) (lf 8191291214212866113584) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1946329101) (lf 756690506821730332) (lf 1946329101) (lf 1946329101)) (node (lf 1368215) (lf 9372062992111659581512) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424395685918) (lf 114362497499206) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 140754468897004)) (node (node (lf 123708011454617) (lf 9150593952646429409308) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228341791) (lf 13288128563) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 8560172032700990390284) (lf 1892455) (lf 1892455)) (lf 3547567))) (node (node (node (lf 11678236815) (lf 3293515) (lf 11678236815) (lf 11678236815)) (node (lf 3288703013) (lf 8265006130714777223212) (lf 3288703013) (lf 3288703013)) (node (lf 876623) (lf 1112518864292118608) (lf 876623) (lf 876623)) (node (lf 110621361578709332567834702) (lf 8560172040397571784730) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 18143619768341) (lf 3375485) (lf 18143619768341) (lf 18143619768341)) (node (lf 7583834161) (lf 9371846811632964010042) (lf 7583834161) (lf 7583834161)) (node (lf 15101255881) (lf 129752707727386) (lf 15101255881) (lf 15101255881)) (node (lf 16980549845) (lf 7674737355146901635140) (lf 16980549845) (lf 16980549845))) (node (node (lf 52229017165839) (lf 9297933718055750565916) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711622837) (lf 1135030259722092640) (lf 16711622837) (lf 16711622837)) (node (lf 6510223393) (lf 130857453863016) (lf 6510223393) (lf 6510223393)) (lf 9445881521099734106302)) (node (node (lf 88255274378863047984037892) (lf 6346436652957855711262) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 70922862567481) (lf 15972810803) (lf 70922862567481) (lf 70922862567481)) (node (lf 1908841) (lf 8781695091172493295628) (lf 1908841) (lf 1908841)) (lf 3195157)))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 1106053) (lf 1106053)) (node (lf 8412526037914533249156) (lf 8486276985408123666472) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231119024) (lf 882803942785318926) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 66527500509225) (lf 8560172033800502018062) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10134659219) (lf 3244383) (lf 10134659219) (lf 10134659219)) (node (lf 97318390243469) (lf 1035922479812231212) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989263) (lf 9395732492) (lf 6375989263) (lf 6375989263)) (node (lf 62129722695761) (lf 8560172043696106668064) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10404369013426501156891) (lf 774702706307989528) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 31339638464533) (lf 963875880890449984) (lf 31339638464533) (lf 31339638464533)) (node (lf 745555) (lf 127554355527716) (lf 745555) (lf 745555)) (node (lf 141303956185273) (lf 8781713137456840015942) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 122606218043535) (lf 7822257242551085383708) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738222026781) (lf 135805658841139) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 9445399575458545303564) (lf 1876069) (lf 1876069)) (lf 70926621089889))) (node (node (node (lf 13221601413) (lf 3440955) (lf 13221601413) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 8265096200508301541416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687899719) (lf 882803943993278496) (lf 56630687899719) (lf 56630687899719)) (node (lf 893035) (lf 8560009907512451268628) (lf 893035) (lf 893035))) (node (node (lf 117108525670547) (lf 3309933) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 9150611976940543574062) (lf 7449600047) (lf 7449600047)) (node (lf 117661972979858) (lf 108861181181966) (lf 117661972979858) (lf 117661972979858)) (node (lf 2023669) (lf 8191291207615796346916) (lf 2023669) (lf 2023669))) (node (node (lf 15944730714125) (lf 9150296715071022415900) (lf 15944730714125) (lf 15944730714125)) (node (lf 93696104730989123072213014) (lf 9298167929425630068808) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1567320846086340636) (lf 14898937916) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 8658067565)) (node (node (lf 53330676293661) (lf 9298059818845317169180) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570810909) (lf 10738393120) (lf 68723570810909) (lf 68723570810909)) (node (lf 130307766132901) (lf 7674584201973245181964) (lf 130307766132901) (lf 130307766132901)) (lf 1157564759124410560))) (node (node (node (lf 11611119757) (lf 3260741) (lf 11611119757) (lf 11611119757)) (node (lf 1044936280432255142) (lf 6862999537914772619308) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 57729796874311) (lf 135805658841148) (lf 57729796874311) (lf 57729796874311)) (node (lf 16980484325) (lf 7231844337501482516506) (lf 16980484325) (lf 16980484325))) (node (node (lf 5838659603) (lf 3424627) (lf 5838659603) (lf 5838659603)) (node (lf 35737416622121) (lf 8486511179185817124916) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967038163) (lf 127553281785876) (lf 14967038163) (lf 14967038163)) (node (lf 8121131093) (lf 8560289146082511536176) (lf 8121131093) (lf 8121131093))) (node (node (lf 88521223397517) (lf 6420241642551826022428) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543157) (lf 9298167936022699835476) (lf 4362543157) (lf 4362543157)) (node (lf 139653010940118) (lf 130855172161606) (lf 139653010940118) (lf 139653010940118)) (lf 115457138711704186634616894)) (node (node (lf 1008911880453079192) (lf 1026906484464451612) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953575611) (lf 13960110160) (lf 12953575611) (lf 12953575611)) (node (lf 128108608643271) (lf 8560181039900245147660) (lf 128108608643271) (lf 128108608643271)) (lf 3244301))) (node (node (node (lf 5435940877) (lf 3244369) (lf 5435940877) (lf 5435940877)) (node (lf 4094009381) (lf 8412616112101741101100) (lf 4094009381) (lf 4094009381)) (node (lf 1486246157188972610) (lf 1153057308252569680) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 140203773452463) (lf 8560226083593100328986) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1261038683667218452) (lf 3383707) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 106114751766697) (lf 1008908578629353530) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430052505) (lf 96767761055776) (lf 14430052505) (lf 14430052505)) (node (lf 16443416757) (lf 8707800059272789360708) (lf 16443416757) (lf 16443416757))) (node (node (lf 86441664369572614550798358) (lf 7822203199355556839452) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416524441) (lf 1035953266137808996) (lf 12416524441) (lf 12416524441)) (node (lf 15101321425) (lf 140753461313646) (lf 15101321425) (lf 15101321425)) (lf 2105473)) (node (node (lf 99517145063587) (lf 8264916051025648255006) (lf 99517145063587) (lf 99517145063587)) (node (lf 70922862534689) (lf 17181892736) (lf 70922862534689) (lf 70922862534689)) (node (lf 57731273498665) (lf 7674512145478718750734) (lf 57731273498665) (lf 57731273498665)) (lf 3375385)))) (node (node (node (node (lf 1335431) (lf 3162411) (lf 1335431) (lf 1335431)) (node (lf 3154452519) (lf 8264979106917989695528) (lf 3154452519) (lf 3154452519)) (node (lf 1153027619828400288) (lf 1153057303823384590) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 136904835915977) (lf 8191291195521168441358) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14161240211) (lf 3342687) (lf 14161240211) (lf 14161240211)) (node (lf 96768634421388) (lf 1144008871808729132) (lf 96768634421388) (lf 96768634421388)) (node (lf 62127843434569) (lf 122055186694156) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722499121) (lf 8707800039481580060704) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 102814874558611) (lf 9371846792941266337816) (lf 102814874558611) (lf 102814874558611)) (node (lf 101716973625493) (lf 9371954901322555981888) (lf 101716973625493) (lf 101716973625493)) (node (lf 8389402715) (lf 11811651632) (lf 8389402715) (lf 8389402715)) (node (lf 2056315) (lf 8781650092559614853200) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104918) (lf 9150422815860589019164) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570860085) (lf 9396215820) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930430971973) (lf 7305604284502109274124) (lf 59930430971973) (lf 59930430971973)) (lf 116061638510497148659695712))) (node (node (node (lf 1105927) (lf 3277117) (lf 1105927) (lf 1105927)) (node (lf 10920940896786378440740) (lf 1008898683024703528) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 98531217821735768159698950) (lf 999897534305124384) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 876643) (lf 1062930883168141332) (lf 876643) (lf 876643))) (node (node (lf 117110136316053) (lf 3244399) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015240155279) (lf 7379535397975390371892) (lf 105015240155279) (lf 105015240155279)) (node (lf 5704818709) (lf 129751902421006) (lf 5704818709) (lf 5704818709)) (node (lf 2007219) (lf 8781695104366632828964) (lf 2007219) (lf 2007219))) (node (node (lf 1946378253) (lf 6420223628153316507676) (lf 1946378253) (lf 1946378253)) (node (lf 1515671) (lf 9150611991234194735176) (lf 1515671) (lf 1515671)) (node (lf 53332690001951) (lf 17180917820) (lf 53332690001951) (lf 53332690001951)) (lf 8389500989)) (node (node (lf 6510092321) (lf 954848890426392604) (lf 6510092321) (lf 6510092321)) (node (lf 95509714830349899919622172) (lf 11811577904) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 134706081079461) (lf 8707655913298387664908) (lf 134706081079461) (lf 134706081079461)) (lf 1157563659344150720))) (node (node (node (lf 3154239495) (lf 3211591) (lf 3154239495) (lf 3154239495)) (node (lf 7181131821) (lf 810742498443296812) (lf 7181131821) (lf 7181131821)) (node (lf 14027399367) (lf 936857586157355078) (lf 14027399367) (lf 14027399367)) (node (lf 138554371768492) (lf 8707583863400931000346) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 10268893319) (lf 3375481) (lf 10268893319) (lf 10268893319)) (node (lf 62126769446959) (lf 1135006070466281524) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430036119) (lf 90170288537626) (lf 14430036119) (lf 14430036119)) (node (lf 8389566517) (lf 1062957271447273532) (lf 8389566517) (lf 8389566517))) (node (node (lf 87971467575444) (lf 7379472334386467536924) (lf 87971467575444) (lf 87971467575444)) (node (lf 4362543145) (lf 9298276022413756923988) (lf 4362543145) (lf 4362543145)) (node (lf 139652943757470) (lf 129756331606096) (lf 139652943757470) (lf 139652943757470)) (lf 141304358985919)) (node (node (lf 319523) (lf 1035913683719208988) (lf 319523) (lf 319523)) (node (lf 12819325103) (lf 16577708126) (lf 12819325103) (lf 12819325103)) (node (lf 131407143526599) (lf 8560226075896518934540) (lf 131407143526599) (lf 131407143526599)) (lf 3162383))) (node (node (node (lf 3288604685) (lf 3359063) (lf 3288604685) (lf 3288604685)) (node (lf 7315365933) (lf 9371846803936382615596) (lf 7315365933) (lf 7315365933)) (node (lf 1941701) (lf 1071984266676387944) (lf 1941701) (lf 1941701)) (node (lf 139654017630382) (lf 8560289133987883630618) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10268893333) (lf 3277185) (lf 10268893333) (lf 10268893333)) (node (lf 105564995961000) (lf 8486529196882861523002) (lf 105564995961000) (lf 105564995961000)) (node (lf 14295834777) (lf 114359947362336) (lf 14295834777) (lf 14295834777)) (node (lf 974935) (lf 9445795923012080205892) (lf 974935) (lf 974935))) (node (node (lf 105014166282395) (lf 783712104586002460) (lf 105014166282395) (lf 105014166282395)) (node (lf 1531963) (lf 1144039658134306916) (lf 1531963) (lf 1531963)) (node (lf 123710025113761) (lf 639588116927201292) (lf 123710025113761) (lf 123710025113761)) (lf 70927023841345)) (node (node (lf 99517413531813) (lf 9371729702649489375262) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268288241696) (lf 806234502648332300) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66527500755017) (lf 8559982882616152113166) (lf 66527500755017) (lf 66527500755017)) (lf 3522841))))))
set_option maxRecDepth 524288 in
private def p38511 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41b635d86c50e9941ae3b0867ca0d31b9c3a650678e5a0e32832c1570249418e82190510ca120ee476883aa0b304240eb504f86e61052824c383208641061df881f11d620e26cfc4a11b3e11f46a74e718aca14d26cfcd332082413c6cf817d1bb3326c09e8ce69b3f413c0968e7108de01ac00e90591bb2194445788eb103e41240928d9ea09341240375059825a04f40928ce6a09f4104738846f08da413c0b3817d20b237646cf90618ca222bc47588010706045a82cd05919cd417e0028054a0b311bc82c86511aa9416623688af116e23ac44e88010fb604540018054a09f39c4237806b00de0074155904f20b237646cf8651115e23ac40f826706fe04aa82ec72f0719413e827806ea08711bc821505b863e032a82cc06f055611bc6aa8651115e22dc475889d20af207c3ed905580aa00141325053a04a075a827ce71209d41467bc88aea09f0aac2378d550ca222bc4758383103e099a820ccfd00fe326a81dc8b5077e3b8e461883e9ce30a2c1448dd88fbb21143ee44a1891a32dc2508167091241040c4817d1dc640ec73888af11d62004236904d8706050408b5041810a33f2444c8ed1111128682084a0a0971c543de504988de0aac8215047916a41167b88534a0870e0c133504184e209d477344a1891612342378d550ca222d4461888d0942021467e8cb708da01ac037801d002e011c0228d5717a234cc5e982c706a614c429a8151097204b46688103018d40fe0a58534a07b0264092503b88de3c34771828b0ca140e638387030abd40de38387030aad40d61a286cb0bcd40ce2ec867a900f230c40350318ec2156a817c7190a2140b608284cb013200ec063502b8e2a1efa814c651204f405c4475025881610441a9502386260c440115021a03601c280fc5d908ba112a80ec7190f7d406e0c1818706a5406601380551e92193a80bc89d116d3f0e01e84328ee31c0c1f18fc287171c0c3b84325861e0c9c192838b007207ec80ac0990045404e1bc8256a0231c8437d877b0cd61d52807c30d01760db41935009861e4022806c10503b121c64388476a017214c43a487d8fba211443e500987c20e2a47ac3dd082d233e46788f4a00f23b44584387860e0e1a802c8f711e9400e38083790e39214e4768852a00321744574fff822a3ff67a687d291e71f74422885a8fc7218446e87e2909b213442788f2906723dc4194ffb83fe0a7a7fcc3e505913fde03b8cb4908f08ac2f443fb908e0fea7f8c3d91fe13fd62af858a9fe710641a5810a9f7f1c041bc8fbe9fe3089c17a82c88c4b1c04312871c9fdf1a9c34e86911e513fb63808fbe9fd7136c2ac4fe9820a03127f3c3e70cf53f965f183529fc7054c71e4fdd8e061cac3b640f79fba03da467c8f711bd2076467881c9e7f0c3c79f4fe186d2085a424c84911c3238c4704fdf8de23f627eec7cd11cd0cae186832a9fb7207446788e49fb30c341b48326834302047d7419d833a0d2c0d04fd78b8a1b143a34e5b8706396a7eac6f10e913f4e37887fc8f9f1f3c4264fd180ee334a7e7c5910b893f366768ca10262340a7e5c0a301e93f2638086e91f8a0cf438e48d38e021bac1b7871c8fa31f4446986b48ff320ac3fc4fc7867a0cec3b786c50bcd3f162c885e8905723c44154fc38e5e1dc2416c7d1105a0cda7e0c8491037238c40d4f5b9eb63d0a7dfc6e70e393ef66a18fbb9a9e11546ae48cd919e23327dccd07010232927dbc6c906a51fee1b1824101f2207446787fa9f6b0e0c69a4fb38e561b3a7d8c5db06a53ebe03b8cac9f5b05cc66e4fab8e060f9c3b887730d920af41a94fa988a62f427d3cd251a46114c69047fd8e561d223e6c7cd0ff93e96186832486530c341944eb184f209ec6df4db39d620a046d94fa380ee325221bc4371a813e8664e80751a493e7e14086370ca121fe47b887e9f3b353c7cdc077196d3e6664e8c9908a6326a7cacf9501553e5e0f182369f2b215c3f9c8c30fe53e4e0bf817b02521d3e187838d0d820d4a191c30d06451d2e3a786b90e950e46187872d07213e46187838a8b9b1bbc3a645c78e0a08bc2c985e6883f171c35d85cc8837107c19d841a9ea311dc02a8f5110cd3e3e58f8b710f322dd23bfcb23170a1dfc5c34f8d86ee095a7c5c40f08120d4a7c4c4db08913e1e459885591ba21527c2c37104ae3e0e1a484169f030dc41bb81d684b308ac2f5425384a60cf412c4f7f846616442f34f7d86ee3d027bdc6991eed3de6475881e9eef167c3274f758a6a3dce3ec8f71918622327b7c4210b4e10b27b6c4210b4e00c42164f6b845e08b433d47c98f92209a7b4c031084210b40f88f6790b2205644e8814904323b44104f4b9e9620827b2c63d055e09927b1c0310476168c0f74f618a46194a7afc37904a13d762698f5b8d6a22047acc8f111a92176475885c9eaf1a243274f558c6e193a7a9c81f1ea323ac3e94f4f8ba229e23efc8eb0fbd3d3647588009e9723b43f04f49916e22743ed4f478fae204e46e88129e8b168432748a5914e22927a1c4b109a53d06382822b06a53cfe397838e9e7b07e410480229e7708cc2f64f399e722e0c3048a4e9e7317c42fb8a5086af17c42fa8b48863708ac2f341eb86ae0c140f583a706352d9679c8b650bf22d9a79cc6050be62daa79bc24f048e0d4a0fac1f50402008a384c6f90e11) (ReplayFast.packedGroup 6 0x18a26e5c6330c6216442f64dc99d3e1a747514a8395063c143538f1895071a7434f8f08916f22dc782848b1e2d22de344869f1e0d12862508493116e32cc45b84a1091e34dc541812d116e20046f3847d025a35f46e3c193211535f66bc8da9026a36726bcc149027e3952541c8b709422a0c2478d368fab23b43ea4a83900211f45414a9d8406094a541c8b7100212841678d790afe06246be90790e9612bc15290811506371c6e582750e6e2a72541c273150535f62488d3c9af322dc40084a1059e35e46e48da91b8e09d46be841b0e96372c1fc873720c135f62be8d7c9be70fe439b8b249b9322dc03f8cf89afb429c84690309af71cdc7704d7989223a4c03f8dc8916f12846be88b7091e124c65d48b7900211f445b4917828205446f948b7916e04b46be89170942124c0a9814102a235ec8478d78911b22344618856916f200423e8d7d0942124c65f84a1100235f445b50b1897200e406548b78926322c145846f0e7e194445b889d0fb601540158479196942ae7a486509afb245c40084a1091e35f40968de7025a11f4841817d21174284092508382a605046d1505d82fa40f26f3c57f0312074c2bf855909ee12ba6bec801122e12846be8de7091e359a6f3c47d1bcd416639f86509bcf123c82c874b059e0a946f35059851611e482a8c9f1aca422c6a250558b12381623484ae9afb200423e8d7c903f420c40f4d7d9002245c0c4857f059e35f415290790e9612bc840827115072a7454585291505379e145873f153936b63a582a5153935f625084911ae6245c0c4806f09421244145873f1afa32926c4c597042d35f62378651116e22743ed88af11d6207c155905494e3032c0b1491790021284249848f1afa245c702807f08fa361248bcd7d1002128424789170296054c23e8dac922f200423e84a1091e35f468089171b1215841459046922f12842478d7d1a02379c250848f1afa340448b9059113a223c03f90ab1bd5245e14584a1091e12446be8d0120ba0fc4167906314e210541b982a5151606ec48b50638ec60b1c33e505d80fe37a21c7c30f07c20e3a82cc28b08de22dc32887391ad5379e2478d8980fe379a6bec801094212442498d890aee416482e847d0296054c6be505d825a417423e8d998296366282ec193024a049c2ad906f062641726ccc1530282366282cc47d0296054c6d8504788de11b439f90469b13200423e8d88907f0e0c41f4e098e660efa6c4c4a10926418c82c8d8900fe3822855c46d0e76425e2b88534a0b3418c82c8d0507e209c440082cf21560b3c8569096a15f0c3c1c75063a0b22004250849320c642c4857828b059e42aa858c3f105160b3c858857d08361d2c1f8828b059e1cfc83050b1a062425a857c07f19150e36187838ca0c70a2c82c88010942124c1678cad20c642ae0c990aaa0c7418c856c57d2061418e14582cf08361d2c39f90631a1142ae0b090a7854a25aa831c3f320c30a945395059900211f42508491194a01fc68348018942121c69a84a10926121c4008cb898df056c08281d290032004250848f090e4164637818902fa050473a505990021284247848708de11b46378167031205f478e8e7504e21cfc8304c6f9002429c2508491091e121c237806b00de00741559065215a09c482c8c6f1abe418c674505988de3c748558e7498df01bc163806b008a011c39f8c6d18de0d4c39d905908223caa82cc06f058e01ac022804718da31bc79583530b024162856c06b003a419403782ab08de3ca473d828b21571cfc83150a7900212842478487214e06246ad50a78942121c853812d02a605040a88da1207a3642854d06f03aa074c1b98416a14f1284243827108de32746af873f20af194445788b700de23ac44e82ab20ad42960ea810502c5413625a86ce90031284400904ca08f411c328509d8af241f2826c4871a69235646a86b49003128424784871002356a41fc46d21392006250909b0942124c24388011972052c41f8193209920fe14584910926121c237846d029620fc711873f0ca222d4461888d0a6a15842b890311c4920fe1f8828b08de413439f8651116a230c41f83bf06fe428a826c3f10516121c237873f0ca222d4461883f1c060efa750c3831cf9380e1c18ce89403007c10a480185161284249848708de11b4701873f0ca222bc45a88eb1186200441f888d1402059c0c9904d1cb1280625084870926380c7508a01077e0dfc1c18e59214704ac850c01d00d53a86096814102a2396481e8e349403128424384911d420fcc751876108da14d42b0855a901f229c407491b940206ac48d509f8266368284ec3bf022e3d3441c509b890e357a84cc4870e72358a84bc41b14e142562478d5a8943128469950938a6642464448874916322c44768874a11f060481e47ef91da1fba250c4a11aa942360c9816089431cfc250508b88de00ac7bb8f499e920152844c7bb0f6a0dd420a508791ba1fc2842c801210723ac428488391c6220a840c4e90ab141fe1bd8352a0fb1c543da507b8d9e3e443985079831241c283bd043070641d64129073900e045a787d02506a61c5c3df4f01842e0c7c1a94e199b3e3c1c24a8f009b3f122c2448f0e94e30a9453844a1894211f46cf44a18942353a6cfcd9f196e01d464d4dd59baa01d470c50718b0240c2837c76b0ab5)) (q (ReplayFast.packedGroup 6 0x18b2226c5dd0899454e06286f7018d1fc600787f0a2a312442e88438a29f23cc216514d8556173c33d514b84f2430e31e81dd2185452604d86cea28f18f43f551458c7a20ba8a1c60b12a145064178894a27f3dfc33d513d8072031a89dc1e50bae165289cc4d9013612da89bc02104293d667ac8326819f134421d40c9819e0064064513582120762899c90105862a0c0c38183203622b679b840d05fd22a645688a90b5544c62e7843ca25f0f7c427512d88aa449a895c00b087944a63a286cea24f168c2165125897e10aa891c7152243161c3df511f8b0e44763df87bd22371cac3ba511987c61cbc3ba51178b22179a88ac7a30e91444e0be8162a223406c035806f008a0afc1a9510f80d601141a9510d900e11da885c51d10e2202c08a5109898a132436751078a360462882c5150a65440e27180eaa1ff43fc216510189be03aa87fc85110ba10f287ec40703c60b32870d0e121dd43ee01a829700b143e62d381dd0ca6414413250cd805e433287bc57b0ab541f63b0907ca1eb1d842ab50f3820a43c62c38f18a1df023c09d8114a1db0aac13250eb81c203940114f4b80ca3d2c13250e980660162873c58703a5439637984cea1c71cdc34e86548c8b12fc01788051e9a215444390b70c8a14da870d085216d437e0ee8264a1bb176422350db90a2146c3f550d98e6e1a7432850d789da112286ac4db088d1f2e3e58870a1a721c441487cb04ca00fc1558068a1a31454865d0cb04c9433e4438532a19b193c7c390b6a19720a443850c988c6112a6cfc1e51b3d431e2c38510a18b055481e50c385720992860c51510e142fe0f18022a17b146c08b50bb88260bfa85cc14f004e015247bc15511ed16ce2d985c30d9d42de25f842ea16b1d843dd50b3a00e20bc2938650a11700e484550a7918a19c284dcf4d0a36426c08a509f9e9a146c08c909b80221faa84cc51b20cf023c08c505d8ba210f281ac43d0ce2407e4628864a0230b0c0364fff9e6e0bfa7e3c51d11a93d0e07e810306a5367e2d785d50b292406161806e91ff012403848f78132031a478c63711db0ab413348eb8c6a0ac433948e384da0c0246ec5d90895236e024901e91b3012403548d784960c0246ac0271ffd230e1378eb08dfb1c0c7e345d38dfa174a215c421085510be210842e88531084214442d884210b2269c6ff09a522ae37f8f428e1b1be438647118df21c42385c6f90e151c3e37c870e89ab1bfc26a47578df61d5a3acc6fb0eb11d5637d8754887f108c21f4439884610e221ec42308790d5e2f98356863b0c1418e443b884610ea453c15520b9213e1879066904f209c2438d9e8f87213c3e147ff909e1ffa3f4c84f0fd121a64718868908b238c45547cb908a1f2a421c845108520a64228828902f211440b480b908a202a3fac8450fe91f9642287e4905f23b4417401591da005204ac8a7012922ee47888d4915323c4454483591e220d2406c8f71019227644e8900908322744204893918623fa3e2c8dd0f89218646e88608fd723ac3f547c191d61f02437c8eb117521b647588928d6b236c35a486b91b21ad2434c8d70d6911de436847690cf21ac23b482f90d211da3f6c86f08ed1fae4338476866f20bc19b40958fd602523e1c7ed012900563e180148f971f2c00a47c78f8e00523e2c7c500291f063e080149f930f4c80848478e0a211a312c3790c493f1630c8fc89eff1c147e24f3b8e0a3dfa12cc70504b11db6381876c8eeb1c0c3ba476f8e061dba38ec7010e391dce381877281430c4c0504327861a0c9a2f4c7050bd11b8e3828f3a8bdb1c142f645e58e0a17920f5c6e303d50c6e382831a8bcf1c142f345eb8e0a17aa0f3c31103cd139638384e48d871b0c81a50958ce61534846c8c11133230c44c4fff826e023c7ff8054846f178c11b508b86a6040c18f80c4a103092c10a47f191ba1fc40555077808e0aec036506985760d4a462c89d118916e62d685b90d9d406631b8281203141263a98672a0870b0c33d4f598072085278bc40705820bfa787c6350ce53c362168ee79f0e193a770c0771a69128639f853485bf0b7c2508d349cb30cdc35a8f59105d128625084870d3e3b9a70ccd5b091e353a6e4c46d20ed31d612682a0843709341a942138436006c1094a83808e0b1403648b78dda1d32251c18d06a50b7e16f84a10946425425082df0946353a413ce19091e124478f44a3890e122434f8f0c85bf128416f8a83090e358c34e8d5e85bf0b7c0c4806b008a011c03784a320e2160425088b7092231cc7948c750d323c942ad8581204a075c3b2875d06a63c3c7c0837b0e9a1aec3768f3b0c550b7e25082df1506121c6e4814b09420b7c541848704e237241f882cf0836209c3a58a73134e015c152482789420b7c541909921350b7e25182df025a371c78342df8942128c138904902ce064c16f83f11cb211b47708383022e202444e882705c2410a770c73f1cf10b7e78b82de9cb30b84770483fa04e194a16fc46d107e396416f9076a0934124818c5792061412625184a1209222da6d5cdab028e427a6d5cdab027a3962830c7c9101120c619b884f106141262488d608947128c2504f7d8f7641a43de4f198e2a144a41fc83f1cb1200e47688029e2f1cfc74f4f078282052c72c4ee1a09233a2749c0210195379e28986331efa) (q (ReplayFast.packedGroup 6 0x21b42a6854902ce1344038844f0556173c33a52e1838a236296fc73f0c6a42aa96ec48b224a402c90c475980f632fa1eac3d50eb14b6e31b827f070611dc3f688070f9204640079242a5b3146c09a8114a5af052c2b392d58a2a1282969cf4d1ef2045c131816723f54b46458864ea59f00ac215526789a2499a966c2bf0576483480d81d6a59711bc149864ea59310ac4468530a58f01ac0eb8045008e4092962d20d03ad4b0e42c92c1a02e193295fc583095d4af62db865ea57705f446c52b98312236295bc45b1f1122ae124830081eb0d6c07a40fb81b222aa079c0fb065e03ca95ac35d0e191136026844ca18f1c548635165809645928b4c0c901321bac1b79169018d4ace0c9812aa5631d4c33752af8042006c0654e9380723a4c10c52ad847a4aae7ed870ea5530124224441986e6106237ec6fd0aad221600b88849fe70dcc7f952a7825204941f0838ca54b00e406592a38042085a92bc49324ad4a8636b870ca53f154c1f48772a4fb0eb41d983a1157929ce5398a5912b20e4c4ae4a5994e60e5c1ce8a58946749f451985f9145d29de53d8a770c0a29f294ec28104fa3baa7fecffd00a929ce4ad8a570752298a535ca6b1516129c53a4a6b894a12a453d4a61a53a29cc530839314d54a7694e8a63073e296294ec3990756295a94dc0dd0349037e66988d519d1036e06f80db00454a665f1845917954a5e9378d42a52b167c22c842ca52723cc02a5291902a4a3e3ed8054a51b1c1c380850ca517038c0115239a4723e867d18fa0a5130a241428eb2a50f03840115285996a01f469052838082124c032526f88b2115c6a04aed876e0e745764fa380fa3e8a936d26f24d94a06143828b1b6949fe30089dea4fb184c2fe8b46a4f717ec3088615149d49e638287030cf149de025844aa4eb00e4062527395d226cc0878a02a4e32df4580839f15b9475e01c80c9018e0c348eb526fa4de49c430a8607149549c69378a510c1e2dea937c6110c2e182c524526da4da49bc59e860d169149be3048613167d49b65188a330c0a28b2220c4e50882144a935c63509161faa934c5970865499e0b38558a4cb01247c45263827e146c08a526190a6449292fc515091220ba92ec04108790e3e396838ea4b73dc429c52158252485409252598ea61532463c63d0d0a0a0433980550fba231a92bc041087549562c284aea4a706042ac5099a13202bc1cf8536a4a31cfc29b50ef8a3643ba927c88d0a6d210e4218890a49b202c448524b8fa60152924c103081a0762923c42b111a14ca922c17d00d5490e31b82689f830d7c7e052418a2a482a91fc6d50e1148f611985e6a477008c811822d06a53f061208fc108050f4e1e98754a473322c6588083197148de00b801f043148d61639233830e01ba918c2af04cd48be28a87eca45b0694915c04900d948a639087548b9b1bbc2e6847f099d489e1e583fea44b1bc480740f5814e03d21c7c11d071d488e9118a33145e17cc5165223a44618343008b3aa4472d1c2fb8b3ea4431c542c3850ca43f1cac1c54e718a2a39c28f8c42323e148762b184aaa4370fa43ba52198ada1a3c255451f8a3e193290bc7eb115e19428cfd19f207948561f0884ea42706240eb5211808a3e2a907c15920794836084810106a5482e23b92099ee214c2847c155211d481e0be81d2a40b1c04315520384960a64180520184f2077402a87c50fad47fe0c4806aa3fb14548cc51fb855601ba8fcc18103a947de20981d8a3eb104c18051f38fd621ca40bc817117147c682e8635237947be427812aa3db07740f751eb8956218443b51e9a12214e28f3c51b105d47962bd8558a217023c88551e3831224028f0c8770955477e0c4855aa3bb147c25551db80ee325a7b7c031103e3dba7b3c0310b463d8c7b3842c9e1b10842cf86991e1947660c9903ca3771bd48dd51d7812e0d4a853d0a70fd947561558266a3a7443408c51d1a282152a8d8c63710e2202c41491b0a39f3d9c0f751cd804602d410c518f84ea463a8e5c23905f545162489144a39341a40cbc19700d546c68d88114a38f18dc13a91c58c9e470e80b87eca38300c42d3842ea37f18dc3f551bd90c2219a8bdc42f097245ea8ddc20d1f4946e631b882ea36f18dc13a8264a36b0ab48d9c63704c946b68d6842aa363003c13251af897e44948d6c88d220946ae39b85710a7146a62cf8f0ca34f207c21651a588c623728d1c4631f1145de047917687c71cbc1f1876e914b229443551a187da0bfa8cfc3e1025144960179124a33b0ae47a5519b809a179c22351999ee211da8cbc5bd042d465624a8670a327169c7ab51918fba01527abc6351ead463e31b8f7aa31b12543f5506980d641a4036518b86da0c9a8c4d14f00a9461e1ef838ca30b0b141638352a30701c48c0c19703320d4a834c3e520d145fe0b3806aa20b159c882517d813204a28bdc08b001e033418a81f0a2f307f4011517782d6416e28e8114820f041c82d517589be0d4a8b9c63d04c945c6022804706a54176248905c89470644251516f82520644427516d825645ae1f1872f0719221600f821681ff041c07f8352906320c4442516980723e928b3c4b9019945960268352a2c7023c05551619426184c53e515f89ae12da8aec6350cd2193a8adc5650a6145662ee82caa2af1f243e351558bb2) (ReplayFast.packedGroup 6 0xac5ca805502a62f125cac17d06160c2401584210fa61f0401f806a95930c0c136830b061200ac2108b95159201543ed87d30f921f0401f901126ee31c25cacc4d010230ca5c9c7510a992e3e0c9806a86072f3c1818ba2959b020c5ea4303860600ac5df8acd175a4d8c09f88070fb22e361398054959b0c0c5668bbf06160c1c184802b084205f4037806b055600fc139915704c52b36566807f17650a16015828525223d8a566c303177d2b260a9814918690c0e5e7830317452b16082913c8b9306240374305813204aa181c30317de481418282fb05fa0dc42e44ac387ae213a2e4c30b06060c24015842100de01b41ed80e5007e011c1a987c51726310a182d20506062fbc56682bb057e2ecc1828301082610342e4910f060e2e545cb8b8f173209f43458a6894af1bd47d24305959a0c0c5f7920515862ecc79d82bf05761094182824906062e322e4d28f07190c16183830504aa17241b58379071a2b1c52b8ac9158a09f42fc8c5095870afc15d920506062b345d98ac3060210345c64ac3857e197c42782bb06062b0c1248b8c95870c1c182825506d60de45638a5715922b0c13e860518a14a3e360910e8b931ae436285c8971b2e34887d01b221d310e1818c43172e406a902c303251e2fbe1619043202219f417d82fd00de03941f483711e812e4638380e706a52b36181937f159a16dc901824b0cbe084c17d83691fbe0aec01c8bb3042a007c57e901b00d52bf63829204959b4dfc1819381159a0bec17e806f049e091c18183db1766060c0be901b1f222e42566c30327024dfc5d98afd057e0aec1858309005610845f78acd06021034035803f008a1f141a98b9390464db45c74acd860601ac0228f37159a1b041c64afd857e0aec181938102fa3e4423d8afc97232b345cb4afd83060624181830717de2b34180840d0392104c80d8b990ee62e445c985690ea62bf2566c303049e3cdc7a086b70e063e94566537f86064e04947c02b178a2fbc947937ea7030b0c93c90110cfa0bec03780e507d23cda9bfd36d17894df617d82fd06e209529bdc87b0955412624a9048a6bf1154216528f84fa051c9474acd860e0c145668ac70cce2b12947c7c9251d4cee206830098e331c40408c42a5ff165c399865ea39f00c48e752df82824bfa958c29525bd48060149200a1c300bc870506184e24182426c791109949f624a92b094b349f452c522f891248ba90cc48b2431191623a864491d71a2447552ed805e4d7a93dc51b25d911ce0098472946749ec519512d806244b2881c04b2205025618580948f870c2c3e148f184ea23c285bc02f216d4c6e1ed933aa4bb124c92e507187a24c6a773c18120e11ba6773842c8c4b1ba43125379917a19ca9bbc30706124dd631e82689eb33d64109536d8c7a4db29b9c451095d4dc622a905ca6df1f6c31e92eea6db0c1c184827d04d14dae3448670a6d322bc32953658a2a152a92cc7d310da15325f0c56524b12f3e015936500e62ecc5e78585095e11ec228846917ce10b42cf8be0979f4d940398bb300561084185830910a21f040208bcf26cf16149885363827e4d8a9b2c07717a94d8e1858307220d3f9e7f38678a6c316f47e1535f86160c1425f80aea3270a1c8c951afa01612aa63bc145235d307e63b8c1500ee307a9aec2ab00c94d6e1f282caa6b3114c7b653579026208a9aac495214d4d4e0598022a6a3136c23190dca69f01248d2534d8a2a14d28bfc049234545de01f917e825f04bc8bb534b82b247628b1c12f22c54d2602492b6a3970aac8e553478846145424787eaa68b145429b51cfa39e10b29a1c127025602640b2534189b6142a99fc515231946a621091a8a67b115c82e533b838e10628e9c3830c7a474a96ac56324d6221c96a53398132048a85fc04d217d4cde26e85588e831b6c39286490e8135f66cc8d7ca66b14fc07d40bf8dee02fc8c553338daa1834998c3650e154cbe1b286130e214c661e89318a65b039c0d2484d86c21b4c1cc872507fe21343a0532b86d24ca63788fa482bb02ec0ae483390660e1a993c38319b94ad670083831bf11b6636c92b4a64b1c941c3532387ce1dca990c7210ead4c7e1ef867c8c3f187c33c531d9ef23d34133826308ea003c08c4f479e8e07c298dc7290ead0ca61b586f5040e0ca298cc7290a821d5a98bc46111b94c561b78326a6270dbc3758fa4a1f30f0477187d890370aac17f47cb903608f212fc27b0c7a0ae487c425d84ba097c3e550a185020152433c85510cd23d61ba87a911e941960be90a120c94c4622f84aea11b19d48468548a0c3146c1c192ed20c248c2987c3f30e761e82986c4db0aad4c2e0248022a613137c2f18352a60f146c1c192ed001e4b4a978c3f325e148c631e9230a60b059c037530380922364224816709a2152a191c36d06454b8e024887b25c6231423a866ea603010482e52ff870618f484f52fd891615b439d921925f7424429a52f9858648aa8f9c28f00a93b7e8f984aa9ba3374413e8ede96271e2c5894a01802e280297bc01f0b8e112a97ac5910bc94bce076856103ad4bc639d83be88e711c4008847325da0e0c40492ef8f9209a2976c38302820462975c09d02f60492974c36b06454b9e02488dca56318f495852e58b7e16c4367509580d601b40b382ab21294b8e43d8873118a)))) (q (q (ReplayFast.packedGroup 6 0x46e4a27944d1a4d513e92f8874a89b214c892851b2897332ca24d34b19c1511e5d18d2aa88b178c227542d8b9e50b2a21c099033d457e04d915ea8831c54315543f82ce1532a1ec5970dd150ee0f28594a87318dc13a8650a85312e4952507d84c609941c2863f11752e8e0428d050d3e10845d18d07091618d483e9125198e50a425585631a0233e4145873f0ca222bca0f9437a6963372a14d125198e18d4210887510e6507c66e815923b2497c680507d8c6a122c34f885910a221544628877095615842b18d01283e33740c9806f18a350a42ad4ba39a0a1a7c210863704ea50e46639437115e405c7a6887b245e340467c943b1a06341431b869f26a20b7c3f584ab0a3615846288cdd20fa05645d1543b84ea18dc78693f700060aac93d806f03263372a1bc2750c6e50daa1cc69f224a216480b94378ca250d639f8cf8a867158c6804f6587e63d92a18d0070d3e18dc13a925f21b2194468a8d1d0e664272a17c37f077d50b626d844ea85718d432854298ea20aac339517d8ece1cc2454c0210431174e0ac917c8b1b163445485d2a84f32540428c90a84b1f4446f4f6f9ede4ffa9fbc69927ed508e0c988d8a28314748a09028a84318dc13a918f1e1a22bc0018f4d25b1507e28d926aa76f4edc255541d90b2405c32a53dd8c6e4f7437488af000a3de48db541b8b4e473aa0cc51d23a5505e2d393fca82b146c93588aea82700c42d382870dd150467ed823ea81f0c3418882169d97121c2448ecaa5d307fc97454098ec25022a06c031224d502e40192d8a81315e43de4f5b80863d6aa03c43d087219bc021926b0e4e150c7ad540581ba0d4aa01c85d20b950062e88b4487c34bd45a240e181c20f829ffc63704f6437a9fbc59f0c6e09d49fb80050dd14ff631a86e8a7f7146c9fcc14125b504ce28d8132a7ef463c82891b6a7eb12242b584aaa7e70f7c165539f8c7a4e7a9d0c2752742463a9f8c02104214fbe16388fea7db0f9c1ec87b8a7d7114c5e953e9832601ba9f3cd1300624ed62d38287202e18dc9da93dca7cb0a2c82c4fb584ea1f246b0923106fe428c7da8ce8a147064c85153d7884e14da9e9c2750c6e064c9ea920f19a64f5c0a293d2a7c7353c9f0cd5b0c6e4d1a9efd18f1ab94f7613a8f54a76b1f2440a91ed05b6437a9ccc085176906ee9cc93b5037632729edc63723da4f6640b8652a78f0abc33941bb9abe4f1c69281bb19fd4f5e3998737213a358a9eac193241e12fc66941bb9abe10840dd93cd99d2146c9e6503b8c6a1a2490b4f6585161a7439c903b0ca106ee0c9920f19a600bc25f8d3505161cfc0a2863727a635843448651115e22cc45a8f79210e3dc47b28539001e06ec05553d3a7a614e4447901721b240c46b153d38ac215c42ad87611ac54f468b5855aa79f34d41458834a79b34d416f8132a797221c9e4d2d71a694f1e6a78cff1ab618dc9e2d3bf1a694f0e8cc92d6a3fb47f496b53c18a3a44329d3c2870c6e4e9a9dfd347277b221c96b53bba68e4ee628a8567028a433e25f90cea76b4e6422993b4a76f49ac439509d8ec2427210dc24504354ec604e812aa74f4ec49d353b5989a021469153b38bb63e5a8c9c2af04ea464a9d8d05121bd4ebe80b8652a05305ac28e854a906b4b5c39f9028826704cc96d4337906a0cda9d4c14527514eb63a98b26a75702640ac80c6a75312fc88251d18a2a159c8e853a58092112c2ee935aa3272f3c8289192a7334e949cc53a78b4e0a1c32753a588a2012422585dd25ce4d6e46c935b24554e8e155922aa74341447b2539f855e19c21f0c3e10242067a9cecfbb273711642298d52a7334e649cb8d2504ea4e6a9ccc45927320214694539b9a6a2e546ad8d5d08424e5c9cc8d250b3e1a640a585150ace411c8e3539999fe116468153979abe11646b65395857e01bc1ed82fca2f3083c8bc539384263f7c1805137803244da9c8c30d062208626ccc249063e084a6bcc0511b3235e29c7c165060a05829c6c02b027e4e249c5cf7300a9065e0228196a713146c09f8534a70f007409553858e061c1c0c4855ea70709f469e518d80724e0c10992370432090c124918d0622443a9c1c30d063e4446888834f20d3011c834537f857e01ba9b7c04911b2060c834536d8e0a1c1c024844ea6c705f40934f63853216dc1258afd04260c347b14e3382a6053c7194a6794d212a45335291827a0534662528f80aa23cc2155205805604f41c1936f00a9463615f818700d145ce28d851519d54216892908521dd45be24584871aad455e2b1856d1ad544f62098d3e9ec73d8c15d82bf221e43e6206824f06013d8e036806f05f601140c38f369d4f121c2448d5097df0b0c2e492350cfa2fbc17e86c908260e2a71bccc718e3449447990b898a315b46844c4d88a633f2621c5530aaa143261ac5630ada3a9a619c1dd239d30b60a78e3697ab1c142274bcf83ba45ca5e2c14922092efe245868d09552eb613e8d38974702648b7903c825f334c674812f1ab52e662448b978a3a1faa5cac4511aba11549328d4e9727356c6b08acd8a2a18f48c64ac98a3a05ac08b418d80d606348344303979e0c0c5d1430ba1f20152181c47b06050c265c9867c86072b345df8ac9060609b45ca8bc506160c24015842102a601543ed87d30f923d343e09363007e40449b68c2c972b) (ReplayFast.packedGroup 6 0x34b4343842120ca3384a0f885110e64494255921d19961584693810502b606240e94a6f9a5648d45418bc31782443c8328ce10a360cfc5e08bc3241a108431b8a6f1a4e12242b1944f173212ac42886970d363db48928d291a5e342c665821b0e36409418f837c94df062495c857b03a6348c096848725b6347a173c2e714de3f8463a53dd891612248b792b91ad13f8634f842120ca3f848b993dd288f1224a2353dda8ce122c6b44fe1a0ca4ae48b78d5719ce146c13a903b0e7e34ca63ac4211aaa35cc95c86931ace2a9690e8acd10e529be1738aa50d3e10845378017006a47fc03682ab28a231d2537c2e7154a3f8424482df269e4ae491582ab14dd3f8683282e7154a1a7c21093dd1fc25124a2d4fe185ce2a949ee90650a763f82552ca83246a2fa45f68d5528b2443c9a788d91ace0cfc6b6816702fa1a94677921d210a21d466c880310a65034a2f8d1885cf0b9c552869f090e108483294632892519e34f84211ad233ac31a82af0a36507c13a90cb10a221cc81d8005095614a42155463831215ec8ff85c9008e0b2ca18c3e70ab52a96173869f090e108455293dd002e00d48ff806d0556512463a53dd8d3e1084a2490650d3e10849ee943122e634542d391c6a8632a0c91a81890af6065c2e482ab0d3e10849d3943117762ef443a920d0956075c2b690251a394f7683284210c6e4f748b987eb115e4f9469b53dd84ea10840c4857b0b920aac9ee859728c6519638387030ab9518e8328a83246a518c082920d175e2eac28d813b25b62f1aa31d1ff003e065c2bd8189246a075ca308217049a086c20b86bf0d921d3484e5461950648d41868369221d2a96173869f28c2005c01a8aa500d95186173869f090e108483294491fc31a7ca2d85c91fc22a961558aa4a8b710846b291730b3e471a7f0c69f0b920aac8ff801f0af60624541923504ea4fdc9ee8be517c6165c887920d1f023f8263ad3a71a292a969d393f71a2d29be9fb8d6494530a2c39f865485cf121c210945b154a0b9c6b986930a2a48748a2887485cf2fb45f492351506443c19f856328c221d425582e705de0bb43538d750b0e40945378c751451518691a8be917da2a0c887880310a6449466c803302b6419402c8cef067e0a84a2fc15b17da2fa4845945f1a752a96a2d8435084a35b423586a528c235cc2e88b450bd609641198a3105b22a92a30cbed17d248d4541910f067e487443a880310a644948968cd91a32056c832908b1a7633bca2fc08b24f5516e24384211ace06242bd91ff28b235cc0cb804720ca33bc28d945b020a3364892914710a1516e5f68be903ae074c812815b1aea4b7466c54598af606245f68be9246a2a0c906819703ae074c81281571aea1d2c69d8f9119de15b439d838315f5504e1c18ae89867168c1378c32a74b504c22c945908a2516c9d28ca0a8bb20bc45e545b884a3e62a2cc451084a3e649738ca0a8af46e444a4fe19fc2075aa09d4131929412e3b0904aa8431cfc0a08534a827328c34f9421192618dca09542199461a7c0dd842128423234a2b80491936121ca2c9449193d5166023801f007206ec0828b9d174206242bd85c903ae0f64887831f1f020a9410854578d3e47fc64f94518912512628a9447a43a46e443a5421973a2e84892885110aa217443b921d193e06242bd91ff032e4ae42e4803f008e326c24384ab087615b42688ca70aba40941f392c4a43b122490e53e390b2405c8c751afa35e44929eac51b25b54f4e1ec84169c331c042884ba387b20b2a0ddc1bb17463864a2353cf885a4f367c38652a79712e421553c58c6a4cfa7aecf5d08754f0631a84910fd54e8631a8491105d3d7625e84bb1eb93ed69a58ce89c33386442c90171a4a357c7da93a11ac212542488d5b1a9e45fc9ef53a1a02e357c8c793ca9f6b386442c88511abe349421093a11f6a2e4a9d0ce1910a2216480b8d5f1a4a4e848c78d5d269e4f8a9d0ce1910b2405c4288d5f1a4a33fc2108637231e1fac6ae93d30a3633a270ccd2519fe357c9e08e19000a00bc9e28d61092a12446ad8d4f22fe4e846ae53c599a611bc6af8275278a356c2478d4f269e357434c9448a78b357c9a58ce9278a4f2e6ae934f05bd4f169fb94210556059c47f82de9c33357c216859f1aba38646b084950922356c8bf8d4e9c33357c216859f1aba4f349a78e18a783357c67f93c108564f146b086350d124f549e78d5aa7834f046ad84210c6e14543f593caa78300bc669934b19d210840998d34825f356c67493c1025d4f566af842127aa33a428d8d3528970a2c39f903aa78b357c216859f1aba33fc9a78d4f0c6e4f349e28d5aa79b357c216859f1aba4d3c215842127aa4f32a24c8351a69511e5d18c9ca84f0f743b9515f898e457a5d1c1bb284e2e8ca23944919ee34b4343944b1a4e4fd443a888928a1512e2458687084215bc255887510e6214ca0f91252895514e0a09306a893511c5d1944919ee514c6938637009210848d28d290d2e5156a2793f4a8a733dc0248421234a34a434b856f11b2064c67081351a3e09fc8238132a89b4abc10854499746511c67b8d23289a18dc24394491a4e4d1c4439451a5ae347aa24c4210ade12ac34b869b1a5234bc84e873324b6332c68f81332891496e89284bf028a496c42b544d8c6e348c243842110ea)) (q (ReplayFast.packedGroup 6 0x8e44718caf052652ae0ee941aa953238c2098077195e3db442c82ff0f925232a4ec2951a69412e2cb865291c7412c47150558b1212ba825c4510c865272815c71522393d46427916b0f75238e125841311c640ac82a802b0842412c03b8d6118e2529c31a849919a612e401c810511ee33a409f851b1ea1412e209802b084201dc638863719a600e4a5384b90b0e412c0828d5b11ee125c28a8ce910e204fc8c854a7805610aca52c85b29471f745cbcb9700a940ae82a902aa943054c949549f829a32a2815c24b0826238c65c802b20563304a48c68719664ac60a992b0a057092c209802b0b0e1c5481587330c6e4f3c2cb94912175524ea4986ed0c65527620985870e2a1efc3de872b049618cc2dd874ca93708e48f653cb90aa4f2aa4cc5bb0de2084aa4bc5d911ba18c493b804d0e2e0d4ca4ac2c10ec619faa49c6330c6216442e55491a2b21ef2a47c5a70ca5523615593fea9170e0c09e931d2495206e11c881a8c3f187c3de54898056216c3ee805510a2108431a93c10a4e4f3aa43c149212f1cdc84b54838e2a18caa3fc4bf19b53c662c18f188ecb1d943de547ba0162efaa14c68727f94d7e015842d259e165ca14514f80aa165c8a7534d87da04b40e851958b9e18ba873c567269943261c1931c9d9718d43418f76972f054c69a40679d96019c69241bb8056167c9af40679d9606ec210806728fa4ae446c922b1abe356c0be82ab051a33a428e90e70c6a1a2424a8b97105e22bc45e90c8a1cf0a3401590e711721f748ca8054a887161c3dd53e78e2a161c3de5251897e145492850c99ef643228cac13d1a6943260248d5d219245fc2e791951ab54f7e04b9442a1cf35849a793dea13f173c86440679d9606ec015842128f60a34033947d1a9e358431a8689213e22bc3e98055025a42e46698105027e43646748d6302fa439a84fc4910c6a21bc628933f1ab531460c4857b18a21722829c09510d5019ea3d8ecb28fe019c91a8a8317b62f5c906910f1a26353c21093e710b218dc7b691c108a23eec25c871b0a2615ec6ad8515091e1fb2033d47f28f63b2c0dd802b0842019c91a8a8317ae2f6c887833f1a9e0a3431b9053003a422c096815500aa34d416f8ce90fa60e0c84f5053a3fe01ac0368d5b02ce05f4155848f19d2147409f91b081bf1c6c1be4067a8fe06eca3d828d1d9648d45418bdb17ae334c887920d067e520c06f806720a6358c31b869d051a00aca42c14f0e6e42aa06fc5c901be01baa41d1ff00d6037e6ad816702fa037c28e8ce8a903165c314547f83763b2ca3e41078072041aa3ec07f19fd51ee7658d5e9ecf07747b3547783ca008aa3ac30d01953ae62d3859f1d714d6e30689d69d9706ec2108ecb08a21164229935b1a4634ac694804908963e249a785cf1a4e34b4343863528ee51baa39c8c524b1519e4678754a4b3122ca3350b38e2a5022765c1bb26b651cc69590b305022f0434b8d2917861a1c696869b1a5e41e4693934f1d961c542c3802b095248d4541920d221e0cfc208905303b21ef40b3817d025a1d4467080550a3a4962859c1bb26b651cc69590b3050251d46968635009200ac21091a91a5245fc8648d270b9e51de46c922b02fa0aac6e48ce0a8eb4d3c694828100564a5442a887710b61f7442c90170b3e46a42379474a1674d6c0dd94731a56348ca3b8d2928f634b41408635090e00ac21090b3259e216442d8855202e1f7443b865100aa14b425550b38c6a121c859805521561f4c29193c0a16742cc43a852b095551ee140923517822f0c541910f241a121c015947d259e3db421684b91a16165ca3d547d90b621543ee887700aa12ac096856103a607640c4841122ad51ee91a8bc317822a0c887833f04361c6c9068487005651e402a87d30faa217443a84ab0ac21434268843b087200fc2e791ff2882349c2b48d2ea8f3054c68f5477a6b6348c24381bb1a5600ac2cf929510b2216c42a90170fba21dca3ac4ab050219542968054a8e74d6c0dd946f810233daa34c36906a54e8e2d191cea3531a5c8d4535b810606ea9aac71b0a21438628d90e09b9314749aa42e78092112c915823326b506ee0dd946920ca0b9c6748d2505ce06ec6af84211a6a372446c82df27f537266af842102ce062469a828b1ab614740a092db05be4e8c6e4546d84da01625cbc495172d48c61c19230a8d7056c062546985ce32729eec6890c6a44947c393e4a74b1c6c31851598cee18aa173c1bb08424e94173845108b2114c8ac90651a52348c6958049269e4ae4915844b22e634b49ee82ab0b9e1a1ca2bc635214d4e5ea27924d21dd4566a2b845308a241948ac939700922364915844b030e08cc16554678c6a19c29cbc69f0842355c6738635283e22bca365159a8ae114c9cb8d550092236491590c9030e4562a2bc45908a6519c228906528d245cca3584890ac61084a2b946ea8e3409c32a546f8d3e108431b922f202e51b69f28d32a8af515c981546b9aa24d3c6b25469a0ca2a0c91a842103124ae42bd8bd319ce2f4428d920d03a604b416f92db1a65519e9cb934f1aa9505e3439416a8c74494446944ea8bf059c46c545b82b60762a2cc06b003a03141b481d0a89f146c25f813b0a65414e2c390529fc30c7c0644c75916212aa537d08b063e4a8a173c1bb274a0b9c5378d2b27ba) (q (ReplayFast.packedGroup 6 0x1f4c80b88410fbe21743f5904b008253845eb8bdb0c5a18cc2e785db0e3610fc2a29283055652f417f8f1707da0d4c04e817b25d604ac096942e8a8b13440b3854523ca356aa70c493092e353c9a88d5aa1bb17648d286310e3653925cbc06329c6018c228861f08a652441258f9b0bb2469486e86310e0e1c6c03b8ba51e2e459230fc61f0112358c140861f29c22e5c3ed90171a6a1ce4a73c6370ca553967f39164972f187c140802b172d187ea7280770c3e018aa72c07700c6114ca488281011232bc65b8cc30b4e1a6c31b864f115e3de49ff82ab20655246a488089005652faa48d4dd00565242a71c0770c3d524603b9490a9c3169c68954bf9a6a52fc6b154df90ae1fcc05854dd80ee3302a6dc077195d536634186851e4d535e37a918aa9ab11dca67cf710a6d53160c58558a3431cdc31a84210aca145499f920b115e109ca69430b8042041493a4063811200ac03182810616167c216885b0fba0154a67802b0b3e5312185c28100c60c2c8d054c18c6e358c34a8f76a34331c466b515d80ee357286dd0db22493f965f28fe480c70c2c044802b05025354031859f085a216c3ee8055299e00ac0318f558b3e10b442c90171ea9018e6b8873700ee018c0158d391aba530402a87d30fb23d347b88e711aca15fc847810522ba33b417b91a080c7190c01584210c6e535c096815500aa1f4c69c8ced0a36522c03187eaa9af1d2ca60896ea9ab0a04044802b29aa167c216885910b6405c3ee8055299e3d5634a8f54a9ab0c2c65e500d8b0a4032a69c6350d0a1932a68c6350d061932a62c42d10b2405c34a86550e725312a67c1531a7d533669a814d1c89532e381867ea983054c69c54b58a2a14c29f0c5a70b3e345a00dc02100360332185c2811c160c2c04494c106164f8403b94b51a254f8670593e0a2ab11848aa54c98a2a34daa63c099211553166388ccca7c30c2c04493e1298200ac03b8d35297f358434292b0a7c30c2c04494c104960c2c01580771a6a1ce4a5f94c3020a4f84a5ed4bd19d14f8601c802b11ee423c25c842b10a24f847ce54bf849600aca5f54c398e2334aa60c0771ac552fe9e58597292952f609e91a08617382c185549f8afe12baa4dc5a71eda216440a87c910374ffc40d91ec9c1711a492a430b85020c2c0158051293e382c2d38f6d10b220543e4949aa93f02241858cc30d3600ac65785a7283b18dc3744ffd8b4e50747b6430b85020c2a6fbc739029a42aa185c30b01123ff46388df6a34301543ed884129160e0c15591a1077d3ff60158cc30d3632cc39c8637293e42aa185c105049602240158ffd1c4a34d439c94a1061537f60a98054861700e4015842b26be12e418a88f71bfa04f41c1830aa797118c8aa4ffd9ffa32cc01c86370d3604140158739259619449e58caaa9770c7c8b254b990420992a15c685285552de03b8d12a96b169c0158637279e1ce4770549b9c16526ca5a53fd8d0a4ff2a5ace0b0c865234a59c2a705f552c60a68054a79723dc9e588b2a5971ce409e90aaa32321d480394ae9ffb0224661487d90fa0152471c7010e061ef20f9c85b025a4642044c1f30112104c7fe92cb08a2115482a8d4f0c6e52742c3859f11c62f6c5eb859f1eee194c341873329523582471c02b116622e442a87dd216e01544718cd2a9531efc3dd87190ec64594984c4492612112a965c08903e63ff496594a8a91352240ec52cb850216242cf802b085a216c3ee841300aa04b40ec90550b12104c31b93cf0e664b2aa54c08903e63ff4a4e859f294b00aca4bd4a50859525631b93cea92745947c44ffd8502524c6ae8c7119ae1624209802b020a07648ae812d1ff945760ec81d7025a05540b38d3922ba33b2a49c45120aa3572a44c0dd03a94b2e28387bea2bb0e0c85e48e3825a40320f9c07703e51fa638c83528c3f116465e451f8c6a2efc28f926a83e7022414081f310b2405c65e86970c6e3dda0f9c02b252a32f2044c8e32952022414085870c3e1fa422890551ac218d468985a70826190c015842522ba470425c8d350e2a524c28987bf047204143998cd30ca60c64459881303e5149e42c885110b6405c3f587dd0ca6149c02a47e98c3e1fa482a92cb1a25457642c87c922951fa630f8413005610843f485a71eda2164428885b202e1f7c42e87dd00aa04b4a4a81d903aa52240b380dd24ba4a0c155915d05fe2fc45f986271e6e0fa43de54958b1216046b093c51ab552260158f6d10b61f7402a88510b4e108496584611aae18d424c93cf0a4e1faa965cf6d10b21f248a58d608c3f0a042098643084a187c228905517b62f5c2c3871529261ef412387631e6e483428880e703ad23462ec949724ee525479b461f8056234482a861f1a252346015861f0fd311a4689461f8b4e3db442c88150f9218dc86f91ed055608e485d4089a952238c65c8caf0b4e0a4c82a845108c23db465b808929123302044d4a919721624209802b11c632bc149905508a23db442d87dd00aa04b40ea8167059e069c04487e911a221444368859202e169c2f787770cc21aac37492cb0caa187c23a852d0ea21d842a68cbaa95301dca5454af8c6a1a1c32854ad8c6a1a1c32754938b0e1c54a4987bea95352a422888e30826190c0158425195e169c14985870e2a1efc399949304724f6aa54c0772952) (ReplayFast.packedGroup 6 0x321c64488ad221d2fce0318ac5103e0a045f9858920aa104c15f82bb055600ac0288f511d7244742838719185e075a5f9c81f0c3e35da562c81f1ac200ac140881f158a18dc8d48d6e958b207c30f8ac51852092c85d8d7696ff39dc80d4ac5903e0a0430f8063057e30a46bb84131c9a2dfc5f98bf100c6207c30f8ac51aed30be0be8183185e522c62b8c55203530a640f82810c3e00ac6bb84132936346a40fc2810c3e018c321802b1e2e207c2e48c2918a201b40378047030e3afc7978f55049239ec2c488e3221e1b2490d8f7c9eab018c30f806f00da011c75f82fe9e5f018c30f802b05023c5c614881f18a201bc03680471d7e061c2e4922b05fe09541bc8f2f0b124472797c02b1e2e18d421088f31e2a10b424885269d7f104c2068e7b9906321480d4c519852018c40f85c924560a0441380630b9239ec0158f1708423142614ce0b1851391620990550b120bfc313911c9853018c40f85c92456209c722824b2176018c2e4861f1a7e30a473dc17d00dd30a62108d6b185233ca722c063103e48ac2e488270502391420982fd00a2190c1534e458c6a187c01584211a3a169c2938f6c903f00ac1408f170c3e018c321805105560aec15f8e7b1c8a207c79784130b12238c7a88eb9223a1c6475f4f2f8056320c642910f18e209247278103063e34fca50935e903f00ac78b881f1a2d3c5e31a859f0d061ba2789cd35291633a2774c68729b13afe88786c90eea3df275cc1892426428c8524e7b9c16391273bc58711c53936209824b005647fc0c48581002e07545de812d229e503a722c64300a210942424c27959a054c9254c25975e522c5e34b7f8e2e447a562c4130b0e4b3240fcf6d103e2f3a463c41305f9187e30f8ebf00c62b143bb88c705862a0c91a922b0b9219ec33e85e90d8a0e2a463c02b118e0a045bf8f5500c62b142108c251e5e3914915806f1e2605f42478e850a3a309c7764e45958a320463f806300560aac15d82bf221e0cfc776948b18e23a147268e3182aa531a612cc7f17792dfe14088c700c62b140158685184a17245bf4c2580564ff42cb868500c6187c5628c2516ff4ac45bf4c25857e0aec8ff81890afe005ca3291a104920bc49c8910e96ff00ac9fe859f1dd21254a5148c7958a00ac14088c70d0a30c439b9494918f0a04562802b118e30c4a0e48c780564f849fe461f918e11446128ac50eee018c0158b951ab63eec46c922b0092112c0c382c31e761dcc6348b7f0b3e3ae430f8f2498d31ddca6c86951e492dfe5bf87531ac1231e6128ac500c6231c1618a83246a48ac7188e450d2a31ac634910f081a392612482fe9c8b2b146128e49118e018c0158e450b3e5072722c90102fa39dc31b904a9c6310942358e310d2a3572463cc251ac22b146128e4900c600ac31a868527fa167c69a8df7259639144538e768c3f31a463592b924564dbc78d82ab04921d4c24a861f118d3926a4e8c25958a018c34d8c2518cb114c22c8451084a108494c8d53177a23649158049089618dc6b2817d05560b0c2e78ced1b9235ba612c28118ca392434d8ac500c600ac5f88d6f177a46a494a8d6908de3092724c48b294538c63218425083e4f8459e4c6580c60b0c2e4922b1d4e24040be8ac50056108431b91a918a335946768d3918531474613c13d25b530968058ec098471ce4a154ac59c16018c6118ac51ac22f5c5ed9132958b308c562806300561a6c612934f11b205f4140863719e24b2c69e4c2588a6355c9f58bd12265308e562877700561984a5f80630502122c34286350e6e50ac457886f18a23c5a5dec5c9057e15ec0c4946523fe011ca174ac580c62ef4125828129c21cdc6388c270aca14549c694c1097230a456282c312024044541923505fe05f40c181c3003a30946118e2e958b39ec724815501322b12614c51508421a6ca234c2780c62ef41258281258a5384632828118e21cdc0318bbd04964b14a70856d271a35a4161890120222a0c91a82ff02fa060c0e1801d1852309c8458e309847308c8454c6598ca3c7a962c02b031215ec2e494cd258a0bcc2cb81d503e610b2a70c28100561a1495894a3091634d2956c36525594b168ff81890af61724a668017008e519415f82f3281e4b12a66d1ff031215ec2e48017003e011ca3282bf04220c34a17d20d221e10349094bbd80561cdc1408bbd0b4e52525dec063050250bc5de8d1aa98300ac96454a38e6e00ac21086350d0a50ac85588af11661fac42a8525085552462d393cea85f1cdc01584210c6a4ff4342942b0b4e42ac4579017025a04fc99f887b1a2a48646e38e60a34347fc0c4857f0b92065c00b801f008e280415f940f042e0d4c179836d03ad412e9658d3498cf0b0c2e4923524f2412c33e4c65858617246338c652265412e89986c907152ef65de8bbb22653b062b484aa91e7169c2cf8ec0811342e447990b680c702240318ebf88a24952415c1811fd50fee41583fa9863169c2cf8ebe985f30bc61883529e2f00ac34292b11bfb29bc69b4b97892e1faa40dc7c9102a169c40d4a6f892a46822a2c737285502260448b971ac62e5c1408089005615146ae94c1294622e230fc33b067a0cfc6348c6b025a533401c8a6e8a8b018c228861f172e5244140802b0842092c65c863717b62f5ca708d350e7243746a78dfd0fb6))))) (q (q (q (ReplayFast.packedGroup 6 0x1543e987d90faa1fac7b888750b1e14d490e872310d2232c6598c2725971aa4962c73b1ce14a4e2bd9340a50f068465c524b82a632ca90dc2ab2915389e2458e26a427017c8068d6ca34301cc7be514f8aee3faa73dc27d1cf540368a7900d1dc1459e39d85389dc3017c7a88f129cf739ec770514f80e63c4a88fc09902aa031288ec2791a193b8667c8ee11c1634e2852ce0b209709e467a500d80be3df67058d049dc33b846594f5584f252da7a8c0771abd3cbe13c8cae9e27017c65f4f0183e60bec18083d91f16106275cc19520dd3a2642e85cf1ca300fc21e4dc986a6044417f8c8787ba19f263fc37f1d11044615e811098cf0c4ca3a481f828601523d6c57d095d0d6638287010c6107ce186831104210446160835280bf00ac1ac805f0b3e10b442d87dd18cd017e1ac881f00560444140805f1a72051c02a87d30fb23dc47a68d3925ae4c1c6b28ced0aee064c9e890a280bf0a0440f835900be018c321802b00a2092c0f98c7f00aa1f5c42a842d0b2e059423484af0c6626cc32489b70f5a1d2a63fc143028e33321bdc04507b60dea0f9c05f02220a041ac802b029201543eb8855085a165c63f82c303e531fe1258afd18fd07ce40f805f022200ac140835900c6052402a87d710aa092c216859715fa1f6c3e48e5100720aac15d82bf236639dc0ed806b250e07ca63fc06f1b9201b21acc02b18fe167c216885b0fba018c140835898ff017c40f80630056044468182810c6e38dc7288cfd19f2054c02a8e490fa64d1c680411180c6321c140811118fe165c75c4ebf98e232a263fc02b18fe10b275cc05f05020444125881f00e6190c0158cb302921cfc02a846929061f64661874b1ee215c47388b370aee32ea744c315078139ee0398cb282230a0402f824b103e018c0158cad022201543ed87d30fae405c42e8855085a165c67c84690c5a520c73d8d091846341a73dc5cf0bb2497467e411180c60442643cd0300e632f21e6c57124b5017e015805f0b3e10b442d87dd079a319e1408c6680bf0f340158281190e207c02f8281079a00ac68b86371cf648ac688814900aa1f4c9a38e491a2939ee40f805f00560b0c68d8e7b00aa1f6c80b8e4d0a8a347273dc3cd028e3432419cf3705f50f36031802b19ea0a4c7b6885b0fba0d6602a811182a633e202fc02b0222167c216885b0fba017c744805500e6051c6594111859e00ac744805f0c6e04442d38f6d03ba3dbc9e7885910b6506c7b487c90fba087c1ac924300aa09041e683a50e4a04c44198818822339ec02fce8900c600ac2108cad19ea3db442c885110b61f243ee8055025a07749ff924300be0dfc3e0808b022204a466e4e8980c60a4c67a8e7b80e632ba6e4c04705fe0f6c73b437b95fa37220f9c24b0072503c57e802b1cf60d4c04c831f28ee1b8c315837b26be07cc93a4e7b80c600ac0288039204635e40b0835300aa0c7c3eb821710aa00848b3842a9cef00e4a07801f008a3c02728c4612552236407384af0aa2139c91582bf033e01249b680390132041c91d4e4d88d24afa724c4691c8b15dc257430583260c126e4cc57042d322628a948698af0c34a34481f80c600ac40f8c5719fe35742cf842d10b61f74a4e8c8898af207c14080630056315c31b91a898af02046814c518af243d240fcc5100c633fc62b881f1ab600ac69a814700aa1f647b892d6991301540a38d34990f3db463fc85b0fba319e0a4805498cb0774921481f903e31940378c51103e018c67f8c570056059c0c98ce9026201543ed87d30f923d345bf8d3498cb314440f806319fe315c6328d1304962f5c5ed82bb057e319c0cb806b06a631fc18f94c298ff007c00b802b042e165c69a842d028e4a4a633c2ab0056064c7894c6580563db442d87dd00aa04b40988dc719d1315ea4e8c518102207c140806318a2315c11c824b295633d262bc2c300c62ed45dc802b18ae30bc31b901100de0bfc00f804507b63e2c1a98d0906d21a6c37480171b11315e161864300a252ca62ac19319c531460318d070d0e00ac0318c31a56233e2617c04727652dfe1c19243001e044a40fcb7f103d30a60408d0897e701dc6614b7f80c6068240fc0630c3f32e40c1c07319fd018e03181832456207c228861f16fe4e6c7dd905515892dfe7058063030648ac40f861f0c860144463841305fe092c20982a705f9231e6b184531ab1060e4638063057e0b0c15d881f08a2187c92a8182958b35c422a8d58830711443218ac5172a3eec9b688d90092112c0c186c30bce0d4c35d86c5081a1dd46b185870e321d343dc4ac588b231943438d6e918f207c228864300a2109446390550909231e70580630586207c30f8637118e358c3438d76918f0b0c1558d6308a210842298d591aee4ae446c8049089635ac0be85cf1b9233ca456c17d0255207e031864300a2207c1618a83246a48ac2e488ad0cf619f493c85e90d961b14887838b118e42ec12482a6915b018c40f828105862a0c480802b115a104c85d824b049e2dfca4d8bba915b018c633881f8c3e018c0158281103e2b145f985c900da01bc023817d030e22b4614842d0b3e30c463f8c811d7e39248874c2990b61f7402a812d1852104c2c49055223a141c0ec4c29825a321c6448e89221e04dc206900d1ca122b6037818700da011402385c91c8a) (ReplayFast.packedGroup 6 0x52866898cf50102324a458d21911621512a4dc4670c5951d6470923ea0a72efc43a887b10e6231442e915109a21244211863d228a2b34337851b193e1d4464781930abd30c6829947508fe30c2a4bcb8f1a0130c66188ca30d0e18d4648842302ca325c14888350e7e327ca5788af283e371c6474c31a92a00a43438081186152560408d04a8eb414ca3a944788fe357a5e7d307179e0dfc1c182ab19d2064ca23547599fe327466984230526207c3e993c119a6327467f8293103e1f6c3e487d30c6a4cfc28d8d5b19d251a60c981dd27fe490c155837f288f4e1c038542b98ba149a829cd4319f63d860408c9890c7218c44c85488a4f149c8298f60a3970dfc9834fb584ee3ed2829c4831abd3d866a190531ec1439e1bf90a2a0d3064c9c791d8a0a7327467f81491a6a47cc3ed87d30f920a3c2118661172621a49838ce906fe0c127b0cd430062334c25f8c9d19fe05246698d3502ca0c648f987d70fb2421c7b880af220a022c0478d5b19d2064c092483b81ae414a1dec83b077937f60ee88150f9207b48e58bce8a4f41a42938d131bfa11f46494dfd80be114422a8d17257e34747248a6f1a29149e834852708fa09ec6fe805f1ec137f6248845108aa37f46508c91257e39242578ca7193e158439b85450a2a1d4c45788b510da3dc42a681a921cd37f622a84510b4e00c4a158d39257e39246fe8d3ea85750ac3ed8153214150ae0ee8635202e20543e4865303e20e7c9834fb587064c1a7b0c5a7006218d49e7881b8e7e325a293d0690b4e206c67f85271a6a0a4431a84910846052c39f8653225622bc6ad92df1f69149e2d380310c6a12442118c9d05260524293805523821f6c3e990171ec24f02834ccfb1a1e350c23e9068a81f503c6985069a0d23262a0bc2ff008e3e2aa07c13319c941a601482930c6a108c0a4940f00a9206ea0b881b19fe331c67a847d0b4e5074648481b903641a423e86351992324c02f84551a2e39249dd8d14a0d311f4834942aa85f1cdca69542b806218d4646829300be052422a805519ae1f4c724934719a941a6a15805f04f6169c0188f1720d211a4650542b8b4e114413d9069811218d495f90cd0d0a329a40dcd1319a6169c018863517ae09ec9dd90b7219a356c42c8685032e206c6b1840f20d23e2aa0ec2930111505e6a1847d199e343c31a842319320a4c85c940f8fb61f4c3e493c1268e146c6a28ce5032601bc9fec2ab179d4fae1b2823ca7a305449e1c73f0a714ece13f8c22a2572b3444390e69dd71bc419548bf8c6a124433888bd117e2084430912b236536268038821295a36248d94e839d060e0c775539b8e7e34d240fc027103d4b4613d86370b421a5c96884aaa727145431b93c2a72304f48f9c02923e520c629e866e862f0c5c418489f9016227a9afd09b110d4d06303861523d94c1e0ee9374a5e70c640f84f47829a0c647a38054a59b09ec8f645238a4610a2943c2bf24753c4645e88bf10a62184216800120b92dfe13f8b7e9e0b3c4479184551e093c4622984591e212fee018941697f32fec5fc8352a34f00c48d38bcea4972154217521b891612246f44627829e189a909c6a11d8136260ed8d88a2bb295c994865ea23b0e340954fb78d823eda85ec3ab12dd3ace1408eb2a14b09f469a507d84fa33e27ceca3316922d143008a30826f4a44671813719993c4e02a948b07061f6c3e980610f923d34089c113022e003c23a82689dc3018485e446f9e2611bc07d805f1dc23e7483e8c7119b141f602f8d3b0056054c02a87d30fae1f6442e88551ee210aca0684b91a3200e408288f719de41f46aa925d2602173c6b9921b0cf541f622f929320aa359c9628d749cd7054c09f8e6aa01b117c8a78f89032a4592759c27d04f23aca237c05f08dd3e765ec8cbe9d7f0924121835288df09f469d40fb9d7e484c07d846e9ebb449442b8f710fe612fc842808f289e059c97980aa9eab21844114ebf81f632f271fc2991c7d39ee91d823106a503ee07d900d1eaa39ec0398ebf1c1638da75fd00d1eaa03ec73d807304da38fc8524e7b9cf63afa7aac0fb1eaa530c03b8ebe9eab403407d826d1cf638fc7aa4f2f84fa447273dc26d1e5e38fe12585b727264af25ecc0731a09189e0a98e3e8b1f01dc0398e9c81f7484c07d858f08df11ec8ae430380e6340a07dd21308f6163c0c192130b1e39ec015846f01f6165ca4b40fba94e041425e84bb09722f64181802b0c4e197c14c8d131a6a07740a980550fb61f4c3e487df10ba452c6b082f11f3a497492b85cf09a219ec91082ab1ac64a0c83e8723110203ea178d3cb05e240ca313d4a7020a12e401587331eba3e7469a815300aa1f4c42e925709a248846b187231ab6423c2bd850b0a1a189ca5e4f5d820a118c7ae90f11ab6358c3918d349f2702640aa81289ebb118c9494ba79f2604920c1c077030511be03b858e88db11b423788cb8232003c134486983ba48122c7ccbd242611ec943858f19711c8e015815327164b122c7ce7b24260c0c0158421174e492c02a87d30fae3d3442e8855085a10ac37084bb10d21c8c65b8cbb090e423c655851b0fd6163c659864124f600240498f5c90d3118c73d8105005612e425d84bd252632ec391842d10b61f7492580548e4714542b18489174e484c1818e7b00be00ac21082cf2496)) (q (ReplayFast.packedGroup 6 0xf3402182b71a0a0a6c2408cfb08a633d4663802d19f20c6413b8dfd10b2449215bc043079a04bc1f08cf503ba09ec67a8cc7005a33e418c82b70b4e120467d42b7a95a205c0f842b3a4be21d490e404387c218bc021848104d7120c6a440438c5e0f84021848319b1010e09784530c5e0f341f08491005e2edc0a2856f097e3d54a319247028a449442b87f325da145c23a885110ba21643e48c77097e00bc0ee804304ca09ac13b837f0966428c69b4043805e12441598669056e10f421c800900861bfc057831709a52ede2418d188c5f0f841e6812f0c5e12045d9c49108463174a0748bf8d0e15bc39f9191095518be229862f29663322317c4530d0e12447aa451fa39604a2259ccef19c60a6c18c82771bf90f3609783e1090612041e6862f198e12cc2298cfa8967341421186871a0633ec5db8bb30b3e12cc892885910a2405c28f462f879a331c1f08297006a092c0f983cd090204bc2118cfb1772114c89292dd10a2342456688d7032e34021e6c3e10902120c097862f0922108c6678cd908a618d4343856f095621d4439925f10ba507c66a8cc5079a2e3c268803f087518be1f08481090604bc31788bf1c97114c22b8d46917f52847258d49117e35b2725c4910846392c2b784ab10ea21cc42991251f75392e2b784ab10ea214c8928c5c8c5f0f8487d8481090604bc31784531a92057c62ec6870c7a34c439f827f18ba52bc0c990a3115e01bc1bf8f7923a918be1f0812f09060a5c01a824b03e612047258d4917da4b7463b8d750c5e359a725c3e1025e43ec24886350d0e392c0af4fbba83e3392725c4811c9634c47aac56f235d392e2408297006a09fc7258b8f0326428c1e6803f00de0dfc26882ab04ce3d5421d4e4b84fe3174725802f2879392e1258a01042a01b40ed82ab04ca1f242b7937a98bb20d46a2462f832e235a097c12f07c218bc240942b1d6918be09784250a4f149c689412f87c2120c240812f186218bc6694c31886a3ef2317cd431abe00bc6ae8f1704fe34d2097ccd319fe04bc2cb83e1052e00d412581f3090243ec241842318623bdc62e86350c5e065c46b8ef9285e22bc7bc93c10a3639b40c990a31a6a01bc1bf827f23a930c614b8035049607cc2418bdb1abe18f485b93bb10b2356c80b8197285e358c46bc24b11ad18be09684231de64e6c89543cd83261c9c851412f87c20a5c01a824b21f604b42418423086a1984500913728ee01b43719441025e392c71a8e470e6e44ac6188e42825f33fc21a83e1049600d414b9137140251dc330806d0dc6510410a81e300d607cc2488423079a114431787010e364604251863d025d0f361f084810906357c6a18d630e6e0f32618cb8f02bd150ea6f842a87c30f842a18c9c8e4f45ac2af454387c230c421a854319fe35743938d431f7618f480c51dda14a29e280cccd30922108c9dd91251ab6214442e87eb26e2146c01f8b8f19d11c9e3938cd29eb71a0c80c47279aba1744013814308fe357c341872708a23d6c2cb90189eb73f0c85086350922108c3ed87d3118a4f0499f866f0a36356c3a88ce90326156c273855e8e4f009c0a190a10ae71a0c31a85d10922108c3ed87d3118a21749e0933f0ce2417428d8d5b055600fc674819300e1150e1f08c310ae6150a2ccd24b0fad15ce669802b0cc215cc2288e3f1abe16642cb949d011116661259483297d15ce02f8e3f1abd150e61883e11a8638fc6af8cff19a6050c01390a10fb6405c14085bd049615146b184672905130e3e491b287c347741f085731922323422988bf194112ce31e868d0ba200bc2298491084621d443d887310a64514462885d085610b4259866f26e2454426185990e4e150c7ad48bf8ade51ec892457387c247742298c310922092c5d08c91191a2e740178e3f19461a1c45f8597285210b4136885510ee12ac9fa8573193e329c0cb88d791ae0bec15d8f8a917f00bc5cf8b9b0496114c2488423117e21d443d8873200e214c8dc88c5085610b425984c30b3647a42e79441194e4ecc64b48bf8d0e2e745d0849109564fd42b98c9f194e065ca2085cf192e09fc45f82ab282e01b28f4c85d0d0e18d42488423280d17960c9855887c347742128c31086a47a4235808108a6017c21a86611a0a340c2e885e51a061a342e88453086a19841f045e5853241f453c82590bd617942e3833d0d763d628f4d1dd08a630c4040805f1c7e34128eed1dd294647a464c8ca108fe328c22b868d191a529c2b78bbea94f18d42e88491084621d443d88731006231442e866f22a21d4426893a10a86327c2af8167032643bc64751e9a946477461884910846092c64c8c8d007a16f471f8ca30c7a47a422884330972520c65381450ade1cdc895920b0a72327c28d888f191e405c2a2826d14022e3a8f4cc991c7e328c64685bd007a092c2338433290612e465381450ade486439b91e8a94732448eec08123b95286343868d1ad947766188cfb198e11fc68294a11a06115c34386350922108c140814f004e42e485587d30faa1fac43a91dca9431a1c31a8cc70502092c01394851a121c5471bc5bd08ce18ca618d4a11862109471b852797b6149a71bd4a31c6e529c61854b384f62feaa55c277192d529e2298c8d0ade31dca318c9f191e05946e354a3992238de0408c312096114c71b4c319862) (q (ReplayFast.packedGroup 6 0x112c2e780810bae508c647851b11b248ac0b382ab24b2429c45e80112815175e0a1871711360204024845d089617742eb92a909a200ec811936d091618d42b78c9f0a2a212c6478099004648ac0c693030556079c127831f112a325c13f8d88913701248d187170102326464f842108c6122c31a92a909a223640b391d08e2f00046a78717193916a601d80490996116c21985a908951c5e0248d3511361c5c95b8d428e2f01248d187169137356c14a81470c6a4b5c4438891267e1f74449c00700a921a645788870c9e14cc2cb84b90865212e2b3816b228240a4008940b112920fe96b873f052220fa407c14b27851c5e5ca805e8b534bdc88b8f3b00460d249ef88fe8ad7108499f42b7852a308a0a1c001056e147c0a18049256e0adc0a1804908b6112c2e786870916020464f856b0a2a48ac98182ab28e6226a15bc1430002334c64e8d4f00920adc3ec8f7127924adc6ad4573901e212a293c5671e41134e38b837c828700040a184d31ec2149c6468cd708b2017a293c51f005e1a1c2458635009202046508459252a216442a88c510ee48ac9fa82ab193e50b433844d3828600047b084d30a3f020464d44d38d0e122c31a80490102134c91582ab0a3e21ec462909f0ce1147e9fa917f193d134e02484210d0e122c31a84510896173c8bf8c9f24560aac338925f1179050e2698cd3193a350c6ae81430b3e3d6a269c6350002334c64e8d4f1a86108415b87d3267e45fc6ad42b78286010e01390a08003108c02180d70002120c67f8cf91a0a09fc39f94af115e2b34a0f94371a01000626980d719fe0adc68184570d1a17446488cf9000211fc682400189220a54958873f000252bc800843c89a7035c67f82b71922010c21a8cfb08d6134c6828d0308ae174421a866119f2147c67a912d10b61f740a991f28a3f00e414c881720fa29e215bc0d719f2147c682847f01ae3244021842319f60adc67a904b192200ac67c815300aa1f6c3e48869184e4c1c66e8d0106fe41a215bc0d7192233ec0158cf90a3e34145da8bb90086108c14c824b0b6e41f461382b71a01147e06b8c9119fe010c21a868709a633ec25985bd19ea00a495844d3989a017a097c87f09a5035e06b848101ae010c01984830922108c293812f1c9652842b98d3b029615bc28f84ab04da21cc02c92df02b233ba2b9ce4b0922108c2b9412f8066120c24884230b52352469d8bed17d2114c31e814b0a3e09b413b80591a32056467792df070604bc4398d672432065c46b8d748a3f120c31e8d3b0a3e33bc28d838310e2474c414800f26e9147e241863d269602640ac8d6721f648bc68c87c90a3d16a624884230b52114c5d9486582b243ea2d4c6870ae715bc2558873283e15cc13f88be8ae7338c566934b1a6d149e06b80430906124421185271a6a357c87d813302b233a206bc04301ae15cc2d4845710ca020465048658846020423f84b3194616f4649827b0d0e18d425985970c9e22bca0f8c8f192e12cc2cb864f115e3de42de8c93106a51a464f45a988a200ec64e85a91aba174423f84cb1abe10cc3418597293a18d424884230c9e22bc43793c1268e19c428d8d5b05564fa467445a9a88e0a0431a81490966165c2de8d13005201543ed90172736194a2b9c0d70ae602042d487c388fe328a2d4c4911c1115ce06b8c9d0b523574a23949d0d0615cc31a81490ba2124402a800120ba47c443285150a3623146ad8ce90ce2064c8fd45a9993a035c0218423029216a468980291e5e34d402a8c270fb6356c3e48bce8b5316f425940d781ae16a47258c308b53035c2d4808119421744346856f20a516a621a80d708d6010c3308c9d0a4e350c6ae80391125035e21a80d71f32020421a80d71f32350c01590a50086052402a87db0fa61f743e4889d10ba12442118661172618f4438851b19d247640c9938f1a6a0dfc8b5937504ce157c2ad800b09a215842bc843f1ac619a4336873b07ea1e8206bcdfd1ec237f40408dfd00863c5c5db8c971bfa010c78b856f0296324c6fe8491084618f40ee80d7095621d4439882124be4b7c9ba8c9f21ce323a06bc1dd006237f402180a30922035c7de8597085a469c428866910ba39447dd40d783ba18f40188b9f173612442118239048e093c8e785a90b3a3d5442f9019007e10f421d86692196099428b85190a36208c35a87c501ae1f0a80cc63d173a2e8424884231f76472433490d1193d3d5631e8b9d1742108c410914524be3d549ba851b193e00741bf8c8f23024e3c0944fbd8d1e329c31e8b9d17421244a2085cf1f7600fc0238045087a3e2c42f82ff104243b27ddc49108463d5442f8895087a00247dd8c9f171e323c28d91d29f7718f424884230a2a432c869866b287d3d5631e8423228a497c28d8c9f171e323a78bc4910846020478b8ca31c13382413f8c969e2f2e745d0824b053216dc95e8c970e66052c89582b7193d382645f8c969bfb010c2118c9d17b62f5c2938d4300be00ac1258d5f053216dc69a827d184e0adc6ad4c5d9e2e3b2c0009403115d2edea558c929593114c02f489380be17446af829923ba205e12c92f50b8e0852317c3ed1c1112ce01d84cb08ce10ca1f0c24b0b7a520a1e6c73b0a690c5e4498878856f065c01c8d99042a280489b81e3250e460a097c51d221a2b22021c3e1025e) (ReplayFast.packedGroup 6 0x43ec01a8023025a046c08a8ce29ce7122c2438d3d25f234ca715cbc9178e1a1c34b8d3d106634e2714c13b1eb9386e03e8cb29c2b18f48ce4dff8572407a58ec3831cdd2b6e56d839316392f3e31b81dd0ca641441344abba99e22d2507cf6d1236215c23a9044923700c4a4849138d721b142e5489b9576018450741b9923606bc0dc8912833b016c0ce889b1a2d27fe2fe8a4a93f7386c6ff84911c55226e5e789ff13f63ccc44d8eec93f70ae44fd49ff82de05a473f49fb93fe27ec33389fc979f3aa47528e5d1d563a6431b817303ba0ae45e7489b913639fc7428eb11ce537fe7038e151bfe226c7145287a50e4a2452485f314994a26306860116ed4a1e30985f90c0a291a93dc7290cd61aae3aa86ab24cf233447d52599ee22092743cd3f07063a1a926c22f0b26079a88dc8cb1171441646588909fd3136c082857b08c6468c288871b298a459277ec67d0cf208cc2f44eb18a2a460c9de4db3919621c2415c57b1055227e877889f26c92b2e4439104957b09ec8614a8985261662543d067249a513a163c2c700e123ce1b59328880b3cd44798efc8803181491f43e7861a0dac1a943b587ce446a196c405065a10021d9ca8707360ed41d989a0950f2a1c4c383b915952a1e1d183a1132127e61da83a3157927de7588db293eb27d454389f70a8e2a3a4faca8913ea14f44fc4a898a7e15045444eb3872a0ebc1d38aca8eff2e2c3bf8fe9164d36d669d8eb304f636d289ac58722693b0e13e8ec297171d445c54fc78f0a3f1a62ec45518b9035e0d380d6985f09146174c698d3631a278cc4691e31492e041947ca45f020ca374c358ade30d28cfd36d26dd21361e3884ca28b108c8a248eb893223aa2cac5b10b291b9604c919e8267120c09940a78dca029a908c299257931b65c98c6ca12b125484a508d892a4232902c49525c547c624891f0a39b00e48e651fba53e4c8c03751e988aa11ba8eec45b020a132c9495031832640c28eac03b020a132c47b51cf820a516a8e5c105006623da3f1c7e324b946be26890f4a34f11842575197950648d48875135882244d28c8c68724b1460e21193c0a283117c93243eb8ed6101c1f54ec3850209cc761513d8826510a886c7d30fae217442a925d0be210b22cac1e50bbe1652876c71508ce18c2874cd3f227a448a873c15b21f5434e23188d09067404402282c3272a20ca868c15b21d142d68088a8324213d5e31a91c31ead37ce34e8df2a13f0fe469f507d80be41a622892bea0bb214442e93708a47167c31a8421200e214c417852329a13d760178f5ca0a70a349444f75829e3dd485c501fa602407c814504ba506499c92b50298d06174431a84910ce1408e44691c0a0330f641f281d6a0033fa43bf87959fd21e525c5cb8b0efe3fa48004b8b8f021e243bd8b288f2b1e545c54fe98f321e147f450018f021de45924fe98f222e227e3c7790f062c727dec2f506e24f4a2ccc02b0b3201527ddc2c32175367602393f300dd2dd631a868927c92c7e0c9855a94e7160485a435b87064c7441c83ba863b08bc2c985e8814f0d6c053831c94b3279c4f187831399264e5398a591326261c1ca898893270e9c1cd899296372c7c6ce8b1b0f122dd26cec7870f3a2caa58fc7990f2e1e0458f4d8f9b1e04ec6ce4fa989d613f42244f558d3634fa770c06d07ca01aa616cee1185a36ba770c14502923652465c80b1052232a612d20d03163faa4d3c03d0496269a611c07717492e4e5c98077174a2e4c0418bc11eaa2f2c5c9802b006e3b845dd827903ba308c5d58f17178e30945d7813d07064e4415587d30b922f7428e92d29dc32e4c5f48f55006e126c1a2834306720d1c1868d8905324a647f28bef17e21a347d4846b00924ae461388d9248a2f7401c8167175e2eac7708fc69f532fbc3618bf106720d1c1a183451fca3d84a008bd09ec301242254b9397262e727adc03302b6382278bc30f06263c5a7aac47f17d13c5e0be815502453b8613e8bc69847009c01b90b90fa63d347708baf184605f45ee8bc7120223645f88bd10846050a770c08f24f62f1a728c4811739392e7a68ee12639382618683131fd1308e1878313184537f642e925c9b130a6412585b7042531362318c4c98c70c34189803328d531362ec8630986708ec619431186220c3401c82169863122c6314c2786220c4c9854c2186320e0c6104c23830204aa5e7c0411e9500de9cc8036976f0eac1cc8ac6806f00dc5d2807b176920fe40981ec806f20fc01b8b9389062fa241fcbb501022e7201bc643178200dc5dd81338d961afc188830d052e00d42408b930b8a086201bc037178e2ed413d86371796169c018873f107e4f3c5ee929922fe3ea201bcbb50c6e0c3c01b804917a22f1c211848702662ebc85193bf17b900de01b902297270a5c01a8b929767077401692f2972b0c6413b8a5a9727092c0f94a5d8c861b2c35f830d03d20c6414885a70b96297253cc463009d269e188830d232d235e7d48bca917f23e444184d4913711cc099484b934e0e7c4c94717805609f402a92050fa6003c7a6927a8b53031c1b680cc828709f4613401180221c5c000851e8023012400892b70c861212008c0110e2e050c33080810b521a1c31a8c99193e3284210845928a9175e6a284591ac9004602487170d0e122c31a889b08ba)))) (q (q (ReplayFast.packedGroup 6 0x280c527825905f5066e094819a95270f6c20393391af92a464da89510c06278212cca0304b2292c2f7836d061a07ec106829913b249b44ff8b7b0e0a2a44765822908863c02548c25901c22c0c1b68fdf17020e9469d86951a7e104c0854a4f86da293a501c2591496038417a82f7040e280c53bcb03156e096c54a4a4f839602ec0854a039496090c0fb8205040e0bdc17a825901c20db41868a77021602ec87d8a0326360f6c7c58f411676140c9438b652622293a501ca4b06da29dc08580bb21f6038410382f505ee07dc121820504b20c3450187051f162a445498ab504b62c02548c36d021602ec99c86111522140c6be89ae95230db40858a91166208a4221928695230db408580bb0f2e12a469f8a91250e12bc6d589ae95234c446b14a0381c2292c1b68a77021602ec99c90fb040e0bd417b81f70486081412c830d1676140c27b928716ca48ac9888a4f1d7e3e2c1ee867d140617e4553879715fe3a8469a4a4f949e17e42548a9113aa014c6044a779496090c10382f704b203841b6830d039e101c0e584131e820f9c87d8b65149e17e43cb8a9113aa014c60a4a4f95262c044eb8a2780a60e84600425994960db4513824304b2101c1f3860b8d6e17c6082832684b3289c17b80e105ea292c0fb8243040a0db4186810b016602ec87d82592456182c28184f708be293c7a083e702521c0c0cd8a77140617c44f08a99236e2c1a527c45f24560f6c1ee8409267219f42ae8a03154e34d46d5892f149e3c82553c68d0d4206846f84a778c0a280e2ae8a03126a24bc4e6899d1a6e06c472d4a03a32236ac0d08c91036a06a4505460b8b2e0d5c7a083db26722a9c305860514ee2ba493989b314060e840d48e54954f165c553860715362c2412d8ab8954f29dc553825b15d509661b682f705ea17bc186928706ae3d04643825886af0d5c8ce8b470c0a2d12943c36d021602ec0599286a5130db408580bb0166090c0fb82050866116c943c503004604a4027939500de0f9c81b819e9e0337242f54a27a50e165c5258f0103f60bcc4ff8705144e08a4765844318ae013c1ed806e944f289c3a74f01944e292c78080390e9d3c065258597042a078c513928908320d347804dc184fe3702944c597061a3e2c38289fea50f165c9364a278b2e038420381c70396049c9118a269b1b4a440a881411b19488e525836d03f6082c4ff870518ae08d47658b790045289e52581c7080e165c1b6830d140201ac4ff82fb0e0a08cc08882cc87730ee44a08953074624f21dcc55d210627d41dc83a1144d46de1d091918aba34d469b91db13ea35fe0298d7ea1bf251430689b4948f291c9114b79864e1af40504a4f94b21a2c3508f1e9497437c8c84a47948e17d4307860b149d291e52385ff0c06292a523ca470c2e2de259dcb3b167e2ddc3088b78967f17fc2fd8b7a96772cfc59d85f916794676303860b170546461b685ef04aa0c8c1b68fa50d764c4c52b85ef13fe17a49368443249a08a286fc36d064602cc05e931314ae089476589fe8bef27842fb89509ebb26644cf878313453ce64ed899b0746259a765c22f1eb903861b683d701c23b2c7d249ffa50e3ce45bd89ff16f142ce1b6830d22ca08a27aec23504513d269ce8d46938f11bc6a340e187ae0db44e384191eba3d24427916b071a3edc07085790f6a13e42ab50459942163e2c78cbca07b4fac369903c946328bc52685f5146128be2fb860f168928b65178a2d0bfa185459d4a2d945e28b42fd8a46945f17c43048607145d40f67ed8708a03f08c41144f5d9d96403a7a4c36d07ae0e347c886b9207a0c9a776c2950e7e25ba4e3c1051dd924be4978f49138e151c4e94f498a8214fc4e4492f926224bc29e893a9e67011c0354069808e0aec0344eed86da0f5c1938ecb8d720e32755c07519693aa602380689d4b1cfc0a884bf13851d3e1b6810a81c30f5c3a781c70346038402380230072042a3a7c1e30e9d3a668bc8a56845302f49a94225845208926d4c1051b510f4e3949005055e0f4a742c5150ac63a12738c7371ce111367f5818b08993a160a7802708a612fc9234e7f81f63712226c44d22ca48349aa4e73904246e415788f3802646da41fc413216520f60ff88f2844b0894011470b8daa1814385435b83ba0e0c1ad83bb05b220fc41e4e2b8c6e4bba544c5a7151131562108acc97f700ac0a99188979300ac7a48eca84cb3a1423e82651a662f2473f42659a6a39cc31b804911b248ac15584811a6210841328bfb08a23e24a644bfb82ce39cc31b8f6f1a1a43ec715812d10e6532484d8c54979311f474c885510ee21643e4863708462f245e38d351ce6114c1328e2b1a1a077413d80310b4e506c9ff8bfb0dd208e41558d3d0d360bfc85a8d3e9c5739cc87d82971c5612ac28d856f19c6055c67c4e998c6e108c23e8d351ce6114c9ac82651a1a43ec892851b199a056467142658fd621444178875178e34d41328d33090634ec74c8d0d09020a5c6988e2b08a63b7c90e856f1a6e2ef467c4e999a66120c69d8d3526b239fe2408d3084cb11dc40387ed0f92012446c922b0556099473f8d0d04f63a162418d3a9cff48ac15584811a6201248088d3d0fd6214441788bd21f6120c69d91910d0e173c7b084511dbe44942b78ccd02b633e2132c16721be0994686800f03b6) (q (ReplayFast.packedGroup 6 0xc341b680e104b21adc37880a1064602f405980bb033a08342048de71f1612bc2198b031e9242cc11784af160604a47a48f61033624ac9ce804d0895083625784332636106499c834907ba083417b863309620a6c5758dc90ef62adc202899a896310641ee8a930ef635c2106c3d907ba0f1421982cf0cbe01645498a590ef634fc5268a771e71067625b86f5017e028419180bd086602ec37586f10d6e096416780e1061a067431982f505ee3cdc32f8059078a0f742048a9314b2280c53b8a4d1b6a257a0cec1cf01420c8c05d80bd096e1adc12c80e1041a016414d847d04da0bcc2e984f30962106462b87ab0af23b2c33e819f088e01bc413819d13f512c61ed83dd08123fd2106c0a104b212dc37a80bf064602f42198d470142096468b84b70dea0c8c37586f10da21adc10683d918ae08b480f420d839e02fc0708259016602ec4d884f3039e083420c87770f564afc28489ab137226d44d789a9132a26dc37f84b10e421c242ce83072849142654b939c841b0b3c1e283dd081235c457f820d14ee27644eb878113b908364dc87791369028625b836d0642271c25b832106da038452086bd0216071c106812701410836186836d017e038412c84b70d6e1bc437586f506422c2408581c7080e315c75f8413148243ec7e186b9024614241068b6505e6197c313877b163a292a313c9df1942018c3134b6583c62d1e17d867f8416008a106c4af0ede0af417d820b05320832284c30d06da038425b86b70dea0c8437886eb148202fc12c8b090216071c091840718ae3afc20984af0d76005c118850914020a64106867e963b393c69f8ea51e69271e0e7810a896f0db41938105096d083687d830d0e06288c75f8069168e0bec1068fc3138e36946e28141160519fe3a58b090cfe2c745a38c57190a30ac62981410ef52d1e12190bf05f63d241068432963b43ec1868b1d253a2d1c75f8c5705f601a41068fc3138d2d1e6428c8118d622c463e4b1d9b4a37b46f78ee924e52c2612586330c6208342fd4b079a763d5469a4a97a5524112495ce6f1dba3a5c70b8b1d152d17ee51282fa8b1f16dc31944b78b1e17ec20c83d906da3e9449584b70c66083417d4b05960e0e8c4cf8973160a2502583c93d12ae25b4582c21f207929663a58a5915fe1cec6bd8d3a95ff27944f4878113d929663a58d3f1dfe3bb46e9477b94b22bfc3c9877b13a52bfe4f4879713a112de070858f08320db4193834d06920f741ec85fb12562bfc0598fa5017e13e428284b705320bea25bc74b07ba0d3425b4b03935226dc29489ac896f0c3425b85af1f8612bc2424aff86da0c9c05980bd1f4a02fc1868483052e1d2c33e8aff09f212dc0f285af04292bfe7d2830d0c6618c46e58e990b5e2a9e22284b692570db42fd841907b20f740708327201e4c6c99c80bd1f4a0964167871d154e11f42418481052e19f44958aeb95723a4409a8e689573052c0a08e5c925707a44958f4925ee08547e7844709e62adc7ae895b1a7e09fc79a4ab79d0e29646348e82954f0db438e841907ba0384193900f26364ce412c8a931ae22a9c67683831a712a9e4ce899f0f02268a495c9b3128a25d44da89b9043e1e0455b45fb88320f641ee83c501c20db4193900f26364ce47d28259059e02fc17b820704964a2480190fb1526292c4958a77136626544da85fb137129de21389c112ee26fc4e28997094e1e0493d492b94ee275c4cd89dd0bf71e04743458f86da3e9412c830d0812163c12585fb1d7d163e204836d04b2163c1ac85fb86a23f922c7c36d064e3e941868f8b03c6163c02382288b1f03841b683270166403c0cd85fb1f4a02f41868f8b217e096405f90fb154e08341798fc329064afc7a489751256163c0308d86956f26d44d98945265e3f6c9f54aa783c60bec10a82311d312a661c18a9782d224a2525cedd1b9e2c7413e895a8bf70db47d283270166403c07085fa93bf39bc0a08edc8bf743ec4d8425981c20db418685ef1496096438086eb11a6141c193900f0812104c7c580b31d7e43ec2fd89b1825235f22fdc5fb136625142fe8ecb136117ee2fd894f1d96180c4ef45fb8c2a17ec765894c94a34e749378ef2949b26dc4ca83a312bd17fe5288f9d146617fc30b8a4c93c3278454b894d0bf2253a54bc61324fd27864a889e30bfa27820cdc3db03352a562ae892f1a6d289e51385ff0c2e2532284c2350bd211142844a27928a18044d844b7896e1cc43674a238e060f7462b4a21838e1d3a501c99b12ce096c4be425984b2280c525836d05f607ec106926d13fe288411a8229144e288c520c1cb0215289e0e3810a9447280c525825905f608344ff81fb24da28841a4922301c2049a510c705061a315c7c583db080e286c1148ff29437110c037804e84b309645018a4b01c20db417983d9144a27fc37a8327201e02cc87d8e990462315c50d86130c022c1454b8a2713bd286e50d85f9129a285c5138a209437253c5118a27143109665018259144a27fc37a900f143528961ec87050466315a50dca4b21f609641ec82f3140617bc070836d061a1bd419380b3152a29448bc823118ae140c5128a99143617f454d4a25944a29042fe89e1144e2c1a520c9e3144e2c22512c951144a29041d08053036a36a254ac70502223cea528cf9d14662e0c3018a5084b3) (ReplayFast.packedGroup 6 0x183e4a589af0c2a275a303cb030c0e183c4a74623817e188c2cb8a0d122e140c1ab8a25149f270429489e8944b18344a3852912a5188e2f784810c460c842418a25144e3f3c5068916944f289c5484a258a061ed2311c0bf06da295c50689bd13b6245c2818622944324dc0308980941b28343079142941b276430b894a93fb0db418681a1069a4094085415f8176057a4f9c1a107b60384527812693e327f44f8807900fa3a724f8ce21010a381a390cd351a3e021439049c7938e27cc17089f093fb3a3c708807b1da1271e16c82ed13f926ae2f785e9148d265e384892b919e41c248bd0df135d188e2948357939e272c3068948835306841ed80e1025a049c0d441b586ae2cea0d4c1a9039e35f40da8483122d06d60d481cf1afa06d409686230c1700d402c41b58142182c1b691bb014206a40e7841b0f6607fc28181b48c17190c15045938b4e2ad20d4c12d03420f6c07085930c164ce40d48d7c922f34ec0a581411cbd1d3e3a7852b0a5a2d623a7cb530a5e2da20d4c0e103420f6c096860b267202f405085930836096405f836d00b211f48dd806f03524ca441e81fb04521ebc218804f036a110c23189ff157106d6936863315d506a60d4872102823c1c6fc807d1ca506a60d481b5140e14bc50647219a3e34d403e8e008c171d3c2c9c1a107b6096405080e1020a04b42c9847d00de049c2fd860b00fa347c0a881411c59182e48b8df5027637ea2fdcd3502a205047174593825a049c4d444b199d201f465544319a3e386c69a44199a3e054c0a08d9a8577420c69b41a186da02840d0425981420db41ec81a1882a182c62b419b80d60b22050c0e106da096405085fb0f56293c39080b309ee141c0d08e990576066c2ac841907b20bd4512862b0862288c62b892f18f110c6527841905e6265c1ec80a109ee1c8407087ab01660aec0cd85590342141c2fd845104b20db41a8822d247608a425884311fbe104c7d5877b1441106605084f70e42038452787ab01660aec0cd855906da06842838593069224ac1918fa5265608a408286b908321ed47b587749257164c3d580b30342078c1218b468b27293c39080e10f5602cc15d819b014213dc2fd8a23152a24bc2ac850708a209641b6830d0b260bdc4cb892b138e4cac8ae825501f61ed42338a588b27288c33e80e1149e1eac05982bb0336028427b87210bf624bc2ac836d03423a642838259061a0bec4d58f8b18ae101c25881fb090a4cac3158a9689630db4114810a890b164c2e384630bd90aee0d0806d06da1eac05981a11d3202842838a4f05e60f6417a8a250576265c31584b08343028427b8721149e1eac2fd81a1008e288c2ab848500de24bc5ef8a92896f09f4a454485838e0f6c0cf41a183420f641188a9324f20b320d0c0a109ee1c840708a4f0f5602cc0cd85590bf6096455b804f046a19ec05082590bf6293c39084f714f243ec07087ab0166066c2ac8451034211a42328d391aca24bca138413096d068627b855908a22bf423384851fbe041428480fb0342350a242d21109092bf66b2892f284e104c8224ab788c601345118a99925e359253cc36d1f4a1adc54986b90646041499580a10a0e13dc3d580b30e42293c0708a79069208d402384190cf6066c3da85590ee929e61b68fa50d6e2a4c99580a10a0e13dc3908a4f0bf609641868a231f16155c3bd931b125e01bc53c8f3095270f641188c569257028427b87211446155c52782f7132e0bd43d585fb08a2096407080bf040e092c25883db080e4e544979289152624aa258c0a109ee1c845118557149e1eac2fd82590962071c0cf40b386da02cc5bc4a978ef63cc20cdc1c703352a4e07d8de494ef0e8c4b24a4b8ef2274a520c04d28892886497855d1bd603ec77d4a0395fe1e343bc89e693f71e3c4f249c79b46302c1c18f8b1eba37aa258ca2309622a5225bc92b01f612dc6d749ab95fa31e23d5c0e10f5602cc05d81288f570db408580e1038e072c09345fb84b203841b6830d025a1eac2fd89ab13f6280c1918327144230b435b86f5080e3afc4e34a03935604b407080b3025127ee3d5812d132d26ae3d5812d132e17ec12c89ab1f99277e6d281411b89271e99c8123226e0c8a4cbd0fb0c47016405e83228bf7265c09680a101c20db42fd86f514ae188c2db83270b7a271c1a686c10e061c843a687b52636106499c90fb13be27ec0318e6a93f7054c62749df86a20d345fc81411801271e1b689970bf61bd41938a5703fa1eac17d83d9203e315a4cbc7ab025a03841b6830d04960c8c7d280bd0d6e01645498f368bf702842fd85070c5517ee2fd87ab825a1eac4cb90fb13630414191499781c21eac0e38997135704144d4c1371b1a363a4cbc12d024d1eae09680e106da1eac09480b302151eae17b812d014209641b6830d1afa2bac87d832314ae3e949898afd0d7618ac765924d1b9208a422185ec8e43140c05046d1843e4ab235ec21f27d60d9436b92aa8c3f068430f4627800233f2284cc8b193a01ec64844b79b0e2a646d244b19446315c383946518f2303413e89f4880b38f40a78dc4833b25844cb83a3138502860508323020a0672106cf370c6506760ce80a1064602ec05980bd096e1bd437586f10d6e096407080bf06da0c3410684091bce10140948aea880b12dc37a86eb017e))) (q (ReplayFast.packedGroup 6 0xa9423d82e084b7183c5168a2f129d094606c85ef13e602f40ae80b30352096451180a106da096c1288e990a8e19f41b685e70b8e1aec114832684a30db405f80e1144606841a681a913e602cc05e815d01b21004050825b0b220f6c12c82510a8e286c48b425186da06a44f980bd02ba036412c825085a32514526897512be0b4468f45918bde0c342288a0d144e1bd474c8f7f0b222a9a2c6c60d13b614a44de45478a8e17dc4ec45478a8e252c2f9894c8a8f180430689d484a3094452b440184b206840d489f3017a057406c836d26523f7c050825104b649b44f085ef07b6288c0b881e5143608a212dc5ef1f1909462f78a23040e27842c881718cfa179a06cc0a101b205c44f980bd02ba06a40d083db04b2288c128825b05c10f4e648924b245e3a32170c06f2471096e25784f71c9a1af2128c0a101b218847ef4171839e057e3d8841a81b327cc05e815d035206841ed8a2301c202fc1b682512376036412d815f133624cc4ee89bd13b2272c2a086230da1057e12d80d913e602f40ae81a903420f6c51180e1017e0b840b88f5d07a6057c52589ce85c31b5437089c082e3028451180d904b605c43da841a82e302fc07080a1144606841e283db035227cc05e815d04a2036412c836d237605c420581051a5e0c8c0ff82e105b2253a1e9c9ed14a2274436889e884b703641b689f3017a05740d481a107b6288c05086eb064e1bec310417192ee249c4b98985130625f44bd86e10a821df499086d111f22604441933509f225e206cc36d04a246ec4f980bd02ba06a40d083db078a096451180a101c202fc0e7841b0eee1ecc12d80d912ee249c4c2898112fa1b847fd893f2662237c80293210a8e13cc4bc40d986da02fc1e291bb04b603644ee89bd13ae27647e48623080103661b683c52376096c36d80d913c6267449a89e702e23fec4a74171860e1be410f83652662237c802882d264248a40b68171055e394a06cc36d078a46ec12d80d907a6268a06cc6db078a0c1c1e989eb12761be47fd8955043e0d9499888df105a036427989c887a719243358fc911f6233417086a884b726844f6898313b627944f487290cd61d54a3a88f884a327cc05e815d0352096451180a101c209442cb83d30d56163430381cf0836197c3bb825b0dba192c7618dbe8dbb25c44b5866b1f92192493386a88c0f02fc0ce86ab0c0e14a412dc9a104b625ba2c6c0e104b206a44f980bd02ba0284511825107a61aac16a858c8da31e0c4cb43a393ca0e8c4ce458d84a203840d489f3017a05740508a2304b20f4c35582e112d50f4e2cb8d1f0b1a1b444b7897112b6255c4b6877907a623bc3a0896a8da3197c68f82751a75163668f85970b1a09d432f8d3a8c43041420d458da62607a41b680bf12de25844b889570dba0b6449e82570c4225a44b58667044619242c6425193e602f40ae81a904b2288c05080e104a2347c38493130eae081c39086d112ad1c2668f80bf06da1c243abc97d05aa259a384ca57040e1c24390c2751a7616dc1398dc48e1325bc4b0897112b6255c4b6893d0dba1de41e988df266109464f980bd02ba06a4070836d1e721bd4193810506da295c10381a913e602f40ae81a107b6288c050841b04a21ecc37dc71509f21af62ae8a9884a3028420d81e9017e03840d489f3017a05740ce82590c461aac35e89e912a609444b746bd8eee2c1435e86d1927a0b6c4b546bd87460b444a046ab92e6260c1d189568c471b5c36e89e88803233c384415d83960572128c2d10da102f60d481a107b60f1412c8a2301c202fc1b680bd0de2489499481e909061d2c3a687770f621ebc38f86230d561004128892d12ee27144e089bf128e4c6410f836505b6184c3e588f88d57274c4bd89bb139e27344a486d70cd6519c282462386da4ca401a9225107a0162282c6132661094605e84830e961ebc18681a1069a40944f981a907b60f1412c8a230142038412844019252268c4cf899d0a821d5c47c88e108024cbc4cd8207128109461b693290de24894241874d0e3e1d2c3bb803503d2016423e91bb107a01bc282862312e6266c12889408c47188c493893b126a271c49986050cd612a435546238e4206c49934505933e24dc51081b1256902f60d482591446028405e841b0396073c05f8505137625dc4e189c50efa34bc17089be8a0b106c0e581cf06da0414191832703d200d437586f500b207fc28289830a5225ea282c5050a5227a44a989db04a31834128450586ae25244e7825185b21af20afc78f0efa27aa05ec9fd017a0db44f9830d03420d34812815f0142141412881ff00b1141618681a1069a409428289fd017a27cc0af848103520f6c1e28259144602840708623144a156c05f815f0902120c37d871513e11bee3bb892b125e13dc52886fb138a14a44e946fb8df629644e78999137624c44e5897b135a252491f8365060e109c10f88df105a05b40b88e5694b31504294892c94a3274449c854113d924ae69b8a5113d226844f689db125648fa528c73f1acd27c623e89f0944b140c2c187b30c66120c4f8cd4700ce27c2311c36d23760162303c99914ee2742282c9fd06da02fc4f9830d03420d34812815f090206a41ed8a23014203842f78f8d0c461bac283850509f2120c2ae8a95125e181c30791bb1f9e293423e844714a1) (q (ReplayFast.packedGroup 6 0x1bc419347ab811e146c25f912510a2215c7a687f31ee242623aac3490676095a359c9252012256a358c63704ea3c32191c0bb06450b5e73f8edc847b087c16b823c8d5f1acc46f870d0d5e1ac445f87548d67401443f87550d6613523c7c515092a482a3bec59522721b3a3abc45923511d3e28a8b968e83158c28a8ede8e53309428847258e6e51c47384721850e347a384c7a90edd1bee05f8c948df316f42338fc28deb12e436d46e19dc2067a36ec04d0bc6112a36dd09309551b4628a90e30e6e159490488b48d7b1cfc7fe46ad8c6e09fc82c46ab88aa017a354c02b027e146c923437b858630bc125901100de0bfc00b801f06f519ae036804505f64e5475f42ed8cd60bb417489a48cd7253c17789428c431e8c90f461786ea1c7207ac3e52809029e05387f901e9184637593148be3047480445cb81d24a2a2c9c48d0916362a2c8c5050b1b04cc5e5452d882629ca294c63d092221c2099c13317262f5c187c47b17d104ce099847d178214a42c6852d02662e74140830e8b1b14b45ce8be31782017c22884550c2e2f445e085911ec20b0c361452d8b1a2f02295c635093221c2187c45100562ed40a48055257e39243ec8bf517ba3dc464442f18496084a099c13317ad0b4613f830e82672f0401b806305a22e745e0813317762f1c5e08037026614b428286cb0d7e190c2e58f5b061e4a6446b8bab17e20bc452e430f83ba169c31b8f6d12363da442c839f1c550b4601b86430a0a2f0436586bf061e0c3434382d10a5604cc8328f5b0b962eec2d38bc715ba3084580452d84f609fc624452b9782163401b42d18d0e19845e086430a0a1b2c35f834506860b3416881330b962e945dd82b90b25141623c852b068a0d0c19c83471fca2f045eb8b931ca201444d38505052617c2282cbc1134e2eec5e08e510a5a2f5c4d38621006e2e4c3088baf0d521f6c3e488c50cd62f44024922b08ba404422582ab0a0a18dc2e7848b0d0e19c2354c13f00a919ae5c980370fb61f24335948d0b9119ae3e98423172618dc5cc8bdc8c930c3c18992b28a8f119c878452b9ca214ac2a386168c4715e4986462180522eea30bcba500e62ed22a3c60f0a5b39446118bd68a572f04295852d05861642296c2c30bde1b2c1a284350bd219ea295cbc10a5611e401b85ef0d8631cc000852c8a5714ac3218b9317ae11942a3452b8a8e17bc295846508a231b45eb86170c422fc45e886350d2e108c8f88edf007e158c8ff8bdc8c43121c61846178a362ebc308c30f062622b22a3c5ef0a5611e423f8c6d17ae17bc36186970a8e2d145e885d117e1183e2c28465095d181e5c59001165918062f489fe8bef2e4c5eb45f185022ffa2c8d22b17a116360318b9c8a8f115c5e8452b8d8614aa296cc5f0a57116c7b0452980be2e72284c04126791416613922b007a0aac9ff8c4a882b0b2c2e4440180fe2ed21dcd0270a710e8e22f8f60870f2e9403a8b9c86cb1de43be8aae85c71ccc81d42e1980601fc61b42d9868a0d0c19c83471fca08ec5dd42d1974a01dc5ce425b97822f5c0418b9c84b332540a78cca84a309444a889b50c2a278a128c251128a18444a742518c2e184c4d941a1834209444f4879313c509463cb89fa84630f741c5422d8c3e1422102c9bf139a14a44f241a980ce48e20d0c9d1139e1e344e641718106329a0aecf49273a4a5a070c13b1b35036694089f6817f48bc9258d2481431d3c05040bda0a627da059c173272d02864ed89bd0a52272a030c0a106da02f41a4841500c2041419182050f5602cc112406186da028405e8349082a05c41b680a1017a0d2420a815d017e0184297836d014202f41a484170eee10540e7821d01b22dcc521810506ca0db4191832703d21bd45b4860d28224cca06cc0610a5602fe030836d014202f41a484170eee10540e581c7039e087407080bf01b22d5c5af8af3141228e4087836503420e8454291bb16b2183499988e5103a23345ad84a905da08f435681e90c860c8c154933908fa39920d0cd1f05da2d6a06cc36d014202f41a48415039e02fc03084170eee071c07080d9146e2d545038af1079e043c1d28725070e347c41b82e311c22a0499991bb0e9d0366296806186da028405e8349082e1ddc20a81cb039e038405f80d90342018439981a9137627044a386d32662239446689bf05da12a468f86ad033a19248dd89bc83530db405080bd069210540e581cf00c21ccc0d080d9082e1ddc3118529043a273c4e689490a0a0bb4472881d27d607a44d84061834203641b680a1017a0d2420a81cb038e073c20b80e1017e01844f287a7137e278c4ce8935139a279c36b85410da101860d080d906da028405e8349082a072c0308171043a02fc4c189c313d2254c118822d0c4608a4176832303d24ab2030c36d069210540e581c7039e0aac75481711272254c4e8806105b212a47088e0b1c1d06861b680a1017a0d240ae841481b30db405080bd0692105406c815d8dd617c206cc0d906da028405e8349082a072c0e780bf02ba05c60828fde82bb0d5c527858d129618144a740d986da028405e8349082a1bd42f840bd814203841b68a2304b206841ed81a913e602f40ae80d90bde0944375931311a613e43d987af0a0e2a5412b817123760b441dc8615074625aa0b8c5ef04ae096c0b881e51eb2) (ReplayFast.packedGroup 6 0xa5c0ac8cc7097e00bc9e787570b2e068c6814985930a32b24d6c73f052226b24d8c985134d1b6e28a86da935b283c2548ffc847f232c11f49a7995a01f467b49a3855a4e9a4d0c4bf0a6526164c2849b0c4e120c6828901058633f467c863702ce121c21193fb19ba064c68085150ac6497c44a8308933f14542b18534933711cc9fd4985890226124cbd3fb19f1261624d89850c86019c67d42dd805a0c6416e4985890634124c1c31902720b724c0c8bd273d25f69ec8bb28347092c18082f103463f7c542497b853219aa4bcc5150ac6491a4bbc7052995225e2e78751112d25d68c080708def1bdc9084973852e0b0c33544a182a61282328c73f0ca2411c63a49698e8644a2072c51301ca144241bc24b1401189e3138d068def36241618299049619f417c872b0f4e3f52379c2150426079437b86ce876b19dc1da461d82aa4ce2192c22b0c3a3dfa0d1c6f71fb10396379904c8163026401985d3024a1b940d1883701ba03948a98325018902b605880030159259e1b5820714ad1e66213805e844b1e641124961a4da3dfc2ff4137804e04dc02a495f80ee383227fc0cd09fe0312390c2910e41255e113867a8eb31d6468243fb9ab6114c6a842d39aaa114c6af41eb85a60fec0f546e78e561b9c88a48e989360f4a388c8e90e2125560e0806a92a7021467d494d80ce250a49bc93719ed252624d9238928f348c2298d24928b00ac8c443d787ae0e324a1cd5f128301f465f493f8106325a49dc7010e061eda49ccd051ace352463b8cd8926f01ec6584935867e0d3c12b493380ce3482498c4132245212e016884a90930a54424492f82a24942496c2712461036622c80d88a53108c29447958bea2cfa1d7c3af13f11e263c487948e1300ac21645af8b5e44ea242c3dd0e1108be1178484925700cc9d542c5858a30ba199c6e70665249e47194a886b30d6486e491f8206516248bc495283123e628a92d491cf3d34a2948e588aa44322a1c02f0a85212e1478f469093009c6fb483d804e521240ec0471ced1f3e1ac8dca8e2f04f438b4011834e00422a8c4232741067e2a8819e87b30f6464347cd9ba20a046e047af867a3e0a3d5c3390d7e1c723c3cac500bd044e1c1811286b7513c8b181ad21dd0ba66148ca681bf483406f42dd870607741ad82e905ba07b498e88108f0304e401787aa8cff09ec9ed41fb83f619fa3b4c98f131a1e344c8470d90960e4c1d589a08e17256485e895c8db3060409346d78ada459a189c313254d1b562db8ca08c071da433e43138626027c97245f182f64ec22e3c0731a0114f6020937087ff122476043fd8912484a1e4c6a11a5d0f1e382923924562364119901b03920df21d8c06d24710eb646f8f7f0cf10ea692790b6872f295429e8a3a86671ebc30b433186620ccc547878115190e3e5d68ca086c3384407d8e1686671e1c3cb8aa086632a6c54f878315150cb603a8d2086530c0491c43278b8e445c10b43238bd61dac33e42e594622cf4524860316ed0956160906a847f1084438423d892240d207ac37701e903860a780e0844b0d84385884907f906de396874c81ef0d9c07b81b6837b0f6c1ec806e836f1b5c38741b384fa347a061cb4f162a0d840d98ad50186239440e81bd06da089453f81b723762d0c11f8b5107620e644dc8aef0176403c97483230d7228d40f4860d047a461c554423f86da46ec5a18361244a20f499489b9146a07a41cb860d11f106de1128a7f03662b540de836d169e030c47487cf11ca207458a8b390f360d8412a9225107a26e451a91bb265206dc5a181e907fe1834198823e84ab2d3c58a8b390f360b92112c1bd169e06cc56a80c311d21f3c58a8b390f36089412a82e58f7234fa12ac225244a26e40db82e4844b0ebc1d68b51244a26e20dec225146a2ce458a891f037a2d3c0d98ad5018623a43e788e70f9a1e6c1b082e908060ccc07c422596722c5448f81bd169e06cc56a80c311d21f3c47387cd0f360dac11281ff14fe0954172c2e5065909561b083af124e2d4450286f101a63f2c193422583662b541b58fa50dee144a061cb1516721e6c1b092a1165e1c3438886d50bde2d0c1c78a3506520dac10380b90186089412a438fa65e2d320d9cb4f16722c543cd86d9169e2c5459c81b30f3623a43e7838f137206dc48b832c871f2d3c1b081b311d21f3c3cd81bf244e0ffc50283c70be22bba0d9c79b06c20ea41d5839313722d44577912f071e2aa450281b30db223a43e783c8924f0ebc4938b509253122c9db4927872a0eb4577838f137124962c388d2922f2c541778b4c87930b741e4840285ef0dc417b841691f7072c82743fd87920ff247cc23d15de44bc55448f3a2ca113a477c6371dbd01c68b8807081fb0da420b406181fa018246fc679046619f246bcb1116960e6457448cf8c6e1f6c3e987c911e61faa461c3531d7e3e5c117821081b300c431b827b235102f606c80bd118636e2466c39f12b1036605e80d8917f1c1c70c48978ac6145424482c3112e4c142a648978912225c430843d007e404207ac22701e922b60a98ce28a8f041426585468f232db45b78791163104de051813691071c1c382844690ff018c69d4837867e0cec0d1482d8c6e09ec32747f988aa1ac23e5c8571ee2216480b81510e7e14dc23a864c8f67145439b915a8f63)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x120c137c0bf07a61bec0428c9c815b120c91c80ad114e48e491a8f91053e0cac1978d1f19c2342c1378c94865f020c64b8c93191e0a0c1c18a6914ce1a9c2c38ca6865748e469a832b1d5e36f4732826f84f209ba195c27106550bbe1778a62865732746898ce904df4e44070c8e70fa502b624180ad247248d40be806b003a04ac21a829f22d60e3423f80e10cf21ae42cb861b065609bc16e832f1a163254690833584f20222197c0831f32325c5ca8c9285bb332c0418c8c84df48e4056817d053e48d4035801d01c2165c1378d351d5e36f471d81dd109509be91c80ad02fa48d4669923900d6007414f8d3508fe09c40708597048332740448d4281c347bc32f40ad890600540568423065e09bc66580e1192a3384685808f04f2146c120920084df020c6498c8d191e04ec64b826f05b90cbe6928015015a108c6698c9d14ee09cc6898ce921720774047851b0fa61f04120d17711a902b62188cb114b202b4657802d195102b62588caf130632a200ac05b002a120c2db80ad247208b414c8e3f2422092c89b8155242902b600a848300b648e4116847f0532480c9088d89049647d417d83ed0e66526418a82ab0ffa19e42e780ad00ee476c51b8c8f24ba0e0c0a083bd10bd02b6241847f012b350c69a8c9d0056024625b8ce8802b120c04880770ff60f341b18091086a01ec01b807700fa114c41d908f193e158c8478c9f0a2a05540518c930062325c5cd8b9f021a010424985ef084604145128ca70e76077413b92c9097212f425d80c922d20c547b485970b3a02b440881ed047218ac2e7925d10be00544cb87d110d6206404a8335065e0902056c041084621749a387c1015a495a41dcc930062325c2298c8d097e44940a888571ee21b5c6538ee712f2327a1e6c09100ee0f343fdc47f19311f1e01687c6879b10d41b1809100f600dc03b807d092617bc321866108a6324c5cf8b9b192e323c01882770706146c0a08e4b047e214443988870c8218fc21584bd09761f4446487fb193e20fc1e68ca68ff74b2c90e47c783ba0e0c13b89f1011e1f1a1b1c48306c50f362b683cc86c73e8c048422180b608b2048c483012104be692807919fd024602d822d012203e623f8d428123024464e40ad8c8220ea048c1a71f4234d40158d1302a60a3c02a87d30122334c08280ad211e05546ad8723144a358a056cd3502a633a41c18e4a81230a3c015815300aa1f647b887d7210e1f4c42e87db102a016c2f780fb08a20b3c0208493086a12fc18c8089015e02b42cb800f011a02440f682390ff60d8ca41822101f2231c21f87f7141e04ba540c2c3032619f453cd16b268529de01480271c7129ce0a08da090874b1442192f082df05bc7d6461d82fa18724a8c18b20dd14fe28a92470a7e495a4a7c5651bc5252e07d8ef4847708ec64947a58f4a487a172c67b1fce0b22114ca2d05c907965398d5c8173079401c881d28ee085c11480b5017227b2302c94f129618144a84a739a4a08ec6894a5994b232ba0f9c339068a095c0f94a5d9e7a258252cc2831965295e1a48f7f1fcd29560a98ccc87c3119c1f04a51827e22b20d9c2730365283626884eb1419293e0a78fe2949b2a0c48084130b0e238c7dd82492035292e88487670aad29262b194b4948715ec3b391de9477146ca104a399932315464f4a37893610d47cc4a3580324a8a518d26110bd0f9e10c893507cd28be31e93c6944f04d428d9096932f14644cb48978586410c44b867c944b161c8fb4a2388ce144a3b2c12d02820544647902d191910262048764829b104c2c3902a815b0c640a680ac94430b0c4bb91329437498c0b3855c941f054c9624a0da32a10fa504c15721f5281e3a589d0940b139486349fd8ada158c6978ee71a4d1f1e3e3847525dd27ee1328cb293f3343c2d08d4893ef161c5419235241a4b1a4f9c56f006d27c609c808f03ba0e0c3e2880520cd27b67f091d693d7050486449e9996a32bc1688cb293bb4bac71849db9dce32ea4eacd1b05a234f24e9c45319691c9e18281930e4d273e04c916c93970fa433e49c39e664fca1fac41b07ea2c3a474c00100cd0fd64748d2f07ea347a4e0c73f207d26ce65f80011ae5265e320882e930b12e449548e987e2427a3a0c14b026a338a313c459224d00de67e89c100ee32b431389b3058601bc01b8d0311d2341434b8457090e108c31b87411a02064c4cb8cdc8a4318dc29048e988fe23a2290c28100524b444d888af11721fac3ee852100a908f6020823c806f189c4d988e9130a126c01b85bd0b6b0dec1164037977226cc31388e9130a00dc24d8467045a20cc54182c3202201bc022867d07d23cdc1a9871b0c6616d415346279366126c3138985045923a647489c119f62b240418cf692f715b442a86a123c123a64e18985138223a46828985006e126c5dc89cb045a0b0c4bd49cb8936189c7d749c9855612da4e3c27d18e108f615c863d0479271613b90c2938733ec4c289b3090e126c2298c9119ea33e411681530c4e47cc80890431d121f4a4e0c985192117f6a0693a310a217f46fe49bd8b462fea4ddc0831a3d26ce474898599fa12044c249b18d2e3d124c2c985136626c24bec63704ee25f24dcd0c320a252ba4dad24f085126ce67d8453084612342418d0519f21cfc13f82d10c6e4fec67a8cdd21f6) (ReplayFast.packedGroup 6 0x32b426d857b24a632ac9c88cb286c71bec91c86fb015a0ef403b92790c862e4c65e903308fe1764160836308a2237493b91651e6e4e9237dc0ad00520ef497c80830df62364915817d0556338425b862a873b020c694428389b2137c14140ad877a02b41ce934f19410e761de80ad0092404464a893f0ff502b6056923884c74694025839c815b0ef41318c9f045a190c5c98c8b08fe326438f848d015a4d4465040ad8062189c428885510ee02b4653906b1dce0aac64b8c8f04ee27aa131c3bd0c862e4c23f8c9904c61c7e93c845108b2328481985d911ba0b0493b839da2ca3cdc38d8c4c84c708b4645807b193214542b1853b091a49e43218263194240cc2ec82ab058219e41ce8777243e0e2c38f91db03ba00c42108b9b173e09dc39d90cb259218fc25e84bb097e1f44646810508c61fdc079891c873b32845c990d3194d098e64c8031091a189c2d1885910ae215440a87c91ee221dc0568ca723b607c60ee827723da07c411c90bb0556098c1cf839d133d0ef64bd8969077a00544cbc0831a450ef63218b93002a0ef46a98a211307020401b43bd8586005413c847f1a8249bc1de8081027e01bc01b817d115925ee00a8c9a92d300544afcf9b19350a1609f81dd05091b86370806a927f116461948e5a49a113a464c73b13a1225e00a80e090d742dc44689a085130a24391484b9e4e1c8c78d43a9897e0ea241dc18522051a960a787fc87931a941e4428391061b742c3902512d2249a070c0e11baa3b22070c0e11b0201f46dd40e18106257a00ac0e105060054241826f059e0a6416185910f8349e43354147890209ba00ac7c101c2005421a848308fe057467f8d35193a051c8528d131aba0ef46a147c181c20cac0708435006e02042438283002a410c80884831926173c01f8ca108ae10f442f885308fe503464c4361825e32e2141c0e1090608b2070c7c110760a0c241853f04b62a0c91a85b5221e0cfc1b08015086a34d423f815d107e38c469a8d43036633a4528802b01c120fe40c8d4290770d8469a87c10506120c91c8015086a11fc0ae83611a8603ec2358299005632e413e815300aa239453d4819938e334a3e0c48306c232721dbc2c1080e0bf21b0c015076e0a0c1b0853f010634a422b864317262a0c91a84830b6a11fc36bcd2106e7443c19f81b306e631c471882dc876f0054141848306c214fc2da843508fe057423584830a7e32843218b93150648d4887833f076e38c47c8862b192a323c3529412876f120c29f8c991942121c16e86d7076e329a36bc4830c862e4c269453f85322fba269ca83246a443c4fb911322690d8600a84350506120c91c847f08d6057414c82cf09a601dc1b08cb300ee09f453d8a6b0d42161c66144d3890648e4645828308fe120c00a843508d6057414c86431726121c8ed8c99194214fc64686d7191e0e0c28d8141020a134c3e08ca689a7104c2c384d303ae327c804856315cd1b5e5d0815501321b5c65386a10e7648545a546d782aa104c8fa82fd04860b047a18a248a7f01042438781097e44940178151191e214442b87df10ba3dc436b8ca708263b9c17e853f193d1ff62b28515053d1f8e13e8f128a7f14fc9ae47c7a0160ff23e0c56d065d0ede4bd9124853f12fc0179246850711fc1db8483002a10d4235815d04a60a7c1418d3503ca284c85282711b790a0e31587c10106324c6508c9905063d9a3e0c62b192a34846948d0b1e5e26f232ccec71b7a167473245b58b6a2f6a315c93f1a3d186e0418d0a847708ec65045b59742020c5e143b7876e2a0c91a8015086a0b3c161904317de478c2c892790cfa17a488786c5081a0e2c17f865d06f244821dbc3b7090648e21dbc48308fe00542da8d35086a11ac0ae8d131972357464e8d4304f207742d183bd1ed217f41db8a7b167a19645a545b5802a11fc241843502ba0b3c2da8caf19160d8413c8cb3137a32d22dac43508d605748ed80771926328464c85b504ee07742d184131ed217f453d8b3d162219641d58b4a8b6b121c6508c99194e25ec896459d805612da269c4130b0241ac3b081d7055619e40b385cf0fc64a0a1dec5a312890cbe39d92fb015b15b435084aa802b02b424185b7002a16d41374015815a16dc24180151ec649e412d847f065e2a0c91a83bd1a4210c60418c98877b121c887824d067e114c1de8e3102fa0b740359125007e2214428861110ba44c431543bd849a0cfc1b98c95192e323c13883830282239c3c08839191a4bc4081831f194e40942694373810606cc0158a511a3e3384070c0e100a90cbe056801524f2120c7b1825b08fe2a0c91a8d351a86120c64e81531ec63494139910f049a0cfc01580550fa61c6c473858f19d2114471894c2802b120c00a85ef247211fc1de8cb8815b120c19780ad059e16442118435045a0b0c8088a8312ee01bc33e801d002e00fc02283e906a63cdc17f836906e60f4c01b8081192610c45408c9f08fe28dc44b4431992e058464780c50f8e32321e9c22d058601bc33e83e9059e16444bb9011008a3cdc17f90b5106609b469a8cff193a344c6b18149005201543e987d911ce3dc46748a0f1502356a197c483065d0f363c08ca8865f11fc056832f059e164451080150bde0ef64e98363991603ec65a432f815a0b3c2c88a21002a32e2056c0ad0657)) (q (ReplayFast.packedGroup 6 0x29c06d89a9019a16fc4e892f924f20b3c2c882550826103430b883b0c121bca12ac0a70096036c4d480ad019a16fc4e892f924f20b3c2c8829908fe264c06882d70492095438e835c85af1b9c05640a781b602b406685bf25f20a64053819d840e3f6419440db815a00e406689d1072207f414c82cf0b2249e410389cb046e0c7c8b28022814f02b44e88299076e029a068cd3908b234c2053c04b13a203341c889a9015a16fc0d392f924f20b3c2c8829908fe07a47c884fd0de2103430b883b0de607e41048ebf1f7a034433e921f04621b1c06d90e505ae0ecc0ce8959014e243216bcd3f05ae1da4350890f014e26fa379c29908fe195c379483ba2ca1144984478da2ea1122379c6f30f130ecc4b788cd12b51bce69f82d70d42278417d89e30cee280a378c2cf0b220ca40fc82091d7e43ac06d81d089fb02b44e892f924f20b3c2c884130dce13f475f46e785320ca21c8c0ad24f20a641db81eb80720b3c2c88237018a13fc36e8f42819b27440259279059e164405682990cbe0e4406681eb02c600e46cc83eb046e42fc373835287d70b040c583ea8dcf3d0c41d41eb819a02b414c865f13a249e40f586f10c0a1b9c7ec88ab0f611b9e16785910072366411b90bf01d6061484541eb819a012c05682990cbe0e444e892f924f20b3c2c8847f246e084c46e824903d626a412a8fed06ba101c304cebf09c7138c0c291e486bb264c69f82d70d42278c4d2857b0f36273212ac2550b02104ca448ebe83d748dc01c8219004213fc7c440cd809602b414c865f072227440d392f9019a058c4d486b30c120f1416084070cfa264c3b186e71a7e07ac3508d3883d725ac4bf89e3131a275c4d2835d03d51ace3788fd90f6209241944609809603340b180ad0532197c1c889d125f249e4167859108fe48dc1098ebf09fa487c33e82f51326137c22491db08a2384c6fa8e291bf513f6209858729110336056829913a20edc06680ad0532366401c89d100964be493c82cf0b2208dc8b290bf239a0d4c7a1910124f23d0c8b28299038a070c99689a706020bf422781f70cee4abc27e87bd22ae1ef41ab83a196363e3c5b6878516310d5e5f98ca6819b02b414c8d990072012c32f839125f249e41678591019a181411b916506ae03ac85f802305764a6c4d381f713da13f427d84c70de61cac3a186090ac61acc19883a100a62be457b8a1f0c26277a359c1530282369a304cd3f0662476c6bf4605858219f43b18fd286af02b414c80cd1b3200e4025865f25f249e41678591002a198411b916501d6008c85f8167034a4cb494d89a703ee03444f684fd09f6131c379872b0e861acc8ab8356871f1824302435786ae0e3a304c6090c264d6a304c9e30c122762359c6b3121a258c4b8833112da0d9c1e886ae819b00e445480cc846f00e400e8021012e3afc108831f06a6044411b40eb807242fc1a9916509be03fc07540cd807249d491b80cd09db13b427f84488c07054c0a88d9687db49e44e78a370c050ebe1f68a61075e2b441cd8ae48627026401c90bf12d203fc062404b859e164405689d100960c4c51b89f68eff11646a646079716181c3bf87890f1a2caa51bc2990676272c3d88a13840e197a4fbd27913d6180e14c865f1fbe027c180431393a20b3c2c880ad013a180c05682cf0b2227444e7809d24f20c4c4f8c24922ca3cf2189c0ad059e164493c89d1013a0c4c14c82cf0b22274e18082fb081a070c0e582bd22ca44041a949cf813a49e414c865f0426027c301c2c102fe45b433e409f9d7e213c2f8409da4f20a6400c8021013a027c108821925ca092475f81110c050c4e4e880ad24f20b3c2c8829913a60c4c975812922d60e2446f8fb71d7e4cea025d279015a055402582c102fe273c33e49eb853216fc1038fd90601274e90a865e93970b044e543ed87da3acc53049d1a5f208b2025c09900720b3c2c8829912d2033406284ff09da112400f804b1d7e08424e5c67d07ba0be24ded4bb22f1269e93c897b0582272a4bdcb9122ca11224b4c099063e1b9490a916522f2197a49fc5a310d524de274844e923b13d422748dd88a23e2243bcd4719da1e0466b471f9a3e054466546fb926e02144d3462da2d64c7c1c643d380920f4a30dd06321110ff60a58151198d0f4e7b084ef089d0ef669084591a510a160c5876b0ab9090602682e4815b120c05641f182a20a7a07cc56f286502b60568d1301f202b400a8d4e81f3090491c81f1015a03e460382838bb23f9c93c826284834d3c07c41f181f24d3c91c934f059e16442ec8fe724f211fc2f780ad07a6350c07d845111ba49dc8b28f3721f2196c31640f983e202b407c41f1815a32740568d5d03e2349491c924b11b205f41428ce883e302b46ae85a3084a4be4116827904820a0c6698451020a07c4949908f097233a409f859883e302b497c822d1a6a356c0828bd702a61c8c2cc8d63097207c42c38413144a0b0428581d702aa4cb2141c5a3294907c633d85df0cfa1b7493c85870ec6104c141920d124e1e8c28840ad802a02b46888c930c36324c97c94da815b1bec91c80ad00ee07c21b1cce5055612dc69841f186c61bec05683bd03e211fc65a41f18052168c22c862710b2215c42a88150f923dc443b8081195a1c7c65d83fd198607c4659471f8052189c42d87dd0102) (q (ReplayFast.packedGroup 6 0x9bc05682c90c2202dc32f820b038a046c0be81fb217e0b9422284430a210b26056809505da058c025826f146a221427388d903ae04ac1c8862d0e5e178c16442ed86ee012c04a81c7015a197410991370c223f54396812913520bb41c783111da10dde0258095038e09bc0ec83770c220f443039239245619dc1e943778c8617dc056804b04de07441ae81d924f222141c883770a020f1a1bbc3910bc611244bd84f106f9071e202804b038e3e341bb8755068a07da0e3c04b080a09bc22081c7016d1106025840504de11040e080b6888311040568405012a1d148c584e38cba084a220c6430096101413792790bee161c3df9489088213e45204405880a012c04a826f09c6058c27684fd838602da276c1d709cf05f491c44e3880a012c13792790c86076420584110bee07ac91c44b58dba25ea202c04b0b0e09ba1d2c3a5080911063dd87bf0ec641fa1d2ca4f02a236521cfc39f15da2afc1d28ad287e71e5c3ce8b28859319f41c482c887db45ac98f8f9087a334fc301838f1ae10ede3bf8d70876719dc303439f936e26541cf898a87571c344c38991073226221d3d19724710e7602492388723113c277844a86cb2ac41b28ab286ab34bc1388d3e867700ac94743218c5634d204bcd2f1a7e05c404b42d78072026485f8e3084ab1c1c5ea4237846e2b6c57d4237846e0eac1cf8ae0846f2b041cc8ace812b012c04a835d046d085e1ae812b071218b20fdc1fb0cbd078e19e81e303ee085a063c049126e3d8204ac04b012a02de46c9238812f39f477c859d1bc50256056804b016e031c93c809506420c7c06080bb012e05840e281eb04aa290428682c911a619f43ad877c84ab2e44996855511bd07ae541910e812f02b405b9279063e459406080b5064200e485f81fb0946197c164877d0e5619f204ac0ad009602dc04a8105012d02de1a282d6812f012c0568097016e13ac5208254816f025402580b7031248e20d2c8df059219f205bc0c7012e02dc056804b08fe02540e181c502aa3e4493c8595002a19840f5893503ee0694916835500920aac0fa865f06761ef41c88d350cb2358c138833087231ef41ce84e90c560c441e48391162e24645938b2316322b8c06a83d10f061aba1c8c39114be0e4c533439d94d618ac18883c907222c442528b1887230e9c1ca8ac6867719dc09084b5089d07ae056803924f2085c1be81e3203648e204bc0ad009611fc063809502aa00e406592a51d26007404b809b03ee09b419e837903d60b240d28c430cf907ae0e181c500da4ae415581eb088214320f5cf9124f2012c05685950cf20c2c90f81eb1a6a19641c88d630d4649c41f9833a8723377c4258ef483d707ac18883c924e20cec5db8adf07262c2a19dcb230be62c82188c39d194107ae0f58d3686171efc3ad912885af0ce412b831084ab404c4428fa8818f031c1ae804b046f4fbc91c40eb814e34d2063c04b018e0c34056831f012a48e493c80ad01d6025c1a991850bc619ea075c039217e406c07541f7926a07dc12b40c7815a012c063835d05ad031e02580ad012a0c2c49a81a704aa34d401c86431c12041488f92750192029c00e80211f523e4410c82370cba031a185c0ad00720c2c10b42d786760d2412b8885058e48e212ac25506760d24056804b05ad0d761f483e50cf90b5e01c8257110a085c010801b09da031212ac0ad0096190c5c992790072095410c802103c603147a1826e84ab02540568643172600e40829275019200740108097042e08dc0ec84e709f6112211bd27905ee104481281f79e82255a0f5c7bf1a3e34fc35385690f2104863778fb2818f1c344c78989132221344c3409584de012e0568299012a031c02589cb0c0a284a063c095015a274414c8bef13d6031a06dc15302a23642063c2990d66197a025c095015a274493c82cf0b220a6411b8105063e45940258121040e031c06d82fa82430b3c2c89279015a0c7c8b28105053208dc01c91cd217e07dc1a99101018f070c180404b859e164493c80ad012a0c7c8b289d1020a0a6411b803917de012c69a8969018e3ea40539179059e164493c80ad063e459414c8237007211fc07590bf0046269c0fb8451071e0272053c15314e502764a58dde812b27440568299076e02b44e88299009649e41678591012a07ac0538163013a27c44e940a7815a34d41678591014e195c12a40a78cae0a640908789014e26a2090d27922d63e4409088df13e24cec5d3425585ae09544d442d785321e247c88255813a04920f5c095015a274414c8bef009634d493c82cf0b22197c1f68213109e058c75f899308263fc433e84e3243d025605689d1053249e41678591046e07ac04a810513e200e4167859104220c0417d801f081a070c06d409593a202b423f829924f207ac0aa82cf0b2208dc02592370426090c75f8f432202070c17e82ab012903364a78ddc814f0274094404ba4f20b3c2c880ad0532012c06680a702c6095405a8207063e272c8b28e9884ab02b44e88299076e02b402580a702c600e44e89279059e164414c823704aa10340e181cb22ca440408888c284ab02b414c82cf0b2249e402580a702c608dc06689f10601067626392e481b7440408840a793a202b406d80a70582101c51b867d22d60952053c0db015a03342df92f90532067402580ad1f22) (ReplayFast.packedGroup 6 0x1bac492861106de1eec40e82f70eb645240fd41c1802a006c13680ad053a0a6423f839305f211ac0709063146a2214035817d1f220e7c64d812d0382058c85881f485ef50ec2f0867720410b1e32d8235858e006c071865f075a120c23f801505f211ac6a982350f520c4c0ce916114f508d600d82c70cbe02b41d6848305ee081c11a826e85ef0c848b583ae846b005400d82c70cbe11fc6a9846b05f20eb424182f712c217fc11a867707610bde93c801b002a03841909197033a45ac1b780b6858f038c93c865f09060b1c17b8301216a08b217bc01b064a410c11642c7815a006c071865f075a120c00a853f082645ac194830b040e0eba118c6a30d4e3c0a0cec19d1a3e09cc6e141cb8036225a0cec27104fa36ea08dcf091bb601dc70e40fd9e12376c0418d2e81c7006c1c782c70396120c071801b002a11fc08d80fd07ba08c4362865f04da0bdc3d789ab07363c5207ec11b058e02b40e5848300360be4071801501c206740de82f701fa106c1bb8885064201ac0e1839e833b06741b88369042506760de819d083a07ac3828a4718c1046e16381cb0906006c0718015023648e4541826f246a0e2c36285e9043b06d41c4411b815a11fc16381cb0906006c17c80e3002a0e7408d80e10b6a09bc1908c9b150648d48cb831f0439046e056826d08fe120c00d82f9002a03842da826f06422a0c1bb9235232e0e7c09683a704023e3408d801d193607d425c80cb043b20fc04186d683eb0cec77780831d89046e13781f500da01ac08d82ab038a087404b43a7910a25541be439d8396197a1cdcdd71e163bc43918ee4872734d44dd8dc2858f006c163838f88fe11aa163c8d3015a072c241801b05f2038c00a82c70ee223d40708a832026221403686771a66235c516838986223c0a163c0ad11a6072c241801b01c600541c483751f0a105c44283db058e03821c4c0ad11a6072c241801b05f2038c00a80e104de0e241bb8885064201ac1cf81c5046e455c6a7438986f206721bbc67911be17a4362862c85f311fc0ae41cb8906072a10ec0c3043a3f1c589421d96722cdc3bc8b348397005400d80e3015a17046a981cb08d6038432d821d06262a0c4b0421d80360eb43b8801501c602b42e0846b02ba072c07085b1150617a419083af11ae081c5198d528397038c241865b015a16fc00d83ad0ee2086c19040e3815a11fc00d815d08d60a6432f83ad14ae16fc2d88483059e07a400a80e317de410c2c582c9064a3f142f48a2b166e2ccc59a821d0da6184c95640e382ba11ac1c586c70ee20b9410b82f9045a038c07481cb040e25842ff823305f5072e1cf830a81d307340e5851081c7139407480e3069e297217cc15d05ca11ac17c830b9a6a3e6c6e142178c2e085a17cc3af11ae081c51982f904662582172cdd701f63bc210dc8d30c2e0eba00dc0ad0c86006c17285f726a217647f3867924f216dc8198595243e1e9431087a722b20c2c126821b09c223ca172c01b015a16dc90885d9269e0b9412293ca85930b2461a85650ae23a6a06ecb6d01ba2dba1aac79307e50bb6017802b19190b2661a85271d45085e312830083e7350c6ad87fd19a5071e1ab8d62833b1d5449a82571e82089c340419b82e2358a08ec3b71ac502ee8b2878c8037120c00d40b794da296c1c98a64816b2bd41cd8ad6812b2be41cd8ad880970ebc190401b8096006c05b809509fa059204ac0950cae02b400d81c7009602dc01c81f3062602d41ec9279012a26f4056801b038e012c05b803903e60c4c05a90bf07b223ec93c80950422032c00f819d01760f640aa841b0eb619f4398811d033502ee27e8160816b02d417540b78036012c05d8163042e046c05b4217809602b404a82c9073a45e2060d16b034902ee0e3801b015a012c01c81f30592030405a80bb015a0c7c93c809522f245947f3835d042e110c222816103ae249428742c9812a195c0e3804b05920bb41d742c980960c8200dc0950cae02b40e3801b012a16fc1648fd90096096c18982eb05da04a44d4878906410bae00c93f08593025432b801b012a0baca6b80ad0c22012c0e385c1247209bc91582c903b20aac2c3809707660f4a175c04b05d60bb691c826f009201ac0be83ec85d7012c0e382ec803702b400d831f038e012c01c81f324f20e9c137401b838e012c056803903e60bac18982110042007c00d84ff21ae49d2189c75506e207da176c99306410bae05681c7009600e40f982eb06420fb44c942eba4f21b9418942c98b7e05f49b1865725d604948b5820b003200841768611040e3f6430387b71a5e0b241aa893d12d60bac4ae42ed84220de41b886070f6e0b241aa870b1a7d071e32d809481bb1de45b8409585da012c06e8755038e3e1404a825b03ee0dac91c826f06420124035884f02fa058c32e899281b7036c69a42ed809603743aa81c71f0a025412d81f706d648e41378321009201ac0be816313520fb41d542c98c0634fa105c62d0e5e0e240d0c8df1f6d037602580b70342012c137825b01ba042416441a1809609bc10584fd0416025405681a11fbe138a0d0c20b009602540e380b704de0d740e4841706ea0f440d084e713510b2693c835d06a612d427b8a408417012c04a81c704de0bb40b1820b016e0d740c0817d243e237c7fc867c8417025417681630096)))) (q (q (ReplayFast.packedGroup 6 0x1c624180c300e1025e34586a31da9025635383c90d1e3b6a038d23900e2005417e93230c0e071a038c65f0b7e085c91c40618906030c00a80ad012e197c03086c11106095400e807112ce3ef41eb8bf7284e02540e681c9039e13ec09180c913521e2406f40958662037c04a915717b50256382836501ba02d404a86690bf23202038c341069a105c1a88015059a0bea030c65f0b6202b400a80611f0a101c0384061a47202b4206840722ca197c2df85b1002a509c066820f03fa3f640309015013641ea066c0ad081a101c8b2865f0b62170400a8097284e0bac17d923d11e60e4422584df08a248ec01c80cd1a7e0d5c6a188191bc5033632f85c10662037c06d91571a86206406640db81ba03841d286a101b503862e081f30d422eb436a40df9a6a476c659409791a6185c35d85bf0cbe0a643d78f850bce221404b40ad815a1c043818607183d02b605680c3853248e2056d2390cbe16fc2d8801506020924801896700e20d2c05686071f560bf2056cd3f075e0f7c17e4097889e13d4225407183f2092418d8ebf0412172c479404ba0f209ba00dc4d70215005602580ad01c21bdc241826f012e006c321801500e203840f580de812f012c07080df07b202b437b85b7082e0dc41b48375110a084c03691590cba012c07080df07b202b400d80150dee106c20b83690b6e0dc4442924506ea120c23f867d0556025c03581c90386030c3bd40df815a012c070801b0c860054038927909061bdc1379197049a48d464d832108fe0b1438d80df0b1e0c7c228883f06e635020f1c14f14a9072e2f78960838309ec4dc41218e0604820dac02f06b506963438928833b108486d411b88c60d62074c27b179d038e24c8e14818303041f6834b0415038600a801b090603f2061cdd9038102e61fd88c7193634cc05bc27d0e45012e23f801b0186190c00a8071009602dc3d383ad0666046c07440b788fe006c23580b902361d54321801500e2030c0fb836b0096120c3a1862d05f2197405b40b988fe005400d80e30906046c05c846b03f502e63218015003601c402580c30f461c0405680e30906046c070906311be19e42f480b90c22138a04dc09b098e45e4065411b890602b414c8643002a006c038804b01861d1408d87a7081e067433c867d063a0bd47ac419d8186046c3218015003601c402587a70759046e056829902360b0c17e411b802a006c07ec95f1a9d030e241847f018503a6235811b1aa5030e00d8643002a01c402580e90cae02b406180fd066611ac1c4811b862649b207ec29905861f02074c0150036072c07040c3890611fc0618015003611ac1c480ad0c86005400d80710096038c07481a524d903a64698fbf09c5030e0749279015a0a643218015003601c406182c320860c041158323049225d2061c01b002a046c00d80ad01c60a64235801505f20b9407e864300e2012c7df80e9018615ec11640c3836a030c33b82fc81fb084c469926c81d3120c23f8643002a006c038804b0cba078c3218015003601c402580e901fa06747df82f908d61d5453e8a6d243e1e1453f41e38c86005400d8071009603a47df80e3015a0b3c14c82f908d6072c5f782c30b160b24551867d166629d459a8b31161e1dc4112839515cd072e00d80e908d60be40718643002a01c40258fbf05ca06960da88470d761b143a440e988fe038c00a801b01d211ac9368d5281d3038c3218015003601c402580ad11a6138a071c643002a006c0388657009502de0ce80b70725030e06183a116361e2c58840719726317a025c01b015a038c02580710ec20f641d680e9034a41e42bc861a8383370c09f8e6681d30a6432f40718096006c05681c101d2006c23f846b015a0be402580e3002a0f64038865f0532105c101837524d901c61ec9279003611fc2358483015a16fc1d6865b0c2e1d9c972915f09ae01c4137810b83124792038cbef0586410c7bf834f067a042c03885530a2103a600d80ad009603a40e0c31305320bd4121913f0cbd03a600d8483015a00540e080e324f2006c23f846b090602b417c804b002a16fc1d686170ece0384972822d05ca457c26b857b01d2494c4d482508097038c02587610af21eea025c01b071e02b4025848301c607d400d82f9002a197c14c826f040608743aa81ff03ee08040f18379036a17a4362838d046234cc46b81cb079208dc1aa8f08846315ec8ef421d802a006c05682f90cbe0a64101848304de49b4469888523fd080e78a8ee51d9a08c439d8b4a809702b407181f500360eb452b84830cb61d9c101826f0312087410391ff003a4474857804a843b07d405680e30906196c93c801b075a1d9c52b8015031208740359197003a0c7c1b6911d02c6074210ec2eb223a42bc1d78d328407006c8218325060107d6056801b002a08740fa80ad003600541018207075a120c8b583af0615087624181c18382197a0fac0ad003600540fa8483065107d614e81c185320382071c0ad046a0a6414e80e3003600540e08a9d0eaa07fc18981f7072603841bc87b70f7e45ac0e5c26f003611fc23582f9073e00540e2806f0cee08720e0c0ad046a0a6414e80e30382072c13781eb87b249e420881ea838302b411a8299053a09bc00a801b01c602b411a829d05320b1c23f846b01c207040fa81fba4da0e220fad0631276) (ReplayFast.packedGroup 6 0x4f9a089c26f016e066c2da825b2472334c0898467038613140b681c7867e042450241c38b6a096c91c811321e204240b6d197193a353c0b68d60835f4424878416f8cf60d747d84123a04a048a0b6c515230605ae3e990b882471d7c3de4113850e0a346db40f7897e1f2c89240db8e421af205bcd271ab601f406d8d5b090202da06ec02719a9036e6a280671975035623190f2819b118c08084df218d02e625c86f8816f020c64f40b5932e326a056c0b51a59014e23f8052814f5374652409b84fa044a029c4830043014c6ad8053193e02040108d0100a7120c053809b00a634d4056842102961cec89540ad802a02dc6f040a780a6350a04dc02119fe014e02980210eee00542c580a7013602e2052c45105cd026e2b48777014a026c05640a58ad21ddc01b80a50ea603745b8409b8ea62dc404d877307d206bc50540b98ad21ddc04f875316e2026c3b991191fba0fa457b8b6f14160e640d78cf8813f027c68340a780a6005434780ac814b120c6d8409f80f6330204ec08119f5014e2b480210eee00542c580530ea61a3c5b8809b0ee644643b68fdd26460d2c1a483c507d22bdc36386c516de2ab450583070732027447f803709ca17b41fb816d02d62d845b593250dfe088c19b409d8ad21a3c3a98b7107d2282c028934302de02046564053804200540408d068043014c6ad8021013a014c6a2809f20ca00546f492bb07f64b744538d92813f0084029809d1a8a34dc0be809f11b200ac0a983fb04fa21f490c409d80a602747798e75014a120c6ee40a59a6e005438b8f1e813b0054029809d0906327a04ec051057634dc6a2809d091600ac210827d0c7a01543e991730fd502760288e810ada1cec04e938c813f00546b440878d22125431e82af28ba4122029c053010e120c64e408780a6021c69a90a50e45021e6a1805380a6029c0108777002a021c3b99323030e23fc04184830d1e3e6451c887307fd021e02980a700421d4c2b4868f16e2021c04184830ad2325c7cc930f062e4872043c49500920f4c06d806d0b9e12ac15584510cea236422488c102ce134444c854e80a700843bb8015019a0084029809f006202540f480a70d1e1d4c02d81a7014a021c3f388e109061a3c2b48753192e28e439d888711fa29243d0879f097a0fbc38740a58ad22dc40288f2f024602e41ff8b4d10ea140c28084fb09de1f544918b8716ba2d8c02a80a501aa03da05cc77708a602e2091d2bb25c229444f340e1a5760d8c915409f814e008400a868f0ea61ddc04f84231216350406ed3232455027e28a863d0d1e15a424a8753013e0acc92f82ab112a22f49158549086e49f206dd2050b9e0f4a029c05301b6120c64940db80a6029c3478021090632542418f631932328431e842108b20aca066c773264648ca029c0db00a63cbc3918d0c80a7014c68f80cd04da1c8a066c0a700421ddc00a80cd0ee64464a13876d1fba4c8c1a481870d721b1495e865f075e23fc2f3821b1a52081c23585fe819b1a3c2b4875316e2283c0a98f7113ce21e497089472431014e053868f0ea600843bb801505323d8c02980cd153d014e01580a70d1e15a43a980210eee00545d6805308b20ffc43a8853085a165c32f8fdd16e2279c5a692e108d5036e68780a70d1e348424a82991a6218f413e8515141e241c8cc40cda84e4c8c17e40c3829e42e47b989a0816b020c65240a7802a352c05380ad89063292053cd3d27061c8a010c4830041026e5b894271631008691c84830041025622c87c70c4d008604d8c9d0136356c04d8d430eee0b3c2c880211a26025469a409b8136326464f851508421ddc16785910042324c00a8c8b194a025c06f409fa4be4de204dc777059e16440108077195e32d465d809501bd025e24c81dd0c7a0ae413b90ca812b0a3c3914091812a025c0488ed08043120c01040918d223c92010c021247101c626c844680c32e8403b8ba88043018400a8021053216dc12590f92406526417d90fd1eb1008623f80610042071c00a8fdd0122037c5618f9300e2350c0538421013602b467487e31c3e050c7114071a2ae01c2048c299002a3f7418082fd04860aac08280df059a44bc80c8f930ac201c4048809b9bc2377c6ee8da107061a2c3a98b0c80e301c405a921b1932026c43984ab08b2328204dc0b50135008614c80c300c20054010840d080e0ccc7ef80df0426090c0e38ac3019a17c404f8fb70d6e1d22066c0cd1a86036c06e8de10572360a06ecce90e2e3582010c061002a0a6406182fd06023efc12182490556071c16683df07ca036c095801900421ec410c40db819a32740668d431aba33a409f84211ab635840f99173092a1a2c31e8795214d033606d8c99194232340668ca481b701dc6608cbd195232d4066c45925b9030e32b8060812302b404840b580ee330465a8717195502b60158d42813b09f46f4409b94723292038c6a10d1e35ba030c061257a0a74908923880c3120c91c801500c2209c14c865f0b2e170407e807106ae3cb47938e251bc63be42e880410056115487f407180c201c414c865f0b8200542df8617284e02b404d82f90139026e14c865f0b8211ac00a82f901361a2c6b040ad80c201c414c865f0b8200542df8617284e03f405a846b015902d636a8077197902b6350845701372d245a687791695)) (q (ReplayFast.packedGroup 6 0x43bc44f880709a221e40f992a8856b146c31e8fb504ee1f2423987ec82db012426f84db0dc10386014849b01c2352c65a8015091a35240b682ad99ca087e1478d3082db126c01480e11a960aa40d380151a9232d450481571a1e34c439f82ad13f2351c0938d45043e333c019809925d604a48b5867911be1764926816c843f1cfc13d81dd005a0c640a8899f111e405c40a87c910821ab40f693ff07861a6c10f82b51f810ab65048d0f12fa03a4667837f0ba50aa665a807b19f50a862318882824f055c0c0812722d643da131c5d91fce098a14ec38322090a3e13f899a81c3126c6a5801512024be46a48d410846121c0708d45032607d667293fb1a61038624d80151a924be46a08423090e038467d8637277e34c2070d06519ca4fec1324029993203842c88d311a1e00a47fb409d88c6468c26d804d049100a6014809d1a96054c8f987db0f920a3c9fe8081245633ec6a085c90846050c6a2409d9fee07d404e42498af61c548638409241907d65e6849b002a4be489991e31a9235046a3815d1d4e108c29041038e6624c2070c5911932126c040807719f62f346988cb504fa0384667803903ea352c1248d4905323d8c6a3810302ba11ac6a088171e9d0926245827d1336229c67241f58936005497c890123c635240be8ea703e90386698827d0936009c85c80e10fa6350442e8423090e09246a5825b159a35246a28f6323fe351c01f933c8493005448091e31a9205f48b991be82070a64024919f231a48ac206824902060c7c79d837d123a3d8212dc68725610956018917a835b023c017851b026a21ac85b90e1035a3e52122c73f0b4e4704122885908ea4eba128c77700e1091692791c08487159428a87371ee908ee8df82378fa6428211ac5630db508ce39f8208816f122405b422ba24a3e1c3564225a04a1ee2111cf532171087622992dc84371944823847525f612aa10bc48d09123612109d2c3216d083e0a78737217220f43ec8475299d082e9f0841f16f908268df88af2871081e2cf83a8840746bc92b42018b3e25120ffc51b230507e628a80968337158c28a8453053d030621185150566497c42f88950872199c2a440b7891a389a038c00b1a5601c424081f880e3002c499800b00e21bec763806706c101c60fc8481016e002c69781f9040234942b18d1f00e24a1483288d91cc6059c0a08a3b111e221c3e48f4d16fd01c668f85630a2a12242c88d2f0842019c03881eb03fe030468540718842347c2b18d2f0b0e114422c8bc3077a1c540388d2d0d0e23e45b6819b0e3d01c606687150b0e01c42ec86dd0c52409448988b7124d08061008d1f1a4a3e9c24482031d8a108c942906527f6398a101cd1f1a4a158c28a848900ce07ac21080c19a3e06946968ccb02b644d430580c104da266c2e98ce08403347c692848904023ab4148928520ca266c73142018ac614547d381eb1a1607fe39f8031135a4b240a084b91996472c67041fda37e21420fcc00b1a5e02dc0d481f883f7009ca5841f984de32540fc8d251a3e0a0469085150e7e158c7ba854705b907e66928c950912347c91c83110a2a158c34b84a10226221c228845710da4c0c05a41238d064ac2089c73f02a6073a005c1130016048c6a4419b834e028c082892101e60d9c3ff871082472534005c1230016044c4a9800b016e048c244819b02264a140fbcd3120ca0a2c0fac99b19c907ce228921c8247019c210800b0d3e02dc244851500fa32cc8df88af0d59002e0898d4300ce0d840338cb9033602dc0338421001501c62ec8d9f08c6033438a811b00e21b74314824d0b76048a005c4970a2a18dc13a91b9055a1fb43f090cb0f92002c478806506fe059c0b984b102ae049a0f5c92f111a44920f4c637277d07263df83dd0f69071e31b920a8337066c0898083035232620cdc1130352350a089c4810226066c0418ca2837b356469f8cf308464fea0cdc48104de06f40cd41c38dca27720dec113016e161c0de81c308ce020c6498287055229aa0e1c1bd0d3e094c041823b19260a1c0e141bd8b0e06f40e485bd08ce1be438a84c51c6e18a40e382450e0a48e412d910f2036102c0a3806e839f4874848899e8393161c34f8489039211440418c9b084651220e4c69f0106326c18884570ac62cca0dec58708b606f42de85470df21c5406684c9098a38dc31485af049a09142ec812306861b243ba85cd0f6906f691c803d08b64db40248c271ec206f405d84cb1f863cec03641bd9ec24aa426f8c2726da161c9158233204a051c38c90130c22461419341478f7e0ed43de40bb88b6161c26581050dba144c83187190175044e6af8113037a051a0b6c04f0045051e240816d028e02dc0e48d352472327414581cf0006009c6698153007a116c265810511ee3f0c6748597145222bc7a6945f20b5073e64e81530e7e18dc85541cd892a39cc4c041c9816e051c6b18d350a2a20046a784232896358491c8d35051620040e488a7133633a20e4cbd717b6134a0b6c113037a044c0b6825303ca0a8450c41c3855228620dec6991ab9044e240811282db0a2c69a411382da044a091c58711061b3c09180ba82db117491c88db05cd044e13781130a8e066a089c46704de044c2de86f9098a48e412d819b0b6a1c542c381c71c6e18a4122901b221e01bc0de93ed076a) (q (ReplayFast.packedGroup 6 0x3966ab8c9b093634cc0a9847f1aaa004412d8037000e009c47c8cd1211e354205ccced051e34e2016c481093600b400a80b912be108c243822d01ca15842b684a9094a158c1ab817700ee32ac65f8cbb0a3614b439991bf038b22bc7cf41778846322c6478ca3193e080c28d91b910bd039624d8487084600540bb8077195632fc28d80e501bd069634b845711dd05de647849b002a328c645848708464fec8ed40b9805a126c2c880b912be08b403b81770ada158c4ed835682ef126c00a8077197e08b4243842302ee32ec8478ee719520d5c34d80df01ca11d442441778936005403b8cbf045a121c2118515050246fc3e990b923aa32a2072c4a101c746fc44340b98936326c11680b90ada158c1ab8ee7193d02e624d822d1916123400a8ca301c603948ed873f0172327c77383570e961a6c2bd8b6e8173328c39f86370846145405c920a81cb126c11680151946324c13d80e5193e3b9c1ab869b0af60a9c54540e583ba126c00a8ca304f618dc645848d01c6108c28a90cb0556126c00a8ca3191608b40bb869b01ca0d5a0bbc49b002a328c8ed873f01ca1d943a5889b13ca07145b740e3893600541358ca108ae12ac43a90070616325a016c49b0b2245bc01680e3014e11fc11680fd00ee108c6558cbf283e1a1c3e981770ac215b4252856306ae32ec0d28cbd0a8e0f846548caf052642e20d2c4230a3618d423b88070aa222f442f85d123e24544337800909a21d4450d41778846507c443887300ee126c116808d271232f4399873712620d5a071d16f093632945d08c8b1936323c28d822d08fe328c2a8885f0a123284071856d094a158c1ab925d24ae327c38a85cf09a2119c12482470c61038e645851b0aa2217c2848ca1117a108c29588290fca18d4343849b045a01040d2845105724ffc03286731926059c0b9875104961be42de8c9f141a15ec2ae402d893600b411682370936423c05380770575023622b8bbe805b126c11b916f194a322c64d822d005a328c046856d06ae476c39f80e307c2070464940e3994612946ff8ca0811b423c64682f71942325c651868702a20c2c39f88b503823dc464980b90a7100b624d822d0846322c020802d19421a342e88457047900b68478c8d030201ec29d810d1c7e324c8ed8319005a077413b8151138a038c411882510261f1477181ed01160234095837f07760f041e5835f0e7605dc2b98402846f126c116849b014e03f421182e500ee32ec28a91d51952053c013847f197e49ac11b42e5814e327c8ea8c8d08fe328c1728c9685ef1a34284845723d5044e0148481022508c66b9848b05ed044e014811325f200a40898591063608c2192c281213646c43e98892864733bc28d8316846308c422d82c6855b323c1568c9686371644014831b02250c860a48e32863708c418d8fb8863b327c0408d00863701245c7823109360c6c343801119f2324468081532562001c47c431b846211fca4a8ca28463467c95d92b9046235a46788d3d09120a3c23f8d7284634aec46c8167257245cc24582311352058c23f83170d0e0c6c18e8c9719c6333414088d4863b1cfc1648534863744d48ab4231a456116c1188f60862f328c69d8cef14a20c4e31e827d070611cc6d941138902044a183c48d00f633e41478cdc853b0a3c6784113853a164424d822d060e126c05380df01c2044c1898077197e1a5c65e4113841a0c5c0a98077197e32ec14a873f0ac61454089899f1eea11444478ca9202e00ec26592690ca90c5e6518c9f0e7e1d944cf888f202e0c2a189cca501c209aa188c02723aa3362135cca30d2e3282106c26b04190c2e3568ca2860f126c00a80a6853b120414e42fb80f633e467a873f03810be61fe8cf9028a333217bcd3b19de0ad468c42eb9a6e359c4cd8cea85cf333466a8cc725ae336214ec59105390aa631a82b904f60774865800d1e950a7614e82a900ee126c15dc2e701bd0aa615d849b01be08b415487c28577126c06f829d057601dc173cca9004e096c23f8cbe8577126c06f822d053a323423f8ca305760b9639f868702a2267c164c88f202e1ab215dc82b193d0ab615a8c92853b126c116849b053a1a1c06f873f23aa0aa403b8295256232aca57800728290aa639f8635091619846458c8f0282083464f817326be267a14ec47f197e01dc651423188b600ec265847f08663cec2de82a721f10836106845b256e136c2bd90d5110601342f386c51fd6155c0c5876f29264834817420d88ba4adc26d857b110611320d7c7330e6e1cfc874410f83ba09ec28a856309161cdc2a28753115e22d47bc886d1ee2490c2a6810f133d0406851916b0461014e24d80531a7d03962c3841311c6119c38a93e70ec61d6c0d785ad01ca04049068f370bb643b20d7c41327ce1d6c3b1871508ce161c471820d0c5204042ea81ae84d709ac22d888284d7116c36e857b09b6435414285df241a292c949421f853a2702070c45b1106098a014c02901c2122c154821f04d64194156421f80520384154848b0576339410f826a857732d45048d0f090635240e0873f1a610aa6245849b19f615bc15480011a8218f446c81670576339409a909b10e605b4954845108c62efc6a342c782da4aa215dc2a9093600046a0804919f62e3c6a2826b0c7a1a1c132827f106907ce2b188d902ce) (ReplayFast.packedGroup 6 0x98496942bb8056108415d814319d50aee245817683db126c00a82bb192e329464780cf0282122c28d81ed25fa329a0f6c1050af6104c0eb818b030a07b415642bb8936005415d8bbd014d0aee24d848b00ee2ef406f817719550a7e0bb8cf283db0a64209858123ea238c75f417f891607b20bdc0971925051e22c82a11941035697f8536819f325c3c08c8c819b04fc0a08c96805b126c01280cd00ce035469385150ac632c42468d2b0842347c39f802d1996030625f81c6805b033c670849b004a00b44a380d51a4e033469585150ac6019c37d80c11786164408290c5125605ec0bf84b905ae14c48118d0a805b033469580d5005a349c012842128a1035624d8025019a019c37d8d2b084a10842c880d5128e0ef4252935110560a846968ce11996507c443944e81ab126c01280cd00ce1bec06080cf19c2055c847818119960494892801910b2215c02c90171ee209b40128ccb097e126c06680670df634ac68f871f0e7e52bc29c89fd1a59033e28d849b004a03340338cb1091a34ac21093f91a3d033624180c1893609bc012849b0352126c00a8d2d004a48e40678d270ac614540608d2f0d1e1d4c0668451128e3d84954922b0b9e1344155908c819b126c00a8d2d004a1a3c2108aa48183126c00a8d2d019e48e45e18025084a16440608451128e0ef47b0922b0e2a03342c385dd204a051a060c49b002a34b40678d270a2a158c91c8c95004a030412c829f05b9030624d80151a5a161c08280d5018233840aa92068183348c2b1849b002a34b4012802b027e1aa425c80c1243a073c43a87330faa214c02a842d04da165c32f40c18a2a158c245868d1a52488426880c10cc61994431843881ab158c012842111b205f467086a909720354694868d1549033e24d92390916009464a802b084a4ae48ff81891a463e9c01f80cf1a5e486496e887510e6332c429885d085610ec2bd8105097213440eb850d11ea1572067c49b247247fc023803f004a109495c8fa71a46065c0c48bc30b22160481292c7020a0b748928e2910a2338442e80cf0bc902c6019815901620162150c2a11fd10a9e39d92c5269a1e82049c7350c72200c43688bb20b6152c440809309a90a761c1827f08d9031e024936d00660a74063818c822718dc089416d809223640b686e10892113c11790ea818f01240198159013216a480a924d018d0a7602488d90dc2039c47290ea809f1764027427789522662027c04f2029074693c81d10cf509ae93c85d92066074633c82bd05e63d0c0ec855303a1061e0ab91f8829b104c0a68587020a061a12dc68d0565061e0c381d6848f041480c82cc846f0a6412591a30b6e280210fc71b144507ee03b8cbe817709ec13f8d0c811b0a540fd4043891235a2014c463234615ec26d90d5009a280430c8728804b00a469084810052126c02180151a56348464a821f19c2146c09f894904de009495c85c91a460aac2118487050218dc8df90cb0fa6417a012c029192a3484021821f19c204fc28d849b002a34ac693802d0912158c0468d2308460a0431b91bf1dbe1f4c2288055004a21a2046c0290936010c00a8d2b005a349c690894904de087c67080bb011a332a10fcc9509360054695894904de05f446c806f1a460aac211848702020a0431b8d270a2a4d1c86587d3000a01548ea8258808700a46908481005234b42458d210936252410f8d2b0d0e010c670851b04de08dc95c85c90312348c1558551117a3c3c3a890f6846f32544a48d2b008633846938d2d1a5604fc11b8d23084623e468f42378ac6146c34386350936012484a875300e1010e4a48c951a5a126c137817d11b2348c0218d27211e0b7468f802704b5010e24d826f0c6a32549a387d323aa096402182dc843f00a423f8d2083e717244e190a2822704d428d827f043d02ee24481f2811b4754240934911b6126c00a936d0b2201c405d856d0226347c39d808c822700b43508ed881cb052c0a08cdc811b10643a58b6f25c22792016c49b0d3601c2014c02902261204016859101ca108c243808d021e069601b8081058601bc24d8015192e069418e819301b9069624d80152726328a087ca21058601bc0be91e31506126c00a848701ba08dc0878a4d22ad043e161806f02fa294451091e322e6121c211810f034a02e2087c2c300de05f48f19173246a28848088045093600545f6810f1d7e3eea11bc49b002a05ae153937c821f121c69d8d6d046e35d206ecc97191e0a3c651408d81ca00b424d808d00023ee2046c0e5005a164406e816b14a2091c69e808d177a34da046c4870c7a108c671851b08ee3dc48a288750ac6267c299808d0e6612e469c847f12621be469d81bd021e3432123c16b090e108c23f8249177a091a124c29d1ae5091e8b98a51062e0a0447c82ea847b4b7c675423788ae0cba0b5c487192e323c14787c281bb0394211802d046e040411e8281114e078c06e8d3d29923334935816a847b08f423f8d3a847b00b4080842308fe35cc6b383110285037639f80dd1ad2336c28a85631ee9037647c80dd04b508de6528c970c7a040464f8563268e21cc443808d19421d94081c515258a14d40818ca681cb00b464d80e51306080e24d80151aaa24048f1817d1d4e339c1478d3281cb326c016916f1aae03940f6cce71a6605de09f851b0625))))) (q (q (q (ReplayFast.packedGroup 6 0x41940ab8033013248547c986e525d645ac1c686c5009e35b404a913d1ae9013e46f867903ce013a029c42122e6018439f8053021e02dc6628ceb097e12242b181c6816f02dc212845901721cfc07e80431442040c13f80de821f1094030805308b202e439f917308424344873826d021e33ac66f84890c6e46fc2d393688173175c24480b8821f1cfc0a080fd0086288406f810389120a3a06fccbb091a0baa021c0430491014e02980df0f020a3c2448cd480a7439c02982d119bd014e02990e713aa056c212849b0282040c4f492f9144211ac9f0841f135d040e246828e81bf33140f58cea80c345cc24d8d6717da33bc24485630282018422c82d31ada0e0c5438cd921ce098c118406182822f9c5f581a70f02336486890e702b609b468c80310706491c11f84bd0976190431f81050fa228943fb874b1aea03cc39d8910805301dc093802d00ee00840128591177a018406f845908a600a40818cf119da4d44673410384fe0504147849f093a411a014c4590e7e122c05c8103016e00a407e82971956070466f410388a61cfc21090d104da52bc15088af283e339a014c45308b21a1c31a80fd176233146768ce70426169c66f824b005103f631a86870842146ca0f88af110e4f5c32640df8e7e109402980df014e12341478cc504fe0b4431b802f097e337c3ab93cf052e21dc2cb81a281bf1cfc21290d121ce056c13689d513d2123406f8ffd051e337a06fc69b0d2e0fb493c80b907d6074413585db037a3d0c209858103b1014e245868700a60a3c1158cc480a7122c86890e702b604141368a251162014a05bc14102a23312053c3cd195501865de8421093632fc677848d0a36050405b845900c2029c66c808f23a502de67781410f0233640ad83830af631bc8048277133901de010802d004a1094210849b0b22027403b80b701fa037c6518c9f0e7e158c28a810308b23e642538ca10506329431a926b0f1e22bc213864c8207328c21081eb191a05540828a25194e1a6ca2840fd804a00b405b809d084a126c95d80fd1946327c7cc81eb114e323207ec02d02fa240401284210056018c6b381431ae502de04e84250936423c08080b71946323439f8151097e20ac7cc912510b2215c80b8f710a7212a418540b780c611bc41582d2813b21fc64b4077804a00b4010859100ee027405b80df80c607ea05bc21701b90276012802d0042164403b809d193e122406e409d804a00b4010859100ee018c04e8d7325f2043c101409d804a00b40318d6709120c8a03bc49b177a15ec05b845908a601dc04e816313521d2c25288c906ad02de2378c8b091a0372053cd7305a64d446b6409d814e018c5d08c9b013a3282053c2d317da02746b6407788b2126c0308063028e326a030c2d3054235b2010c4830041014e67982b51a39008624d8015005a009421284210b22014c22c8061016e01dc64b8ca51f32327c65092bb0a2a322c0108ca70826480c0bd4077816e0184012849b0b2200b4029845301fa037c24d8025005a1644029845300c202dc07e8015014e014c24d845301fa00ac210807704f903f6015801508424aec1fd8d330286355a05bc061004a164401680530202114c24d882b01f90186012849b0b2200b40298459002a018405b8c97194a323c64f8ca10282158c08180f598aa221a05bc053093604ac06f849b002a014c09580a700a62944095849b002a02dc0158425029a03d413680550fa6315411e40f58b0e03d41238162829b126c0108356825745cc229845109360054210812b1a7a34dc699848b0ac64c0c31e925f112904ae015845309360054210812b19e2355c4e4922a825745cc228848b02fe48ac7b084a70556173c31e90a680c3009424d8591005a014c22c8015084a2ef40308ca51f32164c65082370559018624d8591005a2ef406f849b0b2200b45de8015014e29440128591005a014c5de845308b21144245857b00c2058c095829f0ada1a3c4e6412b8af6104c89a88e303aa062ca49895e81eb104c8fa8a2511c60bf407a81d480c3126c03b80fd054232f2029c49b002a014c030812b016e053464b8ca5193e158c28a81f1191a055428a8563020a289465392190d1e1d4c43a887b10e6222444e886d287e0a9a0a6c49b01be03ec24d8015016e054c03b80a719761a342b1851504b608d40e781f106ae12e43998ca90b0e0554102412b80c2014c95d88a705da04ac64b8c9f191a326c0a8819a8257229c0f192bb093600540a6812b1a6e33347428d32829b35a4a3f897882574aec210812b0286354466a821d1ad504ae0be84130b0e238c0eb810922210186029849b002a423c0c082ed0202029c03080df029a32348928151097e4b7442b8ca70fe6104c2c081d701da150c05583190116324c095829906020bf411383df2419053624d80df211e01dc4e38ca880a7126c00a842103da014c64b8ca5191e033c64f921b0282053412d8ca7048e0a64156425b8e761a3c0e742478826161c18082fd044e091a0a6c49b002a32941568f630c7a096c650405394a207b424d826101be34dc2b18ce328c63334015849b002a34f4210863d18aa0acc3e9868d00aa014c0a68bac84c300ac0f6849b002a10841308077014e09f60a18cba84c307b48b98a510056126c00a82bb19e235a425b838304fa122402a823f0fa6) (ReplayFast.packedGroup 6 0x32ca049c02d09360064167806700d2122c210851b0103512c6594069803200b424d82cf00ce250202bc02d0936006416781a8805b126c00a802d090602b41678018805b120c24d8015005a1094034801900ae0b3c3498083247202d47cc8077193e145490e914510e901ee0358017123d01de0be81f280d3126c01b826f045a035c28f405789360054016916f0c862e4c212842100320b3c3498085010609bc3158f99173e2e6c6478781019e146c0a0810500ae327c2b1825b0566073c11a8ca70c7218ec39e84bb0b0e1ad43ff80f31241015e24d82cf04de04142da92390af606248ff85c9032e075c79992c7003a005c80c8c5702e2032c2b686f4809f01f400c402d8906126c00c82cf005a09ba021c131115900b600c82cf0936005405680190d260b3c21a849b002a020c91c862b11b24ae45cf8b9b02ce05f464f8c8f22e6033405285630916108490e8235039e3b7c43a8873097a12ec0494029891a122465d40198102010c00c802d004a164402b802900d2013c0584069893600543ac80690ade01ec6598ca90e7e496c22c845300ee32da034ccf9006e331c1418d0308b2167c34b80f6809f126c00a87590066483c0ac85d3032a063c87d916b071a1b14027806900f632bc06c8cbc80d333d406c8d028053126c02b80150842099497c90111202031c541803713e6007400b8193090e114c0a580690e7e496c014829721f64e040ac8cd719aa1a5c0e7402988424e4c0144069832610945f689391ace128c0ac85a921f612e468c80312359015e210805701f201a404f80b105f2120c3ac809500f632cc47c8cba80d303e413280690c861cfc05b82f9012a02ec34380b9097e0b2440740bb884251fc6b48637017502e617380f519a902de13280690e7e10840ac80b921f600dc0a585d306fe02dc47c80fc80d303e424d806905f202542418d7319b202cc6b340959a0e34040608cc680d3016c05c848301a1015e04a82f900ae027c24187590d0e01a42b7807b196632a439f86ad097e0ee2034c6870c6a32b467c8037198e0bec39f827f005e084c14b87570b2e340c41b91a280af109424d805b04ca120c0c990a3171e371c0cb916b207201bc46c8069023e005c00f8b1f0abe0afc73d912f006e0e3402b86c50dc613c427784f301a21cfc0dc82f506d217fc3e78211041652846b740d19366355204ad34b090605642e98759013e43ec1bf82fb196632bc39f8094818f126c00a826525f2240401b8d55032618dc75391fd1aa1030628a8c55219d02ee2449240817301245c78865018d02ce62a93b88103010c00c802d004a108424d8591045a020497c82c3034a01bc0c98ea68103126c11684211f72122c0008081192e2e846488c9b0c7a15bc0a5804911b22e3c0c68167063a1454895925f0e661cec44a82e90a9a103c3a887190f6d0206210802b010233e401b80490286525a03bc2831979010e059801900c200b40128421018203e4241804300ee1d640688307021d010e07c842104ca010c97c803701ca33ac67781e919cd010e05d8043017233ac47c8cee818302cc00c8061005a009421085910906030403b875901a20c1c2b7810f822632ca060c26501824be401b89f301ca2ec46778ce70e7e18dc13f8453123625cc66f40e59202059c808803f25f2126c28d8113070635541698117090e201443080df887a173c82140c18842126c05d856f017233c467788e90d0e1cfc13f8ce70182086a05cc56f00b6126c28d8113070635cc4d9848b0c7a02e46aa40d1995a33e466e8d05091a4f5205dcd051a0e3374245828e816700640168025093602ec1168061084202cc18e92f90912069205dc019093608b4012802d003202ec068849b002a020497c80dd090e326a068c49b002a3244682803700be030602488dc81770184059c49b1f72000424584210166020464b8c8f1936146c1c1863d0173236423b816720e502ce6488d0719f21c5c66e407799ba01ec655406181ca1d0467c4053993e018c6b340299ace0b4468a4021827a22b200cc02d004a108424d802100ee00a44fd8d3b091a0064a648d370ac6014c6718a091a1a00c42d38637237e02ec0ee88af1022432c0f7882d055608e485d8b0680a727ec21081730166333401990d121ce056c1368d0d0b4e18dc8df8871115e2044428880b0ca6470412a852f20b5006601480211a7600b403b802500a6338c5048157211e060468686d9199a04942d3837f003242dc02c885904da1f246324053805a01dc01489fb091a008469d8025084a108428d8637237e221c0298ccd027612fc0ce8537035e0342029c02d00ee00a44fd848d0a36009421080211a7618dc4388829237e214445790d121ce09b468689b121864d6469c8d3d26a234ca014c077004200b401285910052014c50480610e7e02e406f84890ac6145406082910b4e043a060c42101823322087c73f0842040e31b91bf26d1037e66a8d150b4e25f205cd06502ae2824212803321a2026413692151f261b94975837f22d60e343628913016e158c05c80df08b203f402793e101d2345a07ec0951a35037e01989d5009e4f845a08b6909f6140c49540b9a95e315445740b79a2a02562d380e880c3419450484211ace2fb468c8cbf0ac6145404b8d7300c233640a8819b127e35541318d6c80c3282468c80311ace)) (q (ReplayFast.packedGroup 6 0x3e2c38c94088533043c0a284bf0ae21cdc8d5925b111611449ce8855216e47042cb809f052e092c178863306021c4c7ec42938c6e4eea131c63705020a6208dc29f04c6046c0fdc0732622161467d411b84c60a7c08d81fb19b2468468c8d6d0b460cd20fdc29f04c6046c1498203054e50740fd42a78b2e0acc9f04293853e018c17a829f00c6046c15382930b4e0222153c07319e90a7e1538262850f11f46514263823606f40bf810f013e098c05a828726a20b5c4d14287813e06f405a817f0b4e043c01781e5050d098e0f581e704c606f40bf809f0b4e00bc06390b710b2405c40a827b053e4d04416411b82360b9c179832d042e01d4183420f8d3a083a183cccb060e4d441758d28860f0c1c66542078a2a10842cf8207011242dc323874f10a10c1e02d8241029e00ac21086370502428404487d30b3e1d3c76b42e782360bcc17382fd88fa3262173c47d00b632346518c950c6e09d412082e719410bee64a82f980f23242179c11b021e02d40bf81bd0c6e09d416e9351018e0b9e2cf869921990b760bf813d884206f405a818d05ae125c28a8209027a1cdc05c411b859e163408d82dd08be495417382f305ef01cc67d42f385ce0bcc17ac073198d0bce1818bd905d7167c14080888237092c08d42e98416060a173c2dd054f11f46468c99194618dc1728c9f26a2136c650859f18a242dc65382a710b10b96210874f10a2221c85b93a90b3e32447058ca085bb06f40bf810f0c6e0b740c6935109b6031c2cf90b710b2405c1548c5101710b7625f842103ce0b3c2c8874f10a2221c85b91250f66167c22880b911a2031a16bc69d00e10b568289438859b033c14781e281cb053407282c9892e0a3a15fc07519450af634a872485771f4c42e87d5056f08ac8a6925c856b3dcc25042b388c21b742ec91551ebe18a2143c28703ba4b349ab91b4855b0a045fd8d1e84831764120931685531cdc34a864c854f1cdc34a92c0853f0b440f142998d2a20f2142c479016d057e16783f10e7e052c4ae896f02be2592141c6370b3e00c413d81dd0bfa1ba213ec80f04fe130c4474279819e0a3c0de427780824172135cd4d1a62283c81382b684cb250c0d142618b4e470414893cc80173fbc005423d82ce08f212dc20b00f90956240817e84a315146974249a8da099a123cb750e7e2aea122c63526d508fe2f7937301f505be4bb816e847b126415441cd8d12073211cc291048904f600a8250813704f404d404f88aa013a005c2cf0015070e0aa81c2836b12fc0da4237824608d400391c2846b18d4341829520b108ce10e8cc68447108424c8635044508c6342820e84571f8442f904a844f01d405a422390ce470210ec2790446452a10dc0751a45085e03a8d2a842301d467b420b837a018c0bf420580ea34a2101c075199507ee03a8d0a83ef0a5402a41f588f600520f9c133180507c60d383f481d732843418ca28033006407541e580320792097c019025d07be00c8e0283db00642fd41eb80322f5a0f4c0191e51079e00c8bda83c7006469a41d1803230ea0e7c0191879071e00c85748383006479141bd8032357a0dcc0191d7506be00c8f1c835b006479541a980323a7a0d2c0191c8d068e00c8ed283370064763419580323a6a0c6c0191ab505fe00c8d4282f7006462d417180323bda0a6c0191de5051e00c8ef88263006477a412b80323a52092c0191c81047e00c8c58822f0064721410f8032334a07ec0191c6903e600c8e3a81ef00646b040f580323b3a079c0191d19039600c8e6c81b7006471740d9803239e206bc0191cc1034600c8e74819f006467440cd80323992065c0191da1031e00c8d5c8183006474e40bb8032353a05cc0191ac502de00c8cfe816b006469240ad80323ad2053c0191d6d029600c8ebc813f0064689409580323a2a043c0191c71021600c8dcc8107006465c4081809e317416a902880fb006464e40578d06167c7b68859202e20b2027c59f1e2100de14884bf02a20912016cf792365009625f81ac8033006401b802d004a013c6a08423090e0b3c94289530106326483281f4809f00dc00c8025059e4a1401b8019009e009402b8431003200dc6a28489005a07dc0124057a572013e01b801912a6009201bc019004a020c2408037193e013c64d848708460064012802d0d3e14541198c96806f013c00c8025010a00dc167849b090248e464d8487005a190c08080dc809f006401282cf0936013c2409238809f013c240802d0936006401282cf04de23640be8c9f0912190c06e404f8032009404292b909023242016c019004a00b46a480830902328a016c4830032009404187fa805314540434019809e00b424d8019059e019c02b8cbb0a2a32fc014869f0842094466180698e6e082202bc02d09360064167806700fa32dc22984870df6015c0348cc1084232cc2bd8081014e024e773818102ae42a2040ccbf211e4fec655407d80d200b424d8019059e019c660807d0df6015c65f869f17522e9465980db0e7e32bc2bd84db26a220ac5208285197a32ac0538f430b3e050428d815b136a12e44f6407d88b24d4465e4069803201f4016849b00320b3c0338093197601a4245851508420202049c02d0936006416780670df6006403e8069005a126c00c82cf00ce024c655908f195220ac65b845327ba) (q (ReplayFast.packedGroup 6 0x156c3b39039010a3ae492984d709a20acc773882b053e475405c810f050202ec39b90b9092601043ed87d3202e217492b843f0b9e038406386950bea1952070c2cf0a0a3cdc2dc949a807b0a7c00a8f51010a00f422d81b6807b0a7c00a8f51007a02141678505053e03148ea81110b0e104c140810f21721f6c80b82cd01c2048449341b7818a09a414f41218e66027c06385a129cd044614f8085018a47540c6810f0502090c05c403d853e00547a88085007a0b3c28280c5002a0b3436e888303de161c2098927024210cc2e181b70e9a17c43ad867d0f7a1c640884121a0da104c2c382cf0a0a13142648121036e19f43de85f105821fa20f7c2cd010a0b3c28280e1053e03148ea81ef021d0b3614f80c5010a09a68ea80bb031a043c28a8027029e09a2156c63723890a7e0ee8084853b18dc90b42698846124c11d41ef8172098c06340c5818a11e404241dd890201f209ec13501b5031611084810109024e21391aa810b024c0429367002a04f2042c08505ee024c062808505d2077403981f51a09077604280c5012609a422f8d01257e342467c82950e45070e22a8d6c812707d40498bcb0126021403a813281270214049832d0126070c04281dd03de085c2c28075095e34a4228859f055907be113808483bb02140b7c0730421024e0e1808500b607741438d4103ba016c04281c3050e3524249842303ba070c049805b010a0a1c0f78d3102de423c14cc28f19c905be698873f1a8e351428a828f020633940b789f8850f018c237845124aa3c12134c073010907760e1808503ba0bda0f7c0510f99077602d846f0532115418141c383ea04f4724813d010a382c17b813d1c1611a40428073257e340467c8d05052a01cc684872319f104f6042805100b648e4042820b018b060c042c13d010a0ba409e80c5010a024c847847d08f6326c24980dc827b04f404281f5050d04f6042847d193204f404281c308fa108464f8c95194209d464b84970a2a167c39f8102838703147058084827b021423e847b194603140428e0b08f611f409e8c9882df49e40e18f9322d6237a09ec421193e328404e84970a2a167c39f827f020502160628085027a01f400a805b04ca078c049908f02de02d406381ef053905be847810518c60a840f180cf0176124c147413d812602148af80c50af6423c00a8105059e164414f815b144a31bc924903720121d2c0c2818b022245f41a9867d0cf605bc2aa85e10bc61b3c23584cd0a150216042817f002a04f20a3c6370e7e125c28a920b0aca01c2042c0150126031408282cd02e202140a690e702b643440568a2504da078c0a3873f0c6e077428a80e50aca24ac7c984b906fe14c492c8268859b005404980c5053e078c16682c9831a033c16481bc859b005408281e321ce24ac25c82a9837a027c39f863704c10a7e00a825b018b031417e80c502fd0a0e07281e2818b07d4062828308fa04ba14ec6990e7e0aa2141c0c505f508e614e828e818b0b9c23e82d5018a06f423e829f016e033c09a851b018e167c0f1873f031f033c0f7863704fe232c45c865281d31cfc1c180e881af0a3c06b40c585aa0b9c14f847d016e06f4049920f031e0564372809908fa00cc16781330506079c05d84db148203fc1a9892b018a12e418f81e3013e052c11c42838126056423e8435018e4e7414190fb013d0a7e23e9351016e06f405d829f09260b3214fc2cf02660bd4049920f031e056423e9037053e0c1e0f1814b017215c439b8a0685eb024c04c815902520dfc23e8579017243ec04f85a70e6e03a2174c57726210b9e16a82e700fa15dc6518c911942167c179857721ea137417442f39942328c65385710d2a1cdc5b38b6f0dda3f5a174c577206e0b3c099829e85cf0b54724807c85cb108486042d583ea0b5423e84211946327c64882dd8a2a0b7444392d7192d0b7624b91be85ab01f42108093016e06f40c6849705aa033c0f181350a2a4b6a16ac05b016105ce3a78172857f339c22a8cec812707d404942bb89724a4a159c18f266d083e2d2859b041d0aa631b827505aa23b2149d3510e661cdc84e88c6841f14e429b81c70a32145c452411b851a083a049c11b012635246678d41052635141038c99029e009c0bf8577095e114415d90a08527024c667811b1a82124c2118d490a2a081c64c80270525081e23e817e82e722bc15440938126081c69582bf012605ca103c11b012635540de805b02e6328c8f480731efa35b20b9c47d0379024e04980750126046c1598173040e024c02d82dd199647a47248cd685bb01cc16e8e491a5211541408c7085bb016c8f48063056f3924681417382e6024a103c09300ea024c08d8173040e0ace69182a780c60a660398cfc840f014414c8ccb1a4e01cc67b8259040e382c694429980c60bd40318493005610840398d010a2a0a4e0a7823a82e70ba405a40938126046c23e8c9b191a05cc64f8577095e1144892885110a6217415b41738c6e0b92049c11b00fa02ec0b98293016e0a642bd849303c60a3c04980ce853305cc16e429382e607f603c80b482e7046c05d8493021e0a4c05b8173031a049c1664173884212fc28a81fd019e04ec0b9910b0c8a43ba0fec4211412027c0fe91c0852702ec0878293031a07ac0f38299017215e487a84dd053f1d8433e88df0222) (ReplayFast.packedGroup 6 0x109421081a70a76059c0c5939721de438440288071e9a202c8438477110e14ac05580af0c7214dc07686df06321ccc39d88bf038e228c42285ab0bde057408e901d292501ce0c0815700e61b641f1855a824702141284111824620ac042805d0842006407b80cf0932044431e91e68223006404280f70932048c08881eb00ba05bc08782a102b6031c0198421090601640de826d0b3e3d5a0b7c8bd0032021407b82b10932048c41580cf00ba03ec22890d50b9e091424181bc8247021400c80bb024603dc410816f019e055c36c837f090623c40de416f8a364512091c085003215ec05d80f7056212643f088bd2506059c241855b037a1d443448f0e810b11f404240fb8c7a0672042c05d0032014c652849908f6382c6518ca1010a326c22a853d0a46217a042c57b2621017602e847900a6095403e40738826061a02ec053040e3262029c05308f601ca029c05d1fa2014c0678183093201d60bb81e280a7014c028805b010901ce039805d040601d4091847900a605bc03981830cc234845e08d2903d2348c22f80fa82df0144039816f1f41048e028805b247201ce029805d00a2016c0fb810f00e60216847822c80e701740fb810f059e16440c1812300a6033c28d8073016e082c10680bb230622bc04280c7046a078a042c5470966021405c41f780e6048c0fd81830c6a11e424c81f700c6382c6728d471a62146c11b41f78306048c31a81fb08f2126402d8cdd19f6146c210846f0fd6114445781f7257e340c684859f285d07ee029812300ba05bc0fd820500e6060c681847903d233ea102c063211e08120fdc16f0246014c2bb9037059e060c33084790b2207ec22f84db21aa403495f86fc83f70a9c6a0416f9c92014a091c05b00ba33640de84791a9211bc5f491a108a2014c0c186610386355407dc4db02461b14026c45f1f12013444184db0aee453c2ab83e90ede524c07f902e813b1ef431787b480a7014c02d805d021e187c0c1849903c602740bb80ce813b078c0c691d502fe1084015814280a7014c04e847b1acd0276039809d00a611ec682409d80a607ec01584210306014423d80751a56050c04e40538c8607ec02880fb00ea349c02985c681f7060c0fd80fb00e6190c02d816f00c611bc2288a6f257e34220b7c16f26ce086a102c479199d07ee07d847903f6350207dc47b01f6081423c8d48840b03ec23c82f701f611e46a2818308f218d49a388af1c16351c11a8d3081f7060c113805b08f607a410b80fb040a01cc1084227840a11ec5ec421782de08160c1847b040a07a602d81e923d2085a102c47b00ba089c101847b044e085c082818308f6089c1028423093218d403a8d270a2a20bc8c18895110e08c40aa85851c9a074c697816717c108c66938a511ce23934697422780c6090a0f7cd09141e33e20c1c019030607bc23d80f68307006407b84791a9601d40398d2d00c6341a02ec01900b9048e8cd844880bb01cc091847900ba341c11882270306048c02e82331c9a340467d8d0903ee1a92119c05d1a09060e0c181230aee469a113c22700ba340a118c47b0245089e091818300ba117c95f847b1a12098c682421d8b3e084a0c1c07300ba048c0c181b788f233ea0c1c05d00e6006468381b71a0a33f40c1812300b611bc8f482119a0607de22892bf1c9234245378d00836f01cc02e8cfd030600646838041014606dc67a847f1c7e33ec0fb8d02836f017400c8d07014608ca0c1c05d042105ce31a81728247060c02ec12308f601740bf847f024706dc12c821d036e017412c822704ba05fc091846726c20f8425c80b9050208c2091c1b7004e096412e80c70246078a12ec1b7037909660db8251803203da0dbc05d04a200640db8d4a84a3094402e8d49036f11940db425184a2017470581b708be11946a08dff1a8d094622881b6843f1cfc69e41b7836e087a121ce0b1ad9087e02e8e0b08f2351a0f7c0191ae506de02e81b70c1e35220dbd05500ba11e41318d4c810b165ca17405d80b607bc031805d036e06f202ec47b00b607bc02e80fb010a4494428885d2602126421080bb228e044628d8515019e20ac0c6405d88a2495410f842502ba0214013824300ba033a06ac851110e0354217405d8a36023c0a784990842009c051863d0fd621c43e9880b0222441c877805d04b9090e210882b031a08fe0a181e2843f07bc7058085014638fc10ec21d013d06162bd8353241a061426e85110a16075c2ae8713099e1b1c24241ef80ea02d423d81ee83ef4dc422a8a3083df021403a8d2b016a009c051805104b20a048508bc90fb634a480b8e4d04a107a613b81ba810b01d421280851a5a03dc031847b1ae506de2c29311047e0a1a09ec153027906860f480d90372146c1c190751f6900460de801101ed000607b8001017504f615a81f6826f01f438b80ce8243051409e40e1a6960632062c2af20c2000c25b4019810a11e400a8019037900f6265857b020a119c10f850b09ba04da00cc08501c2031409091dd053e078c01e80510032033c05d851b0846124c96d4121824200f414f81e3052a04443ed87c900a200643e98f4d047104de265803b020a319c2bd928d22be12cc2dc89510ece0682090c03d019d044609b8fd081c300f400a82c903c500f602d829f00a248e414f80151ea200f406281810af6)))) (q (q (ReplayFast.packedGroup 6 0xb602980050032382c64880851932108416e80868033014c0428c99174200646528037059e07cc04380051942167c04b8577006a146c647802d012a22bc42e853d1936117c26d90d50dfa4032016c00500a6328404b8087010a32642cf802d003232940758635006e0b3c0f9881b0152084c4578c8d10ba14f464d86230eba013201ac00500a6328404380851932167c00c8ca5084218d424c80350fda326c80b845f257e025204bc08700a6021464c859f084200646528635000a327c28a8173006a329c64d805b8b064c4201bc087010a00b400c8053006e016c6528c95194232640758c9f0932167c21080738a2a471a01bc03700a6021464c4037800a39340298c950032329404386890842014c6538037115e021c39b80532872325201bc08700a600646528635006e4cfc0398c9e812b3294a178ca6810f00b40298ca2810b11e400240659c9a328202ec51b2332289a02dc05300e60bea02cc691275900de01b8053192900de02982f8806b108c24c91bd0a7900b623d8004801f1cfc13f86ad053a22bc009802c801b19bc2f9879e800b02140068421000a003c12884830222078c0fc81ae801b120c007848102e100160078005001a00dc01a8481090605c201bc48321ce06e201ac421001a001400781e304a200d42418a09034a04440f680d9035e023c48b4035801e120c0dc400f83c6001402e8059006a094431a8499006e003c39f8117010e145402d400f8e7e016401a800f04a218d40068005093243440ad810504da28940328515267e016c45785450149019612f80a680b300d4007800504a2120405681e300ba025c28a814c806b003400284811412078c01a805d01c900d6128849903c60a3c002800d03c6282487382510932036c03c805d01a1003e00680050842120402e800f14120a0a007c251000a120421080ad00ba11c40f1800f01ca08f4907400f800a120421080ad03c61cfc02e812506320544007815701c9003e4828eeb1205001602c80b104a2003c02c81110c6a00d40028cdd011e04ec28d800d0932108401784bf0a561fac11187f510a2025405790b7052e0c542cb859f05e2030202cc035001e001402c82510242019428d808f02d2045440581110a56108412a4065800a033a007c059021e019405b4005801e001401a806580ca095201ac059021d001602c810f0222120400781e304a2001401a864302fe12fc154403588a2094415c81110e7e003401a8297019205fc04c925b08c6158411580ba819309fc39f8635200e208442986ad0ca646cc89286830b2e076c8408130813318d4063817f0d06087201bc03700f2029a007c0b103c6016407e8151001a094424c802f097e003c0ca851500f206a414d8c5501a901e628a84210c6a01e2007c05901fa078c0e881cf02221cfc29d84bf02a2094413f8005001e1144892406584a210840a284bf031a2b34565405983c6120c128849900b2052c0d4863500ca025404c80b1890204aa04cc73f04c2149402d406580b204b487d800c80b710848e180a080b3120c0de800d019200cc02c826d090243ec128805b0e7e019445a8ee3019a02640588005025231fc27f40cd84a2003406490fb09021cfc03288af1ef2126455e80d6819309440ac8483093209e2054c59f29a1019631a809f014205fa006c00d00b6120c132400d80ca094431a800d03c62dd4457848102fe15ac0c6400d801a03d4032c05d025d00360f1800d04a2126429d81fd01e6041424084830336068c210828f028e2614066400d825e078c128849900b6120c13286350e7e02a41588b75115e22d408787df10de3dc402e815111d6063428a933f0a6a00342a080648153078c02d848304ca094431a849901f2017407a85150902066c2108079a33224ba020d04104cd00160548079000a1f8415c8499022203240208065036206ac12a8145057212fc01781e327a209f43f8888a8153032424c82b9000a1f84087920f02ce0104032407980e602da007c63510b2215c80b8f710a8a083c32940058572044431a80c900e620840078005016d003e01985d302b20dfc1244005821e03240889007057220849ff84810fde18d424c81e30e7e01e413f86532366099c9bb8597000a003c00981db03be07841c283812372145c04f80a9062a048a054c145015e02a425f84c101de03c40bd8e58824700d410c82970169047639f81e2822306f424180c8808300fc0208f89017503260398220810b014c03e407380ba014c042807c80bb021408880b50af6021400c8073019e02140f1811d0af6048c24c808500ba473c241828f03490286148948e80bb050408e80190af601cc091849900ba04440998085081a104c0b784b902ee0414873815b21a2120c63780c90e96059c8dd80a10342169c06b4177823a0214087416f8826050428d842102ee06040b784210856000c8e94181880e10340c08451085600c408790e7013d05de42888570fd63dc431a85370e76120c0d6411d8a36048c24c805d022204cc042813b03c61e04228811d081a101c20981770303220ca494177897e10840b7c8c70e7614dc44387eb0c6a05ba08ec05d010a15ec25f802f03c61e0409d808f0a36048c210811d03ae03b405587f50a563fac0b7c48305a5047602e8111026602142bd84bf005e078c3c084510276023c28d81230932) (q (ReplayFast.packedGroup 6 0x146041805108fa01ca028c083005a01441c34083804a4d3c01686c90d7e382c0fa8e4d08f21d1c23e82e10106310403f8c0e81070ce41678343083a020c5fe8df31825020e210828d00fe30fc6238c390a2a1cdc34e848f05390166247823a805b009436586c9068a0d0c2828bc10266020c161922b005a17a4726838b0cf900b65e080250a0a04cc8218082804b164402c8e0517e20d14167834305961b0c167805906861b243ba83450672095c012802d014a0b6c5598667155500b651f8a3d0cce2912012c02508fa1b0c1d18bdd068a0ce416782570d9a0d1c27283430d921dd436586bf061a11ec23c806d0b8a221416c82a3017a00b41cb40a596d62dc43368aac80b311e41a186c90eea2f7402c858317e901662c280590b2231140148c3680b316342c1858506860ce416783f9083a01645f840a380561ac401b409f88f612bc228847d08f201cc2378070813311e40384097a17200ea049c38301250256799806f17460752014c4210051024e31b86ad0a36446a002c005183502460028cbe811b0014660408b800a05d2043c00502f102160028cb08107001460b4081800a32aa03cc005196d01de0028cb280eb00146564073800a322a038c005196901360028cba807700146544037800a32f2019c005198500960028ba4804700140414015800a3062008c005183900360158b8c8017024400a800b03821a74065400b8d461a540d14001800a00340de8083001605fc0338023021e12fc0088033216e216442888570f923d347b88037016e051401293a92356033c0c680b92846012c0004037800a020c83280cf027608e40f14033800a020c005817f001a019c011810f037a07ac2cb859f0b4e031c04f837b01ee00cc5de818d03c6125403c4033800a03dc04180b7000202cc8bf818c802300140bf84bf037a020c033807d04b6053c14080b70b322a2400885970b3e027c1bd80c68047001400681bd0c6e020c005817f00ce00dc011807d04b6017c0158281016e1144008814905864b9c02a80bb0fb61f4c3ec9347202e3dc40c6906b052602e404986528047001400681bd0106002c0bf806703ce07ac01980230b2e169c04f90e704960dec14b90fb1b3200045008159239205b2011c005037a020c0f1827f0e7e18dc0118653016e22bc45a814b1e9a3de47b8823925ae03840674037800a06f40bf80c70b3e020c0338037013e00ec02f807d21f6078c09681590e7e033c28d818e8077001401b809f037a05fc063859f004602dc041806708a2057402492652552137c01d90fb02b21b8201dc005010600ec0334037837a05fc063859f004602dc01b81e280774be40084037800a09ec0bf8031018e167c31b80830e7e0b4433f845102ba185493288350319008e00281bd010605fc033825b21ce419404f81e301d2033a006c00b02fe005407b800d031a008c01d810f211e00da01dc005001a0634041801503d6008c5de803b00ee033a01dc483000a005407b800b02fe00340c68023009a02ec24880fb08a200ec047851b0276043401784bf0146020c0c4857b03ce07ac2e48f3300c2061480c80ed0a521fd405540618212058c0e9404d800a4ae4041403b82fe02ec0ae849101f5008e0028083001605fc006818d016e008c195801500024994228912510a2215c7a687f31ee206d4a1180ce80470014041800d031a005407b800b02fe043c011800109b61c9c01bc483026e078a011c005002a03dc31e8083016a09bc9a58033019e01840f1851b0706418413888cb0a52022c05d84db00924994227822f00450036005800d090601f2006c01501ee05fc210802b047d002e04380050016043c01b818d0a2a020c240807d029e009c0f1808d027a1f6c3e985670f923d3405b863704724d1c06792bb0175002e01b8005031a002c240807d001a1454041803b23aa033c02680bb25f203dc24a8074809b11fc0de91d5019e108c24792db03c500ee0438005016e063400584810106190c31b801103c6001404193bf25f202ea005c1dd016a002c00a81bd05ae132c01d818d0a2a0134219845b0176108c247811d04110136006800b002a06f42cb8637016a00540de828d05ae063432788b51ee239c4038400d829229448ea80b68017001405a818d0a2a020c07b800b0092116c23f844b037a173c0e6400b831a03dc24a80b50a2a02ec211847f037a002c31a804d0b2e12cc03880c70aca1d4c39b800c809b125403980b4806f001404181eb006e03dc9a4804d01020214043c47f0379021600280b501064d2405d849108460214067851b2896078a042c00501064d2c8ea826e810300140f58083006e4d2402680b5017603dc087848100fa11fc0de86890c6a0a3441e80b90af209bc002849101061a2414690b90fb623148ef8751145d01365de800080970b0c8354037800a00540de8083269202ec211848100fa00dc05a828d009a033c28d804b01721a7439b82df0539012e002804b0105014e40488070f921f6482f9242809b001403e8015037a02d41468083206202fc05c88a70d3a043c31b883c806f001404182c327d2001406784810106478c05b8015037a0b0c0f18161022615848358306806b115404040198c6a1744027866e800b001423e8018805b285c3338a1c801b1fac41788fd117a003200cc053000a00640168e49193d) (ReplayFast.packedGroup 6 0x624a18800b03123ccc20a4017859e16445de400b80ce1204029857b0312519400591ff008a011c00e855b0ece1dac1a9911d00c1002e9c2806708fe11e48ff8047003e005c8f18661031214ec2bd801b1486014c082803d12a2002c15285b300e9019e8ff8017003a06249c28067000215fc23e8101000a465c08481d303ae518453840678af606242ac84eb09d24e148ff804712a20114a4f81f523c6019c08f835323be01240c485c91f0219dc0e58631026101d61f3821480170a8c05e800a80a700140f5400b834e079412989ef142a2454069800b038e2284802880d07aa021c0458a1d079e043450883c51e7d002e3bb800b1431014603f8ca2804f000401380510026001c21080010102069c456807f19c211ec677805f00a633b4257807519ce4afc7248cf319d645cc738848f01c501d602488d925523b84073819e80a702042f782c7057d0146000805119c201fc013405188a2004c003800108f633bc02f802788fa323a009c4790001003e0249316800f34c40078d4502fe11f423d8c991a92054c14a80271a82123c0098015000e0a62009c00f1a8a159c0094007801e351428a80071a9601c40be88a700de240466782ab1a42233c85c4027801e35140038d4b02fe01c402492f9262e34846a386370d3220d40498015248a3392009c637001e351428a8071091e4efc9a3828f002a221c672906509423262007cd31002633941c1800f1a9209fc0038d4b02fe01c439f88e70282024c41c8887077e28ec2b0879d095e35343b090f509ea0272009c00f1a9218dc0038d4b02fe01c40c9809b1a9a01bc6e390a3058604b41bf8f651a41001e0bf82fd000e3524007c47b02fd001e698800f1a4201c43448b75256222bc003802700fe4f1466780151a8a423c95c8ce503fe3502007c66102fe01c45e68bcb20ee003c0cb801308f635240288f8b1c9245045de8d47002a17ac6a085d10d062c840df8b6a80a305fc038800f00a64504028405380e2003c5e58bbc80a33504248842300e219840bf800f002600946728d4d08f6352431a805d0029009685183e3163d004e0bf8577001f05fc007858502fe11ec6a48d4508fa3264135817f08f635246a2851508fa326424a8635001e004c6a08551117a217c03890770cc241542288e4d1a8e17ac2e8868322a220c45b5401380e248ac46c92bb0556059c6728a510649003e6a2817f0a2a11ec6a4849500e2004c0128d412456469c1558d470d06003c698402582fe351400a847b1a923ac4698401382fe11f464c80151a8a145423d8d49002635048c18887290e0092009cd45092a005400080710ac248ac46c82ab02ce18f423e847b095a32646a492a905021454268930323a2225400994b8805b06649bf40258b063532010c07f002900360108d07016e003402840158042341c02980151921008602981f51a0a020c67b82750c6e01d405b8c91005a340c1428cfb0056008402a80191a0200949738cfd268e22bc95f90d91a110086648802d1a0607d4682808319ee09d4010863700ea02dc3ed87d3202e4364684809b1a024d1c01292e719f9026e0c990ac805b020c67b81f51a0a1a6401080b700ea026c6808193003200b439b90ad1a11026e05b847901360aac0418cf703ea341434c82750c6e02dc67d8f7727ee22d42288f71257e07ba04dc075010633dc0fa8d050d320084915806f19fa064c2118d01091e1454a1a8208810700840fa8d050c6e02dc03a82c325f201bc67e81931a024d1c42880831a06014c64881bb036d020e03a8021016e0b0c03781931a0207d4682863725f233f49a38887032201b40228bb9176a3ffc85a81ef00a1014e23e80b6804302dc0db8cf9016e0084028c47d192100860fa8d0519ba0e0c13f8075004200ac25b805300aa0aac3ed87c9260a026a016c2810c6e415a012c469016d005605b847b001b34140128d0900a2003467b8015016d009601280511a1234040168cf704e6145424a80b7050a33ec2108f570b3e393468140519a0200b467b82730a2a125405b8737207610840db402d8a2a18d403a802d1a121a1439b87530aca42540248cfd268e0712016c0b708f202dc83e8cfa804b02dc0128cf7002b11e400a805f19f5009613980b700ea450423c8e4d19fa33ec62e8d02803304b46bc91d906410036342863500ea09cc41e8cc7001a4764182812d06fe3d9467c400d84e618d486c88b90fba02dc6bc800d036d005605b8479016e01d48a08cfb016e33f422a82b68023041c1a940058b2211f41c38345067200b41678257061e001435f847b0d96009423c85c508fa15dc1a18347228217a47f286490d3227fc11484f508a243d408585570ea200446088c03180a124400c4011851a35e405240058d7e11ec365802508f200b42e2834506721eac2c882cf0022095c002805118f5004635f847b0d921d1c365802508f200b42e28577068a0ce41678257002a00b43d586bf08f61b2c01284790b8a0d140088c8300a345043004015868a0ce416782570f560c3434e873714a62dbc5be8b8505b21e6c3068885164a00549e9806c805b3924012c02501061004016402588f20d1419c802d059e014412b85850106009436586c90d7e0d0c1a381f5095e4c442e285e91dfa0e2c7f2845113fe141c3d481d9025a2fa414680a584022f2a041c47d1739))) (q (ReplayFast.packedGroup 6 0x1fe45e1400b807a01f4038803d000632540308ca300161a7434c8ca700223282005c009007a327c28a8061194610840018c9500e6002c9a78c9b091e00440348ca6802300f4726807c801700f40308ca3097232842cf8c97007a002c65380611946000c64a807d145222cc42a90690851002e01e8003192a002464f8061194609d43684009801600240008479000e00f400880732282326c0018c95173a2e847248a831942167c22a918f0ff24fdc61988b305da0aac649885500de01b42149181003a12e4083400b807a0044039800b002a00048a08c9b084611e40038577000632540048ca50c6a124401a8ca11c9a329c012805d191d004600482810002005c2348010802f00043d6800900160054000800308f2001c00d80171a5e052439b857100aa1f6c3ec90171ee2521c8d584750ca6109c2bb81f08023014c00880090016005400080030032450400b8d291a46167c22a8945025a4764021401980160054001807f01090046005801500fe002400580150002000c69480851996450440f8d230fae21540dd80708013002c00a800300c234ac01e80508007018400181bd001235b40088e491acd00460308003002235cc01e801e802301840018515007a328c0de8091001235b423c801b17da2fa451082c325f220cc00a806f1aaa09b40a4856702ce123c02a87d310da0c22004c061000602440de80111ace00248a08d54801301840018091037a41dc0088d67032e2fb45f4802d06a6002c01e8ca3003217bc004885f0faa214c23c80070036070c89680550e12449468c826d0b2e366466c4009800601840088d67007a328c2f78091037a11e400381c3004635cc9b8803f001201ac5c7816719de146c931880b0a51008e0308003012206f423c800720ee065c5f68be9005a0d4c0058015007a328c02582c3202235d4037801d0ae2059c0c98cef210a1aa466c84b9020e05aa008c5ef00c2000c04880231ae64be48088d55007e123c00980070386004442f80de80230184001803d194602440118d7325f2355400980070bde070c8088045003a0b0c037907717da2fa4429912d224a4b3c68c8cd909720d740084023807a0184001801f994606f423c8007003610840a18d3a800700f4001801f0002008c01792f924560aac0208c9f1942329403884950d06145421094570b9e0e8a020c01f000200bc97c8023000601046b78d65092a145423c800700361084031823b02920052020c01f000200bc14092f9000611e4003806300be167c00a8451029212bc5e485831ad20af46bb402f8082008c000803d005e32846a98075002a18dc9df8d38805f0004030802f009e052403a800c805f0104017801f00c200f464d8ca5091e0b0c0378637192e03749df817d0019013e140804f00a7004c003404f8082000402f86ab0b3e114415e92bf1ab101060118001000600f4020402f80460004001803d005e010664f8d5101023592017c01300460004003802f00be29bc22892bf0f0d00be167858d000e125431a8023003e018401e8ba11942326c07585d108aa013c62e867100ae09b4155866b1925008e0008e4d0002007c0018061007a008c64f8ca70e6e00bc65287530d0a38148fd874b171100be01e8023194e1cdc0018c9f0a2a2e84000801f08f2001c21082cf0b1a4be44198c9b04da123c08185970b4e0dec64940238c6e008c00f800108f2001c02f8451095e158403180150036000c0a4802f21421cdc3e98d6b1aee4d1c97c8d588047000423c800700be1144257856100c6005400d80030292108401790a10e6e1f4c9e28d6a803f008c23c8023003e00f40398061000e41a4237401f8006013401e807300c200cc39b85650082001c00d801f002a0524017404188f2008a001c0030082023401e807300c2004c003846f08a2002c00a803d00e600040a48281005642843ed87ad202e151401940418082021c00040418016000401e8083194e15f4033800b002a000401e8ba1173a020c653857d095e11e40038451032e41dc7c5800300a6329431a802d06a6009c28d808b05563dbc6498ebf0602325c136873f02260e0c0df8040811700f4036922b05fe00fc64d824f23e23282041c00108f21ddc003800b002a0004030803d0aee3924179859f1941000e00580150106022c161806f02ce064c00180268117000401e8073010f11e4003805f08a23912017c637050242843ed87d9202e3dc40174083810600cc000857d013d020e01e82c300de41ac653800108f219f4003855326e6017a001c00b002a00f409a8571144e044c44388911e9a1f7496c80032142325a040c6ab00e101d6031807188f2001a033c19314f22c7a014c03d00523292030c47b0001014e01e8073001600540a28c8d007a04b409a91d9191d00f623e8000805f14e43cc8652802f0084005c01708f600f4005808500ce002c017812700e6423c0298091051a3aac030885b0fba025a030c0370b3e42dc01d402f801602040058017005e11f40398061051a04fc0298071005601543eb8855020a019c01b859f040206ec2cc8451057601e2030c00b012100be0058091001600ec029800b000e12fc0178067006e167c03040679c16005a030d3e3085d014e23c8016807b005c23d800b08f211f4039801f8122018c003401b8056001a00bc0230017005c00085c90afe) (q (ReplayFast.packedGroup 6 0x24439f803d00e6054c31b8003010a0a3400080232155001600f8003002e0014003800b002a01fc0018001002e0014003800b002a007c00480611a4e34ac68f85150ace008c09e400b803a3c5c0be815500f6465a003c005003e005c00c80010012000c03086c117da4db45ef8bc30c6e2f4c9a388af21b201fc5fb800d0b1205f430e815507ae0752002c01f000200240308a5122e600145f6936d17be2f4c211848f004608ea002c01f14a20064004800300c200f415280051a562fa46b38cef1a760e0c06288431ae635d41f6895b14d205848cb841105dd00160008479003e2944008800b0c6e00248b98017003200140018061007a001c00d842100aa08ec3ed87d3202e1f247a6800f0e7e08e432980a1004e2ebc2cf8cdf001a0084676400f800200240018d371a3e123c8c78d33001e34e2008c01f0032004c003801b00220152005c001001601c2011c479003500861628039246a465c1528f43049a0c7ca264017800201c400f80190002002403080171ace336428a8c71018611442b084ae802f007c010801921721f647b88c7108a21f4c0a784bf002e1084000863700464154012933f1ce24d1c6ac92e71aed009600480031a4e046c6b540238042007c00c90b90fb23dc400a93a90049005e010801f0032002400b8015103e1f647b8802327523592011c2eb003d005e010801f0056006431b802300aa1f6c3e987d7202e3d3442a80170052012446c924502ce00b42cf8088805b43bc6764017803e00240dd80168053000c691918f1aa5008e010814f003d008600f802b0032000c0308ccb0c6e008c0108cd70ff23ddc66888b900921f7403f90a1001a491452840218006332c00f80211c160002011c00319960004030869919ae008c705800c8047000c0118cca804b00240018d27004701fc00fc03d003e32340308003054a008c01e8c9700c2328c65387390006325434e82750012327c3a5851502a2159448490470539008e01e8c9700060184152801f1946325413a8009193e2e745d080010046323c012916b005205f42c4924500de3ccc96389f5008a44bc27c8224805300f40144025807a008c6478c9700060184152801f1946325413a8009193e0094014c01502ca159c0af402582fa4e1c9224023807a325c0018061054a007c6468ca3192a09d40048c9f021a147404783830272046440487c9125a32941f6816312b5007e01e8061194618dc0018c9504ea002464f8b9d174200040028479000e108428a801f0092011c64d848f268e22bc7bd90d91942329c2c18f190e2a03fc83181c905c6329200fc03d00c2328c0008479000e18dc0018c950012327c00f8ca1231e22bc9a38c9b004600f40308ca30006325413a8ca1194e1cdc34c8dac8047016c000401f801200f464f851500c2328c0008479000e10840018c9508d2007c65280290d1212540e68ca7238e173c38a9480803f00f40008479000e002464f8515003e324c0308ca30c6e000c64a8275173a2e8400282c5262e326c9a388af21b2329c78c906301fd007e01e80611946108431b8003192a002464f80010062464c9da8ca50fda4c5c2478c9a802f4d1c6b240118842002400187db0fa6405c9e28d2716ea34da005c42500020024001803d1ad234f46528d2d05160a2439f8153003635dc02a87db202e39346b7859f0d321952002c00100e2001400884b90012018401e800b1ae635a4652802b051a01fc006801700aa1f647b8821f2689005e046803d194a000c0a78a51003a336a005c0050006018401e800b1946024400b8023007a01840058ca3003201840058001007a328c00884b9067601fc22892550019005e030800b19b218f401e8061194600246b38421267e1f4c00c90b88017005c25c8011001200f40058c9f0a2a091c64b400b802e0044344863509720004004806100560a34005833b2156114439b8d6b00fe41540064017800a00240018061007a007c00b8c9f009a008e0a48a51003a003200fc12d000a00040018061007a007c0128c8d028a04ec0068023191d009600f812d0002000c5288321004705f42c28094803f00f4039814f0075005e0088689007a005c039802b256201da00bc001092a001428a80110d12108401e8017005209d41568ca70b3e019200ec61d248a05f46ce401780c2052452888a70019004600284b90012000c030803d1a4e32546958d2d0022001ca3c800a8023000c23c80b48017145424a8635084200ac17293c529aa1f7442880550c9610ba002c00b0972000c000801108f2001c00e8005010a393495f84510145001625c800b0002004423c80070032001400a9069002d00160028a83257e48d493c8451221e0cec0969134803b11e4003801900c2024495f845118e20cec00b8a51001a229c66c4011801612e4008803300c202440018085051a0024026807f0da2003404c859f1c1600da008c07100160064008801509720024001802b003a349c0a4938b1789007600580110041006600181b2802f052419d4011800a002c25c8003246a11e42c28a831c16001c00d8011241a0064922817d0092074c09681b3002d00667058479000e002c00d85850972000c0d98a51003100469b6801080334c4400bc061067601542cc87db202e005c0e18d54802f000c2cf86371a5243646b84011800601845f68be517a6) (ReplayFast.packedGroup 1 0x1840028077007a01cc0a98009009a14540488003010a000400386890d32023401b824108f201e400d842300b1001e030800500ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38511 : (runProg 6 (evenMask 217) (s38511,get4 s38511 0) p38511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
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
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h46 h68 h85 h94 h102 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u38 := (R u102 Z1905 102)
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s38511 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3441,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z921,Z5266,Z921,Z921⟩,⟨Z1630,(R Z6060 u94 94),Z1630,Z1630⟩,⟨Z2656,(R Z7071 u94 94),Z2656,Z2656⟩⟩,⟨⟨(R u8 Z368 8),Z3718,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u21 Z1105 21),Z5474,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u102 (R u101 Z1938 101) 102),Z6696,(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,⟨(R (R Z2858 u103 103) u117 117),Z7390,(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨(R u108 Z598 108),Z3891,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5694 u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u108 Z2266 108),(R (R Z6788 u4 4) u68 68),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7771,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z754,Z5112,Z754,Z754⟩,⟨(R u21 Z1449 21),Z5860,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2471,Z6892,Z2471,Z2471⟩,Z3269⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3519,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z945 27),Z5358,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6170,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2682,Z7148,Z2682,Z2682⟩⟩,⟨⟨Z455,Z3758,Z455,Z455⟩,⟨(R (R Z1143 u85 85) u94 94),Z5507,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u8 Z2020 8),(R (R Z6727 u4 4) u68 68),(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2876,Z7466,Z2876,Z2876⟩⟩,⟨⟨Z656,(R Z5038 u120 120),Z656,Z656⟩,⟨Z1353,(R Z5743 u120 120),Z1353,Z1353⟩,⟨(R u46 Z2333 46),(R (R Z6819 u4 4) u68 68),(R u46 Z2333 46),(R u46 Z2333 46)⟩,⟨(R u57 Z3106 57),Z7811,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z774,Z5136,Z774,Z774⟩,⟨Z1508,(R (R Z5956 u4 4) u68 68),Z1508,Z1508⟩,⟨Z2554,Z6924,Z2554,Z2554⟩,Z3288⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3603,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1014 u4 4),Z5400,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1799,Z6338,Z1799,Z1799⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7249,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z504,Z3822,Z504,Z504⟩,⟨Z1183,Z5591,Z1183,Z1183⟩,⟨(R u46 Z2136 46),(R (R Z6746 u4 4) u68 68),(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨(R u121 Z2935 121),Z7563,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u46 Z681 46),Z5076,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u91 Z1382 91),Z5777,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2392,(R (R Z6839 u4 4) u68 68),Z2392,Z2392⟩,Z3180⟩,⟨⟨Z804,Z5162,Z804,Z804⟩,⟨Z1525,(R (R Z5982 u4 4) u68 68),Z1525,Z1525⟩,⟨Z2586,(R Z6982 u94 94),Z2586,Z2586⟩,Z3317⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3645,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u21 Z1055 21),Z5441,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨Z1850,Z6588,Z1850,Z1850⟩,⟨Z2806,Z7312,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z550 91),Z3860,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u8 Z1211 8),Z5656,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2211,(R (R Z6767 u4 4) u68 68),Z2211,Z2211⟩,⟨(R u57 Z2954 57),(R Z7696 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),Z5093,(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨(R u27 Z1401 27),(R Z5819 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2435,(R (R Z6861 u4 4) u68 68),Z2435,Z2435⟩,Z3245⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5184,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1591 91),(R (R Z6013 u4 4) u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2633,Z7014,Z2633,Z2633⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3447,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z925,Z5283,Z925,Z925⟩,⟨Z1641,Z6072,Z1641,Z1641⟩,⟨Z2660,Z7079,Z2660,Z2660⟩⟩,⟨⟨(R u8 (R Z378 u4 4) 8),Z3743,(R u8 (R Z378 u4 4) 8),(R u8 (R Z378 u4 4) 8)⟩,⟨Z1109,Z5487,Z1109,Z1109⟩,⟨(R u37 Z1960 37),Z6712,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2863,Z7397,Z2863,Z2863⟩⟩,⟨⟨(R u108 Z610 108),Z4363,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5702 u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2270 108),(R (R Z6792 u4 4) u68 68),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3073 u44 44),Z7775,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z759,Z5116,Z759,Z759⟩,⟨Z1489,(R Z5871 u120 120),Z1489,Z1489⟩,⟨Z2481,Z6898,Z2481,Z2481⟩,Z3273⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3525,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z970 91),Z5366,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1733 u38 38),Z6276,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2694 u120 120),Z7167,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z480,Z3776,Z480,Z480⟩,⟨(R Z1147 u94 94),Z5550,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u8 Z2031 8),(R (R Z6731 u4 4) u68 68),(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2881,Z7483,Z2881,Z2881⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5061,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1357,Z5750,Z1357,Z1357⟩,⟨(R u46 Z2341 46),(R (R Z6825 u4 4) u68 68),(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R u57 Z3118 57),Z7815,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u8 Z779 8),Z5148,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1512,(R (R Z5960 u4 4) u68 68),Z1512,Z1512⟩,⟨Z2561,(R Z6935 u94 94),Z2561,Z2561⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1026,(R Z5404 u120 120),Z1026,Z1026⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z6358 u94 94),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2764,Z7270,Z2764,Z2764⟩⟩,⟨⟨Z508,Z3826,Z508,Z508⟩,⟨(R Z1195 u85 85),Z5595,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2157 108),(R (R Z6750 u4 4) u68 68),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2941 121),Z7652,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u46 Z686 46),Z5081,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u91 Z1387 91),(R Z5783 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2403,(R (R Z6845 u4 4) u68 68),Z2403,Z2403⟩,(R (R Z3207 u94 94) u110 110)⟩,⟨⟨Z813,Z5171,Z813,Z813⟩,⟨(R u27 Z1558 27),(R (R (R Z5988 u4 4) u68 68) u94 94),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2591,(R Z6990 u94 94),Z2591,Z2591⟩,Z3326⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3663,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z5450 u120 120),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u108 Z1861 108),Z6614,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2813,(R Z7349 u94 94),Z2813,Z2813⟩⟩,⟨⟨(R u91 Z558 91),Z3864,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u8 Z1218 8),(R Z5668 u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2251 108),(R (R Z6771 u4 4) u68 68),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2974 121),(R Z7723 u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z726,Z5097,Z726,Z726⟩,⟨(R u91 Z1421 91),Z5841,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2443,(R (R Z6876 u4 4) u68 68),Z2443,Z2443⟩,Z3252⟩,⟨⟨Z883,Z5190,Z883,Z883⟩,⟨(R u91 Z1598 91),(R (R Z6018 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2644,Z7029,Z2644,Z2644⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3488,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z930,Z5315,Z930,Z930⟩,⟨Z1651,Z6094,Z1651,Z1651⟩,⟨Z2664,Z7114,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z415 1),Z3749,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1113,Z5494,Z1113,Z1113⟩,⟨(R u37 Z1970 37),(R (R Z6716 u4 4) u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2868,(R Z7440 u94 94),Z2868,Z2868⟩⟩,⟨⟨Z624,Z4919,Z624,Z624⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5713 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2274 108),(R (R Z6797 u4 4) u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3077 u44 44),Z7791,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z764,Z5125,Z764,Z764⟩,⟨(R (R Z1498 u85 85) u94 94),Z5922,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u121 Z2516 121),Z6909,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3277⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z979 91),(R Z5378 u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u102 Z1751 102),Z6288,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2698 u120 120),Z7183,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z485,Z3811,Z485,Z485⟩,⟨Z1158,Z5570,Z1158,Z1158⟩,⟨(R u57 Z2067 57),(R (R Z6736 u4 4) u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2917 57),Z7509,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z673,Z5066,Z673,Z673⟩,⟨(R u27 Z1371 27),Z5768,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u46 (R Z2350 u38 38) 46),(R (R (R Z6829 u4 4) u68 68) u94 94),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨(R (R Z3155 u109 109) u117 117),Z7845,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨(R u8 Z786 8),Z5152,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1516,(R (R Z5968 u4 4) u68 68),Z1516,Z1516⟩,⟨Z2574,Z6944,Z2574,Z2574⟩,Z3306⟩⟩,⟨⟨⟨Z247,Z3632,Z247,Z247⟩,⟨(R Z1036 u68 68),(R Z5412 u120 120),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1818,(R Z6517 u94 94),Z1818,Z1818⟩,⟨(R Z2777 u38 38),Z7292,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z512,Z3832,Z512,Z512⟩,⟨Z1202,Z5606,Z1202,Z1202⟩,⟨Z2170,(R (R Z6755 u4 4) u68 68),Z2170,Z2170⟩,⟨Z2946,Z7663,Z2946,Z2946⟩⟩,⟨⟨(R u46 Z690 46),Z5085,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u91 Z1391 91),Z5788,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2415,(R (R Z6851 u4 4) u68 68),Z2415,Z2415⟩,Z3211⟩,⟨⟨(R Z824 u72 72),Z5176,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1566 27),(R (R Z5994 u4 4) u68 68),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2600,Z6998,Z2600,Z2600⟩,Z3341⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),Z3670,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u21 Z1097 21),(R Z5460 u120 120),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1882 37),Z6621,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2829,Z7365,Z2829,Z2829⟩⟩,⟨⟨Z577,Z3875,Z577,Z577⟩,⟨Z1228,Z5673,Z1228,Z1228⟩,⟨(R u108 Z2255 108),(R (R Z6777 u4 4) u68 68),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2979 121),Z7737,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z737,Z5101,Z737,Z737⟩,⟨(R u91 Z1425 91),(R Z5849 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u46 Z2451 46),(R (R Z6880 u4 4) u68 68),(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3260⟩,⟨⟨Z908,Z5194,Z908,Z908⟩,⟨Z1620,(R (R Z6022 u4 4) u68 68),Z1620,Z1620⟩,⟨Z2648,Z7036,Z2648,Z2648⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3508,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z934,(R Z5323 u120 120),Z934,Z934⟩,⟨(R Z1655 u94 94),Z6154,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2675,Z7137,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z437 65),Z3754,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1134,Z5500,Z1134,Z1134⟩,⟨(R u37 Z1974 37),(R (R Z6721 u4 4) u68 68),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2872,Z7457,Z2872,Z2872⟩⟩,⟨⟨(R Z643 u5 5),(R Z5008 u120 120),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1324,(R Z5734 u120 120),Z1324,Z1324⟩,⟨(R u46 (R u37 Z2284 37) 46),(R (R Z6803 u4 4) u68 68),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u108 Z3097 108),Z7795,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z770,Z5131,Z770,Z770⟩,⟨Z1504,Z5950,Z1504,Z1504⟩,⟨Z2544,Z6917,Z2544,Z2544⟩,Z3282⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3598,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z989,Z5388,Z989,Z989⟩,⟨Z1786,Z6314,Z1786,Z1786⟩,⟨(R u37 Z2712 37),Z7207,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z495,Z3817,Z495,Z495⟩,⟨(R u21 Z1164 21),(R Z5581 u120 120),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2117,(R (R Z6740 u4 4) u68 68),Z2117,Z2117⟩,⟨(R u121 Z2931 121),Z7542,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z677,Z5071,Z677,Z677⟩,⟨(R u91 Z1378 91),Z5773,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 (R Z2355 u38 38) 46),(R (R (R Z6835 u4 4) u68 68) u94 94),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3173⟩,⟨⟨(R u8 Z794 8),Z5156,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1520,(R (R Z5972 u4 4) u68 68),Z1520,Z1520⟩,⟨Z2581,Z6956,Z2581,Z2581⟩,Z3313⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3639,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1041 u68 68),Z5432,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1830,Z6538,Z1830,Z1830⟩,⟨Z2797,Z7299,Z2797,Z2797⟩⟩,⟨⟨(R u27 Z531 27),Z3840,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u8 Z1207 8),Z5635,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2198 108),(R (R Z6761 u4 4) u68 68),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2950 57),Z7682,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z702,Z5089,Z702,Z702⟩,⟨(R u27 Z1396 27),Z5805,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2430 u103 103) u109 109),(R (R Z6855 u4 4) u68 68),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3236⟩,⟨⟨(R Z829 u72 72),Z5180,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1584 91),(R (R Z5999 u4 4) u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2626,Z7006,Z2626,Z2626⟩,Z3376⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3692,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u21 Z1101 21),Z5468,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u102 (R u101 Z1932 101) 102),Z6676,(R u102 (R u101 Z1932 101) 102),(R u102 (R u101 Z1932 101) 102)⟩,⟨(R (R (R Z2853 u103 103) u117 117) u120 120),Z7374,(R (R (R Z2853 u103 103) u117 117) u120 120),(R (R (R Z2853 u103 103) u117 117) u120 120)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3883,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R Z1249 u120 120),Z5690,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2259 108),(R (R (R Z6782 u4 4) u68 68) u94 94),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7747,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z749,Z5107,Z749,Z749⟩,⟨(R u91 Z1429 91),Z5854,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2467 108),Z6884,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3265⟩,⟨⟨Z913,Z5221,Z913,Z913⟩,⟨Z1626,Z6038,Z1626,Z1626⟩,⟨Z2652,Z7053,Z2652,Z2652⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3443,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,(R Z5273 u120 120),Z922,Z922⟩,⟨Z1631,Z6062,Z1631,Z1631⟩,⟨Z2657,Z7074,Z2657,Z2657⟩⟩,⟨⟨(R u8 Z369 8),Z3719,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1106,(R Z5477 u120 120),Z1106,Z1106⟩,⟨(R u102 (R u101 Z1941 101) 102),Z6698,(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,⟨Z2860,Z7392,Z2860,Z2860⟩⟩,⟨⟨Z603,Z4139,Z603,Z603⟩,⟨Z1254,Z5695,Z1254,Z1254⟩,⟨(R u108 Z2267 108),(R (R Z6789 u4 4) u68 68),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7772,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z755,Z5113,Z755,Z755⟩,⟨(R u21 Z1455 21),(R Z5863 u120 120),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2478 108),Z6893,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3270⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3521,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u27 Z954 27),(R Z5359 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6262,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2687,Z7150,Z2687,Z2687⟩⟩,⟨⟨Z459,Z3760,Z459,Z459⟩,⟨(R Z1144 u85 85),Z5544,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u8 Z2021 8),(R (R Z6728 u4 4) u68 68),(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2877,Z7467,Z2877,Z2877⟩⟩,⟨⟨(R Z665 u69 69),(R Z5053 u120 120),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1354 u94 94),(R Z5747 u120 120),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u46 Z2335 46),(R (R Z6820 u4 4) u68 68),(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨(R u57 Z3110 57),Z7812,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z775,Z5137,Z775,Z775⟩,⟨Z1509,(R (R Z5957 u4 4) u68 68),Z1509,Z1509⟩,⟨Z2557,Z6927,Z2557,Z2557⟩,Z3291⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3604,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1016,Z5401,Z1016,Z1016⟩,⟨Z1801,Z6341,Z1801,Z1801⟩,⟨Z2753,Z7267,Z2753,Z2753⟩⟩,⟨⟨Z505,Z3823,Z505,Z505⟩,⟨Z1184,Z5592,Z1184,Z1184⟩,⟨Z2137,(R (R Z6747 u4 4) u68 68),Z2137,Z2137⟩,⟨(R u121 Z2938 121),(R Z7640 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z682,Z5077,Z682,Z682⟩,⟨(R u91 Z1383 91),Z5778,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2394,(R (R Z6840 u4 4) u68 68),Z2394,Z2394⟩,Z3186⟩,⟨⟨Z806,Z5163,Z806,Z806⟩,⟨Z1526,(R (R Z5984 u4 4) u68 68),Z1526,Z1526⟩,⟨Z2587,(R Z6983 u94 94),Z2587,Z2587⟩,Z3319⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3647,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5443,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u108 Z1852 108),Z6594,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2807,Z7333,Z2807,Z2807⟩⟩,⟨⟨(R u91 Z554 91),Z3861,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u8 Z1213 8),(R Z5659 u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2214,(R (R (R Z6768 u4 4) u68 68) u94 94),Z2214,Z2214⟩,⟨(R u57 Z2955 57),(R Z7700 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),Z5094,(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨(R u27 Z1402 27),(R Z5834 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 Z2437 46),(R (R Z6862 u4 4) u68 68),(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3246⟩,⟨⟨(R u65 Z859 65),(R Z5187 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1592 91),(R (R Z6014 u4 4) u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2639,Z7015,Z2639,Z2639⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3449,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z926,(R Z5294 u120 120),Z926,Z926⟩,⟨Z1642,Z6084,Z1642,Z1642⟩,⟨Z2661,Z7087,Z2661,Z2661⟩⟩,⟨⟨Z406,Z3745,Z406,Z406⟩,⟨Z1110,(R Z5490 u120 120),Z1110,Z1110⟩,⟨(R u37 Z1961 37),(R (R Z6713 u4 4) u68 68),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2864,Z7403,Z2864,Z2864⟩⟩,⟨⟨(R Z612 u68 68),(R Z4719 u120 120),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5703 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2271 108),(R (R Z6794 u4 4) u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3074,Z7787,Z3074,Z3074⟩⟩,⟨⟨Z760,Z5117,Z760,Z760⟩,⟨(R (R Z1494 u85 85) u94 94),Z5872,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R Z2485 u110 110),Z6899,(R Z2485 u110 110),(R Z2485 u110 110)⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z971 91),Z5375,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1734 u38 38),Z6280,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2695 u120 120),Z7168,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z481,Z3778,Z481,Z481⟩,⟨Z1148,Z5567,Z1148,Z1148⟩,⟨(R Z2032 u38 38),(R (R Z6732 u4 4) u68 68),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2884,Z7484,Z2884,Z2884⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5063,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R Z1358 u94 94),Z5751,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u46 Z2342 46),(R (R Z6826 u4 4) u68 68),(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨(R u121 Z3132 121),Z7816,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u8 Z782 8),Z5149,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1513,(R (R Z5962 u4 4) u68 68),Z1513,Z1513⟩,⟨Z2563,Z6938,Z2563,Z2563⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1028,Z5405,Z1028,Z1028⟩,⟨(R (R Z1814 u97 97) u103 103),Z6394,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2771,Z7271,Z2771,Z2771⟩⟩,⟨⟨Z509,Z3828,Z509,Z509⟩,⟨(R Z1196 u85 85),Z5596,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2158 108),(R (R Z6752 u4 4) u68 68),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2943 121),Z7655,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u46 Z687 46),Z5082,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u91 Z1388 91),(R Z5784 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2404,(R (R Z6846 u4 4) u68 68),Z2404,Z2404⟩,(R (R Z3208 u94 94) u110 110)⟩,⟨⟨Z815,Z5172,Z815,Z815⟩,⟨(R u27 Z1559 27),(R (R Z5990 u4 4) u68 68),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2592,(R Z6991 u94 94),Z2592,Z2592⟩,Z3327⟩⟩,⟨⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3665,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5452,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R Z1867 u68 68),Z6616,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2815,(R Z7350 u94 94),Z2815,Z2815⟩⟩,⟨⟨Z560,Z3866,Z560,Z560⟩,⟨Z1219,Z5669,Z1219,Z1219⟩,⟨(R u108 Z2252 108),(R (R Z6774 u4 4) u68 68),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2976 121),(R Z7727 u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z728,(R Z5098 u120 120),Z728,Z728⟩,⟨(R u91 Z1422 91),(R Z5843 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2444,(R (R Z6877 u4 4) u68 68),Z2444,Z2444⟩,Z3257⟩,⟨⟨Z901,Z5191,Z901,Z901⟩,⟨Z1603,(R (R Z6019 u4 4) u68 68),Z1603,Z1603⟩,⟨Z2645,Z7030,Z2645,Z2645⟩,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3491,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z931,Z5317,Z931,Z931⟩,⟨Z1652,Z6098,Z1652,Z1652⟩,⟨Z2665,(R Z7118 u94 94),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z417 1),Z3750,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1114,(R Z5495 u120 120),Z1114,Z1114⟩,⟨(R u37 Z1971 37),(R (R Z6717 u4 4) u68 68),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2869,(R Z7442 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R Z639 u5 5),Z4935,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5714,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2275 108),(R (R Z6798 u4 4) u68 68),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3092 108),Z7792,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z765,Z5127,Z765,Z765⟩,⟨Z1501,Z5934,Z1501,Z1501⟩,⟨(R u121 Z2529 121),Z6912,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3278⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z980 91),Z5379,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1762 u97 97),Z6301,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2699 u120 120),(R Z7191 u94 94),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z488,Z3813,Z488,Z488⟩,⟨(R u21 Z1161 21),Z5571,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u57 Z2070 57),(R (R (R Z6737 u4 4) u68 68) u94 94),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2924 57),(R Z7519 u94 94),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z674,Z5067,Z674,Z674⟩,⟨(R u27 Z1372 27),(R Z5770 u120 120),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u46 (R Z2351 u38 38) 46),(R (R (R Z6830 u4 4) u68 68) u94 94),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨Z3158,Z7849,Z3158,Z3158⟩⟩,⟨⟨Z787,(R Z5153 u120 120),Z787,Z787⟩,⟨Z1517,(R (R Z5969 u4 4) u68 68),Z1517,Z1517⟩,⟨Z2577,Z6947,Z2577,Z2577⟩,Z3309⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3633,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1038 u68 68),(R Z5413 u120 120),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1819,(R Z6520 u94 94),Z1819,Z1819⟩,⟨(R Z2778 u38 38),Z7295,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u27 Z518 27),Z3833,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1203,Z5615,Z1203,Z1203⟩,⟨(R Z2193 u44 44),(R (R Z6756 u4 4) u68 68),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2947 57),Z7664,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u46 Z691 46),Z5086,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u91 Z1393 91),Z5796,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2418,(R (R Z6852 u4 4) u68 68),Z2418,Z2418⟩,Z3219⟩,⟨⟨(R Z825 u72 72),Z5177,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1571 27),(R (R Z5996 u4 4) u68 68),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2616,Z7000,Z2616,Z2616⟩,Z3372⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3689,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u21 Z1098 21),Z5462,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1883 37),Z6622,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2830,Z7366,Z2830,Z2830⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3879,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1229,Z5678,Z1229,Z1229⟩,⟨(R u108 Z2256 108),(R (R Z6778 u4 4) u68 68),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2980 121),Z7743,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z739,Z5103,Z739,Z739⟩,⟨(R u91 Z1426 91),Z5850,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2455,(R (R Z6881 u4 4) u68 68),Z2455,Z2455⟩,Z3262⟩,⟨⟨Z909,(R Z5204 u120 120),Z909,Z909⟩,⟨Z1621,(R (R Z6024 u4 4) u68 68),Z1621,Z1621⟩,⟨Z2649,Z7037,Z2649,Z2649⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3510,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z5324,Z935,Z935⟩,⟨(R Z1656 u94 94),Z6158,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2676,Z7141,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z441 65),Z3755,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1137,(R Z5503 u120 120),Z1137,Z1137⟩,⟨Z2011,(R (R Z6722 u4 4) u68 68),Z2011,Z2011⟩,⟨Z2873,Z7463,Z2873,Z2873⟩⟩,⟨⟨Z645,Z5010,Z645,Z645⟩,⟨Z1329,Z5735,Z1329,Z1329⟩,⟨(R u46 (R u37 Z2285 37) 46),(R (R Z6804 u4 4) u68 68),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u108 Z3098 108),Z7808,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨Z771,Z5132,Z771,Z771⟩,⟨Z1505,(R (R Z5953 u4 4) u68 68),Z1505,Z1505⟩,⟨Z2547,Z6920,Z2547,Z2547⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3599,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1002,(R Z5393 u120 120),Z1002,Z1002⟩,⟨Z1787,Z6317,Z1787,Z1787⟩,⟨(R u37 Z2714 37),Z7230,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z497,Z3818,Z497,Z497⟩,⟨Z1180,(R Z5582 u120 120),Z1180,Z1180⟩,⟨(R u46 Z2122 46),(R (R Z6743 u4 4) u68 68),(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z2932 121),Z7543,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u46 Z678 46),Z5072,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u91 Z1379 91),Z5774,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2382,(R (R (R Z6836 u4 4) u68 68) u94 94),Z2382,Z2382⟩,(R u46 Z3174 46)⟩,⟨⟨(R u8 Z795 8),Z5158,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1521,(R (R Z5974 u4 4) u68 68),Z1521,Z1521⟩,⟨Z2582,Z6973,Z2582,Z2582⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨Z300,Z3641,Z300,Z300⟩,⟨(R u21 Z1044 21),Z5433,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u108 Z1846 108),Z6539,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u102 Z2798 102),Z7302,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u91 Z541 91),Z3841,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1208,Z5636,Z1208,Z1208⟩,⟨(R u108 Z2201 108),(R (R Z6762 u4 4) u68 68),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2951 57),Z7683,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z708,Z5090,Z708,Z708⟩,⟨(R u27 Z1397 27),(R Z5812 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2432 u103 103) u109 109),(R (R Z6858 u4 4) u68 68),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3239⟩,⟨⟨Z830,Z5181,Z830,Z830⟩,⟨(R u91 Z1585 91),(R (R Z6000 u4 4) u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2627,Z7008,Z2627,Z2627⟩,Z3378⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3694,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u21 Z1102 21),(R Z5469 u120 120),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u102 (R u101 Z1934 101) 102),Z6690,(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,⟨(R (R (R Z2855 u103 103) u117 117) u120 120),Z7375,(R (R (R Z2855 u103 103) u117 117) u120 120),(R (R (R Z2855 u103 103) u117 117) u120 120)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3884,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5691,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u108 Z2260 108),(R (R Z6783 u4 4) u68 68),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7762,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z751,Z5108,Z751,Z751⟩,⟨(R u91 Z1430 91),(R Z5857 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2468 108),Z6885,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3266⟩,⟨⟨Z914,Z5230,Z914,Z914⟩,⟨Z1627,Z6040,Z1627,Z1627⟩,⟨Z2653,(R Z7057 u94 94),Z2653,Z2653⟩,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3445,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z923,Z5276,Z923,Z923⟩,⟨Z1632,Z6066,Z1632,Z1632⟩,⟨Z2658,Z7077,Z2658,Z2658⟩⟩,⟨⟨(R u8 Z373 8),Z3724,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1107,Z5479,Z1107,Z1107⟩,⟨(R (R u102 Z1957 102) u110 110),Z6700,(R (R u102 Z1957 102) u110 110),(R (R u102 Z1957 102) u110 110)⟩,⟨Z2861,Z7393,Z2861,Z2861⟩⟩,⟨⟨(R u108 Z604 108),Z4183,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5698 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2268 108),(R (R Z6790 u4 4) u68 68),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7773,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z757,Z5114,Z757,Z757⟩,⟨(R u21 Z1456 21),(R Z5869 u120 120),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u108 Z2479 108),Z6896,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3271⟩⟩,⟨⟨⟨Z35,Z3522,Z35,Z35⟩,⟨(R u91 Z964 91),Z5360,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1712,Z6264,Z1712,Z1712⟩,⟨Z2688,Z7151,Z2688,Z2688⟩⟩,⟨⟨Z472,Z3762,Z472,Z472⟩,⟨(R (R Z1145 u85 85) u94 94),(R Z5547 u120 120),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u8 Z2029 8),(R (R Z6729 u4 4) u68 68),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2878,Z7479,Z2878,Z2878⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5058,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R Z1355 u94 94),(R Z5748 u120 120),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u46 Z2336 46),(R (R Z6821 u4 4) u68 68),(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨(R u57 Z3112 57),Z7813,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z776,(R Z5144 u120 120),Z776,Z776⟩,⟨Z1510,(R (R Z5958 u4 4) u68 68),Z1510,Z1510⟩,⟨Z2558,Z6928,Z2558,Z2558⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1019,Z5402,Z1019,Z1019⟩,⟨Z1811,Z6342,Z1811,Z1811⟩,⟨Z2758,Z7268,Z2758,Z2758⟩⟩,⟨⟨Z506,Z3824,Z506,Z506⟩,⟨Z1193,Z5593,Z1193,Z1193⟩,⟨(R u108 Z2145 108),(R (R Z6748 u4 4) u68 68),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2939 121),Z7643,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u46 Z684 46),Z5078,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨(R u91 Z1384 91),(R Z5779 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2395,(R (R Z6843 u4 4) u68 68),Z2395,Z2395⟩,Z3195⟩,⟨⟨Z807,Z5164,Z807,Z807⟩,⟨Z1553,(R (R (R Z5985 u4 4) u68 68) u94 94),Z1553,Z1553⟩,⟨Z2588,(R Z6988 u94 94),Z2588,Z2588⟩,Z3321⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3649,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5444,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u108 Z1855 108),Z6610,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2808,Z7335,Z2808,Z2808⟩⟩,⟨⟨(R u91 Z555 91),Z3862,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u8 Z1215 8),Z5661,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2222,(R (R Z6769 u4 4) u68 68),Z2222,Z2222⟩,⟨(R u57 Z2956 57),(R Z7701 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),Z5095,(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨(R u27 Z1403 27),Z5838,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 Z2438 46),(R (R Z6874 u4 4) u68 68),(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3247⟩,⟨⟨(R u65 Z866 65),(R Z5188 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1596 91),(R (R Z6016 u4 4) u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2641,Z7027,Z2641,Z2641⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3460,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z927,Z5296,Z927,Z927⟩,⟨Z1649,Z6088,Z1649,Z1649⟩,⟨Z2662,Z7109,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z408 1),Z3746,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1111,Z5491,Z1111,Z1111⟩,⟨(R u37 Z1962 37),(R (R Z6714 u4 4) u68 68),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2865,Z7426,Z2865,Z2865⟩⟩,⟨⟨Z618,Z4906,Z618,Z618⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5704 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2272 108),(R (R (R Z6795 u4 4) u68 68) u94 94),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3075 u44 44),Z7788,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z761,(R Z5123 u120 120),Z761,Z761⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z5874 u4 4) u68 68),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u57 Z2490 57),Z6901,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3275⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z973 91),Z5376,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1735 u38 38),Z6285,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2696 u120 120),Z7176,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z482,Z3786,Z482,Z482⟩,⟨(R u21 Z1151 21),(R Z5568 u120 120),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u102 Z2048 102),(R (R Z6733 u4 4) u68 68),(R u102 Z2048 102),(R u102 Z2048 102)⟩,⟨Z2885,Z7502,Z2885,Z2885⟩⟩,⟨⟨Z671,Z5064,Z671,Z671⟩,⟨(R u27 Z1363 27),Z5752,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u46 Z2345 46),(R (R Z6827 u4 4) u68 68),(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R u121 Z3138 121),Z7817,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z784,Z5150,Z784,Z784⟩,⟨Z1514,(R (R Z5965 u4 4) u68 68),Z1514,Z1514⟩,⟨Z2570,Z6941,Z2570,Z2570⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1030,(R Z5408 u120 120),Z1030,Z1030⟩,⟨(R Z1815 u97 97),Z6461,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2774 u38 38),Z7288,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z510,Z3829,Z510,Z510⟩,⟨(R Z1200 u85 85),Z5597,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2159 108),(R (R (R Z6753 u4 4) u68 68) u94 94),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2944 121),Z7656,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z688,Z5083,Z688,Z688⟩,⟨(R u91 Z1389 91),(R Z5785 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2406,(R (R Z6847 u4 4) u68 68),Z2406,Z2406⟩,(R (R Z3209 u94 94) u110 110)⟩,⟨⟨Z819,(R Z5174 u120 120),Z819,Z819⟩,⟨(R u27 Z1564 27),(R (R Z5992 u4 4) u68 68),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2593,Z6993,Z2593,Z2593⟩,Z3337⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3666,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1095,Z5454,Z1095,Z1095⟩,⟨(R u37 Z1879 37),Z6618,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2824,Z7354,Z2824,Z2824⟩⟩,⟨⟨Z565,Z3868,Z565,Z565⟩,⟨(R u8 Z1220 8),Z5670,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u108 Z2253 108),(R (R Z6775 u4 4) u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2977 121),(R Z7728 u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z731,Z5099,Z731,Z731⟩,⟨(R u91 Z1423 91),(R Z5847 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 Z2449 46),(R (R Z6878 u4 4) u68 68),(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3258⟩,⟨⟨Z904,Z5192,Z904,Z904⟩,⟨Z1606,(R (R Z6020 u4 4) u68 68),Z1606,Z1606⟩,⟨Z2646,Z7031,Z2646,Z2646⟩,Z3410⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3495,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z932,Z5320,Z932,Z932⟩,⟨(R Z1653 u94 94),Z6100,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2666,(R Z7124 u94 94),Z2666,Z2666⟩⟩,⟨⟨Z429,Z3752,Z429,Z429⟩,⟨Z1115,Z5496,Z1115,Z1115⟩,⟨(R u37 Z1972 37),(R (R Z6719 u4 4) u68 68),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2870,Z7445,Z2870,Z2870⟩⟩,⟨⟨(R Z640 u5 5),Z4937,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1307,Z5716,Z1307,Z1307⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z6801 u4 4) u68 68),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u108 Z3095 108),Z7793,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z766,Z5128,Z766,Z766⟩,⟨Z1502,Z5938,Z1502,Z1502⟩,⟨(R (R Z2537 u97 97) u117 117),Z6913,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3279⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z982 91),Z5381,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1765,(R Z6305 u94 94),Z1765,Z1765⟩,⟨(R u37 Z2703 37),Z7194,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z491,Z3814,Z491,Z491⟩,⟨(R u21 Z1162 21),(R Z5573 u120 120),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u121 Z2093 121),(R (R Z6738 u4 4) u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2929 57),Z7523,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u46 Z675 46),(R Z5069 u120 120),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u27 Z1374 27),Z5771,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u46 (R Z2353 u38 38) 46),(R (R (R Z6831 u4 4) u68 68) u94 94),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R u46 Z3168 46),Z7850,(R u46 Z3168 46),(R u46 Z3168 46)⟩⟩,⟨⟨(R u8 Z792 8),Z5154,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1518,(R (R Z5970 u4 4) u68 68),Z1518,Z1518⟩,⟨Z2579,(R Z6948 u94 94),Z2579,Z2579⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3635,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1039 u68 68),(R Z5414 u120 120),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1821,(R Z6526 u94 94),Z1821,Z1821⟩,⟨(R Z2779 u38 38),(R Z7296 u94 94),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u27 Z522 27),Z3835,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u8 Z1204 8),Z5616,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2194 u44 44),(R (R Z6759 u4 4) u68 68),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2948 57),Z7665,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z698,Z5087,Z698,Z698⟩,⟨Z1394,Z5799,Z1394,Z1394⟩,⟨Z2427,(R (R Z6853 u4 4) u68 68),Z2427,Z2427⟩,Z3233⟩,⟨⟨(R Z827 u72 72),Z5178,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1572 27),(R (R Z5997 u4 4) u68 68),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2621,Z7001,Z2621,Z2621⟩,Z3373⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3690,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u21 Z1099 21),Z5466,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1885 37),Z6624,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2831,Z7372,Z2831,Z2831⟩⟩,⟨⟨(R Z588 u44 44),Z3880,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1232,Z5688,Z1232,Z1232⟩,⟨(R u108 Z2257 108),(R (R Z6779 u4 4) u68 68),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2981 121),Z7744,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z746,Z5105,Z746,Z746⟩,⟨(R u91 Z1427 91),Z5851,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2460 u44 44),(R (R Z6882 u4 4) u68 68),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3263⟩,⟨⟨Z910,Z5214,Z910,Z910⟩,⟨Z1622,(R (R Z6026 u4 4) u68 68),Z1622,Z1622⟩,⟨Z2650,(R Z7042 u94 94),Z2650,Z2650⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,Z5326,Z936,Z936⟩,⟨Z1657,Z6166,Z1657,Z1657⟩,⟨Z2677,Z7144,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z443 65),Z3756,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1140,(R Z5504 u120 120),Z1140,Z1140⟩,⟨Z2016,(R (R Z6723 u4 4) u68 68),Z2016,Z2016⟩,⟨Z2874,Z7464,Z2874,Z2874⟩⟩,⟨⟨Z647,Z5019,Z647,Z647⟩,⟨Z1331,Z5736,Z1331,Z1331⟩,⟨(R u37 Z2291 37),(R (R Z6805 u4 4) u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3100,Z7809,Z3100,Z3100⟩⟩,⟨⟨Z772,(R Z5134 u120 120),Z772,Z772⟩,⟨Z1506,(R (R Z5954 u4 4) u68 68),Z1506,Z1506⟩,⟨Z2551,(R Z6921 u94 94),Z2551,Z2551⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3601,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1011,Z5398,Z1011,Z1011⟩,⟨Z1788,Z6319,Z1788,Z1788⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7244 u94 94),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z499,Z3820,Z499,Z499⟩,⟨Z1181,Z5587,Z1181,Z1181⟩,⟨(R u46 Z2134 46),(R (R Z6744 u4 4) u68 68),(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 Z2933 121),Z7545,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z679,Z5073,Z679,Z679⟩,⟨(R u91 Z1380 91),(R Z5775 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2388,(R (R (R Z6837 u4 4) u68 68) u94 94),Z2388,Z2388⟩,(R u46 Z3177 46)⟩,⟨⟨Z796,Z5159,Z796,Z796⟩,⟨Z1523,(R (R Z5976 u4 4) u68 68),Z1523,Z1523⟩,⟨Z2583,Z6974,Z2583,Z2583⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3642,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u21 Z1047 21),Z5437,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨Z1847,Z6540,Z1847,Z1847⟩,⟨(R u102 Z2799 102),Z7303,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u91 Z544 91),Z3854,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u8 Z1209 8),(R Z5639 u120 120),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2203 108),(R (R Z6764 u4 4) u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2952 57),(R Z7693 u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z718 u94 94),Z5091,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u27 Z1398 27),(R Z5813 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2433 u103 103),(R (R Z6859 u4 4) u68 68),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3240⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5182,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1586 91),(R (R Z6010 u4 4) u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2630,Z7011,Z2630,Z2630⟩,Z3380⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3696,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u21 Z1103 21),Z5470,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u102 (R u101 Z1935 101) 102),Z6692,(R u102 (R u101 Z1935 101) 102),(R u102 (R u101 Z1935 101) 102)⟩,⟨(R (R (R Z2856 u103 103) u117 117) u120 120),Z7376,(R (R (R Z2856 u103 103) u117 117) u120 120),(R (R (R Z2856 u103 103) u117 117) u120 120)⟩⟩,⟨⟨Z592,Z3887,Z592,Z592⟩,⟨(R (R Z1251 u72 72) u120 120),Z5692,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u108 Z2263 108),(R (R Z6784 u4 4) u68 68),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7765,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z752,Z5109,Z752,Z752⟩,⟨Z1446,(R Z5858 u120 120),Z1446,Z1446⟩,⟨Z2469,Z6886,Z2469,Z2469⟩,Z3267⟩,⟨⟨Z918,(R Z5231 u120 120),Z918,Z918⟩,⟨Z1628,Z6042,Z1628,Z1628⟩,⟨Z2654,Z7060,Z2654,Z2654⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3446,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z924,Z5278,Z924,Z924⟩,⟨Z1640,Z6070,Z1640,Z1640⟩,⟨Z2659,Z7078,Z2659,Z2659⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3742,(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨Z1108,Z5481,Z1108,Z1108⟩,⟨(R u37 Z1959 37),Z6710,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2862,Z7394,Z2862,Z2862⟩⟩,⟨⟨(R u108 Z607 108),(R Z4355 u120 120),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5699,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2269 108),(R (R Z6791 u4 4) u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7774,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z758,Z5115,Z758,Z758⟩,⟨Z1470,(R Z5870 u120 120),Z1470,Z1470⟩,⟨(R u108 Z2480 108),Z6897,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3272⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3524,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z967 91),Z5361,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1726,Z6274,Z1726,Z1726⟩,⟨Z2693,Z7165,Z2693,Z2693⟩⟩,⟨⟨Z475,Z3763,Z475,Z475⟩,⟨(R (R Z1146 u85 85) u94 94),Z5548,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u8 Z2030 8),(R (R Z6730 u4 4) u68 68),(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2879,Z7482,Z2879,Z2879⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5059,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R Z1356 u94 94),(R Z5749 u120 120),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u46 Z2339 46),(R (R Z6824 u4 4) u68 68),(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨(R u57 Z3117 57),Z7814,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z777,Z5146,Z777,Z777⟩,⟨Z1511,(R (R Z5959 u4 4) u68 68),Z1511,Z1511⟩,⟨Z2560,Z6931,Z2560,Z2560⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1022,Z5403,Z1022,Z1022⟩,⟨(R (R Z1812 u97 97) u103 103),Z6346,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2762,Z7269,Z2762,Z2762⟩⟩,⟨⟨Z507,Z3825,Z507,Z507⟩,⟨Z1194,(R Z5594 u120 120),Z1194,Z1194⟩,⟨(R u108 Z2147 108),(R (R Z6749 u4 4) u68 68),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2940 121),Z7644,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z685,Z5079,Z685,Z685⟩,⟨(R u91 Z1385 91),Z5780,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2401,(R (R Z6844 u4 4) u68 68),Z2401,Z2401⟩,(R Z3205 u110 110)⟩,⟨⟨Z809,Z5165,Z809,Z809⟩,⟨(R u27 Z1554 27),(R (R (R Z5986 u4 4) u68 68) u94 94),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2590,(R Z6989 u94 94),Z2590,Z2590⟩,Z3325⟩⟩,⟨⟨⟨Z343,Z3661,Z343,Z343⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5447,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u108 Z1858 108),Z6612,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2811,(R Z7344 u94 94),Z2811,Z2811⟩⟩,⟨⟨(R u91 Z557 91),Z3863,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u8 Z1217 8),Z5665,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u108 Z2250 108),(R (R Z6770 u4 4) u68 68),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2973 121),(R Z7702 u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z724,Z5096,Z724,Z724⟩,⟨(R u27 Z1404 27),(R Z5839 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u46 Z2439 46),(R (R Z6875 u4 4) u68 68),(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3251⟩,⟨⟨(R Z878 u85 85),(R Z5189 u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1597 91),(R (R Z6017 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2642,Z7028,Z2642,Z2642⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3465,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z929,(R Z5308 u120 120),Z929,Z929⟩,⟨Z1650,Z6090,Z1650,Z1650⟩,⟨Z2663,Z7110,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z411 1),Z3747,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1112,Z5493,Z1112,Z1112⟩,⟨(R u37 Z1969 37),(R (R Z6715 u4 4) u68 68),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2867,Z7430,Z2867,Z2867⟩⟩,⟨⟨Z621,(R Z4917 u120 120),Z621,Z621⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5710,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2273 108),(R (R Z6796 u4 4) u68 68),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3076 u44 44),Z7789,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z763,Z5124,Z763,Z763⟩,⟨(R Z1496 u94 94),(R Z5910 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 Z2493 57),(R Z6906 u94 94),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3276⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z977 91),Z5377,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1737 u38 38),Z6286,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2697,Z7180,Z2697,Z2697⟩⟩,⟨⟨Z484,Z3810,Z484,Z484⟩,⟨(R u21 Z1152 21),Z5569,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R Z6734 u4 4) u68 68),(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z2915 57),Z7504,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z672,Z5065,Z672,Z672⟩,⟨(R u27 Z1365 27),Z5760,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u46 Z2348 46),(R (R Z6828 u4 4) u68 68),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R u121 Z3144 121),Z7844,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u8 Z785 8),Z5151,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1515,(R (R Z5966 u4 4) u68 68),Z1515,Z1515⟩,⟨Z2571,Z6942,Z2571,Z2571⟩,Z3303⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3620,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1033,Z5409,Z1033,Z1033⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6496 u94 94),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R Z2776 u38 38),Z7289,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z511,Z3830,Z511,Z511⟩,⟨Z1201,Z5601,Z1201,Z1201⟩,⟨(R Z2168 u110 110),(R (R Z6754 u4 4) u68 68),(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u121 Z2945 121),Z7662,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u46 Z689 46),(R Z5084 u120 120),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u91 Z1390 91),Z5787,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2407,(R (R Z6848 u4 4) u68 68),Z2407,Z2407⟩,(R (R Z3210 u94 94) u110 110)⟩,⟨⟨Z822,Z5175,Z822,Z822⟩,⟨(R u27 Z1565 27),(R (R Z5993 u4 4) u68 68),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2594,Z6997,Z2594,Z2594⟩,Z3339⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3668,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u21 Z1096 21),Z5457,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1880 37),Z6620,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2827,Z7358,Z2827,Z2827⟩⟩,⟨⟨Z566,Z3873,Z566,Z566⟩,⟨(R u8 Z1221 8),Z5671,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u108 Z2254 108),(R (R Z6776 u4 4) u68 68),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2978 121),Z7733,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z733,Z5100,Z733,Z733⟩,⟨(R u91 Z1424 91),(R Z5848 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 Z2450 46),(R (R Z6879 u4 4) u68 68),(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3259⟩,⟨⟨Z906,Z5193,Z906,Z906⟩,⟨Z1619,(R (R Z6021 u4 4) u68 68),Z1619,Z1619⟩,⟨Z2647,Z7032,Z2647,Z2647⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z933,Z5322,Z933,Z933⟩,⟨(R Z1654 u94 94),Z6130,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2667,Z7133,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z434 65),Z3753,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1133,(R Z5499 u120 120),Z1133,Z1133⟩,⟨(R u37 Z1973 37),(R (R (R Z6720 u4 4) u68 68) u94 94),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2871,Z7449,Z2871,Z2871⟩⟩,⟨⟨(R Z642 u5 5),(R Z4962 u120 120),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1321,(R Z5728 u120 120),Z1321,Z1321⟩,⟨(R u46 (R u37 Z2281 37) 46),(R (R Z6802 u4 4) u68 68),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨Z3096,Z7794,Z3096,Z3096⟩⟩,⟨⟨Z768,Z5129,Z768,Z768⟩,⟨Z1503,Z5946,Z1503,Z1503⟩,⟨Z2541,Z6916,Z2541,Z2541⟩,Z3281⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3593,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z985,Z5383,Z985,Z985⟩,⟨Z1773,Z6310,Z1773,Z1773⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7198,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z492,Z3816,Z492,Z492⟩,⟨(R u21 Z1163 21),Z5574,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z6739 u4 4) u68 68),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u121 Z2930 121),Z7541,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z676,Z5070,Z676,Z676⟩,⟨(R u27 Z1377 27),Z5772,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 (R Z2354 u38 38) 46),(R (R (R Z6834 u4 4) u68 68) u94 94),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,(R u46 Z3172 46)⟩,⟨⟨Z793,Z5155,Z793,Z793⟩,⟨Z1519,(R (R Z5971 u4 4) u68 68),Z1519,Z1519⟩,⟨Z2580,Z6951,Z2580,Z2580⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u102 Z293 102),Z3637,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1040 u68 68),Z5431,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1824,(R Z6528 u94 94),Z1824,Z1824⟩,⟨(R u102 Z2796 102),Z7297,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u27 Z528 27),Z3837,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1206,Z5633,Z1206,Z1206⟩,⟨(R u108 Z2197 108),(R (R Z6760 u4 4) u68 68),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2949 57),Z7678,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z699,Z5088,Z699,Z699⟩,⟨(R u27 Z1395 27),Z5800,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2429 u103 103) u109 109),(R (R Z6854 u4 4) u68 68),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3234⟩,⟨⟨(R Z828 u72 72),(R Z5179 u120 120),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1580 91),(R (R Z5998 u4 4) u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2623,Z7005,Z2623,Z2623⟩,Z3375⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3691,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u21 Z1100 21),Z5467,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6628,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2850,Z7373,Z2850,Z2850⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3881,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1238,(R Z5689 u120 120),Z1238,Z1238⟩,⟨(R u108 Z2258 108),(R (R Z6781 u4 4) u68 68),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2982 121),Z7745,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z747,Z5106,Z747,Z747⟩,⟨(R u91 Z1428 91),(R Z5853 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2466 108),(R (R Z6883 u4 4) u68 68),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3264⟩,⟨⟨Z911,Z5215,Z911,Z911⟩,⟨Z1625,(R (R Z6028 u4 4) u68 68),Z1625,Z1625⟩,⟨Z2651,Z7045,Z2651,Z2651⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3517,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z941 27),Z5356,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1658 u94 94),Z6168,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2681,Z7147,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z450 65),Z3757,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1142 u85 85) u94 94),(R Z5505 u120 120),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2017,(R (R Z6726 u4 4) u68 68),Z2017,Z2017⟩,⟨Z2875,Z7465,Z2875,Z2875⟩⟩,⟨⟨Z650,Z5020,Z650,Z650⟩,⟨Z1347,Z5737,Z1347,Z1347⟩,⟨(R u46 Z2332 46),(R (R (R Z6818 u4 4) u68 68) u94 94),(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨Z3105,Z7810,Z3105,Z3105⟩⟩,⟨⟨Z773,Z5135,Z773,Z773⟩,⟨Z1507,(R (R Z5955 u4 4) u68 68),Z1507,Z1507⟩,⟨Z2553,Z6923,Z2553,Z2553⟩,Z3285⟩⟩,⟨⟨⟨Z88,Z3602,Z88,Z88⟩,⟨(R Z1013 u4 4),(R Z5399 u120 120),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z1791,Z6330,Z1791,Z1791⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7245 u94 94),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z501,Z3821,Z501,Z501⟩,⟨Z1182,Z5588,Z1182,Z1182⟩,⟨(R u46 Z2135 46),(R (R Z6745 u4 4) u68 68),(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u121 Z2934 121),Z7562,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u46 Z680 46),Z5074,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u91 Z1381 91),Z5776,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2389,(R (R (R Z6838 u4 4) u68 68) u94 94),Z2389,Z2389⟩,(R u46 Z3178 46)⟩,⟨⟨(R u8 Z797 8),(R Z5161 u120 120),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1524,(R (R Z5981 u4 4) u68 68),Z1524,Z1524⟩,⟨Z2585,Z6979,Z2585,Z2585⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u8 Z306 8),Z3644,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u21 Z1051 21),(R Z5439 u120 120),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u108 Z1849 108),Z6570,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2801 u117 117) u120 120),Z7304,(R (R Z2801 u117 117) u120 120),(R (R Z2801 u117 117) u120 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3858,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1210,(R Z5648 u120 120),Z1210,Z1210⟩,⟨(R u108 Z2205 108),(R (R Z6765 u4 4) u68 68),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2953 57),(R Z7694 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z5092,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R u27 Z1399 27),Z5814,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2434 u103 103) u109 109),(R (R Z6860 u4 4) u68 68),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3241⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z5183 u120 120),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1590 91),(R (R Z6012 u4 4) u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2632,Z7012,Z2632,Z2632⟩,Z3382⟩⟩,⟨⟨⟨(R u8 Z367 8),Z3716,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u21 Z1104 21),Z5472,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u102 (R u101 Z1937 101) 102),Z6694,(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7388,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u108 Z595 108),Z3890,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5693,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u108 Z2264 108),(R (R Z6785 u4 4) u68 68),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7767,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z753,(R Z5111 u120 120),Z753,Z753⟩,⟨Z1447,(R Z5859 u120 120),Z1447,Z1447⟩,⟨Z2470,(R Z6890 u94 94),Z2470,Z2470⟩,Z3268⟩,⟨⟨Z920,Z5234,Z920,Z920⟩,⟨Z1629,Z6046,Z1629,Z1629⟩,⟨Z2655,Z7064,Z2655,Z2655⟩,Z3439⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38511 ok38511)
