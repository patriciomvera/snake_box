import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s42557 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358772929) (lf 738675005982015514) (lf 57349)) (node (lf 8265006124671624773784) (lf 9298023787849274884120) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 68723570745373) (lf 9298167918430513791028) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906676901) (lf 135805256138822) (lf 15906676901) (lf 15906676901))) (node (node (lf 10470137988) (lf 3260709) (lf 990879885126402080) (lf 10470137988)) (node (lf 97318121824421) (lf 7822284264148849655836) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197728417) (lf 8265105231896812109908) (lf 141300197728417) (lf 141300197728417)) (node (lf 68726792429613) (lf 9445426594857286320136) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10671562903) (lf 3178845) (lf 8707854091473201627184) (lf 10671562903)) (node (lf 8707709976289488437388) (lf 9150368779262130241576) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1098999269653364884) (lf 1112510063367127048) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056437) (lf 8707529812508821061644) (lf 2056437) (lf 2056437))) (node (node (lf 51129237020685) (lf 1008898681950724136) (lf 51129237020685) (lf 51129237020685)) (node (lf 1515699) (lf 7896071249239915102252) (lf 1515699) (lf 1515699)) (node (lf 8523620443) (lf 98416626352154) (lf 8523620443) (lf 8523620443)) (node (lf 70926889492573) (lf 9445777877827245113356) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1335443) (lf 9482761497348356702400) (lf 8707709964190497603610) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 9150548914451132366872) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103915996946589) (lf 9298239979323086733370) (lf 103915996946589) (lf 103915996946589)) (node (lf 62129454243941) (lf 140754065293392) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5436219425) (lf 3391797) (lf 792723699739787300) (lf 5436219425)) (node (lf 6789194545579406164104) (lf 8855401011470265925660) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14228717700) (lf 9150621006130030886998) (lf 14228717700) (lf 14228717700)) (node (lf 62129856929895) (lf 8560027915313891016712) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 88520954929301) (lf 3424613) (lf 1044938474622943292) (lf 88520954929301)) (node (lf 3288703017) (lf 9371783751342576058408) (lf 3288703017) (lf 3288703017)) (node (lf 8120885321) (lf 846775145632071692) (lf 8120885321) (lf 8120885321)) (node (lf 8121131061) (lf 720652910891106316) (lf 8121131061) (lf 8121131061))) (node (node (lf 121506840682645) (lf 1135017065582231619) (lf 121506840682645) (lf 121506840682645)) (node (lf 3825639465) (lf 8265105209906579554348) (lf 3825639465) (lf 3825639465)) (node (lf 794705) (lf 1112516662047604768) (lf 794705) (lf 794705)) (node (lf 139104664527069) (lf 738671707447132180) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11074183301) (lf 3178765) (lf 8707908122574102265882) (lf 11074183301)) (node (lf 125906229436549) (lf 6346436651858344083484) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523341883) (lf 9150593972437638709312) (lf 8523341883) (lf 8523341883)) (node (lf 66528037642313) (lf 6051162634893771505672) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1220629) (lf 3309885) (lf 90167336026148) (lf 1220629)) (node (lf 7315267629) (lf 9372026939125384740892) (lf 7315267629) (lf 7315267629)) (node (lf 7047094345) (lf 9150666049822886068324) (lf 7047094345) (lf 7047094345)) (node (lf 62129856946225) (lf 846751504118808584) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 50031738707987) (lf 3309935) (lf 129749620490310) (lf 50031738707987)) (node (lf 8855301943827497320616) (lf 8486466136592473571368) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12691900407449651839000) (lf 1112518859728715788) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 2023543) (lf 6936768482219049484300) (lf 2023543) (lf 2023543))) (node (node (lf 2080595991) (lf 6420223625954293252120) (lf 2080595991) (lf 2080595991)) (node (lf 1531963) (lf 9372080991117006307372) (lf 1531963) (lf 1531963)) (node (lf 17181712604) (lf 98417297440804) (lf 17181712604) (lf 17181712604)) (node (lf 140754603163894) (lf 8560136008302017871892) (lf 140754603163894) (lf 140754603163894)))) (node (node (node (lf 79791760605869319544422404) (lf 3375385) (lf 8707655924293503942688) (lf 79791760605869319544422404)) (node (lf 15503515811) (lf 8855211860285916020764) (lf 15503515811) (lf 15503515811)) (node (lf 70922862567457) (lf 9371909869724328706120) (lf 70922862567457) (lf 70922862567457)) (node (lf 128108474212521) (lf 666607517010395144) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 86321931657349) (lf 3195211) (lf 8560136023695180660784) (lf 86321931657349)) (node (lf 59927477723149) (lf 9372026940224896368670) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134419) (lf 720650710592782344) (lf 14430134419) (lf 14430134419)) (node (lf 70926083956785) (lf 9445723832432693313544) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 18143888236557) (lf 3391869) (lf 1153049056546455632) (lf 18143888236557)) (node (lf 33538661720085) (lf 9298275998224501112872) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718556701) (lf 135799619043348) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445854497302812360888) (lf 990868890010042380) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 4362346521) (lf 8855211858086892765208) (lf 4362346521) (lf 4362346521)) (node (lf 68723839311931) (lf 8265006135112823734324) (lf 68723839311931) (lf 68723839311931)) (node (lf 64328745918501) (lf 96765010100272) (lf 64328745918501) (lf 64328745918501)) (node (lf 70926889590881) (lf 8707854076080038838292) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 155655) (lf 141304224686305) (lf 6936768489915630878746) (lf 155655)) (node (lf 1335331) (lf 8486403077401597247512) (lf 1335331) (lf 1335331)) (node (lf 106115557187765) (lf 9150666023434607001652) (lf 106115557187765) (lf 106115557187765)) (node (lf 57731273482311) (lf 120958292295760) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 11745353863) (lf 3408169) (lf 1153009474127659040) (lf 11745353863)) (node (lf 128104984289447) (lf 8855301932278463594524) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197630113) (lf 9150593983432754987092) (lf 141300197630113) (lf 141300197630113)) (node (lf 13429788191944845590572) (lf 720650711867850760) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14429642899) (lf 3293533) (lf 1044931877956026416) (lf 14429642899)) (node (lf 7449600047) (lf 7084360464600666636328) (lf 7449600047) (lf 7449600047)) (node (lf 712727) (lf 98415418392584) (lf 712727) (lf 712727)) (node (lf 2056439) (lf 6493947545257412608012) (lf 2056439) (lf 2056439))) (node (node (lf 88521223397525) (lf 1035922479140855852) (lf 88521223397525) (lf 88521223397525)) (node (lf 2023609) (lf 9150449846254446313516) (lf 2023609) (lf 2023609)) (node (lf 8523571287) (lf 806241101060374560) (lf 8523571287) (lf 8523571287)) (node (lf 68726792364093) (lf 6493947549655459119124) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1409359877) (lf 3260675) (lf 990876586591436826) (lf 1409359877)) (node (lf 95119098552483) (lf 8486511163792654336024) (lf 95119098552483) (lf 95119098552483)) (node (lf 7084401006900703232156) (lf 7896161332227578953792) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 66528037642343) (lf 135804450881628) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1204243) (lf 3408183) (lf 792723701753053220) (lf 1204243)) (node (lf 8560118009301034123400) (lf 8486511165991677591580) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 56630687899719) (lf 9372026971011221946454) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826572574767) (lf 6936768480020026228744) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 101715631349909) (lf 3309929) (lf 8560280145480326545468) (lf 101715631349909)) (node (lf 7583834161) (lf 8265006128515753967656) (lf 7583834161) (lf 7583834161)) (node (lf 8120967253) (lf 76973800472588) (lf 8120967253) (lf 8120967253)) (node (lf 7852564533) (lf 8707583855704349605900) (lf 7852564533) (lf 7852564533))) (node (node (lf 103914386137229) (lf 1135030259721961539) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362543129) (lf 9371909854331165917228) (lf 4362543129) (lf 4362543129)) (node (lf 6510223393) (lf 806241101328810020) (lf 6510223393) (lf 6510223393)) (node (lf 9445872513900345131228) (lf 738671710131486740) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4764803079) (lf 3293453) (lf 6936714450018637217824) (lf 4764803079)) (node (lf 8412526037914533249156) (lf 7379454319987958022172) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575583) (lf 8855473088855513284672) (lf 12953575583) (lf 12953575583)) (node (lf 108807751488355205487820872) (lf 630578719991365640) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 46732801155093) (lf 3408193) (lf 90167336108068) (lf 46732801155093)) (node (lf 4094009357) (lf 9297915704756752678942) (lf 4094009357) (lf 4094009357)) (node (lf 15638012041) (lf 9298276037806919712880) (lf 15638012041) (lf 15638012041)) (node (lf 70926084202577) (lf 1044909887320539144) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10404369013426366930962) (lf 3359091) (lf 1062970465587003462) (lf 10404369013426366930962)) (node (lf 1466419) (lf 8855446054063609479208) (lf 1466419) (lf 1466419)) (node (lf 6241869851) (lf 135799082172428) (lf 6241869851) (lf 6241869851)) (node (lf 974935) (lf 8560081960708442816524) (lf 974935) (lf 974935))) (node (node (lf 10805829783) (lf 7379454317788934766616) (lf 10805829783) (lf 10805829783)) (node (lf 105016045559963) (lf 8486403089496225153070) (lf 105016045559963) (lf 105016045559963)) (node (lf 140752589652128) (lf 96761721282608) (lf 140752589652128) (lf 140752589652128)) (node (lf 140204511772862) (lf 81369229738004) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 110512261243017) (lf 3195163) (lf 846764696245076000) (lf 110512261243017)) (node (lf 1384489) (lf 7379508363183486566428) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268288241696) (lf 9371954905720602493000) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9150666052579048063144) (lf 666607519023661064) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 117110136316053) (lf 3342667) (lf 96762392526896) (lf 117110136316053)) (node (lf 103915728511117) (lf 7084324435803647606824) (lf 103915728511117) (lf 103915728511117)) (node (lf 5704933397) (lf 806234502379896840) (lf 5704933397) (lf 5704933397)) (node (lf 141303419347121) (lf 1062924286232985608) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 33537051025429) (lf 3383707) (lf 8707908158857985982556) (lf 33537051025429)) (node (lf 103915996881045) (lf 8855220876281263800364) (lf 103915996881045) (lf 103915996881045)) (node (lf 12839492372788973043740) (lf 806241100657721370) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8523849851) (lf 1152998479011299340) (lf 8523849851) (lf 8523849851))) (node (node (lf 88521357631641) (lf 7379508360984463310872) (lf 88521357631641) (lf 88521357631641)) (node (lf 33539064438813) (lf 8855337974269622157364) (lf 33539064438813) (lf 33539064438813)) (node (lf 130307766132963) (lf 135802303152188) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926889394241) (lf 1062930883302752276) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 548883) (lf 141303956250817) (lf 8560081968405024210970) (lf 548883)) (node (lf 11208532131) (lf 8265096191712208519192) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665309) (lf 8265006138411358617658) (lf 103916399665309) (lf 103916399665309)) (node (lf 61029808365639) (lf 135805256138832) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 3288440841) (lf 3195179) (lf 9445723845626832846880) (lf 3288440841)) (node (lf 128104984289445) (lf 8855337961075482624028) (lf 128104984289445) (lf 128104984289445)) (node (lf 9445602264933327044768) (lf 8412724221582542372950) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139104396091565) (lf 8707583853505326350344) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7895918115861830975622) (lf 3244383) (lf 1153018270220927024) (lf 7895918115861830975622)) (node (lf 104465417232550) (lf 9150395800859894513704) (lf 104465417232550) (lf 104465417232550)) (node (lf 135254360342678) (lf 806229005090111500) (lf 135254360342678) (lf 135254360342678)) (node (lf 2056419) (lf 8117261023746805940236) (lf 2056419) (lf 2056419))) (node (node (lf 86322065875085) (lf 837768491234181172) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564839) (lf 8265042159511796252716) (lf 1564839) (lf 1564839)) (node (lf 1576312652178309150) (lf 98417028677664) (lf 1576312652178309150) (lf 1576312652178309150)) (node (lf 141304224768221) (lf 693635713857699860) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 990876586591518746) (lf 2483200005)) (node (lf 125906229436579) (lf 8855473066865280729112) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298010295745849426076) (lf 8265105220901695832128) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 66527500754985) (lf 135805256188008) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 82814444134824463330082835) (lf 3391803) (lf 8117414159328276348964) (lf 82814444134824463330082835)) (node (lf 1342130966160048162) (lf 8486529180390187106332) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 12027736550504384708614) (lf 9150666047623862812768) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13503584177088541573222) (lf 8560081958509419560968) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 720660063086346376) (lf 3260781) (lf 8707908141265799938108) (lf 720660063086346376)) (node (lf 132503030849709) (lf 9371810772940340330536) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120868889) (lf 76973800554508) (lf 8120868889) (lf 8120868889)) (node (lf 16712114389) (lf 6936714439023520940044) (lf 16712114389) (lf 16712114389))) (node (node (lf 6936696433977169445004) (lf 6641530511643681980440) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12416622745) (lf 9371954890327439704108) (lf 12416622745) (lf 12416622745)) (node (lf 6510321697) (lf 90165322604580) (lf 6510321697) (lf 6510321697)) (node (lf 9335178535360133824700) (lf 8117360107336654782484) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10134560903) (lf 3490065) (lf 8560027928508030550048) (lf 10134560903)) (node (lf 3154452519) (lf 8855193845887406506012) (lf 3154452519) (lf 3154452519)) (node (lf 17114325179) (lf 9298276011418640646208) (lf 17114325179) (lf 17114325179)) (node (lf 128108608659657) (lf 630578722004631560) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 83418980840616371656237074) (lf 3547567) (lf 990882085357715492) (lf 83418980840616371656237074)) (node (lf 26941055082509) (lf 9298023791147809767454) (lf 26941055082509) (lf 26941055082509)) (node (lf 876635) (lf 98418102820912) (lf 876635) (lf 876635)) (node (lf 62129722695761) (lf 990866690986868744) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 102814874558611) (lf 3252619) (lf 129749754937414) (lf 102814874558611)) (node (lf 417811) (lf 8486529186987256873000) (lf 417811) (lf 417811)) (node (lf 6107586587) (lf 806241100255068180) (lf 6107586587) (lf 6107586587)) (node (lf 2023639) (lf 846753700457709580) (lf 2023639) (lf 2023639))) (node (node (lf 855771900802187414) (lf 9150341748868272947224) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1126004373065261234) (lf 9371954891426951331886) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15504023779) (lf 98418102501424) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841345) (lf 81371243003924) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 7379454317793297612932) (lf 3326235) (lf 846764698258341920) (lf 7379454317793297612932)) (node (lf 31338833158153) (lf 9150395794262824747036) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115691421857) (lf 8855473093253559795784) (lf 106115691421857) (lf 106115691421857)) (node (lf 893035) (lf 6493947543058389352456) (lf 893035) (lf 893035))) (node (node (lf 7822230220957885309074) (lf 3260753) (lf 96764405792816) (lf 7822230220957885309074)) (node (lf 130304812884133) (lf 8855211866882985787432) (lf 130304812884133) (lf 130304812884133)) (node (lf 12544308438262509879316) (lf 1112492471180820488) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132506990739632) (lf 5903624713299868942348) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 51131384569883) (lf 756690503801831452) (lf 51131384569883) (lf 51131384569883)) (node (lf 9002857885867424759956) (lf 8264952087519248678956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139103322218653) (lf 135800021368858) (lf 139103322218653) (lf 139103322218653)) (node (lf 8523833403) (lf 76973196574732) (lf 8523833403) (lf 8523833403))) (node (node (lf 123705863954585) (lf 8486313005409049673752) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738221977629) (lf 8486466143189543338036) (lf 35738221977629) (lf 35738221977629)) (node (lf 15369789605) (lf 103366106398780) (lf 15369789605) (lf 15369789605)) (node (lf 70926084087873) (lf 6936696432321592819738) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 1204357) (lf 9482770506747171700928) (lf 846761397039104026) (lf 1204357)) (node (lf 29139809902627) (lf 8265105198911463276568) (lf 29139809902627) (lf 29139809902627)) (node (lf 139101174472885) (lf 8486466146488078221370) (lf 139101174472885) (lf 139101174472885)) (node (lf 1108013067185963174) (lf 12013387856) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 5436219405) (lf 3326251) (lf 1062937480372518944) (lf 5436219405)) (node (lf 101716705222793) (lf 8855392004271011168284) (lf 101716705222793) (lf 101716705222793)) (node (lf 811075) (lf 9371954913417183887446) (lf 811075) (lf 811075)) (node (lf 131957302001836) (lf 6936714436824497684488) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 1677893641) (lf 3514795) (lf 1062952873400778812) (lf 1677893641)) (node (lf 3288719401) (lf 7896044225443127574568) (lf 3288719401) (lf 3288719401)) (node (lf 5839167513) (lf 792710503654096908) (lf 5839167513) (lf 5839167513)) (node (lf 1859763) (lf 9445426597056309575692) (lf 1859763) (lf 1859763))) (node (node (lf 121506572230797) (lf 1008911876090257472) (lf 121506572230797) (lf 121506572230797)) (node (lf 2023591) (lf 7896161321232462676012) (lf 2023591) (lf 2023591)) (node (lf 794717) (lf 87968916832288) (lf 794717) (lf 794717)) (node (lf 141304224719069) (lf 720657309608706068) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1122437) (lf 3211529) (lf 1153006175592775706) (lf 1122437)) (node (lf 125906229469349) (lf 9372026936926361485336) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592287) (lf 9298122889031309770816) (lf 4362592287) (lf 4362592287)) (node (lf 62129454227497) (lf 140754065293422) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10403111059) (lf 3178813) (lf 90165322760228) (lf 10403111059)) (node (lf 1417261) (lf 8855473069064303984668) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 9372063005305799114848) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974385) (lf 846751501434454024) (lf 1974385) (lf 1974385))) (node (node (lf 828750302635262088) (lf 3211631) (lf 9445795918614033694780) (lf 828750302635262088)) (node (lf 106114751766697) (lf 9150485872852442087464) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120770585) (lf 1044933529236733964) (lf 8120770585) (lf 8120770585)) (node (lf 16980549813) (lf 8560027917512914272268) (lf 16980549813) (lf 16980549813))) (node (node (lf 1302559) (lf 7895909108658213191704) (lf 1302559) (lf 1302559)) (node (lf 16711688377) (lf 9298239971626505338924) (lf 16711688377) (lf 16711688377)) (node (lf 6510223393) (lf 990890335318802468) (lf 6510223393) (lf 6510223393)) (node (lf 8658083903) (lf 9445525680646158417940) (lf 8658083903) (lf 8658083903)))) (node (node (node (lf 1122313) (lf 3227925) (lf 792721500045443104) (lf 1122313)) (node (lf 11745435815) (lf 6862963500321660567580) (lf 11745435815) (lf 11745435815)) (node (lf 1581121) (lf 8265105225299742343240) (lf 1581121) (lf 1581121)) (node (lf 132506789388489) (lf 6051198663690790535176) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 86321931657363) (lf 3260743) (lf 1062939679395774500) (lf 86321931657363)) (node (lf 59926672416781) (lf 8855401012569777553438) (lf 59926672416781) (lf 59926672416781)) (node (lf 7584096337) (lf 630578722608611336) (lf 7584096337) (lf 7584096337)) (node (lf 62129722499121) (lf 1152996279988125704) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 102265051635858) (lf 3449251) (lf 120953661784144) (lf 102265051635858)) (node (lf 1466515) (lf 9150620980841263448104) (lf 1466515) (lf 1466515)) (node (lf 53332555816989) (lf 98416223453204) (lf 53332555816989) (lf 53332555816989)) (node (lf 8121032761) (lf 8707709956493916209164) (lf 8121032761) (lf 8121032761))) (node (node (lf 35736342749209) (lf 7822194189957278826520) (lf 35736342749209) (lf 35736342749209)) (node (lf 1548349) (lf 8855274923874838855732) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 1044933531652653104) (lf 1876069) (lf 1876069)) (node (lf 70927023743073) (lf 1062930883168305172) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1946263557) (lf 3326241) (lf 1044923081460072480) (lf 1946263557)) (node (lf 89464347826477860678582308) (lf 8412553052910864777244) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115557171377) (lf 9372026963314640552008) (lf 106115557171377) (lf 106115557171377)) (node (lf 1941613) (lf 8117261021547782684680) (lf 1941613) (lf 1941613))) (node (node (lf 2080579607) (lf 3178841) (lf 1062946276331094064) (lf 2080579607)) (node (lf 1062952877965025444) (lf 6641611585233067819048) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16443482325) (lf 135798813409288) (lf 16443482325) (lf 16443482325)) (node (lf 958563) (lf 666609715362562060) (lf 958563) (lf 958563))) (node (node (lf 33537319477261) (lf 1080949679992627228) (lf 33537319477261) (lf 33537319477261)) (node (lf 466983) (lf 9297969755648862617644) (lf 466983) (lf 466983)) (node (lf 1135030266232471708) (lf 135800021450778) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17114816699) (lf 990868891218182156) (lf 17114816699) (lf 17114816699))) (node (node (lf 123708011454621) (lf 7896071238244798824472) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311901) (lf 8412724202890844700724) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443580645) (lf 7986610246) (lf 16443580645) (lf 16443580645)) (node (lf 141304358969569) (lf 8707583863400931000346) (lf 141304358969569) (lf 141304358969569)))))) (node (node (node (node (node (lf 155653) (lf 141304224751857) (lf 738675006653104154) (lf 155653)) (node (lf 1008911880453079196) (lf 7896107267041817853976) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 95507501207548606221221916) (lf 9371954894725486215220) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16443547813) (lf 129754385449030) (lf 16443547813) (lf 16443547813))) (node (node (lf 11543879812) (lf 3309861) (lf 1044923081460154400) (lf 11543879812)) (node (lf 92919941079177) (lf 7896071240443822080028) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115288670369) (lf 8855401042256591503444) (lf 106115288670369) (lf 106115288670369)) (node (lf 13429788193594314408036) (lf 6051252706886319079432) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10268893319) (lf 3195229) (lf 990888682427482160) (lf 10268893319)) (node (lf 1433647) (lf 9297942731852075089960) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 1044933528968298504) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 666609718046916620) (lf 2007267) (lf 2007267))) (node (node (lf 51131384569877) (lf 1116985074618228776) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564857) (lf 8265006130714777223212) (lf 1564857) (lf 1564857)) (node (lf 8523620439) (lf 135800021696538) (lf 8523620439) (lf 8523620439)) (node (lf 70926889492541) (lf 1062926485256241164) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 89070240841860) (lf 3162371) (lf 846761399723458586) (lf 89070240841860)) (node (lf 88255274378863047984037892) (lf 9298122867041077215256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100905971885) (lf 9372026955618059157562) (lf 139100905971885) (lf 139100905971885)) (node (lf 66527500755045) (lf 1112516666074136668) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1225005489071423496) (lf 3424565) (lf 8117360116132747804708) (lf 1225005489071423496)) (node (lf 8560118009301034123428) (lf 9150548916650155622428) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15302459524) (lf 9371981935014948159574) (lf 15302459524) (lf 15302459524)) (node (lf 69826572574827) (lf 8707601867903835865096) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 84122774184073) (lf 3408231) (lf 1062952873400860732) (lf 84122774184073)) (node (lf 4362477613) (lf 7379562412976084877352) (lf 4362477613) (lf 4362477613)) (node (lf 5839069209) (lf 1112492471449255948) (lf 5839069209) (lf 5839069209)) (node (lf 8389566565) (lf 720652911562194956) (lf 8389566565) (lf 8389566565))) (node (node (lf 103914654638221) (lf 1080981565829988419) (lf 103914654638221) (lf 103914654638221)) (node (lf 3825639449) (lf 8486466138791496826924) (lf 3825639449) (lf 3825639449)) (node (lf 1056865) (lf 1062947929088426016) (lf 1056865) (lf 1056865)) (node (lf 139104664527037) (lf 738671708118220820) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1220741) (lf 3195149) (lf 1044919783328120858) (lf 1220741)) (node (lf 6641602578041397330052) (lf 6641584557038233780252) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341871) (lf 9298167925027583557696) (lf 8523341871) (lf 8523341871)) (node (lf 66528037642281) (lf 6493884492663606050824) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 29138736029715) (lf 3326269) (lf 990882084149657636) (lf 29138736029715)) (node (lf 4094009381) (lf 9298275991627431346204) (lf 4094009381) (lf 4094009381)) (node (lf 5436416009) (lf 9150666050922397696102) (lf 5436416009) (lf 5436416009)) (node (lf 70926084202601) (lf 9445579717244617195528) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10404224882845128286226) (lf 3342703) (lf 7382630470) (lf 10404224882845128286226)) (node (lf 1080969475564880044) (lf 8855401018067335692328) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 761947) (lf 76973196337164) (lf 761947) (lf 761947)) (node (lf 991351) (lf 792710504929165324) (lf 991351) (lf 991351))) (node (node (lf 88521357615255) (lf 6641584554839210524696) (lf 88521357615255) (lf 88521357615255)) (node (lf 4094124059) (lf 8265006131814288850990) (lf 4094124059) (lf 4094124059)) (node (lf 15101296800) (lf 135800692785188) (lf 15101296800) (lf 15101296800)) (node (lf 1153061709118619838) (lf 8707709960891962720276) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 92919001325703) (lf 3408153) (lf 792721502729797664) (lf 92919001325703)) (node (lf 15503581351) (lf 9297933718055750565916) (lf 15503581351) (lf 15503581351)) (node (lf 35737953509409) (lf 8486511190180933402696) (lf 35737953509409) (lf 35737953509409)) (node (lf 136905372803273) (lf 8117233999950018412552) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 99516339658901) (lf 3244363) (lf 8707709976285125509168) (lf 99516339658901)) (node (lf 103915728511141) (lf 6420241649148895789096) (lf 103915728511141) (lf 103915728511141)) (node (lf 117661972979858) (lf 806232303356608520) (lf 117661972979858) (lf 117661972979858)) (node (lf 111225898279994892218925104) (lf 8707908112678497615880) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 33537319477275) (lf 3416479) (lf 129749754937424) (lf 33537319477275)) (node (lf 93091568025198314593337380) (lf 9372062974519473537064) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12839492374438441861204) (lf 1153019920830693396) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153058410315284664) (lf 1044912086343794700) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6509830169) (lf 9150359763266782461976) (lf 6509830169) (lf 6509830169)) (node (lf 33539064504365) (lf 8486367063997741006900) (lf 33539064504365) (lf 33539064504365)) (node (lf 13134604257418583777378) (lf 103366106071100) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 70926889590849) (lf 990873289264693268) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 286727) (lf 141304224686273) (lf 792718201510559770) (lf 286727)) (node (lf 303139) (lf 8855337958876459368472) (lf 303139) (lf 303139)) (node (lf 106115557187757) (lf 9298239976024551850036) (lf 106115557187757) (lf 106115557187757)) (node (lf 61029942616135) (lf 135804450734160) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433759) (lf 3424553) (lf 8560280130087163756576) (lf 1433759)) (node (lf 128104447402121) (lf 9298023790048298139676) (lf 128104447402121) (lf 128104447402121)) (node (lf 7121298999747529801888) (lf 9150621005030519259220) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 13429788193594314358828) (lf 720650712538939400) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10671546503) (lf 3342685) (lf 9445777897618454413360) (lf 10671546503)) (node (lf 11142328850567662002214) (lf 7896017203845363302440) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5839052823) (lf 135798813736968) (lf 5839052823) (lf 5839052823)) (node (lf 2023651) (lf 6936669403027247153164) (lf 2023651) (lf 2023651))) (node (node (lf 88521223397517) (lf 1080958476085649452) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564851) (lf 9298023798844391161900) (lf 1564851) (lf 1564851)) (node (lf 6107619359) (lf 846764694902824992) (lf 6107619359) (lf 6107619359)) (node (lf 114852675792889672658419804) (lf 693635711173345300) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2483101701) (lf 3293443) (lf 1044919782925189146) (lf 2483101701)) (node (lf 125905424130211) (lf 8855446045267516456984) (lf 125905424130211) (lf 125905424130211)) (node (lf 9298023808194401697964) (lf 8265096213702441074752) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 62129454243913) (lf 1062977067421630568) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1543675923) (lf 3424567) (lf 9445525689442251440164) (lf 1543675923)) (node (lf 8560118009301034107016) (lf 8855446047466539712540) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12027736550504451858498) (lf 8855464099248444571744) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 69826438324327) (lf 792708305905909768) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 101715094446217) (lf 3178861) (lf 8707854098070271393852) (lf 101715094446217)) (node (lf 91882494649641645491191848) (lf 8855301938875533361192) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 6510256153) (lf 135799081844748) (lf 6510256153) (lf 6510256153)) (node (lf 7852433461) (lf 720652913575460876) (lf 7852433461) (lf 7852433461))) (node (node (lf 121506572181645) (lf 1144037459110920259) (lf 121506572181645) (lf 121506572181645)) (node (lf 8120639529) (lf 8412724198492798189612) (lf 8120639529) (lf 8120639529)) (node (lf 8657838113) (lf 846775147242684452) (lf 8657838113) (lf 8657838113)) (node (lf 9445872513900345131196) (lf 6936768486617095995412) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4764917767) (lf 3326221) (lf 738678304516898848) (lf 4764917767)) (node (lf 8412526040113556504708) (lf 8264898035527627112476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 9150666030031676768320) (lf 17114341567) (lf 17114341567)) (node (lf 108807456308923179341512744) (lf 8117197971152999383048) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 46732801187861) (lf 3440961) (lf 1153011673150914596) (lf 46732801187861)) (node (lf 7315365933) (lf 8486276979910565527582) (lf 7315365933) (lf 7315365933)) (node (lf 15570903176) (lf 9372063014101892137072) (lf 15570903176) (lf 15570903176)) (node (lf 70926084202545) (lf 1062924286098456584) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10404369013426501148690) (lf 3391859) (lf 120953661784134) (lf 10404369013426501148690)) (node (lf 434227) (lf 9150593959243499175976) (lf 434227) (lf 434227)) (node (lf 745555) (lf 1153019920293822476) (lf 745555) (lf 745555)) (node (lf 2040055) (lf 8707655913298387664908) (lf 2040055) (lf 2040055))) (node (node (lf 12819112095) (lf 7822176175558769311768) (lf 12819112095) (lf 12819112095)) (node (lf 138001528627387) (lf 8265105211006091182126) (lf 138001528627387) (lf 138001528627387)) (node (lf 1859683) (lf 98418102419504) (lf 1859683) (lf 1859683)) (node (lf 2105473) (lf 990873288056553492) (lf 2105473) (lf 2105473)))) (node (node (node (lf 756688309476966532) (lf 3244315) (lf 8117414157129253093408) (lf 756688309476966532)) (node (lf 22542605918217) (lf 7896017197248293535772) (lf 22542605918217) (lf 22542605918217)) (node (lf 96718788228421268288176160) (lf 8486529204579442917448) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 9150634525732254580904) (lf 9445399573259522048008) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 117110136348821) (lf 3178833) (lf 990888681219342384) (lf 117110136348821)) (node (lf 130304812916909) (lf 7379472340983537303592) (lf 130304812916909) (lf 130304812916909)) (node (lf 7852499029) (lf 806241099449761800) (lf 7852499029) (lf 7852499029)) (node (lf 141303419314353) (lf 9445795890026731372552) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 51129237069845) (lf 3277185) (lf 1044956067211837532) (lf 51129237069845)) (node (lf 134702859460773) (lf 6862999537914772619308) (lf 134702859460773) (lf 134702859460773)) (node (lf 12839492374438441811996) (lf 846761396367941658) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389615707) (lf 990868890010124300) (lf 8389615707) (lf 8389615707))) (node (node (lf 106113677910173) (lf 7896017195049270280216) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570860077) (lf 8855392017465150701620) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638241507) (lf 990895284127760444) (lf 15638241507) (lf 15638241507)) (node (lf 70926621089889) (lf 1153002877058138132) (lf 70926621089889) (lf 70926621089889))))) (node (node (node (node (lf 548899) (lf 141303956119745) (lf 8707655920994969059354) (lf 548899)) (node (lf 15235063971) (lf 8486457120597125791768) (lf 15235063971) (lf 15235063971)) (node (lf 139100906021045) (lf 8855301948771138011194) (lf 139100906021045) (lf 139100906021045)) (node (lf 61029808136231) (lf 129754385449040) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5435924489) (lf 3244331) (lf 8707908125872637149216) (lf 5435924489)) (node (lf 101716168319113) (lf 9150485866255372320796) (lf 101716168319113) (lf 101716168319113)) (node (lf 9445602263833815416992) (lf 8486511197877514797142) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 139104127590573) (lf 720650714552205320) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1253401) (lf 3277151) (lf 103359462293564) (lf 1253401)) (node (lf 1450033) (lf 9297969753449839362088) (lf 1450033) (lf 1450033)) (node (lf 16510541974) (lf 1112473779751305228) (lf 16510541974) (lf 16510541974)) (node (lf 2056403) (lf 8559982881516640485388) (lf 2056403) (lf 2056403))) (node (node (lf 103914386186389) (lf 1008905279020490804) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564823) (lf 8486403088396713525292) (lf 1564823) (lf 1564823)) (node (lf 1576329145255411742) (lf 135800424022048) (lf 1576329145255411742) (lf 1576329145255411742)) (node (lf 139105067180253) (lf 6493974571253223391252) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 1044919782925271066) (lf 9463472261)) (node (lf 99517413531813) (lf 9150620972045170425880) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808193998979228) (lf 8486466149786613104704) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 57731273269289) (lf 1153057309863182440) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10134659219) (lf 3440955) (lf 8560136017098110894116) (lf 10134659219)) (node (lf 1342130966965370924) (lf 8855464061865049227292) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1646665) (lf 9298240000213807661152) (lf 1646665) (lf 1646665)) (node (lf 13503521126143666995246) (lf 8707655911099364409352) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 828750302635278484) (lf 3309933) (lf 1044938475025793084) (lf 828750302635278484)) (node (lf 106114751783081) (lf 8412616109902717845544) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120967241) (lf 135799081926668) (lf 8120967241) (lf 8120967241)) (node (lf 16712114357) (lf 738667309400621068) (lf 16712114357) (lf 16712114357))) (node (node (lf 8117414157133615939732) (lf 7084252369413516525592) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16711622837) (lf 8855473077860397006892) (lf 16711622837) (lf 16711622837)) (node (lf 70925010313297) (lf 98417297195044) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872510601273245884) (lf 8560081965106489327636) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 11208302727) (lf 3522835) (lf 8707601881097975398432) (lf 11208302727)) (node (lf 6912548903) (lf 9150341751067296202780) (lf 6912548903) (lf 6912548903)) (node (lf 12819226783) (lf 9372062987713613070400) (lf 12819226783) (lf 12819226783)) (node (lf 128108608659625) (lf 9445363544462503018504) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 83418980840614172431630340) (lf 3162439) (lf 8707908128071660404772) (lf 83418980840614172431630340)) (node (lf 59926672416805) (lf 8855337962174994251806) (lf 59926672416805) (lf 59926672416805)) (node (lf 181426532859970) (lf 16576790579) (lf 181426532859970) (lf 181426532859970)) (node (lf 62129722695729) (lf 1044909887320621064) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 837756402579759250) (lf 3375481) (lf 1153051255569743942) (lf 837756402579759250)) (node (lf 1482931) (lf 8855464068462118993960) (lf 1482931) (lf 1482931)) (node (lf 8255135771) (lf 846775146168942612) (lf 8255135771) (lf 8255135771)) (node (lf 2039929) (lf 846753701128798220) (lf 2039929) (lf 2039929))) (node (node (lf 1318945) (lf 9371702677753190219800) (lf 1318945) (lf 1318945)) (node (lf 9224227824150620029082) (lf 8855473078959908634670) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15369789603) (lf 96765009854512) (lf 15369789603) (lf 15369789603)) (node (lf 70927023808625) (lf 1153002877057810452) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 900812294652502150) (lf 3391773) (lf 9445579730438756728864) (lf 900812294652502150)) (node (lf 57728185999397) (lf 9297969746852769595420) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115691323553) (lf 9150620998433449492552) (lf 106115691323553) (lf 106115691323553)) (node (lf 7449960547) (lf 6936669400828223897608) (lf 7449960547) (lf 7449960547))) (node (node (lf 7822230218758660702340) (lf 3293521) (lf 1153018270220599344) (lf 7822230218758660702340)) (node (lf 130303739076749) (lf 9150359772062875484200) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832804051) (lf 74771488727048) (lf 14832804051) (lf 14832804051)) (node (lf 140753663525040) (lf 6051198665889813790732) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 18143888187405) (lf 774704902311346204) (lf 18143888187405) (lf 18143888187405)) (node (lf 9002839869819446395028) (lf 8486313016404165951532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103053717661) (lf 84667764465690) (lf 139103053717661) (lf 139103053717661)) (node (lf 8255135803) (lf 1152998479011381260) (lf 8255135803) (lf 8255135803))) (node (node (lf 123708011454623) (lf 8855247886883911794712) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723839311925) (lf 8855401024664405458996) (lf 68723839311925) (lf 68723839311925)) (node (lf 134706081112293) (lf 135802303397948) (lf 134706081112293) (lf 134706081112293)) (node (lf 116061638510497148659695712) (lf 720660607472500762) (lf 116061638510497148659695712) (lf 116061638510497148659695712))))) (node (node (node (node (lf 1335429) (lf 9482770506747171569856) (lf 846761397710192666) (lf 1335429)) (node (lf 55528894275619) (lf 8412679151501408124952) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557073053) (lf 8855401027962940342330) (lf 106115557073053) (lf 106115557073053)) (node (lf 135255501365414) (lf 7986856016) (lf 135255501365414) (lf 135255501365414))) (node (node (lf 3288604681) (lf 3359023) (lf 1153009474127904800) (lf 3288604681)) (node (lf 128105521225897) (lf 8265105201110486532124) (lf 128105521225897) (lf 128105521225897)) (node (lf 15369674953) (lf 8486529212276024311894) (lf 15369674953) (lf 15369674953)) (node (lf 138554573168812) (lf 738665110377365512) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 3825410069) (lf 3195235) (lf 103361475559484) (lf 3825410069)) (node (lf 62125695688745) (lf 8264979106917989695528) (lf 62125695688745) (lf 62125695688745)) (node (lf 6510272585) (lf 806241099718197260) (lf 6510272585) (lf 6510272585)) (node (lf 1728691) (lf 6051252709085342334988) (lf 1728691) (lf 1728691))) (node (node (lf 121508719730843) (lf 1080969471201927232) (lf 121508719730843) (lf 121508719730843)) (node (lf 2023575) (lf 8486457131592242069548) (lf 2023575) (lf 2023575)) (node (lf 6510321745) (lf 135800424103968) (lf 6510321745) (lf 6510321745)) (node (lf 141304224653533) (lf 8560009907512451268628) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 10000375941) (lf 3227913) (lf 8560280126788628873242) (lf 10000375941)) (node (lf 125905424130181) (lf 7895918118056491204636) (lf 125905424130181) (lf 125905424130181)) (node (lf 8523358271) (lf 9371909865326282195008) (lf 8523358271) (lf 8523358271)) (node (lf 66527500738633) (lf 5460866824533992112136) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161207443) (lf 3195197) (lf 990882084149575716) (lf 14161207443)) (node (lf 3288703013) (lf 9150620974244193681436) (lf 3288703013) (lf 3288703013)) (node (lf 7047028807) (lf 9372081019704308629600) (lf 7047028807) (lf 7047028807)) (node (lf 62129856946281) (lf 846751502105542664) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269787) (lf 3244399) (lf 1153024867290693692) (lf 1269787)) (node (lf 132503030833321) (lf 8855392010868080934952) (lf 132503030833321) (lf 132503030833321)) (node (lf 12691900407449786155080) (lf 1044912087350706188) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 16443547861) (lf 8707601870102859120652) (lf 16443547861) (lf 16443547861))) (node (node (lf 18144022454295) (lf 8264843990133075312664) (lf 18144022454295) (lf 18144022454295)) (node (lf 12416524441) (lf 9372026947921477763116) (lf 12416524441) (lf 12416524441)) (node (lf 8657838113) (lf 1044933530847346724) (lf 8657838113) (lf 8657838113)) (node (lf 8523833455) (lf 846758098504220692) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 22541666164743) (lf 3277077) (lf 792721500716531744) (lf 22541666164743)) (node (lf 11342766215) (lf 7084324429206577840156) (lf 11342766215) (lf 11342766215)) (node (lf 70922862583841) (lf 8486466154184659615816) (lf 70922862583841) (lf 70922862583841)) (node (lf 132506789388457) (lf 6493920521460625080328) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 99516071190675) (lf 3293511) (lf 846773491667009584) (lf 99516071190675)) (node (lf 33538124849165) (lf 8855446048566051340318) (lf 33538124849165) (lf 33538124849165)) (node (lf 1513271053890756680) (lf 1112466082901360648) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 70926084153425) (lf 8560280116893024223240) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 102265185853586) (lf 3187075) (lf 1153042459476590672) (lf 102265185853586)) (node (lf 1482805) (lf 9150666016837537234984) (lf 1482805) (lf 1482805)) (node (lf 68725718605853) (lf 135799618797588) (lf 68725718605853) (lf 68725718605853)) (node (lf 113643749955258445950943288) (lf 846753703142064140) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 4362346527) (lf 7895981166252251250712) (lf 4362346527) (lf 4362346527)) (node (lf 35738222026805) (lf 9297996781644673400884) (lf 35738222026805) (lf 35738222026805)) (node (lf 59930162520101) (lf 1062947930162167856) (lf 59930162520101) (lf 59930162520101)) (node (lf 70927023743041) (lf 81371243085844) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 3020136461) (lf 3178789) (lf 1062937480237989920) (lf 3020136461)) (node (lf 89464347790445215167578120) (lf 8855274910680699322396) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 106115557171361) (lf 9298276015816687157320) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129722712165) (lf 8559982879317617229832) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 5838675991) (lf 3211609) (lf 96764405874736) (lf 5838675991)) (node (lf 1062946280693858444) (lf 7084333443002902364200) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14832803989) (lf 98415418146824) (lf 14832803989) (lf 14832803989)) (node (lf 1007715) (lf 666609716033650700) (lf 1007715) (lf 1007715))) (node (node (lf 51129505521677) (lf 810740296400142376) (lf 51129505521677) (lf 51129505521677)) (node (lf 466967) (lf 7084387488397454164012) (lf 466967) (lf 466967)) (node (lf 138553499295900) (lf 990890334647713818) (lf 138553499295900) (lf 138553499295900)) (node (lf 139654890217658) (lf 9445723834631716569100) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 123708011454617) (lf 8265006119719660945432) (lf 123708011454617) (lf 123708011454617)) (node (lf 33538661785629) (lf 8486511179185817124916) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638241445) (lf 16576544838) (lf 15638241445) (lf 15638241445)) (node (lf 141304358969537) (lf 720660610156855322) (lf 141304358969537) (lf 141304358969537)))))) (node (node (node (node (node (lf 286725) (lf 141304224751841) (lf 8560027925209495666714) (lf 286725)) (node (lf 1008911880453079192) (lf 8265042148516679974936) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 95509714830349899919622172) (lf 8855473082258443518004) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9003074085041039229092) (lf 135805524607046) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11544002701) (lf 3326245) (lf 1062937480238071840) (lf 11544002701)) (node (lf 128104447402149) (lf 8265006121918684200988) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197695665) (lf 9150548947436481200212) (lf 141300197695665) (lf 141300197695665)) (node (lf 13429734148749317144620) (lf 6493974564656153624584) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14429659287) (lf 3244381) (lf 9445723854422925869104) (lf 14429659287)) (node (lf 7449485359) (lf 9371729708147047514152) (lf 7449485359) (lf 7449485359)) (node (lf 5839151175) (lf 1112516660436992008) (lf 5839151175) (lf 5839151175)) (node (lf 2007251) (lf 9445399575458545303564) (lf 2007251) (lf 2007251))) (node (node (lf 51131384569869) (lf 1134999473396146216) (lf 51131384569869) (lf 51131384569869)) (node (lf 1515687) (lf 8486367059599694495788) (lf 1515687) (lf 1515687)) (node (lf 6510272543) (lf 1153019921233346586) (lf 6510272543) (lf 6510272543)) (node (lf 70926889361469) (lf 9445795892225754628108) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1089541) (lf 3195139) (lf 9445579727140221845530) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 9371909843336049639448) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139100905971869) (lf 8265042170506912530496) (lf 139100905971869) (lf 139100905971869)) (node (lf 57731273498697) (lf 1062970470351863900) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1225023081257467912) (lf 3506485) (lf 8560081973902582349860) (lf 1225023081257467912)) (node (lf 8560081976655523119240) (lf 9298122869240100470812) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 125358554284164) (lf 9150666042126304673878) (lf 125358554284164) (lf 125358554284164)) (node (lf 69826572574823) (lf 738665113061720072) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 88520954929289) (lf 3211625) (lf 103361475641404) (lf 88520954929289)) (node (lf 7583703085) (lf 7822284270745919422504) (lf 7583703085) (lf 7583703085)) (node (lf 8120885273) (lf 76970511982604) (lf 8120885273) (lf 8120885273)) (node (lf 8389566549) (lf 8117288045344570212364) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506840682637) (lf 1035951066443415619) (lf 121506840682637) (lf 121506840682637)) (node (lf 8120639541) (lf 8855401020266358947884) (lf 8120639541) (lf 8120639541)) (node (lf 794657) (lf 1112518861070893088) (lf 794657) (lf 794657)) (node (lf 139104664395965) (lf 8117306064141126238228) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1351813) (lf 3244301) (lf 1062934181837635610) (lf 1351813)) (node (lf 8412526040113757855906) (lf 6862945485923151052828) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575611) (lf 9371954901322555981888) (lf 12953575611) (lf 12953575611)) (node (lf 62129453998121) (lf 6936606350433440595976) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 29139004497941) (lf 3350935) (lf 1044925280483409956) (lf 29139004497941)) (node (lf 3020201997) (lf 9372062967922403770396) (lf 3020201997) (lf 3020201997)) (node (lf 57729796874249) (lf 9298240003512342544486) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856913489) (lf 74772159971336) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10404368998033204142098) (lf 3408241) (lf 140746078945350) (lf 10404368998033204142098)) (node (lf 1080969475564880040) (lf 9150548923247225389096) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6241869907) (lf 98415686828044) (lf 6241869907) (lf 6241869907)) (node (lf 1040503) (lf 792710505600253964) (lf 1040503) (lf 1040503))) (node (node (lf 10805829787) (lf 6862945483724127797272) (lf 10805829787) (lf 10805829787)) (node (lf 8254890043) (lf 8855301942174068244526) (lf 8254890043) (lf 8254890043)) (node (lf 140752589652128) (lf 1153019921904435236) (lf 140752589652128) (lf 140752589652128)) (node (lf 1153061709118619838) (lf 846758101188575252) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 92919001325701) (lf 3490073) (lf 9445525687243228184608) (lf 92919001325701)) (node (lf 15503515783) (lf 6862999529118679597084) (lf 15503515783) (lf 15503515783)) (node (lf 70922862469153) (lf 8855446071655795523656) (lf 70922862469153) (lf 70922862469153)) (node (lf 132506789159081) (lf 8559955857719852957704) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117108525703317) (lf 3260747) (lf 846773494351364144) (lf 117108525703317)) (node (lf 97318390243469) (lf 6641602578033813061672) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 720650715156185096) (lf 1744981) (lf 1744981)) (node (lf 141303419347177) (lf 1044909887723470856) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 51129505521691) (lf 3539325) (lf 1153051255569743952) (lf 51129505521691)) (node (lf 93091568025198314593337364) (lf 9372080988917983051816) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12839366271999406669852) (lf 806232304564568090) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1121531563521933496) (lf 1062926485121712140) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6510092321) (lf 6862999526919656341528) (lf 6510092321) (lf 6510092321)) (node (lf 33539064504349) (lf 8855301945472603127860) (lf 33539064504349) (lf 33539064504349)) (node (lf 13134568226422340206628) (lf 135802303070268) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 70926889525345) (lf 8707908119275567382548) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 548871) (lf 141304224555201) (lf 792718202181648410) (lf 548871)) (node (lf 319523) (lf 9150485864056349065240) (lf 319523) (lf 319523)) (node (lf 139101174472891) (lf 9372026952319524274228) (lf 139101174472891) (lf 139101174472891)) (node (lf 61029942616103) (lf 127550328799283) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 11678236806) (lf 3522857) (lf 8707854082677108604960) (lf 11678236806)) (node (lf 101716705222821) (lf 7896107269240841109532) (lf 101716705222821) (lf 101716705222821)) (node (lf 9445602264933595545776) (lf 9150666041026793046100) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139104396091621) (lf 8117288043145546956808) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14429708439) (lf 3162463) (lf 1062946276465541168) (lf 14429708439)) (node (lf 11879702695) (lf 8264952085320225423400) (lf 11879702695) (lf 11879702695)) (node (lf 16510542034) (lf 1153019920025387016) (lf 16510542034) (lf 16510542034)) (node (lf 2023635) (lf 693631313126834188) (lf 2023635) (lf 2023635))) (node (node (lf 103914654638235) (lf 1144008871808360492) (lf 103914654638235) (lf 103914654638235)) (node (lf 1466535) (lf 9371810775139363586092) (lf 1466535) (lf 1466535)) (node (lf 8523538463) (lf 846775146974248992) (lf 8523538463) (lf 8523538463)) (node (lf 114852675792889672658288700) (lf 693635711844433940) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1062934181703106586) (lf 1409392645)) (node (lf 99517413499043) (lf 9150593950447406153752) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298023808194401697948) (lf 8855392024062220468288) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 62129454243881) (lf 1112518865902731368) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1812111379) (lf 3522871) (lf 846766894597242916) (lf 1812111379)) (node (lf 3959808045) (lf 9150593952646429409308) (lf 3959808045) (lf 3959808045)) (node (lf 12027664485213765386246) (lf 9371972933313251541088) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 69826438324271) (lf 792708306576998408) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 101715631349897) (lf 3195245) (lf 990895279497248828) (lf 101715631349897)) (node (lf 97318524526761) (lf 9150449844055423057960) (lf 97318524526761) (lf 97318524526761)) (node (lf 8120868937) (lf 76971183071244) (lf 8120868937) (lf 8120868937)) (node (lf 16980582645) (lf 9445453618654073847820) (lf 16980582645) (lf 16980582645))) (node (node (lf 121508719730837) (lf 1080990361923141699) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953526453) (lf 8855446056262632734764) (lf 12953526453) (lf 12953526453)) (node (lf 6510321745) (lf 98417297113124) (lf 6510321745) (lf 6510321745)) (node (lf 9445872513900345000124) (lf 792714902975676436) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4765048839) (lf 3408145) (lf 738678305187987488) (lf 4765048839)) (node (lf 8412526040113757855876) (lf 8412471988117571960860) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819325103) (lf 9298239982621621616704) (lf 12819325103) (lf 12819325103)) (node (lf 108807751488355205487591464) (lf 8559919828922833928200) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 83417800140907063963435012) (lf 3506497) (lf 8560280132286187012132) (lf 83417800140907063963435012)) (node (lf 7315234829) (lf 8855211861385427648542) (lf 7315234829) (lf 7315234829)) (node (lf 745539) (lf 9372081028500401651824) (lf 745539) (lf 745539)) (node (lf 62129856716849) (lf 74774173237256) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 87421711769747) (lf 3424627) (lf 1062977062656868422) (lf 87421711769747)) (node (lf 483379) (lf 9298167911833444024360) (lf 483379) (lf 483379)) (node (lf 1007707) (lf 806229005626982420) (lf 1007707) (lf 1007707)) (node (lf 2089207) (lf 792710507613519884) (lf 2089207) (lf 2089207))) (node (node (lf 10671579287) (lf 8486258962213521129496) (lf 10671579287) (lf 10671579287)) (node (lf 138001394393243) (lf 8855401021365870575662) (lf 138001394393243) (lf 138001394393243)) (node (lf 6913040483) (lf 96765009772592) (lf 6913040483) (lf 6913040483)) (node (lf 70927023841401) (lf 1044916484390305812) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 900803497552822404) (lf 3277083) (lf 8560136014899087638560) (lf 900803497552822404)) (node (lf 26940786647049) (lf 8412526031313100505116) (lf 26940786647049) (lf 26940786647049)) (node (lf 96718788228421268019740704) (lf 8855464086054305038408) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9150666052578913616040) (lf 5903651732698609958920) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 6641530511650192507012) (lf 3211601) (lf 1044931877553094704) (lf 6641530511650192507012)) (node (lf 130304007577741) (lf 7895981175048344272936) (lf 130304007577741) (lf 130304007577741)) (node (lf 6241820693) (lf 1112485874110955528) (lf 6241820693) (lf 6241820693)) (node (lf 140753663525096) (lf 1152996279988371464) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 33537051025421) (lf 3309953) (lf 1062970465721352284) (lf 33537051025421)) (node (lf 6936804533563976614036) (lf 7084360466799689891884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 139103322218709) (lf 846775146571595802) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615675) (lf 1044912086343876620) (lf 8389615675) (lf 8389615675))) (node (node (lf 123705863954589) (lf 8264952076524132401176) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723570860061) (lf 8265105214304626065460) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906676963) (lf 1112510066856788028) (lf 15906676963) (lf 15906676963)) (node (lf 70926621089857) (lf 6051252716781923729434) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419248833) (lf 792718204194914330) (lf 9518817198302440767492)) (node (lf 1017911383462019235) (lf 8855392002071987912728) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 139100906021037) (lf 9298023806540972556346) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214755541699262988326) (lf 135805524607056) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 3288604685) (lf 3260715) (lf 1044923081863004192) (lf 3288604685)) (node (lf 128105521160357) (lf 9298059818845317169180) (lf 128105521160357) (lf 128105521160357)) (node (lf 581699) (lf 8855446079352376918102) (lf 581699) (lf 581699)) (node (lf 138554573168868) (lf 9445453616455050592264) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 18143619751945) (lf 3318163) (lf 990895278289109052) (lf 18143619751945)) (node (lf 3288719405) (lf 7084387486198430908456) (lf 3288719405) (lf 3288719405)) (node (lf 6510272597) (lf 806232303625043980) (lf 6510272597) (lf 6510272597)) (node (lf 2056371) (lf 8707556834106585333772) (lf 2056371) (lf 2056371))) (node (node (lf 121506572230805) (lf 1080962874132160564) (lf 121506572230805) (lf 121506572230805)) (node (lf 2023615) (lf 8855337969871575646252) (lf 2023615) (lf 2023615)) (node (lf 1576329145255378974) (lf 87966299349024) (lf 1576329145255378974) (lf 1576329145255378974)) (node (lf 139105067180221) (lf 6936696429023057936404) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 1062934181703188506) (lf 10000343173)) (node (lf 95119098552453) (lf 9150666008041444212760) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592315) (lf 8855401031261475225664) (lf 4362592315) (lf 4362592315)) (node (lf 66528037642341) (lf 135805524623468) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403094675) (lf 3506491) (lf 8707709969688055742500) (lf 10403094675)) (node (lf 1342130966965354530) (lf 9150611967044938924060) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 5436416071) (lf 9372026976508780085344) (lf 5436416071) (lf 5436416071)) (node (lf 13503584177088541573166) (lf 792708308590264328) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 828746454143238280) (lf 3342701) (lf 9445777904215524180028) (lf 828746454143238280)) (node (lf 132503030849705) (lf 8486403086197690269736) (lf 132503030849705) (lf 132503030849705)) (node (lf 6510157849) (lf 990890333708189708) (lf 6510157849) (lf 6510157849)) (node (lf 16980549861) (lf 738667310071709708) (lf 16980549861) (lf 16980549861))) (node (node (lf 8117414155484147122316) (lf 7379400274593406222360) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953526441) (lf 9298194935630231552044) (lf 12953526441) (lf 12953526441)) (node (lf 53332555735073) (lf 90167940087844) (lf 53332555735073) (lf 53332555735073)) (node (lf 2089087) (lf 8707655917696434176020) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1237127) (lf 3178773) (lf 738678307201253408) (lf 1237127)) (node (lf 6912598055) (lf 9297915703657241051164) (lf 6912598055) (lf 6912598055)) (node (lf 17114325167) (lf 9372081002112122585152) (lf 17114325167) (lf 17114325167)) (node (lf 132506789404841) (lf 5682263782215928414216) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 83418980840616371454885892) (lf 3211591) (lf 1044925280886259748) (lf 83418980840616371454885892)) (node (lf 33538393350157) (lf 8265105202209998159902) (lf 33538393350157) (lf 33538393350157)) (node (lf 6510223433) (lf 630578718045208584) (lf 6510223433) (lf 6510223433)) (node (lf 70926084186193) (lf 1062924286098538504) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 86871888846994) (lf 3408249) (lf 1044956066809086032) (lf 86871888846994)) (node (lf 1532083) (lf 9150611973642008690728) (lf 1532083) (lf 1532083)) (node (lf 1810525) (lf 98416223371284) (lf 1810525) (lf 1810525)) (node (lf 8121131113) (lf 8117414146134136815628) (lf 8121131113) (lf 8121131113))) (node (node (lf 2214846493) (lf 6641602569237720039448) (lf 2214846493) (lf 2214846493)) (node (lf 1126003273486450842) (lf 7084387492795500675124) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15504007331) (lf 135801497845808) (lf 15504007331) (lf 15504007331)) (node (lf 70927023808609) (lf 990873288056635412) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 900812294652502148) (lf 3490077) (lf 87966299504672) (lf 900812294652502148)) (node (lf 57727112224777) (lf 9371756723147742019612) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197744817) (lf 9150666034429723279432) (lf 141300197744817) (lf 141300197744817)) (node (lf 8255299691) (lf 693629114103578632) (lf 8255299691) (lf 8255299691))) (node (node (lf 7822230220957683957892) (lf 3342673) (lf 990888681219424304) (lf 7822230220957683957892)) (node (lf 130304812884109) (lf 9297933724652820332584) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510330785941) (lf 98415418064904) (lf 121510330785941) (lf 121510330785941)) (node (lf 140753663492272) (lf 6493920523659648335884) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 33537319477269) (lf 864776894858919964) (lf 33537319477269) (lf 33537319477269)) (node (lf 9002857884217955877012) (lf 8855247897879028072492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 138553499295956) (lf 98416626106394) (lf 138553499295956) (lf 138553499295956)) (node (lf 17114833147) (lf 8560280119092047478796) (lf 17114833147) (lf 17114833147))) (node (node (lf 106113677893785) (lf 9297969744653746339864) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738221912093) (lf 9150548929844295155764) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906709733) (lf 5369282611) (lf 15906709733) (lf 15906709733)) (node (lf 116061638501487749844697152) (lf 720660608143589402) (lf 116061638501487749844697152) (lf 116061638501487749844697152))))) (node (node (node (node (lf 1204359) (lf 9482770506746634698944) (lf 8117414153830718210074) (lf 1204359)) (node (lf 55528894308389) (lf 8486466127796380549144) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472877) (lf 9298167921729048674362) (lf 139101174472877) (lf 139101174472877)) (node (lf 135255434215590) (lf 16576790608) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 5436088329) (lf 3178801) (lf 6936768495413189017636) (lf 5436088329)) (node (lf 128104984289417) (lf 8412679153700431380508) (lf 128104984289417) (lf 128104984289417)) (node (lf 14295834757) (lf 8855464093750886432854) (lf 14295834757) (lf 14295834757)) (node (lf 138554371768492) (lf 738665111048454152) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 2214797321) (lf 3309923) (lf 1153024867290366012) (lf 2214797321)) (node (lf 4362477615) (lf 9150422822457658785832) (lf 4362477615) (lf 4362477615)) (node (lf 8120967255) (lf 792710508217499660) (lf 8120967255) (lf 8120967255)) (node (lf 9224480056518695862450) (lf 6493974566855176880140) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88521223348365) (lf 1008916274136809539) (lf 88521223348365) (lf 88521223348365)) (node (lf 9076653869361316282518) (lf 8855392013067104190508) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8657838173) (lf 990890335050367008) (lf 8657838173) (lf 8657838173)) (node (lf 141304224653501) (lf 8707583860102396117012) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11074117765) (lf 3260681) (lf 8707854079378573721626) (lf 11074117765)) (node (lf 99517413499013) (lf 8264852999531353325596) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228341807) (lf 8486511185782886891584) (lf 4228341807) (lf 4228341807)) (node (lf 66527500738601) (lf 5682227753418909384712) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14161240211) (lf 3244349) (lf 1044925280483328036) (lf 14161240211)) (node (lf 4094042157) (lf 9150666010240467468316) (lf 4094042157) (lf 4094042157)) (node (lf 4899528713) (lf 8855473108646722584676) (lf 4899528713) (lf 4899528713)) (node (lf 70926084202605) (lf 8117414143935113560072) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 32437673631771) (lf 3260783) (lf 120952453726278) (lf 32437673631771)) (node (lf 132504104607917) (lf 8265105207707556298792) (lf 132504104607917) (lf 132504104607917)) (node (lf 12691792315561036808216) (lf 1112516660705427468) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 16443547829) (lf 738667312084975628) (lf 16443547829) (lf 16443547829))) (node (node (lf 34636831121435) (lf 8855139800492854706200) (lf 34636831121435) (lf 34636831121435)) (node (lf 16711622825) (lf 9298276000423524368428) (lf 16711622825) (lf 16711622825)) (node (lf 70925010214945) (lf 1112516662316040228) (lf 70925010214945) (lf 70925010214945)) (node (lf 8523735103) (lf 846758099175309332) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 2751668233) (lf 3293461) (lf 8117360113933724549152) (lf 2751668233)) (node (lf 15503532199) (lf 7379472334386467536924) (lf 15503532199) (lf 15503532199)) (node (lf 35738221944865) (lf 8855401035659521736776) (lf 35738221944865) (lf 35738221944865)) (node (lf 136904835899593) (lf 6936642379230459625480) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117108525670547) (lf 3342663) (lf 846773492338098224) (lf 117108525670547)) (node (lf 59927477723173) (lf 8855473070163815612446) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430150867) (lf 806225706286743560) (lf 14430150867) (lf 14430150867)) (node (lf 70926084153393) (lf 8707854069482969071624) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1286173) (lf 3219847) (lf 1062977062656868432) (lf 1286173)) (node (lf 33538930286613) (lf 9298239969427482083368) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725987057749) (lf 990890334245060628) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303956185273) (lf 9445579719443640451084) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214830105) (lf 8264916047727113371672) (lf 2214830105) (lf 2214830105)) (node (lf 35738222026797) (lf 7822284277342989189172) (lf 35738222026797) (lf 35738222026797)) (node (lf 64328745951333) (lf 96764405637168) (lf 64328745951333) (lf 64328745951333)) (node (lf 70927023611969) (lf 1153002877057892372) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1206988891270258692) (lf 3195173) (lf 87968312770592) (lf 1206988891270258692)) (node (lf 89464347826477860678582280) (lf 9297996768450533867548) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 106115557105825) (lf 9372062992111659581512) (lf 106115557105825) (lf 106115557105825)) (node (lf 59930565189677) (lf 8707556831907562078216) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 5838659603) (lf 3227993) (lf 1153018270220681264) (lf 5838659603)) (node (lf 1062952877965025420) (lf 8412499016312405999656) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 134705007206549) (lf 135798813491208) (lf 134705007206549) (lf 134705007206549)) (node (lf 111830139851395718072385586) (lf 8117234002149041668108) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51131384602653) (lf 837761894164414504) (lf 51131384602653) (lf 51131384602653)) (node (lf 516119) (lf 8855274919476792344620) (lf 516119) (lf 516119)) (node (lf 138553297895580) (lf 1112516661644951578) (lf 138553297895580) (lf 138553297895580)) (node (lf 2072701) (lf 8707908114877520871436) (lf 2072701) (lf 2072701))) (node (node (lf 864779649745649816) (lf 8855301930079440338968) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 68723570810925) (lf 8855446060660679245876) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443613413) (lf 120958292295750) (lf 16443613413) (lf 16443613413)) (node (lf 141304358904033) (lf 6493992588950267789338) (lf 141304358904033) (lf 141304358904033)))))) (node (node (node (node (node (lf 548869) (lf 141304224751809) (lf 738675008666370074) (lf 548869)) (node (lf 1008911880453062808) (lf 8412616101106624823320) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 95509714830349899516968988) (lf 9298194940028278063156) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1892455) (lf 16576790598) (lf 1892455) (lf 1892455))) (node (node (lf 94568470126724) (lf 3375401) (lf 87968312852512) (lf 94568470126724)) (node (lf 97318121824393) (lf 8486367050803601473564) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197695649) (lf 8855446078252865290324) (lf 141300197695649) (lf 141300197695649)) (node (lf 13429788193594314407980) (lf 6936696422425988169736) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10671546515) (lf 3277149) (lf 8707908134668730171440) (lf 10671546515)) (node (lf 7449468967) (lf 6862999535715749363752) (lf 7449468967) (lf 7449468967)) (node (lf 712775) (lf 1062947927477813256) (lf 712775) (lf 712775)) (node (lf 2007219) (lf 5903651734897633214476) (lf 2007219) (lf 2007219))) (node (node (lf 85837127663781805736280076) (lf 1008900880973979692) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515671) (lf 8855301941074556616748) (lf 1515671) (lf 1515671)) (node (lf 8523620383) (lf 806234503990509600) (lf 8523620383) (lf 8523620383)) (node (lf 68727329366109) (lf 1152998479011627020) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 872488965) (lf 3227907) (lf 84667764621338) (lf 872488965)) (node (lf 88255274414894044227608580) (lf 8412724187497681911832) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139100905906333) (lf 8486403099391829803072) (lf 139100905906333) (lf 139100905906333)) (node (lf 57731273498665) (lf 120958292443228) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1225023082331373576) (lf 3359031) (lf 8707655926492527198244) (lf 1225023082331373576)) (node (lf 8560118005452542083208) (lf 9371909845535072895004) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15302557828) (lf 9298239994716249522262) (lf 15302557828) (lf 15302557828)) (node (lf 62129856897071) (lf 9445471630853560107016) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 88520954912905) (lf 3228009) (lf 1153024867290447932) (lf 88520954912905)) (node (lf 4362477609) (lf 7896071247040891846696) (lf 4362477609) (lf 4362477609)) (node (lf 6510256201) (lf 98415686500364) (lf 6510256201) (lf 6510256201)) (node (lf 8389566517) (lf 8560009903114404757516) (lf 8389566517) (lf 8389566517))) (node (node (lf 121508719763613) (lf 1080987063388209219) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362543145) (lf 9150548925446248644652) (lf 4362543145) (lf 4362543145)) (node (lf 8657838161) (lf 135800424349728) (lf 8657838161) (lf 8657838161)) (node (lf 139104127525053) (lf 8560027921910960783380) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1105927) (lf 3260685) (lf 6493992592248802672672) (lf 1105927)) (node (lf 8412490009117514285188) (lf 7084306414808068325404) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575599) (lf 8855464081656258527296) (lf 12953575599) (lf 12953575599)) (node (lf 66527500509225) (lf 630578719320277000) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 46731190542357) (lf 3375425) (lf 1062939679261327396) (lf 46731190542357)) (node (lf 7315234853) (lf 9372080982320913285148) (lf 7315234853) (lf 7315234853)) (node (lf 7047028745) (lf 9372026979807314968678) (lf 7047028745) (lf 7047028745)) (node (lf 62129856913457) (lf 990866690986786824) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10404369013426501156891) (lf 3441009) (lf 1044956066809086022) (lf 10404369013426501156891)) (node (lf 1080969475564863656) (lf 8486511172588747358248) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8255152219) (lf 76973800800268) (lf 8255152219) (lf 8255152219)) (node (lf 974951) (lf 8117360102938608271372) (lf 974951) (lf 974951))) (node (node (lf 105014166282395) (lf 7084306412609045069848) (lf 105014166282395) (lf 105014166282395)) (node (lf 94905178124558541550665754) (lf 7896107279136445759534) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17181712544) (lf 846775148047990832) (lf 17181712544) (lf 17181712544)) (node (lf 140754603131070) (lf 9445579723841686962196) (lf 140754603131070) (lf 140754603131070)))) (node (node (node (lf 110511187370117) (lf 3162395) (lf 846764695573987360) (lf 110511187370117)) (node (lf 8486285992611741450374) (lf 7084360458003596869660) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96718788228421268288241712) (lf 9150593976835685220424) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 136904835670185) (lf 8707529810309797806088) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 99516071190661) (lf 3293515) (lf 9445579739234849751088) (lf 99516071190661)) (node (lf 130304007577765) (lf 6862963506918730334248) (lf 130304007577765) (lf 130304007577765)) (node (lf 6241820755) (lf 1112477078017802248) (lf 6241820755) (lf 6241820755)) (node (lf 132507057856689) (lf 9445777875628221857800) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 15944730714125) (lf 3359103) (lf 140746079191120) (lf 15944730714125)) (node (lf 103916265447589) (lf 7084333445201925619756) (lf 103916265447589) (lf 103916265447589)) (node (lf 12839492374438441861148) (lf 806234503587856410) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153058410315186360) (lf 76973196492812) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 87046201075363972919820312) (lf 7084360455804573614104) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 68723570860085) (lf 9298023803242437673012) (lf 68723570860085) (lf 68723570860085)) (node (lf 13134604257418583777316) (lf 103366106153020) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 70926889525313) (lf 1044916484793237524) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 286739) (lf 141303956250849) (lf 8117360110635189665818) (lf 286739)) (node (lf 811043) (lf 7896161310237346398232) (lf 811043) (lf 811043)) (node (lf 103916399665325) (lf 7896071256936496496698) (lf 103916399665325) (lf 103916399665325)) (node (lf 57731273252903) (lf 127555362160720) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214699017) (lf 3162411) (lf 990879886334459936) (lf 2214699017)) (node (lf 97318121808009) (lf 8265042150715703230492) (lf 97318121808009) (lf 97318121808009)) (node (lf 9445602264933595480224) (lf 9372026969911710318676) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 132507057823917) (lf 8560009900915381501960) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14429642887) (lf 3211615) (lf 9445795912016963928112) (lf 14429642887)) (node (lf 12819243183) (lf 8855247895680004816936) (lf 12819243183) (lf 12819243183)) (node (lf 135254360342678) (lf 806225706555179020) (lf 135254360342678) (lf 135254360342678)) (node (lf 2023603) (lf 693631313797922828) (lf 2023603) (lf 2023603))) (node (node (lf 121506840682651) (lf 1008901980485607470) (lf 121506840682651) (lf 121506840682651)) (node (lf 1466519) (lf 7896107278036934131756) (lf 1466519) (lf 1466519)) (node (lf 1576329145255411798) (lf 846764698862321696) (lf 1576329145255411798) (lf 1576329145255411798)) (node (lf 141304224768237) (lf 8559982885914686996500) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 2483134469) (lf 3326211) (lf 84669777887258) (lf 2483134469)) (node (lf 125905692565667) (lf 9371954879332323426328) (lf 125905692565667) (lf 125905692565667)) (node (lf 9298023808194401632412) (lf 9150539929242110165056) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 66527500755017) (lf 127555362209896) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5570207763) (lf 3359035) (lf 846766895268331556) (lf 5570207763)) (node (lf 1342104577880981538) (lf 9371954881531346681884) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 12027736542807803314182) (lf 8855473106447699329120) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 69826438291503) (lf 8117360100739585015816) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6789122479188201341064) (lf 3244397) (lf 9445723861019995635772) (lf 6789122479188201341064)) (node (lf 106114751783085) (lf 9298023796645367906344) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704851481) (lf 98415686582284) (lf 5704851481) (lf 5704851481)) (node (lf 16712114405) (lf 6493992581253686394892) (lf 16712114405) (lf 16712114405))) (node (node (lf 121508719730829) (lf 6346382606463792283672) (lf 121508719730829) (lf 121508719730829)) (node (lf 12416622761) (lf 9150593961442522431532) (lf 12416622761) (lf 12416622761)) (node (lf 8657838173) (lf 135800692457508) (lf 8657838173) (lf 8657838173)) (node (lf 9445872513899808129212) (lf 792714903646765076) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1122439) (lf 3440913) (lf 8117306070738196004896) (lf 1122439)) (node (lf 1368103) (lf 8486258964412544385052) (lf 1368103) (lf 1368103)) (node (lf 12819325087) (lf 9372026958916594040896) (lf 12819325087) (lf 12819325087)) (node (lf 108807751488355205353373736) (lf 8707493781512778776584) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 83418980732527781374738436) (lf 3522881) (lf 8707854084876131860516) (lf 83418980732527781374738436)) (node (lf 33538393350181) (lf 8855247890182446678046) (lf 33538393350181) (lf 33538393350181)) (node (lf 876611) (lf 9372081032898448162936) (lf 876611) (lf 876611)) (node (lf 70926084186217) (lf 1152996279988043784) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 102815008792731) (lf 3539315) (lf 127550731649094) (lf 102815008792731)) (node (lf 417827) (lf 9371954888128416448552) (lf 417827) (lf 417827)) (node (lf 745499) (lf 806232304161914900) (lf 745499) (lf 745499)) (node (lf 2023655) (lf 9445525676248111906828) (lf 2023655) (lf 2023655))) (node (node (lf 12819095707) (lf 8855193843688383250456) (lf 12819095707) (lf 12819095707)) (node (lf 855787295844221082) (lf 8855446057362144362542) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 106993846205060452603936802) (lf 96762392371248) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 70927023841393) (lf 1062930883168223252) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 900812293645844612) (lf 3293467) (lf 8707709967489032486944) (lf 900812293645844612)) (node (lf 57727649128485) (lf 8855247889082935050268) (lf 57727649128485) (lf 57727649128485)) (node (lf 96718788228420168508112928) (lf 9150611991234194735176) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 7449976939) (lf 6051225685288554807304) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822122132367603810436) (lf 3244369) (lf 1062946276331012144) (lf 7822122132367603810436)) (node (lf 103915460010125) (lf 8264916056523206393896) (lf 103915460010125) (lf 103915460010125)) (node (lf 7852433429) (lf 846775145363636232) (lf 7852433429) (lf 7852433429)) (node (lf 1153054011597586608) (lf 5682263784414951669772) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 51129237069837) (lf 3342721) (lf 1062977062791118952) (lf 51129237069837)) (node (lf 9002857885867424759972) (lf 7896017206044386557996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709890928797) (lf 98416626024474) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523833435) (lf 1062926485121794060) (lf 8523833435) (lf 8523833435))) (node (node (lf 106113677910169) (lf 8412526029114077249560) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221977645) (lf 8412679166894570913844) (lf 35738221977645) (lf 35738221977645)) (node (lf 130307497681061) (lf 1062952878165819452) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926620958785) (lf 6493974574551758274586) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 1106053) (lf 9482770506747171700960) (lf 9445525683944693301274) (lf 1106053)) (node (lf 1351717) (lf 9150539907251877609496) (lf 1351717) (lf 1351717)) (node (lf 106115557138589) (lf 8265105217603160948794) (lf 106115557138589) (lf 106115557138589)) (node (lf 135255501365474) (lf 7382630451) (lf 135255501365474) (lf 135255501365474))) (node (node (lf 5436088333) (lf 3309867) (lf 9445777888822361391136) (lf 5436088333)) (node (lf 128104447385737) (lf 8265096193911231774748) (lf 128104447385737) (lf 128104447385737)) (node (lf 680003) (lf 9150593984532266614870) (lf 680003) (lf 680003)) (node (lf 1135039063399366828) (lf 6493992579054663139336) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 2214797333) (lf 3342687) (lf 1044938474622861372) (lf 2214797333)) (node (lf 35737416622121) (lf 7822257249148155150376) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120885333) (lf 806234502648332300) (lf 8120885333) (lf 8120885333)) (node (lf 1859795) (lf 693631315811188748) (lf 1859795) (lf 1859795))) (node (node (lf 103914386186381) (lf 900825483422752832) (lf 103914386186381) (lf 103914386186381)) (node (lf 1368215) (lf 9150485875051465343020) (lf 1368215) (lf 1368215)) (node (lf 1843297) (lf 98417028759584) (lf 1843297) (lf 1843297)) (node (lf 139105067049149) (lf 720657308937617428) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 11074084997) (lf 3178761) (lf 84669777969178) (lf 11074084997)) (node (lf 125905692598437) (lf 9298239960631389061144) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592303) (lf 9150548936441364922432) (lf 4362592303) (lf 4362592303)) (node (lf 62129454227529) (lf 140749501890670) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14161191059) (lf 3522875) (lf 846766897281597476) (lf 14161191059)) (node (lf 1342130966965370914) (lf 9298185919634883772444) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 57729796874311) (lf 9298276029010826690656) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503584176538450182190) (lf 9445525674049088651272) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 828750302635278472) (lf 3162479) (lf 1062952873535307836) (lf 828750302635278472)) (node (lf 132504104607919) (lf 8855337967672552390696) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120967193) (lf 1044912086343639052) (lf 8120967193) (lf 8120967193)) (node (lf 16980549845) (lf 8117306059743079727116) (lf 16980549845) (lf 16980549845))) (node (node (lf 8117414157133615890572) (lf 7822122132363240767512) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953526425) (lf 9150666019036560490540) (lf 12953526425) (lf 12953526425)) (node (lf 8657838161) (lf 135800692539428) (lf 8657838161) (lf 8657838161)) (node (lf 8658083951) (lf 792714905660030996) (lf 8658083951) (lf 8658083951)))) (node (node (node (lf 1368199) (lf 3195157) (lf 6936768493214165762080) (lf 1368199)) (node (lf 11342766243) (lf 6641602571436743295004) (lf 11342766243) (lf 11342766243)) (node (lf 17114325151) (lf 8855392028460266979400) (lf 17114325151) (lf 17114325151)) (node (lf 136904835915977) (lf 5903624711100845686792) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 83418980840616371656237060) (lf 3227975) (lf 9445777891021384646692) (lf 83418980840616371656237060)) (node (lf 59927477755949) (lf 8486466131094915432478) (lf 59927477755949) (lf 59927477755949)) (node (lf 7583965257) (lf 806221308240166920) (lf 7583965257) (lf 7583965257)) (node (lf 70926084186161) (lf 74774173319176) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 102265185861787) (lf 3424633) (lf 1062970465587003472) (lf 102265185861787)) (node (lf 1466531) (lf 8855473075661373751336) (lf 1466531) (lf 1466531)) (node (lf 53332555817045) (lf 135799618715668) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658034793) (lf 8560136003903971360780) (lf 8658034793) (lf 8658034793))) (node (node (lf 2214846489) (lf 7379472332187444281368) (lf 2214846489) (lf 2214846489)) (node (lf 1126004372998078618) (lf 8264979113515059462196) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 126459139874978) (lf 990890336124108848) (lf 126459139874978) (lf 126459139874978)) (node (lf 70927023808577) (lf 1044916484390387732) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1155085) (lf 3277089) (lf 990879885126320160) (lf 1155085)) (node (lf 57727649128457) (lf 7084387479601361141788) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197744801) (lf 9298239987019668127816) (lf 141300197744801) (lf 141300197744801)) (node (lf 909419) (lf 693629114774667272) (lf 909419) (lf 909419))) (node (node (lf 7822230220957885309060) (lf 3375445) (lf 1044931877553176624) (lf 7822230220957885309060)) (node (lf 846773498580074636) (lf 9371720700947792756776) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916693) (lf 74774777217032) (lf 14295916693) (lf 14295916693)) (node (lf 1153054011597586608) (lf 6936642381429482881036) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 51129505521685) (lf 1008892084880957468) (lf 51129505521685) (lf 51129505521685)) (node (lf 516153) (lf 9150395803058917769260) (lf 516153) (lf 516153)) (node (lf 123160135106716) (lf 84670381948954) (lf 123160135106716) (lf 123160135106716)) (node (lf 16980598971) (lf 8707854071681992327180) (lf 16980598971) (lf 16980598971))) (node (node (lf 123705863938201) (lf 7822284261949826400280) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723839311917) (lf 9371909858729212428340) (lf 68723839311917) (lf 68723839311917)) (node (lf 130307766132901) (lf 12013142086) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304359002353) (lf 8560009910810986151962) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1335431) (lf 9482770504547611443392) (lf 8560136011600552755226) (lf 1335431)) (node (lf 55528894341157) (lf 8855401009271242670104) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472861) (lf 9371954898024021098554) (lf 139101174472861) (lf 139101174472861)) (node (lf 1908841) (lf 140749501890640) (lf 1908841) (lf 1908841))) (node (node (lf 5436219401) (lf 3211569) (lf 792723699068698660) (lf 5436219401)) (node (lf 128105521160329) (lf 8486466129995403804700) (lf 128105521160329) (lf 128105521160329)) (node (lf 15302557896) (lf 8855473100950141190230) (lf 15302557896) (lf 15302557896)) (node (lf 1135039063399366828) (lf 8117306057544056471560) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 84626873552489231146975240) (lf 3391845) (lf 990895278289190972) (lf 84626873552489231146975240)) (node (lf 7583703087) (lf 9297996775047603634216) (lf 7583703087) (lf 7583703087)) (node (lf 6510272537) (lf 1112485874379390988) (lf 6510272537) (lf 6510272537)) (node (lf 8121131093) (lf 6936696424625011425292) (lf 8121131093) (lf 8121131093))) (node (node (lf 103914654638229) (lf 1080973869248479299) (lf 103914654638229) (lf 103914654638229)) (node (lf 4362543157) (lf 9150539918246993887276) (lf 4362543157) (lf 4362543157)) (node (lf 6510321697) (lf 1044933530578911264) (lf 6510321697) (lf 6510321697)) (node (lf 141304224522429) (lf 720657311621971988) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1155205) (lf 3326217) (lf 990876587799576602) (lf 1155205)) (node (lf 125906229502117) (lf 9371657643955939688476) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228341791) (lf 8855446067257749012544) (lf 4228341791) (lf 4228341791)) (node (lf 57731139051561) (lf 5903588682303826657288) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7748434236364146507923) (lf 3277117) (lf 1062939679261245476) (lf 7748434236364146507923)) (node (lf 3288702989) (lf 9298239962830412316700) (lf 3288702989) (lf 3288702989)) (node (lf 57729259986953) (lf 9150621013826612281444) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856946257) (lf 8707709954294892953608) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 50031738724379) (lf 3285391) (lf 127550328799302) (lf 50031738724379)) (node (lf 864788446912544936) (lf 8412679160297501147176) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12691900407449786056728) (lf 1062947927746248716) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 16443416757) (lf 9445471633052583362572) (lf 16443416757) (lf 16443416757))) (node (node (lf 2214846491) (lf 9297870665461944008728) (lf 2214846491) (lf 2214846491)) (node (lf 16711622809) (lf 9372062976718496792620) (lf 16711622809) (lf 16711622809)) (node (lf 141302345474209) (lf 1062947929356861476) (lf 141302345474209) (lf 141302345474209)) (node (lf 115457138711704186634747966) (lf 8117414150532183326740) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 4899282953) (lf 3326229) (lf 8560081971703559094304) (lf 4899282953)) (node (lf 11745419427) (lf 8264916049926136627228) (lf 11745419427) (lf 11745419427)) (node (lf 70922862567473) (lf 9150548940839411433544) (lf 70922862567473) (lf 70922862567473)) (node (lf 136904835899561) (lf 666607516339306504) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117110136283283) (lf 3162443) (lf 8117414165925346115632) (lf 117110136283283)) (node (lf 59926403915789) (lf 9298239963929923944478) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916691) (lf 806229004821676040) (lf 14295916691) (lf 14295916691)) (node (lf 62129454063665) (lf 990866692194926600) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18143888236565) (lf 3375485) (lf 127550731649104) (lf 18143888236565)) (node (lf 31339638464533) (lf 9372026945722454507560) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725987057693) (lf 1062947928283119636) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315284712) (lf 76971183226892) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6509830173) (lf 8486276976612030644248) (lf 6509830173) (lf 6509830173)) (node (lf 35738222026781) (lf 7896071253637961613364) (lf 35738222026781) (lf 35738222026781)) (node (lf 59930430971941) (lf 98418102747184) (lf 59930430971941) (lf 59930430971941)) (node (lf 70926889590897) (lf 8560280123490093989908) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 94568470126724) (lf 3227941) (lf 1153009474127577120) (lf 94568470126724)) (node (lf 89464347826477860678565896) (lf 7379562406379015110684) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 141300197728433) (lf 9372081006510169096264) (lf 141300197728433) (lf 141300197728433)) (node (lf 68727060930661) (lf 693629116787933192) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10268893331) (lf 3277145) (lf 8560280138883256778800) (lf 10268893331)) (node (lf 1062952877763625100) (lf 8486285992607378423848) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16443416725) (lf 990890333439754248) (lf 16443416725) (lf 16443416725)) (node (lf 2023669) (lf 8559955859918876213260) (lf 2023669) (lf 2023669))) (node (node (lf 33537050976269) (lf 864783491928686632) (lf 33537050976269) (lf 33537050976269)) (node (lf 93696104730989123072213014) (lf 9297996777246626889772) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6510305367) (lf 1062947928685772826) (lf 6510305367) (lf 6510305367)) (node (lf 68727732019293) (lf 1044912086746726412) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1008894837821505688) (lf 9150449835259330035736) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 68723570810909) (lf 9150593965840568942644) (lf 68723570810909) (lf 68723570810909)) (node (lf 134706081079461) (lf 135804450734150) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304358904001) (lf 6936714446720102334490) (lf 141304358904001) (lf 141304358904001)))))))
set_option maxRecDepth 524288 in
private def p42557 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x128c2d192d4a5d3011485782df0bbe4b5a973d24908e60ccc1ce805501194b7609392dca5cb010412352e180a24b82971c5a30a7d4b86029839ca5bb4b7407752df8cde1ad296ec01d00d54b6e0d292d98066020241fc8c5107d4b5e3389244a5ab37a489091ab09761d5c549856f18cd464e3c48566852b0dfc37e9193115109362fd8246848b0a541ce401b849a006c12252d3839a0e72968d2550d114b3e0488e8aa59b0a7c1ce52a3a59a05e495152cd9e4605b47fa52cb912e21ba964c031258f0d8406a48ad86fe2344456486992ba21a2962d2c502e205f47fa52c5a102058c81852c3876a122a6f6c95d108501ce02780729bd737ac6f6839ca58308dc15252bf808a128a11dc35504754af60e291d0a5771e2434352b987060c4295bc5d904914ad6027803500d546c63a591b087a30d541e8486790ce033c4ad88548a231d4428852b3840607fc1db848ca56302447b752af8bb2193a956c75d07394aae04d90689297252c37e52a9878639da953c3c320614a9600f824695a3007c1214a0195a2075c50052a382c63c3a950c4c924994a7e0b181751f194a762ec8684a537025484352998202492a94bc565252b240c4765293925a2574476529181323d42947c83910af257442b528d82260812945c39309154a2612c8310a50f010c253528592a22162941c04f006601ba43cc8c510f147ae3a891eaa50302647b24075806e04b41498074a4ff1ddc1e8527d8316020245dc95d117548e658f83db1625223e0309239111d49ee1db848aa4f316742b35277a35224aa93ac12700d922fe49f88bea4e723144255271822603b243bc93f10ed49be447895b1139240e4ae8902a4db241c2b3526b82fa159a934c03f0bf6128a933c1a5010149961c687190c31498e0d38206a4c30d6c124525f815203ba92ec5df228d21b649f886ca4b700e4038525985c60cfa92bc68724ab24cc484525388ee121c1ce525186b20d5c011487f90fe1a1a927c5a10b4616648ad524d808613ec250524b80de01b41dd8132a49307240e5839ca48f00e42515245805a01f443f8684926724544995243808a1292287c1090a1d480e3a6845124051f163a687c4a48302d4011523f86a6038c1d88370879f0d541e7523d834e067c280523b89ee1c7291cc95b106d23a647484d2a46f212c46288f4879f113c1e747638e961d8a8dbc74b236d20ee4a8883a8ecf1d2c3b35235876a01aa919c95d1259467e3a5919ea40b48141b25231877e467a917c0e502650f1e1a6813d078d48b61a683c692cf25a44b3522b83f2123a914d18f1255489e0a29225a2ee21028dbc667236d488e486895b11d5228e4ac88a2a44303241b248af92d222ba90fc8cf06c947fe3a583bd23fd48763a5865f0ec1486e37086d70d96458a90cc74b23fd485e38987aca42b1ce41b952139a72024c6815211830a3f02907c68f05fd0d961a58364a41b1d343ba87c0a4170d4c20c83ad0e720dc2904c8cb12af25644ab437586a60dd2903c353075a0dc2467c8a112a920ce41988ce92931d2c39983b30ec120d641a89490df9481646488a192c62282901c7790f89229e41a88a706fd4806465888b92b2222a131c2630c3547fe3968760a3fb1c541ce51fb8e7a0dca432c74d08aa1f1a418c83110c90dbe1a9836e86e70d4c1b951f9858a0b1c7a551f7a14e0b3479751f5859a19c434347c38eea1f0a8f9c0ff0269099e10882668f6724fc42d436d86a60db23d7c7b30e021eba8f8ca4716120f9458a51ef86aa1ddc1ea51ed8ea204148f5c4dd0a1d47a63a5872f142d1cd639a87b123cf1c4430251e586aa0f3a8edc74b23b5478e39b87b0a3c32cb459285291651461e21b846d06fe461c46351af8e9646ba8efc74f04c2175430c4493965a2c9c28b8b2482731c043898500826304e41c38130891f124c1c1848ea3bb00340008543030a4606269807d2302237a8edc3bd0e621d928eccc45196a1fb465c51d787060e4415351d5989633243e88ccaa3a7068427d8576a3a302d40aa51cf834a473601f8080a3970eec15451c9833a24a28e3c0e5125300ec040482d905a24a28e2c2f3007a020a8e1c3910919470601d81ab010146fe1dc8766a37b00fc25151bb8e9646da8dcc03f010546de1de8766a36746cc1c987c6924b24b44ae8924a36b0b9404151b38e9a143c38987c08557097430d42a5854a0e141554a17877a1d92508ca11142e288428a8a2ca3630efc3b351af877e1d92508ca0f1432145c5084a0f8a3a14a450751ad8ba218628d5c72f0ebd46a64ad888ea34f159c8d2c847120f24fc4834897905a225a8d1c12701d9220e48a88829123257444851a18cee0c14158519f8e5a1d8a8cec01f0036466e14e806ea33301bc036919787760a8a8cac3b70921464e4b1894aa32321ec8c7c95b11a5463600f801b00dd462e3608684a31319c4342518792d2229a8c2c28f00dd460e447918192b621028bfc29700dd45f63058b92a2f7180434c5179824a0e728bbc95b10cd21fe499891510911c96422855d92a221fa1bec5df0d090dee1bd837d08d10f4e2ae87250f19038606c80e1004508ee228877907a508ae115823b004545d61db81f5026545ce8b98cc30c722d628b9c6210c4e2d6a312c6210c4a31d28b8c1050a1d119e14d8289073908d61cf83db08cd08a611482350045) (q (ReplayFast.packedGroup 6 0x210c343832b0d6a1acc3be878108b21ed43059127224219943338818a5f3448c126911f25f2449297fd113129f150c4a752fda24a0b3497c92fba5ea3ef44ac807d02ba05bc8e8901a92b30094013802f1d7642bc0278958a5f319bc97bd273222612542a188e8a5eb0604016807ca5e717c4301871c906720cc37e52f1801e088a977c12512b94bb62ad8686a4cb45dc2a4926502894ace2a188aaa4ff45dc2a4814924cb004442952318a92489e0568148a43b182c25751b3895e283e35989639086236a4a5c03712952566093894b851e01aa37bc04309f6129a126d123049a258c12691230dee252c86e46f78dee09344ac9123224a071480d81c903961ae46f38de90d7a1aec89391210912119c1038347068a0ae4186894d02423ef24b5c09121b90486090812907391bde12691230dee258e2df91270d7a449237bc24d22461bdc4a5c6c122491bde12689592246437489286bd224e1224101424d92b201dc6f38de912960934189896b038a406c4a68fbd01223aec09392b512da492414f8293076a0ef48908301040e16fc89386f712c525b6189825905060a2c89283010de20c145b4496b849a0c4c4ac91231bd225ac2df912701223aec027808d224a1bcc88983030cde1edc24a85070d6a24e4455854f203605540ab84e1240632a24b5c24d0626252c4ac8077012207fc1018ebb024a013c046857b0a26444c22385072566202c4b4c2fd1749258e3ab8bb692c302d4077495d850e0a641ce495b85220d1a4acc15d224606847de802d129601f4420818f20364494889854f12a319bc4a7c49510a525360dc893f8a9e24fa4a5c2cd224524fe0169226926f0aec8fc49218e9a46ca3dfc537141d18563a386148eb71d0c3ad47458e8a1efa258c495096112ae24a84aa895f125425746258c4618921b1c34b06c512b624a84ac846b10d411a491983124af2468c35524fd02c646880b0916f234445b488d91a22232471c95911c50dfe4ac837e918b2564490482f918a20ba461c8c5118522664628898910b23144424871918a21c242fc8c510bd23864ae88e091572574455482592ba209243ec95d10f921d648c887490a32464428492792c6252a48fc96312c124564b1891e9163258c458487392c621ca44dc9691135173e48a85ce923b24544b648c1922a230248dc93f12d523fe49f88fe904f2544413490d92a2249a47ec95111f9235e4a888d690a7256c429482392b6208a473c95b126d23964ad890c8dfb253c37e48e3929a1bf22e7c91d0b9d238648d85ce89a7239426948df91c6134a455c8e109a522a647384d290a7237c269437f91560dfa414c8a906fd02c642980b0802b20a400a4825904a0052417c82f002920ae4158014904f209c00a482390460052287c74b24611386270850e8f871d343e151e9877a4872131c74f04c546b63a791aca3571d2c8d551bf8e9646fa50bc74b142d0aae3a782aa8f831d343e043d786aa0f5a1eac35507a91f263a687c88ecb1d2c3b247618e961d823afc74b0ebd1f1e3a687c6817f0d6405f437186a60dc230ec74f0c39185e3a786168c331d3c30c461b8e9e186a10ac357042945c63a891708a1b1d4428645138ea2144a387c70f24c9197e32f91e8a5d7473c7a9424d849a444a489c93f1225489e0b380ad244e01f2974c04509f2250630184a690b31edc665424da1ba37a46f391cf1ea60934027885902ba2a8c7de8167203607140aa808d003202e4187830d073a04b414c806a90b337a46f3894115463ef442c8de91bce07140ab884b02aa16fc05e850f224e480c89292e78a0e4b8e3db8aa69547049c95a8299050e492497381fc90b3448c8e788591ea5250689191cf1ea6063c0d08fbd10b3216485788d30bb2177c92384c92241216601c901b015a00b4027828f11a60b3403585d900fa044c253884509ca254442c80ce91f3141c26984ad11c2257446a4267861a099a425c1c502aa080c00e80b908e6120c046830d0739210e48a8940849b448c8e78f53109612242df824d02ba080c0e2901b02ce474c7de449d8bd617e438e424d9d7601248e78f53092a12f447c86eb0b7e122475d8de9108609345488aab040e080c021849d020204d454c85130eba14a428a8aa291f34484974892d11f23ef496ac4cb249924b626584a291f31764469c671059a4912425cebb097a449c75d80492246473c7a984951096057428384ad11aa234c46b895d12b6254449688f912764b54971901b02ce3ef427d92870bb217ec85782df0d161df42be52e3838a055400e808d0606449433792d78f6e1ad296acebb2242132c3ab924d1f7a0464971484ba246473c7a98ebb004e012424a92d5049a011485782df00fa212c46288dd0a0e12b2126c8431bd209347de924d09f6129c32e86610cb2294454c8abd00ba145c4de8aa10242144a126c8430232093405480ad2036216e0e281549087009c0c781a120363ef40568119049a011485782df00fa2104421884512b625744a888231072216400a883d80c2086610c80cc849b009c96b84e5019e216442d8951127e211441e882900fa018400a82b905be09a4104824d215d4b5e25385d90bf642bc16f92d6a5ab449c89191cf1ea637a489092d525d2132c3ab84a323562a4a974c04325d23ef296ad121224e448c8e78f5303423ef497484cb0942) (ReplayFast.packedGroup 6 0x447c7a980c30432379c6f48aa31f7a0604892802d096600e427693812226044c24a93712672002442a80cea613448410c91250186379c6f48aa31f7a12cc7a980392702444c08980690a0e4e0c9c284e509364c229c2c60b09554c2601680c31bce37a446a88d910ae23fc984901b015a059c0675383804a030c25385770afa07ec3468693068d4e06027806b05320a1c924808d066607f29bfc75710b14df639e8374a6f7449c9bcc6e926ef1e6c34d537380721804173828f094e006c123873f003e01ac093812d06e14c9646b890492d7141c25642199ea63aec992896b004a4494889933b215e12f410c53259d764c949b953759156243a9b9d11f2242444c02484bf224a4dc624a85430c1612bc46a936d8cee22aa992cf53264a4db29b7c6990d3a1e6c37a536da2263aec89084c7004a49349b28fbd215e09d48928049004e182c25788dd023220fc030536b87661d8a9b4c0b709c54d9e0108246a6cb180495f533b85ce4cea972d2e506e103de28184ac81e303dc00c80f0a6c7071480d816f26214c967a98ebb222612cc99290af0996449410cc0250bea12540138219223e0b1499c884125ea01f47de816f1232406a9a0c44d11a14ce62a1867710a508660248495004e030c6f38de90a0e1bdc2568fbd11aa236446e811910ae23fc41f806101224374984901b015a059c10c8824a613212c0e281550b2e0064984853ca65b059c98d53258996449475d932512d600941739340a64b009430086f70122437417393388187444c99280250186471485780330106082c17690dd033a3ef4018818b203602b40d2911f265a0574027936300da044c2769125019e468444b885ca6c74c9401280c30066020c17690dd265a4d769ae9124a6c3243c2c8535f9082463c9a1c50709554c960618f53004a449433b935f264a4d0c01790aea6bf44940618039004a444c027932d21ba4d74923806f0bea1804155912105ee182c25d8b92a6bb0c1433b84b309924484363860b26b71acc49c893b1122235c8d09359801612ba9a1c0c300720094027932d1bce37a499290af04164d5c0468303061a0c3c1589179112601ac2ae8269065a0cd49a18222a6af013c0f481cb03924d564ae806aa66f1e6c34a532580720b9c300828f266e129a061d113018600948e290af04163aec0ce8fbd0052062c80d80ad265a12540248823106e21ec01291c5215e082c014934f264a43748de826d09664d4e08c8060a6a30ebc39f8370a69f0bb48dc40c3818644929a6c0450c02129a061cebb1ea625ac0ae932d1d763d4c8898677009212540618027004a0b9c857820b00fa4cb44248841112e208c15a92ff10a6447c0a0818f20354d2e410881f0ef31dd43e4445188a21de43e440c39ea63aec061896aa693132c5c953258bb217d411182752241030e8899325215e082c0128ebb004e4cb40ae9329224209d40618fbd008601f442488830446176449640c3897e09d40248495004e4cb49a48221224a182c25788d511ba209441f80c300c14d26996815d0aba211403e53259d7625ac0129325224a4d0633b9340a68f00cc041532d849a4cb29a2c86d09a54d0e2ec8698a6731b9c14885f70d3e0d1c00d87a1240d4cb67a9932d004a3d4c15c80450c024ce42539125057e4d0c86e804f051e01ac00d873f247d4d0e15c82bf0cee43749a0cebb008a009430091130092125425184b3223e4ca4890860b095e4cfe95988d4a67b150c2b25179825a45e2988c54326214cee37385f70d314ce615c9324a66f091c00d801f0e7e48fc03553358b224cce48988d8a66317f434e8737094d4cbe39b87aca65b0b14857532ba31e20da994c6e7264f17d434c5325808a180434e8573094d4c8e26f80bea63b24cc4154959815a05ac0a24025804a3d4c8e68959038a406c2a780251ea606e4891931d10da19c4269849522254c8618182b08217041c0858022a63f141c2c8531d82ba062c0ce901b1f7a4c6e0568144a63300ec03f53178f021b5c3455315803a01b2989c20b05614c462cc8564a61f128439d8604a61b00c411380d526171764984c4e5094d4c1e338820b105e23a24acc0251ea625648e653058a7a4bae47e890492b325648929123260e1b0486e80251ea64bac88f866f0316067480d8fbd0a9202b49825307804a3d4c97c80251ea647344ac80251ea6444c24a912325d6447c892866f0316067480d8fbd0a9202b44748871028a19bc889849510a624ac34285d9120222ac49c803f094e13942b2930521ba0c142c386b4a60b00fc8898495236a42bc018820b260723a444c882f0562011c181808ca5d70094975530192da0ac297dc8531202159297cc15d239925b644c88e892b300947a9824d857246e2012c96d004a093488f9123224a1b0486e92f910820b340e292f520363ef40b7895900f94be64b681b9038a4c0480d52f7831247424b6d123049a447c01282cd224a19bc36090dd25ee4bea456c6fd04e222b24a6c6a7095d009689182cd049a447c03b8de71bd24be40dc81c5203605bc9808841129a01f47de8025004e00bc4ac8ebb215e4374027812700d625b41499248a603093488f816f22464bf63389264a5f3093488f912325fa437416c92f925ea02447de8ebb009e00d4093808d00da01ac8929113060609a42a1866f092a4bfc454892b113a))) (q (ReplayFast.packedGroup 6 0x1c729fbc20b10494fd601380291ded4fce08c80cea7e312241a353ef807e46e48da82ed21694fb642988eaa7d702b42a49306a7d30b1c36886710bbe4f9e34293df110b221449a53e5a43a19bc9e953e391d6136a9cdc60127354f86300892c8c43188411153df8416088a9eec8d711dd447e0498024a22715244554a8f812e0096012815d151d4376272853ca0d30a4c141822901660e7280dc30305653aee9a28148951f47345474025951e00948e64bd3a6ea1642012d113151e2f4c0c8901b004a41a40df81ab223e167c2a4803b1d76013c2838591121e244443488d7028a002425684b30942471c0364ebba2263aec86e8a8f092a2f4c0c8901b004a41a40df81ab223e167c2a486711156243c98f5123803a03ca86ed123151e0094834809b23720bb486e53db8ce20b0434293d9926622a29ebc25f04294f563388852a7a7235c46f53d18ce222aa9afc4c926bd4f3e0c891cca78319c416082b0a5ff19c4158512580663ef2890c00f05613ef60cc80809ea70e943ad483d815a20ec942883d104d37a605693a497a73ef401290691ea6447c97f84ed0b3e444c6f48a8f007e013c037806d077646f404182370bb2444c24a802520d2167c2a182b9224a194c9e090dd279e448c9af868f22420a8c30586c704b20c145e953cfa316495499e4de99bd24492329c653055537a60129069096637a446c81170a0e23fc29e53cd85da020a9e5c8ff11b14f2626993c7920e4cf29e2c0ad0a92033c42f88e8a78717b42fe871ca5ff3aec7a9911f25fe3ef29e0ca8f01060bb4891866f25f54efe48384d2a5ff4494547803f004a41a404d808321ba0bb4891866f25fe2404276933ca6c321a49b05299a53201b228ac5270a2a12b27a9ca8f1ea6406c9dec19923994ed62fd82489ea73d4c88952ab8a0e31727a9cfbd1ea63aec0568a8f007e00948348081009e4ed4250806d2496169428381bf0ade47b40808ad4a15f235c4354f53815a125401290690052012495590dd1ea642bc10593a5275321b400a52ab804a4aaa7a9ca8f1bcf00fc8da4a8fa7523d4c0129069151e05cc7de8161203602d40bd911f02ba379c10b939f806a13ec37b80ef01ea1cf4095836e9743141c5d052cda4e601f28c0c02f058a19dc8c04a8f951e4b34889537b873a04ac95a410d821a144a966d1251ea6379c01793a9058a19dc03e8841231e4bfc6f4924d223d462e337918aa33b082c33882b50562214c21e854724592a3e7de9113004a46740db802520d2447c2cf8543224a4ea427685651202463c9cf8de922464d7c2e1912109762a3a8ced19d1f794af614592cca33b444c9d4802520d2045c8ce912326f6444c2838039224a491c250935f0bda13cc89086170a1a12ec95e537b804a41a49d48117233a448c28385a5224a3d4c6f3802f096637a426488d511b244846f688ff00fa14fc04a82b90eae4dec86e519da75200e48928f531bce00bc02782df0cde01f44208845231e4a146f49247094217642729245019e1aec36080a9224243748ce8022a76b00948349125274a21ac46b8de9896613245a291209bcf4ea48578037009e3d4c01290691bce37a4889809521ba46149d684b3276a04ac09185a50a0e4ee480d93bb816a008c108839d039e0c3c04653b982c2153c0df8591121e244443488d7028a002425653b5a2264ea47a9802520d2025486e93ad051e00dc9da91230c020b9c253801b0e7e4ede1d88370a76b4ea47a9802520d2025486e9185099244847de8173005a12cc166807d1082463c5a29124a76715949d8c0cf275f217c48553ad809e252a8c2c037009e461299ec59f26794eae0ca80b502b14ea67a9802520d2023c75d538d81ea07349c642318462008a9d3c8b70df94e960df854f02894e8e33b82b0a743015402b839ca73f19c497f52d3839e4b4a9cec0b523a215f40ac81cf11a14e6e173801aa733007c1245397914e221c13e539389da4e4a4b0c19512c14e5605680cea727045c06744fd8f4213f42be5391a6d21c729c7c6010ded4e361d88136a70f16742b140c38bea46f2012c0c3239a00929b8c89710554dae179803d010d4d761768084901b1ecc4234219a50a21aa012c025043220349ae935ea6c71ccc9b5535f8bea491a9aec80d099208625a2c5072709203610c8b45024a013c4069125224200e403791130a260aac984c4bb0a0e4af63058c5a968b0864027880d007201b2576c0ed0e7e03ba406c2191ea62bb488f84b32242203488981271f7a06042769125167f141c98893252709203610c91131ea62bb488f930921ba12cc89080c3004a379c6f4880d215e00bc1688b3f1f7a4494305935f00fa05bc95e901a967f030c2a18f53030213b497a8847120e4d8c2b2859703fd203601c804f00d618041418293249202340fe81ff088e123440a880d0d292bb6012930921ba448410c8f53018600e4889850726e2049c034812d024a4d7485782d104de4e1c24d84f923d646bc5768b3f168a18d43ab8b43224e1a449c5c5bf0af54d76889860125d20dc400d82b926b94e261d7836ea6e337a46f380c304324c2401c804f00d64dc4857802521ba3d4c9c3849b05ee4dba9c3c2d12226009489080c3094e17b430b857d224a1a3434986c72707182c5d95371809e0a0c1499249011a07f40ff84470b7e1232984d1212612) (q (ReplayFast.packedGroup 6 0xacaa0bc84100f903dea0b8dbd1b7602640498097214a3a848288035024e013c0d0819f21aa4d5c95a806d011a43348598299050e12cc2a1830f217a0e7424a936d016619dc16488d50222477407b54179b7a36ec86280990126025c8528ea115464142a0ac507277104a60948483040d4fd63db8aaea5f34fd475092f91e72024c862541388fa07f297cd2f902ba24a29fac15d27ea473479c53f5a7ea414497c815d1b7a36ec8628099154642929fad3f5281f3ce404b90c4a7eb4be49fa8ea1006a05748e0807f219a43140be80a121660ba485253f5813a43129aed35d21a54be69fa92f91e71502e1c28134a7eb3e9c0ae816702fe05cc80290b320a24fd4852809921894fd60e2847d1b7a36ec0aa815703fa00741e490c501263a849f7c08d061a45e29f2c67105694f8e02484aca7c301b4037810112b94f268e68dbd1b763ce49e482b927c2025c04990511d424354551804f0cde1afc7d3802d00fa2124420884322ee4f8c04681b9038a40142a7931aa7c70c4c1818331065e0cb435a86b3151229443de87b704a648061d39200a7934f249f186bf21a94f8e9f193e50cf202340498ea1059a36f46dd8a61012e1bb48288489039607244ae833ea7cb013c0498ea0a7c736f46dd830d061e025c04990511d4245e49c0c03927014f8679c93c9813242929e2c667142d097e011925104be0e72900c27d0e8b4804236444388861d129d9c017003e092a9d3c30505654bee2a188a8a4f3197c8ed84a4a477207c40e872d142d46d638b83970c3946763b8922c887710ec234506b89b6488c2c74fff8a8649e27f8c04527c13efe24a93e49f2b166c26d4f0b8c16363a417c0ad105e23726c7c64b1b1720b446d4d6b8f6e32d2678c5b30d92136a48ac85312561a1a456c44f11a1212e0c7884a9113063c2bb469f922a222212ac0250996095434f8eb909663aa424a85b9012e391467891c11d7a47348dc819105da39cc75f85490ce222ac47688ad09b533c67548495012e391472e8cf11d7a05dc27691b905da3afc3388543279133c608b85b9012e391401f85051d7e19c48e691b9236a05740cc82b91d3239cc01880ad115a136c476923310ae1a1498580ce915b1afc760483d89fe48ea282c6e7007e0bb42fa85048d3f009404e8255804a33c412a8eb91d523a1c24a91c9239e4d3c72e8ebd239a3afc2d684ed02ba062c3388e730a924bea282c087094e15cc34f425599e2095428291c920cd14162598025092a472482b85a123724704176906b20de141441e93e28a0b47348dc819105da3fc4837854927a90956678802504aa3eec83391cf005244548e685ad09da05740c581192766406212accf1004a012424a84b3007e47348dc82b90a0a415c6c58d8f1f2a46d4176802902324124837820b0ce220f46b584db11da23ac477923311222094455918f10761a1434382b5056202bc05584af00c217342f0876b04aa10f44564d6b82ba12542d6906b03323fc405688251046235442a93f4907b1afc8384505a39a057401f91cf031616849e288ed11d623bc42b8fbf0a0a3eac8048029023213b49ca45058092463c25685050e9212bc8e6818b23720ae40ae803f092a4d3c8da8f0b1ad63f0c9f790210052046441e4d6b912248cc33886850d0e22ac2e687230ed615247ff8d6b274e46727dfc049092a3efc86f901d0052046441e91b521614f168e6818b239e057426d940b1e163eac8048029023213b49d9c549015a4eca785d1cd031605740248495269e4f147e193ef204200a408c8f0aa78b19c435f8fc5023213b481180292789502e86f934f22561afc8964f0b89da152441e89050ac933c601284cb096633c47858e451d7212542d0940b09b623b4a078ebf0bea1bdc75e8ec12823150c9b6540fa46619c416686851156176437b940d8a863af2a05c0430d723b0433b86bf1d7e17d437b84a728163af2785c0251e16012424a8cf1004a132c259911f00861684a0284db0d723d6c33b86bf1eb217d437b84a71eaa502e27286950efa150ca04c4d3120e158aa00c74b0cd1460637386989a4717d437b4cf1804a132c2598d2319e2391472e8eb91d5233bc743802d092a50048c08e7327fa071476085070cee5024256800b008e0024981808d0a860c0c75e82b1031e46a442588eb0b7e136c3648ec2a8133b040168cef19e223548c78ded11d601f497a84db02ba3af4364884b0b7e3b0a8c0c495005a059c8c0807d280f37b44769402a8030ae416682c51d7e3a64905c6e70bea1a7c14894012416006a8c0c6b91d821afc3648ebf1d861224a008e990a9e4602a00c29105ce0d1a9fec5a100494fd625685150a3e033a691c0251a463c2e0498f509a47132c0128d2301263d02691c02501263c7c77b8d211a46012424a84b3004a3c2c7ad86770a0e12b49fa85a111aa463c9b688eb0a86136c7aa86c9109616fc7ae53f582ba063c7aa84ed277f4c442a193be9e173bdc08c849527ea12cc0128f0b27fa5004a01804909665016475918f12d550067ad86770d7e1b247ac8f5d27163d54276816b27894e2e3cd938aa7fb3c2c77b811927ea12cc012815d036a4ff4a0094038b42136aa00c0ad0092125447688ef10ae20f40678f3109ca4ffe02285fb094d4ff635c8f5b0d7e1b247ac8f5d27f717d499b5261a4c2034a9fcc4f909e6) (ReplayFast.packedGroup 6 0x480c225842e8e531db43c643658e520d92a60c73f01d24edaa5fc731278952f63938364a9771c841b154b9875a52de39c836ea96b201c1dc919ea9671d5c7be54b1915e48b298ec67104164c7434254af8e5a1d7aa56c6d11e9150a609c9428a9571e9c1758432a7d700c49f554a98e5e46baa53d1a922ee0acc15784d1001e05224adc6eb12b552963c6891f12a91c963928224a9471e7c2bd54a1875e1cf411c8372a93f1ccca4f4745874e1d1413c549f87661d92a4ec3b30e660dbaa4dc73f01d6481aa4cc6e90f3a1a6aa4bc44d23c952563d3869aa9270b3403e54918e6246baa47d1b1237601caa46c5490786516c96593a6a9170e5c18854898836123aa43c03328ad52160d7947ca907082c8d047a58f4a1c72a40d1af040d51f601e947ca8ff00f41778082a4e302a4938547d85de021a202c45f08094e9e33b93a6a8f7202c103547987620db20f4c04f25b207a404654778b72136aa3ac3c30cee49fa45dc0ad10ae21a445d80cd28e7050c0ec8402a8e313b429e546fa52a159aa36c2db00f94fb69f684daa54b005c9524a0f941e50faa35c7b7197151a635989439132250aa33c5d10c2d5196030928f01994cae9958060a8c7013c14c828724920232202c7850809498e23e9262899b133400884cf28b60f0ca30c86f28bf225c15a545d83460ba403f545b878605c40a441c38172070c0aa5459875e0db2a2bc1a300fd51560cf84810865514e059812301e5279e33b89e68bff17fc2f7871ca8a300e425246158f1219bc43f45cd876203a409a425384a6173430a544f883a1eba1b5c2470036084c1b5871ca89b19c416583c309a622a443688970292003c9f2544b85ea021299ac4bd0092141c99a84aca89315240b28144a88f05f42cf94458a86464aa21d2930d0951062649246a87f0124257543d8efa1a0aa1dc447062150e62fb869689c702f4271489b913601f239bc7370a0150de1e08303056d50ae3ce869697bb025c7cf49e78f6e1ac21e2c3c5052926ce01f84a6818f50ac4d980c7018a2f724d9c9e7136550d61b089b093cf279c06589f6a867005c9cc543180420922a17d39900d5448e01a912300d550b601c84a6a85726cc53380c9150150a62b687370f51509e22b87c6a84b06bc043542380d219942655421a5e6503e02284a6a44b0fd41fd83e917a9296652c8c8514ae0f6c52d4c8594b20f7c1f28b6c96ff321459c862916692dee056802d0292489403e4b6b86a62dfca078b7907da295a52cca5916d60fc45bd540f96fe0f9c1f28a62a1a736cc04f8ce8972335441b08da896ff0d541a98b7f16d60ffc52c44d986aa0d4c86944d589aa2eb426b8b9089ab135426c8b94a6bb141c7a152f9834e10ba936d26d17162de41ed8b7ea4db49b45bd83e716d949b61f083f316d5319e0748c668207040c07f8022a403068427d804301e9461e0d3879f0af1434e0d384810f3e10b2866c26f16a5089e1378361044d04260848022a13b0924381837098cf1cfc1b94b3385c20b7c84e4ab7956e438c16d90a6956f0b5416890b4945b10dc18b8251240128865108a2d156e281428e8a0c956f149428f8c66945b288462c8a030a6e317a510ca2d156e28642998a20956f14e429a8c96945b146c2908523145929e618b8251230d29b655b8a6d07ce29e231fc63f16653d4e13b826f1d453cc616c82d305ae3cc2644c7211ea53216321862d18e52d6631586410c8a2d62076c04101d9320625d84c1098e3b12508c5070b4212d462c47bf94221efc640851f0a323222640cc850a56325a3dfc5310f7e1494640463fa19a18fc322863716a918fe8668b5b0c7e3302866c6410c8e18ec5a94b3396664334636863d18e9433631c864318dd2cce59b8b390c6a2cca859c8d70955429633788529d4305bc2a48144913746942b248879136221a6ddc06d00de09648cb40f79b76414407b90a50142431207bcdbb20a2503c862809d1d4200cc0418dbb20a2431497c940f013a3a84a0f90d301ee43342da82e9216619c43c4935d0a8649b4269541f80664f32a0ec9010acd503e6dd940f20a1506e0cc80810af60064456c159115a0552802c1af1f4f0ba404240f79b7641448628097013a3ce47508033010206648028dbb20a2027475080971e7202848528033279a434c33880f71f4e4be46f4854f26ba4d126ddcdbb21894e061dd82a690ff21fc03e52fd88fa0d0a971c18f02a9435e027806c9b774d7486a86771b7643342a180f71f4e4be42698907279136ee97e8f39013242940498ea11b7a36eca0d938128364bf479c80931d42435402792f9024a168485e85130a0e2a6c0f885bf011a435c43292e2a8374bf479c90d5031e069c80290b30a9e0b2433b80f71f4e00b497c807d1082214c9aec495217925662a48958a5fb4314a0d8ea125f2027c85292fd219a06949ae52fda8363a8404f90a5239a46e49a7818b03464bf4869541b81ee3e9c97c803325b64334040818b0346401485983c3246245dc48080f71f4e4be49e4c4ed26214bf680290b30a9203dc7d392f905720f0c338923110de21b444b84d300264f9207bc0f7238243342a1803b25f2166486293c9035206440ce90b3200a41440df80a1214a4f3486987890ace4bf448053c9a39a03da33dc67f0cf650229aed3c926b903de79c80f7218950661e188e91132)))) (q (q (ReplayFast.packedGroup 6 0x243ca7255d1878653faae7c1632a2f0f0ca8b55cd816a0742ae5c3610441175e10985d6ab9319c41608686ab8f225c98955c58f12570e3378686ab83165c26d55bf906a254aadec7b1103156ee2a7944cab73153c9ba9564ab6f152485255b5850a136aa45c393291556ce499868aab63153c75d52b9870a4ae2ad7c19705f156b61a98357049156ae0d782f8ab53182caab55a7814243ba03fc1a900fd569601a8123016603baad1c2b9253956860c98158ab3f141cab24111824602cc088559da8ce31c2acdc671058e4c4aaccc54902e25132acbc6d10d7e4422acac5492ac1564e0f08c3eab231b3436f916eab1f113418855578cee555aac6c54f2149562e22a84471035560e16989330ce2560c8c4558985ae4aeaac3c7830d0d56162708022a3130b048c4531b82be4c6aac1c89711064f7c18d9312aaef1524abb5581860a1ad248ac66f0d822452abfc6710416214c43d8224aafb0da4215557b84960d6c06a5579801e0352abbc1650ac955d608080b902a94d162a79344aae7253cab8c901288d0a1685288ea848b0a14122556f81423aaaab6c1990af955ae0508f42aacf559c76a4867822a53ac0af80ad10cd55a615e816307864e9c9659516aacf026c8425565837e153c2c855638a9e4d14a755257a88e1e2492b556182c65132458c8b11051557e3db8c4eaabb02d40c980ec97a7150c2cf8bd2aab7028479555598336055aaabc3050d6555560bc817f1f310906027803724a108c61208230a6cf00649b3555386a60d5c1255551a34a01f2aa7ccfb011e365aaa6c2c52195552e2a4816f0acd552686193a322b1551e23e8432aa8b07140ab5543aa8605b40c2903eaa87408c0b7912caa8305b40bf8e54aa7f1b24a9ec5b709b554ee16290bcaa730b1416490b6aa6f0c3c0e5808caa6b120c14d834688cf072c2335533824e4ad2a98c33528c554be175952d8f4e1a5aa95ce930d923a52a94d08b03023e6aa93c2eb29294e8e10593a2aa4b05ec99e55238d8a136aa90c2c520a1547e73094eb1ced547616290c4aa37153c4295519a6723b5aa1cc6e7287154261469508aa2f153c0df8146aa2b0d641aa8158aa27153c0a45511852601aaa87c0b5032601041b480f4a23b013c88e550d8eae1502a85c89911e954261b3801aaa0f1cf41b754018e9e5002090c19f024207f2a82c823106d540e47388eaa83b150c4a7941ca987048c95a54b988fa0cfaa4dc101026552361b4801aa8eb05c4a3a461585c21852113c031044d29e61d38a78a8b74834a615225857a5232642d22519092dee0b38b7a919f0e944674b7f8a92516a266c01309992cce16c8b3296b32d645bf45cf8932173a470c49911c102c61a880b0a8a700d4a2942538c4e094a8c3c5bf230d4676220919ca46305ac9184417882e526a20cc41929715406402850ea3d300fc2504c678762319a270c75109c10d3e39791e8869b0d341a794ff8cee0ad2a7ec47d068d4b96972801aa9f719dca2f54f9831e15eaa7ac7a72335539e14b8072a9cb150c2c854d7858a4c0298fc5fb24854bbe3d9801490bf217c47a52dd807e01fa93ec19523a149d625c943ea337066c2be517f831a0f240e38152a27744ec03692ef00dd44ee029805122f22574039513985ea020a893c1a925b10a7614e9126a26b215c067512f8b4a4c7a88ec03524e9439e093894a9ebb00dc8bf4959877e1d8a14ec29d1eba256404c90e69d87072c95e495992b23b0c89a84b722393b0ea6b8ec31f8f013c8394959853a3d7404c90e7227616847e384db11d6463ca6b8ec3009e41cc89a8959223941ce01c84c923353f1ea6b8ec30d8a1afc7e39138a04b00d496e4fc7a6be44d24accb4522750a768128959053a00942598fc711da136a812c0250b5a16e4a73912e9f8f009493e902520e63f1c43494eb29c9256614e94d71d8600942648958a0e749f481291c1225e15248e48025223a41cc2d684950142439ca7a913aa9cb240c83994e7225e539493e90250a9247348e4815d29ee3f1aa72d4e70b5a44ba4acd1350dbe1b44873941f22710a764ac907329ca535c7619283223a009405090e7283e0a7489d86ed227244d4155860b0d7e31c24acd1cd29ae3b0c96d912f004a16b493e90250a9200cc0ae819d1f8e13b42b2890122ee25640dc84a1248e46e439d85010e2e137c0279283011a008c1148259042953de2768564a9cb009425a911ca4fb535c761803324fa41cc0408025223a44ec0cc94e5092a44bc2a194f50142439aa7ad4d71d8600cc04182b905da44e433b86bf214a24ac475868509b617642599246a9e7062c8e654f18aba224a06dc0db004553be2a18566a9db20d44af878ca9d7057c6f454e985e61a729cac15f2729539e8e79072a9cb06640c5912f0b6a41caa6ec02b29b9538e398875ea9bf12fc7df54d7a9ae44e402c80250126027404f8f5d20e600fc93e91cf2372409489782b90ce244ec35f94df12561a14a70c5d904aa46f2a6fc549214a125488e54dd84ea4fa2a6bc0250126535aa6dc043125953662fa84a2a9af3d7404f91b905da439aa6ac139265d534e26e850ca9a3150c42954cf896e4872a66c4bf2439532e35d8684a99301bc32d9440a97710549a048cfa976233c6444ebb878619dc75d54458b3642944809444a98f02d40a954c5830205fc75e54c38f8e) (q (ReplayFast.packedGroup 6 0x243c488886911ae5b940a2575380660e3c1cd9463065a020aba8c6bb24ad5d3e79395631e255d3689290349a27344c688839cae971edc6545749806e5aa2ba3c2c31ea15d161618024ae870b0c690573b8d8a5cea9c1c6c527052f4e33b850717a55d062a18f2491031ecc440573f8b261edc796912f1ed15cf6099806aae771b247c04d6b8f8e3e043648d6aae6f5cdcb9cc6db1f0d5a0eb418f7eae6f51dca9e8f2cae6b3bfca758f26ae6751e40395731809e0c3c046844906895cbe2d29414ae5b412c5a29054ae57044c29e56938db654f2b34c20503fa1a642cb815d0d7259a2b2dc1c52d25485e382921680cf019cb2d5729809e02340f78344ae4f593c7c856838cee5a0ab92c4890b7e081a95bc209256d4deea61937aae471b1436d909aad570bacb5557218116056ab8fc8430d615a6e17586e92d355c762c493849b3f025c0dc8f9b127e367ab8dc5c10f3a06d2b8cc04f011a07bc19f5717abe2071410285c12e2a056c380877708a2285c40c571582b605540c683d0ae270b146de56ab8dd25aaa6cfcda11b3e4b4c7fb57118f4e5932b87d163206a5c3633b9644ae173f5c84190c522be5474b84c1732e0f01f48c193a2ae0b45747eb9083218a05cca4991832b351e963cb87a4ae07066caba56c1859a5b02b78c2cd2de15bfeb7f817302c23e2ab80d0812672421ab7fcff302ce3e5a8fec70923f9298e1f98a62adfb013c04683452df70404b71c3b702655a960cf8369085113d6b5296e31cad02de27a80b701dd5be65ac8c7518e218c459b56f79d0e0b6c7415541aa8239cc0b38e5cadeb050c0a3800f09a20ad2b79cded00f959e621080f2aa1b16dca86494b851e4a9400d894b06b659e2b78c2c5218d0a0614682810739497e0e383c92c653a862b28ea109ca497ab77c5490ad15bb646b8892add70b6c0125697a106555401290c52d2e4582b74c4e50aed53f60d3847d05d61e9c219952f294253f2b73c397070a04ca905c2e724155a5e1b09696adcb00244b5405b8442002402d80ccad8b0b24b6256e3ad4a05fc74356e185920092534c3f314d15b7e01290272546545ab6ec50f296a081ab6dc59b0b4e3b829c8c5b90b6e3a5227ec4fd0afa1e4c9c856d98292003c15a56d791da21f411056d585d61a62b69c3c129fd5b460c295511ffd5b3e0cf847d040d5b3635084aa9fff1e147ff56cbaa5e234434a56c98f6e3262a15c2eb28555b1e16d80f6ad8b0b1474c56c3858a3a0a209c41301e95b0616290bead7f0b1482656bd8f1e1c72b5dc7a70d395ae60b79034ad6f1b2477556b596922d3c3ed8b28aa5b1b9ca9656b3ad0a4a4ca9f5555aaaa0092b10c3592c415ac60d6963ead5f05cc03e56ad83264742b55c47f068d5aa61a983570485256e23f895aad4f09a41a356a582e605e472e56a382f605cc731561184ea4f7aa00d4012c215a868cf87630e6215f2b08c24906a65842b4fc2e303364d9c0aa569d82da0f0c9f2800f02855a6e23f8342ad331e0cb4bc461080d53c6a7893deab7b1bfc384874d2b795a560e2815aad2706340fe569181263b929a5c18502da40c291dd34b2476285c38087c8ad1f4554b46d339030a505ab45c5bf10955a263be842aacfb1f2cb3e86cf22bd5a1e2a7816d28995a163c195c2ad07153c980568185c6542292cc47d24b1540ea8192d6a42b10bc90a8428acff1e04ae155b3ab662122b3ec6bb0d7a4582b3dc9070ad1341618192d69a073414681839cacf3044c06b56778cde1af43415675a40610b2b39c17f225148469088fdeace3150c2b1566f8b66552a491c6bd0cde59b228ad18f0a29094e4918252acdb1e0c0bf887eacd716dc36a84daacd301f491bd23709b5570e35e95c2accf05fc03e566585c65232b31c16d10fd598647692332ca9594623e9650acbf48dc03e565d8e961d3440f565ba4a245e2b2cc2070202080a2bcc579040e524441056578a0e5392b2ac66f0d7e1a1ab29c66f0d7e1a12b28c2e3068d18560c28614ac9f0f0c0b694a7282d59360cd857aaabb0da4aae45cf841e173a9cec1952739592e0ca857cac931384af8564781263ad2ad2c11109bb143438284dd2b4a514c0cf836eac8b059ca8d9416ac8732540fd8c34ac831694acf563f8aee58ec2be5261801e082493054ef8b3e53bab1ec3c3294d58ee3cf85c6ac73023c75656378606566ab1ac209056158ce0c78156ab9b02ccae65631834215e2b17c18f1ced58b60dc808cac57063caa2562983021e0443f52cf812a4b3ab13c0911da958960278f5cac471b04369915eac430d4c079561f812a421233ac6750a9a214ab0ec6a30b1d586e80594eb1f5958662a894ecac2f024c75956158126025c742561385a242fab08c3ad0739583e04b9060a8af00f4a2b560d823205ac067560b85fa2e52b04c3c3274d581e3be842cac0b19bc3595603a4aa1a2ab00d29309b54af68bc92bd00d5515e1779456abff152448a55fd85ae1e2434555fb846603c2afcc3050cee082c98055f7a57a45e403955f58c16192aaf9c78902e2159aaf8c1c525c557be4779402abdb2d241938c3eabd700dc0969510abd3096415155e789b65796949868aabc71524a2655e1888e1232aefc04912d5577622f9088abb721a49d255d982ea033aaebc66f1155547e7de8e76a68b39dc9a2951eabab112c3e355d3a566) (ReplayFast.packedGroup 6 0x5c16b729770ade73d8c01c8f27009e16a4046929909665bcc26d86b92e765a6c7ab97551e26073c0e6895d2dfa01aab79c5071dfe3c9c08b9299096606e447688eb10ae463c472896b29ca00247ba97712e3a0bac7ab563f860658fcb798f210cee4c4c26085b9112e23cca9156f38d8a0c0c3059468ac7f3df47b1867706064c4c44b88f3112623f446b9285096a3c9c2dc8eff09b65cec25a8f27022e16e424a974f0a0e4bec4b5853d1eea0024272879b2ee2466c7ab4c9b90ee326cb1f5529aa5203dab1fcfc701ee4c2ca94c6c52a51326e43b80390b123f1c0278c9b2de602340dc963f0d8a025c7cb907b127e3fcc0e781cd27c22574259806b1b3e044cb7e94030d1e1ba447784a720fe23f4272950cade70c0cb1f86c527465a5e2609768ac7f025c83c4c9b9f8e162443b8c9b294200e4027808d0372025c8498f9b0b42141c49f8ff7039e07344ae851300d6367ca4d96fd07620bac374906d0b8e0d845f64c9b8606326ca50c4b70d8a4f9c5a24c9b805e025c8498f9b0cee4c4c25a8897109223cc03e953f02ba05fc84b906d0dd21e7417596ab285611fca50843290ef21dc0278f351f8e3db42c48f6f1e463bec64d808d03723d7c30580392e5a045c25d8507168a1694af788d511b2150c44888ff12263dac9d1853f0b2a1d5c35497791ee5326e7af83032d2d21de7e38877218a41347d190b9005a05cc5a296f311a9230633b88491082225c8c7970490ef16247e388c1193658fc43b9140af0b24fc8134877805e00e443b578384165e0443d82210c4e0892bc0d1a911ca0ac4bbdc6af0b255c7694c8d9f26f201a42e389dc90ef013c83a85a51f92045c0b9808d037224fc03e9027108e073c0e6887712ba079c0358d9f2dfa0bac374802508c24512b1fcfc70b12230464d971d210a013c7cc808d005e00e494c8b4511aa37b497a908100fa0574aaa963f05d6126cb5d571d8b1223047e38c9b2e395de6374969b0f36009434a83610bfa0dd4602572d8556186c035838529355c7601c804f011a4a6425981b9005e5c747ec8b452bde153c46a8f8d1bda073c0e6807d12ba55541758d9eae3b00bc0b9807d2e3a210264dc30d0c36326ab84c79b1031326e1818c9b20ea5a5e33b93131126235c5a24c9b860600bc64d97091f91326e181802f2d2e19dc9898893112e157446b884919365dec03e570ba31e2d1625d8b44ad2f182c0458add95ba0cc419b8acb03b62e1256ecbb315ba0cbc0ed8c4891833f1c8ae8fc7009e5c2c04681b921063f5c0b9802f007201f449f8849108e40cc44b88c110ee073c0e6895d00d6367c08996fd05d6169410594ff0dd200940f383e12d2d5c2e01783032e1551a633b946927455bee31c8220abdf141c89793332709326e31b864527bd16267e3866f19360b1caf786bf059a3ccc78d8f39092a12dc30585b92a4623b447988eb1086463c35893850b12575aaf7c2cd1e69367e03596fb067d326e01c8fc7193603dc35d8d9f2bde3ccc78d84b728ee23acb8ed18f16895c16158800b243957be35d930b2a5312dc04b972d27cf235caf7530b812e412a6cfc6bb0cde3cd48268fa3217200b40b9807d248a212442085d91086463c35d866f092a182c85286b1094612ccb8e4c9b8cde3f1c0278c9b04d20a641438d9f0d76177c9858685125624bc49a91772352463c2ae890d24e64f9c04692d32a5257d47868ef929d63c82afac4b72be954a6017807d04465bfc00594cea7cf0c0c989530b9b3e177c35d8fc719360a6414382690cde013cbbc808d03724b4c9858f0f1e463bec7af854f29d621a4487912ea61700bc9f34d9f9f8e326c14c82870cde013c98586bf1b3e3bfc7938f63092a5d3c969808d065a0ccc19a8acd03b62e1a6cfc299050e013ca948d9f011954a61819529012e12d483c530b9f8e326c14c82870cde19e40278f6d227e3f5c01784952c8a40cc969808d06065c1264dc0390cf2013c035806f09664c2c35d85df2ef20234b7e810129361bb4bb5838507060ec430d81d119365dfeb29977d926623cca014c9b8bbe12ccbbe8f231df63d7c2d2860b0a0e324c64d8bf10b86202424d836123360092bbec5df0d7619bc0178685125624d48c7927300fa5dec5a29074aef705cc5a28fc8aef30c0c2ef86bb0cde5dd6342892b23524c4a985c039009e01bc259806b022619bcbba96fd0d725de49858f271ec616e4a01850711da23bc91988fd2ca614f42ec84e528594c2e04b90792806141c2d088ed11de48cc47e9653261614f2bbccf6d210644fc7eb802f02e6141c2d2807d248a21142ec88fd21ba50b2bbac67906065c1435f95292eea3c9aa94c6bf005e025c9d1889723522124479892b00fa136cb2a815d2a52165cbbbc77d0af55c167b6802f2e092ace5598a51043a29ba389c7130f5507a68bc830d03d15dc601881752ee12eae5b88aef043a2eaabbac5b927465dcea8584daaee30d84066576f8b425db62838c94aed704142895769aa16500a9f7c47d009e54dc0e293ef2cb55d9e10594feaecb153c0b49763878651861058677058651849135729809e54dc8bc830d2e515d861b08224aebf082c1b082c3044a21ec8d4918f11ca0ac4baec4ab0d5e163a392c17f06c21c9403e575b8b4a5d5203fc2e900fd5d6616393deaeaf0c3c12f57558a0e06fcab2854f02c6))) (q (ReplayFast.packedGroup 6 0x42f40178219009e21dc7e6953b205619dc49f8167037201f404688490606571a43bc03909d10d2e7e380f7092a0d2c02782192a6e3f1c01c913b09d212cc5168877011a0c0c186917900d60ccc19a81fd02ba2b747c78eff0a9e535e33b820b29ad3f962b8869a95bb2b747f282c51efa19dc05684952b62546c7ab890129fa4f247ba551d8d3653f48a3c79d0b813f961628f1295bb00c424a8add1fca01f44208ded231e23b424a96450a0e445e25586a128053f96105968295bb5c1c7894877809e54dc0e98059039204344ae935522f25ca40f781f1061a0cfc43b87cb0b4e1edc37687c7236232e462286910fc632ea516cfc7043200e427484951eda3f5c819951d005e5c321a5cfc701ee3f1c10c803909d2013ca9b913b09660d2c7b1913f1f9a40ac16f802f0d7e500c0b3965e8697125451686bf069528b624a804f043254dc01c913b09660d2c516808d06060c348bc806b066608142cb84db11da2244acd4acf805e5912516cfc7043200e424a834b0cf2013ca9b81d300b20724086895d26aa45e4b9481ef03e20c3437687cb10ef16842838c31167a28b45e544e9809e54dc0e2808d061a45e49aa806b01720ccc19a9716869719bc10c8fc71eda3f5c166802f2c8a40cc9f7802512465a3cb45916084330864274941f1f8e0d2c43b90c720a61b1485f860b15b921de1a586bb0cde086427480331f8e46e415c88772172412c7d084c10b72045c26d88ed11de48cc47e86850bb2129c27285410c462b7243bc4e9069608647e3860b0d762b74a50904c869708647e380f684330d2c274941f10ee3f3c8dc82e922320d840188677228241ec2dc8fc704321b1415c8033009e2b74567808d03720404bc1806b0a9e0a6414392d320592b3e33b91b905d20ae40198303065a0cc49d1806b11220404a3c976b12722b3c5f9858d0d69311e1b083c317b121de7e384e9069608642ef86bb0cde00cc0278877011a06e4080806b04d20a6414392d3188e41d47cb803127d1311e8dc82e90066013c03582690572177c35d866f15ba311c9f48685000e00c4495951b1f15311e7e48025204e00c41b0854f0b4a5e0a43bd1b905720c0cbba41e5995607946234219a83e453489f866f0d7e46e415c82e91f9a41e488b811724ae451c892902b015a53ac10c9770869713a47e3887701f6182c8dc82e90572507c1a58add294242121a5c6c51fb200940188b4506c2082c46a887d044218e411240fb8d76182c8dc82e9057200cc03b804f00b20c4c56e946906120c1c181808d2e5a0404086806b05320ce419d836d189228c464f8c0501460ea407d874906960dfe1bf884e95bb46e4019804f15ba0234b96810100d60ce419d8c4903c228c256ed1b9057200cc027830d065a186c035810115b921de27491b905d247340ae941f1f8e21dc8ae90931fca44c425a85b9092a5d54820912522d254a699c8901279121de33784e9092a3f1c43b90830d7e12d4460d40311da23ac959951b211644947fb487789d246e417482b900663f1c02788c1011a4a64259810100d609a414c828706760db4969810d10ee1afc79cc02514535d6c81948778416125443b88ed11d621a443e8a292b1a3e3a514c03129d608841b0901e82034734019949b02020e141c181d1224a053401182150e2e1c0c2e98501094d23061748033009e0c0c186832d06620cbc30d928300d612ccbb5947911821afc0128fd706c2566c28385a517be22545f881db12261a942ca48c1ab36225c4798877a8ee3f5c012850706c22fca2c4c8c125e913a67e38a2909d23ce479a44e9945216247e384e91ec63d7c79088771eca00e4b7e4877945213a4790830f1f8e28a42748f631ebe1b1443b82b90b12013c7b297470b7200e46b583350d321a6ca93865f0f3a170c7b4930b8eae32c26b5d6ab00d63da42e391b10eab1f1c3ab946a89d33f1c2c48877145213a4a5084e905723df479387550b5234c6027808d00723c9c6cf850705320a1c9698f132e6a34b6ab28c9b90e2245a3aac2b905863d5c35bcf27009e0c3c2dc80390a0e1adc19a8f270b721a6ca93879d0b8635aa35bd6ab00d63e043e385c72ed65b22274c2b91eda3c8c77d84e90b9f013c04681b900723c8c6cf84bb05320a1caf792d30a9e3c3a274cf6d1a6234b4181974507b2082c08b84bb0cee182c2d28b450a0e235446d88d910d2224442188ff29d60adc35986b70a7e14f48ce86350f761d5427488b30b9e238a514d71d14524c2c85c4a29ae3a3f1ca94971d10ee0ae42c48fc7009e431c862904d1f4600e464d808d2532367c51484b305320a1c01285a525a65d548014c9ba09a43141818117097619dcb70860b0b4a2d1428388db11b24ee442188ff20061adc29e87b709ca13b4aa68c9b21855c7616288769453013c04682b91f8e367cb96929905320a1c03484b325a65afc0dc860b2de65a6c2e385a50a0e28a49dc81171f195bce81a963f8a9e57ba64dc79b233521de7e38877193658fc79ccf3329423ce2b1fcc9b10ee00e42c48fc72c7e5bccb8e8f651e425bf62d4804f1e423be404681b9022e5bf414c828725a63c3405694eb0a9e21ac4349285121e5dc4b9f969b1ea15bf677c804f011a01ac6cf949b2dfa0ec41df82eb0dd23d442e38f6906c21d5c5ff571d90ee3f1c2c48c9b29425bceb1f96f31ef9) (q (ReplayFast.packedGroup 6 0xa14a50975522610a1624a86bf050a51da4c0d1cd0322013c839941f130252848204981809e237c25991b905721afca3b88ed2466594c2ec89b3238e4ad419d976e921b009424a890d1fea56ec842490d9e722604b8596f30bbe19dc49594ca91bf473401a806d01ca47a2143c30d061e0cb49bd4163828a0a64143804f11be3c848398f631ebe1b14260890d1e1a06fc0b18f6102ca3e54475867724c9058e0a288df05320a1c4868f0d1e663c8410589df2e8e3d440b183c32a2e4b2ca7f490d828a0a6414388df1ebe013c8398f6309821b1479085a5006a02d401191df06964ad4a61867702565d5c284808d1ec2170c0dc85431f2a23b447588ab11ca263cbbd89a491bf051414c8287009e243483988df012e412c83c8ff30d8a1304a0188ed1bda22445514bd382da134a551c02f058a082ca7f807d078605bc83389df20ed237e0a28299050e243483a9027037e051414c8287217200bc83a902702c219dc16288df227a4994a0b490d828a0a6401a804f016a41cc011820923be0d2c95a94c300de04ac25997570a1202342e181b91546025c825907920ee1b142d08677058a150c7ca88ed11d624349594aa3a0ea42e489e802f0b4a19dc162817b0a8601f44209339121b5e044d24299806a013ca9b95331546257414c93572b49237e10581450dee237c2ec826927be277c43d802523525742143c90d050e051456e94a1170b3c3c79184bb037e58fa56ec04f20e63c9c7b68f130b5212d428381bf2eaa55947ab890f122221a446b896b001251244ef8f74959712548418ff70a9e12d42d085070b22243c48889131156235c47884ab0d42136a4c0d63f2005134e017946c850f2434269828713022876a50849521022d1433b933e93030a1c48684d30c16013c839814509f61bdc46f94670532277ca83945312ba144c187808d089e52847fa80250a0e0f0c60c4287921a134c0279073143a051401a804f0b862b2c14382ab15ba02cc01182150e2e14344c04add9596013c4ae8513061e2b740464acb828a013c95a94c32ed62b2c56ec5c303a226041c8861a943b2434269860b009e41cc0a284fb249a1bdca3388df053201a44ef950728a62574289830f011a11242838a1d03c230ca46fc6f7009e530c4ef88df159702344ccc30d061e4dea46fc1d10892022cb98920f067d134e0279073092a2664828952121063fdc2a784b50b42141c33b820b11be134c98088d712265d724ccc04f20e6025c4cc49df89f65ac24ccc495206619dc2d285072b7124360279073028a00d405a802323be0d2c95a94c302565d5c04681b92ed6142448685c313322604a508f22933312547938bd31ee924360279073028a00d405a802323be0d2c95a94c302565dacbab808d037214242e1890d0c162604a5090810a0e166464949818c1608662d28218921b125448690832116168428386772ba5243604b864d892a2f4c8aa450989f65ac49ce434b850e0a6401a804f016a4b4c0469721061e008c8e8821503261c441e842198a0e324a0a2c04f043254dc0a281e980660d2c0f4806a8697013ca9b975312b9093e9659226828b19341a582191f8e05147d08ef91f921b140279537005e00e489d84e909663e2ca0185a10cee082c162854f11da23cc4758ded1122210c03e82b129fe05740b6816f060604f47dd8fcb011a518cbc0806b13ce07c4a518fd2828b19341a582191f8e093c85c86c51e6642e40279537005a00e489d84e909664004a0180ad02ce153c4768ded120621a403e93c9028a5b0485d81b906ff0234139c04f2a6e0c348bc935500d607241968333066a07f47f28204849f0d2c10c864d121a1b14027953703a6016418989df15960234a318d291a4a06e40e481c5007219dc26094030b423c349aa88eb0a9e45e40f781f111ca546c12789811332263c2c88273086e028c284837e95971b14018804f2a6e0c348bc803922764d5403584b3039209a41968333066a500c9f481fd040a23b47b2815d12061a6c9e485711ec1277e3628031009e0864a9b8fc713be0234a3181b90392071401c913b26aa4d5c25997292e3207c415c893f280623b46f6807d25ea05fc81490190af60bac3cf86ec93bf00c402782192a6e0c348bc803922764d5403584b303920ccc0fe820502ba165ca9188ed1bda0b1403e490d8062013c7af867704160b14486807d1092225c1588303011a06e40e29784921b05fc0b3802527de409a326c64d29420d2a326c64d092a0d2c10c8fc70cee00e45a284e911ae400c2a788de8c9b3f1c10c80390696193427494a1092a24347c6464d843200e47e384e906961934a5089de94630d8460149df892a3c3c486c6770a9e4f4c5a2464d809e0864a9b913b0966182c7e3890d011a0c348bc861b00d609a41968333066a08142cb89df0d8a548c51888f311d620b48c7864d0a4a4e124efc20503a6016418989df2dc25474b784a6da28e1a6a4efc9df170a2b2c5d980a708720ea43618851119a11b2486c04f043254dc7e384e903924d5c4ae935522f25ca40f7830d067e528453646498cde177c342892b125e24cc8c7890d11e64e14324851d09b529b615c86b90062125456e970f0dd20bac348868f23624794a3c802502fe0d845368a430c7a29c256ec66f0bbe1a14516d70b125521dea3194b886973f1c1a58f631f8e) (ReplayFast.packedGroup 6 0x23040a2804f020209cc8a190730072453c8608f67283e46e40f4915105720ba483e86710da2177c105911b0d0a24ac49991a911e6566c9f283030786023481781cf27c212cca3b4273820205140278273050e54dc14c90730072453c89d90c11fa213a425982c5205e168479c893f121a452c0dc837f22a10a1e1398101028a025c83e4273820205148a14101828a013c839803902020a64139828706660d2c7959055212a507c8dc84b70b42426415c89a4869716a40279073096a07741a5900683bb141c25a85a92aca243c488891310d2235c47e88f112d612aca018009274a05740ee91cd0a7e18a47bf434ba08624347c74333828a013c839803902020a641398287016a008c8ef834b256a530c037812b2ed612ccbab8509011a170c0dc93cf1efe3de479585070b520864a728b3d122618b4196c8f109b50a1e7b8915f210e01fc8e684bb0b4a00940c89755206d09ce139804f02020a648398145065a0a1c86a9055200e12dc2d49414850f0cb41398101053200e40279073028a12d42d08507012e42547fd8333061a0c3c143937b121a257419a909901661a6401185ed04290cce2a785a1009e02340dc8591121e244c6f688f117a6500c83897230da25a6c84c432d84e6013c0808299007241cc0a280b50046477c1a592b5298601bc095976b09665d5c284808d0b8606e42d0850719262cf404b9095211e18b4a72922309b509ce0278101053241cc0a2915f210e09cc81b84bb2e5d09ce0a290c9005e040414c90870072013c05a834b058a4ad4a61812b2eae14240469159037205ec2a1912f00fa49cc48b4101828a21dc08081e91e7a07a40279073007213a424a827317b907a6027953703d109ce0279537227612cc2748f7f1e2e153c2d0850714da24340468f83061a09cc8bc806b2a620cb4199869b03fa5c6c1024bdd80723dc481b941f239a51742a7916302ba5134012410190ee013c839814502023ea47f38f031fb63e7c25b941f23723fa415c8bdc9a5b22143424bdd8b7226924c7c36107862992486c2c71349217e2dc811709b6217cbb8410190ee013c8398495028a263c0808f3d21aa4154a0f91b921b20ae417486d10ce242dc92b956321a244948034101931e21dc0a28101009e41cc2d08507121a0ae416391b91f1e0734795490d896a168424a8bdd1a5a3e3c4868f2b283e4262486c5070062243448895649f1f3c5ca0f90449a5b3dfca0f916e97bb19c44d290952ac6410a0e6cd2d29d504064c78877009e41cc0a2810105720b1c16191b91eb63dfc7958f83096e16a408b850718323de40bb84ed260a4f22080c145009e41cc01884950b4212d4080808d060607345ee8f91283e3dfc7958f8f1ef13e46018916f213245b47c7c90d02ee24149e44bdd841619c44d293010a8645aa0e6c507096a16841058031224a3dfc795890d134a224c47789111f064c4c157973709a20f04374879b0b1e056c34a87b5017a1dec9e141018a0e12d42d08145009e41cc01c80310372073c0e6895d00d60404a4d83b7077e3dfc795890d134a23bc4888f832e6e53942ca86e91ef21ed4b84498f90ee013c8398495028a43247b8915f210e00c4a0f91cd2372458c0ae82b90ce22434ab18905206e4f24892915890ef00e40279073028a263ca9b913b09d212cc43b8fa91fce3f6c7c8802f058a1684283854f134a3fa4536808d06060c34139972722f23f14035847d05d63f1a536c5a1009e54dc89d84b3037207242c8935512ba244cb9488f10d72500a43bc04f20e600e4a9b84e9028a21dc86490070b42141c7c781b9011a0c0c186917900d654c4196833303fa08145ee82cd2a7243640d38a6c97bb00b479c964f21a2069c85b4877828a00e4027953720e613a45ee802d227612cc24a820b058a21dc05681670a9e24fc03e81b91092211c04693031106241c186867122f201ac134832d06664f7c0fe82050bb2165c253966909ca15bc2b2916c90ef0b14105804f2a6e44ec25990430b42141c79c89a5154640fc822902304e60bac43b4fc7840a54c45364f8f8a9e4d849964bdd805a12540279037058a3ce40b3807d127e456442081b92a360234338827322c5263e0a2898f2192025c82a498f828a263c5ee8fda931f0b140a2898f1f1d3e862ec93de9f1f082c843804f20e6425425b802f0b42141c4d29099154641c41758f39211e30647fd816700fa37b447693792d26426a79cc18125ea46949e44c1985d65c449bc85c6954700bc0bf836109a61c9442488411106463c11086270955269633885df0da2510c26d490d8aba235c486498f812e0b14027907322be26060b9802f00fa212442088451106463c486c8fd022e169425d8507095614fc318862327bd05160278145118300e492841638f6e168c2838594828b013c0a280350532058c8e0941f00fe23048e690732372237c0ae8191057212cc486898f229a452488c902d0d8a26047ca498f931e3fcc83b90670a9e1334a22498f8d7e51dc47689032466594c2ec89b309ca4cf492e90ba921b41d489e9141227e00943379750918305140b1941f23820a6402785c3239a41cc8dc912702ba064415c8287011a06e408688df096623044864981a8ea23aa460c04f11be12cc8398495283e2604a5090930cde1afc4604981809e237c259912720e6507c2d489810a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x16e4a9188f3108623b4448886924661afc337828f006e53ac96b8f0d1ed2172c23f871f076204cca4d80ff2e4210440aa471f8486006c10485d9056e1a0c1e096888b971afc3378f510596495c2e58f6125d24eda385c5b92a4623bc47e88ed2466044c147803705720b8cb2a96531ea21e242ec81751ec250b427294c10a820924311863d23be2d1c2b78a4e8b9f0d3413985cf0c9b528409580fb1bce2b722e7c34d294212541a686bf0cde03ec6f39185009e23048398273275a044c2598d371a763bfc2dc84db11da23cc47588ef1122575c421918f11fa173c69883032c0a1ad4308876f092a19bcab185070a9625ac3de853d001613bc15b92ff11c60b2c459922c8b9f1afc07d91850966136c47788fd11da48cc9d681130572594c2ec942d0b2b1394283853c869b09cc07d834d1bce3c8a1a6c27301f60a3c01b93ad009e0d348398de71ebe3db47b7860b269a0b9c300939b23da091ca6091df2d56171c10c434d84e603ec6f38f5f009e41cc13980fb1bce3db41a6812b17090d36027907304e6230407d8de71eda182c35d91850cde4eb408984b30b4a141c5a288d511b62364919884311fe1acc29e830309ca173cad1942c84e703ec14793ad009e0d3413990730c9a41e42ca907b269a4e6ca4f94c1076203a4b55813320fe171c1c985a70ea916561a68273009e41cc07d91850c9a41e436288c109660a3c9d682cd0b2a048c095837f1fe60234a0181b903a223b4224886911220cfcb4e82e320cd165607d918504e61934166834d009e41cc83c86c509664eb47cb802d280623b46f6923300fa594c0ae96ff02fe1764aba859520cd172e91988912ca64adc97f4273869a03ec9d6918509660a3c027907304e61934a50811321264d349cd85070b421394a60853d2d5623fc84b88f12a7d09ce02788c120e60d34326827302560dfc04681b929422b2a139c64d069a013c83994a1059a1afc337849501f6461425993ad009e3e6c2d09403005a09cc4769645292648cc7fb815d02fe594caba85cb20d9193604b834c8b9717642cad68102650d3607d828f275a013c1a69073227e41d42ca9141269a0b9c300801b293e53041d880e92d5604cc8a285c707261edc2d587570f8e32e22cac0fb069a013c46082cd20e644fc35d907500ee4eb4089828f0b2a3f24091812b06fe409c04681d108920cfc17180252dbe5a1c1e1886f002653ea2cac2cd0cee00b40b988d3069621fc2ec8849108a50b444b928509ca252c06780d705c6003c01283e729fd13c69a682e70c0203a400d437f81f60a3c4cc434d892a03ec9d6804f20e65dac1bf860b069a28745a2850711aa37b49b6854f1fea04ac7cc802d09e20b34164908518320092278c07d02ba5554aba82e302662e8ca339508825703ec9d6812b0246013c460803727750d361bf80fb230a12549d6811309662d1428385a511aa23649dc88ff0a7a14fc2728757269a0d349b682cd0a8640d48b291572dc213a63cf919a88db367c046434d81f6461425985a50a0e4eb4089837f168a236447f853f0e8614f438f88d5112237b4305976b009e41cc24a828f069619dc1a6936d0a86152c2a684f111ee20d42e5820f11c2185c31e8b4086ff03ec8c2804f20e6125425990830a0e16949dc903306fe3f5c016817308da0ae416682c922ba00949a68601183213948aa894b26722152236c5a504e60d2a1bfc04f20e6420c07d8037275a02d4091812b0a125d5cb16864c84e719dc424884104e6225c8c781b912d602340059320869700b4b5742738cee141c4248841112e463c472896b0956165400581018d5e0ac207dc04f020203ec7039073007209cc7188e1d1a920d2c6d385a10a0e12dc6e1874d0e961c2c1cc821504160b1448680231c6a0dfc09380b51b06153c2369693280638e435c848910321df43cd879d1c5237ccaa18567234a2f4a236c54f005e23b44758ded11ca01f45e9859102ba37cc0dc941286ff141c6e186ff071235841b98f39154638a46f987a7034e0bacaa3434b820203ec1398d49012e387207dc101009e0164839827301f607a41a582871a550d2e02c8101009e41cc07d81e90696380426086c5280623b444888eb0b4236bc01c870d0e160e641cd874f042a008c33b820b058a4e8c181808d037207146b880bf0a9e546ca999781135a0cec4c4434b81f6040402c804f20e607a4a5080590202013c83980fb03d2168428384b51b7a12543a6874b2e2619dc105834b09b654fc35c86bf1c6638b4244881906fe1e6c255933f1c450dfe33b874d0ea21a9c35293011932150c2df8e22869719dc47688eb11224acca8d94ff1c4635f4199c3c12c5507a60e9874d0e961d3c3a883131bf6384430585071942328c05387590eae1ef44288e21119a12242368c3281f709cc08080fb03d20a66695804f20e60a1ea508d3c84e700e4027907302021c3438586ff07320e6ca0f91cd0c0a08544d9802301ba140489280be83d303ec08081e9012e364a0f4c0fb009e040483981cf812e52846d040fb8072013c83981010e161bfc1cc8db71bf638440e78d33283e47343028e15042a26cc01180dd01f5073e0808dfb092a00e4027907302021c2c1cc83951b6e366c708802f042a008c33b820b058a02a40e78d5b2b9a02d4981854f1af1073e1628980828b1edc5d44101809e) (q (ReplayFast.packedGroup 6 0x23bc919887d2bae463c33a88fd2ca6152c4b5853d0bb6178437e800b009a046c062888d04422d1413e47bd896a338467282df0d7e19bc1ec802f0aaa125443f807d248a1df44208ded0bb6178485288ed0ed654fc26d94ed0b2e1544b268e6c8edf025c25a84950ede05740b385771cda58ec8cd476f99c2339416f86bf0cde0f64017855510fe01f4922877d108237b42ed85e1233642944768e6d0ed654fcb0c470b8e161d6604b8e908e1713d435f82df0e151d4604b8e568e1700bc03e846d9bda23b425a940288b7019c724845b1daa1c2c0338e491da23a2c7308131022e13b423682eb0ea23b4c2658c81058a275a3a8c2eb1da23a2c2d885f50dce50ac16285c913b91c2e0338ed50e16019c7308e8b0262045c3a882eb0eaa3b4c265860b1412519cb5d475585d617d4a96475180ce3984012811702e6134c4208845231e4a14b82474393d20dd42fe873f093d1c2e0338e8b1cc205cc38547419086279a385c4b31cc23a2c0988c811da6045c2fa86e7093e54bc27c802506ea0d844d885730d29116e0338e8b1c9239840b984950cde1d0c38584b302621d443a041e788b606f40f3475185be0d2c42292851082463c08b97048e87019c7308e491d160b7c1a588410cde5344768470b9cc23a2c33781730262045c3858741804a398408b8495268a066c28389b9021a1c7e27081548e170b7c1a58845250a05cc01783612ee2035c00784e50e4a176424f47098a0e577c3db88d91226163a35bc0ad0786209c44997668c9b46a4bb3430985860c22304c15d200a06640128e770b9f0b0c2e5c361015a0f0cbb38893112a4a1443688bf28e65dc22a6c549078623a444c97668a7f3dac284c495267113c67b6811d04cd13bea338b9288db3b447248e8b2d46009426993c7108d10469779770878b565480143ab8f1203fa1cdc20b0cde24cc44188970d1208941bfc3e72ecd0d3675e8e7906130f0cbb342998092537a143d2cd126909ce24a854327a6577a135c60b0d7612fc13a85df1b1e50fa133c4bf009209d4995921c83d326bca3c8a56815f0d84105803110ba2154441889710460894110959b29fe02bc05585db0bc209ac1388309078907761d58278839f060c095c7890ad503fe99c890129dd03ee39c837480cf013c07d9185275a0a3c259811301fe019c1ca86ff0e121c343a08e0719a641cc7188e1d0256439c6b085a10432099c71a412b80ce03fc07d8e1d1bce352404b8da680cf03fc07d80670256073c6f3907d012e3d9a0e7c12b01fe450a095c06701fe03ec14793ad009e04ac0ee90731bce07a47958f7f1f0616e49a6939b23da527ca6096ab1f0e171c0e741e983ba03ec8c2804f20e6019c09580ff275a12cc089828f012e426484a85070b424d349cd84e5298214f4b5588ff213623c4b4941dd80ce04ac07f80fb051e4eb4027907322be421c8b1934d273647b4a4f94c12d56459c2e385ab039f1d5c2838c96825703fc07d804f039e41cc6f381e91e5609cc781812b03ba3c5a139c1cf01fe013c83980fb1bce07a47bf918509663cac2dc8d431a8e4eb408982198da2136c47788fd11d6463c24a88ed27a248cc33892b30a9a152c28384ab0a7a14fc30484ef0c461d5c3428683059653b20f4c2cd0ce203ec8c2804f20e6073c07f93ad022612cc04b90950da2141c2d0940311da23ac4779233231e23f434284ab0c4614fa0e7c0ff210e03fc02780fb1bce3dc4166918520e6457c9d681130966169428393b9206e04ac7ed81730696052e4208845231e23f4255853f0c52188c46940ff81f64614259828f009e03fc0a590e703d2355c8398de7039e09cc7008d2b1c0a1b1401682cd28063ce44768dff1bda48cc03e965302ce05fc2ec8d711bca0714b4f41e981fe013c10c81e920e609cca508e2c84e703ec147814b009e439c07f870d0e121bfc1ca8267a69a0b9c30093730a024d9c23e87a72be20f5c97c421981f603fc02781e920e6379c14381e92942013c83981e90d7e19bc24a80fb029603fc8c284b3280623b447588912566463ca8d8e2312d635f4b15800b07820b34a7f41e9829603fc02781cf80b241cc0f4414b81fe03ec6f3814b1a56364c04b8dfa829703ec9d6828f01fe0e241cd813309e2379c0a58e151b4a025c6a0414b81fe0e241cd80fb275a46140998de7009e41cc259814b0532013c07d9185096603fc8398de707120e6c9d68133039e052e1ca839b0e9e1d446cd8e111a66182c35d82cd02460c0c04681d1043214242e141238cde1acc49c893b1122235c9ac92fe81ff03fc033c0fb275a013c87395eb2a6e0a3c01b918520e6019c133830d0422519c30b9259213903fe13980fb1bce03fc1a6804f20e63c9ca508f2081ff03ec6f3804f20e60d34139828f006e4eb407f81231ec63d942dc934d273653041d880e902660e4c6b54123869a09cc326812329420d32091c0ff01f6379c02788c120e60d34139828f275a3df42dc934d05ce4e6c69886b7298103fe07d8de7230a013c4609073069a09cc259828f275a19bc2e78f630b72548c47688eb10d203fc091812b06fe3c3404681bf2a36153c0e88011029611241e1833f05c63d4207fc0fb230a379c13985cf009e41cc7b1834d09660a3c01b93ad1df21c2c236830301f64eb48c284b304e60d3402790731bce173c7b18ef90e16) (ReplayFast.packedGroup 6 0x19dc03382731c910d7e0f3801500ce0d7c2a28e8b00ce39840b98ed31fe20dc476a85d90e171aec46946fb89961282371c66f0bc71254a6888408b2b019c7f8454586be079c00a8067011e150684181d511aa48cc7f890850cde1aec1b885d9059a1a121b8c4cb257d0d7e00a81e700ce0d7c7458e61008a17ec9058173005a3b54a498841108a463c94292bf094e12cc27281172dca033a1afc08f097a079c00a920b210a17ec0228f9900ce1504974813102320d7c16680270a96555403e8841231e50fc2a586eb0522181c334875d06e20c0c35386af068a1fec51c4371859a55541b8807d04922124104889725fd1506166849521024bd4b80884089eb0b2c78f41e7802a019c0f384f50a82027471d8e4d0c161b1425b8ff10262132c2dc8117140a282450582ab28ce1bb440789c9140e18f4506454189ea079c00a8541096a019c9058e4f1c7616e408b86bf09b623bc47e85fb008a16542534541813a13d60f3801500ce38fc7788045097213d4793860b0262132c08c84a328ce282227ac0671c7e482c2128f2883cf025c0f342118d7e1b1477141e7802a019c04985411d22079c35f80671cae00b40228ce319ce0a442fd82cd096a13d49c88e9509b65acc4768e871bda0b8cb40807d048e4d9c0ae8167042239b4969815489eb019c2a284f50a970b8c4ad454580ce395c0169407292515069b2920b0995012e02e8220802b019c00a804b209a3a740478f348097019c0258e83012e39021b6c5d92879012e049809d1e350056025836d002912b667892932cfd0db601580670262027425680931de204641338f27058e3ca437385f505863c7c3aa942b1e4a3cb42e485ad06d912b603381310056024c778811904ce3c9c2128f290dce17d425682eb285627843648f2c895b00ac778811904ce3c9c79486e71e3e01341b084ad036e3c940c189b0895b046401582671e4e3ca4373836113e61b249fd8f2c884b1afc10fc4b927ce577a10dc6eb0bea50aa0eac0492999005600a8f231f325afc0ea8f392101075600a804b00563e6408c82672106019c0988313043642143aa86e70bea0094026836113de27cc0ea835e843700ac7cc811904ce420c25e806702623c8c10d821f06bf422428387b70b46171c51789211431087e33784950f3e1bac10f84f306be126c283850d1436287c33f8a2286bf14342838a02843f1e7c8cd96451fe9086e33c802b1f320464133908300ce04c479180250436248c3759088802b012c0158067026204741338015011e3bec7b68f6b02ee16c41af84ad05d61b9c2fa8697285617244dd89dd144e109410f89ec895b3dbc22dc66f1ed6108625e827286bf3bec7b581770056099c7b68025036e116c1b086e7009a26c200ac04b00560474133806702620c4c00a808f1df63db42fa86e70eaa0d7c012836113e627bc0ea8f730b76171c4f641d58cf215543e5879b0dc627d44a389450e46231448f85e30df61e2a00ac11d00ce04c40478f6f1df619bc25e845b002a577c0ea88d91226058c2564015897a00ac1338f6d0092125421086eb1ee616ec16386eb0d72150478780ad0056082c98e8825002a20e43d98061043a03322a0c19b0b8e26ea210c4bd0cde012424a84210d7a12b67b9879f097a12542d285072bbe558c46c8f0f11fe43748cd4421937a066c78780ad058e00ac4f0842113e6082c98e8823043a20dc030445b897a00ac1338f6d1df63dbc012817505ba0d8410d86b90dd63dccb4c85bb08c21e0c46188bd11ba25bc94293e30fea145c06b421b86c20b7402682ff13a901361ba873d06bd012e22d804d00ce086c72b8e3f1d1a0604018804b096a16b425685411d1e548c4768ded2d8601f22a0c2eb1d1a16b42fa86e728565b0ca9585c9175912b67468e571c7e5bdc79c421b8096019c09880971c76392c0bb85b5096a045c10d84ad1c9a132c3628a0514161ba42e444ad8bea1b9ca1585c91ca60db63648a2a8437392c71d84ed026206dc72289bb136a26dc1b085c90996126c4d886e906bd013622d804d00ce38ec71f804b026212d408b821b05d61e9c3aa8e4d0996182c50494670d39086e0338e3b1c7e045c25a8131009639141b087430436132a1afd49d06ea0db41d786690e060e1430e421b80ce391437385f51c7638fc098821b0d924cdc729421b86c205d408b85b9096a217c26d8a2b137a27cc00488eb0ade52748c78a15146a145c256404d88b6012c04b8067009a1d540f3d4a11d1d013625a8067005e13d4b7b807d109221046f68897231e23b49d194030d4e4d0a025c0670096013471f8e3b1c9e335466c8e4b0b6a05dc35f8031096a045c27684db11da23ac477890310ae463c47e856b0aca033c06b85410f0e1dfc3c0854500120d7c257921d0eb61844adf404d80ce1d6435f82df012e395c74684b50b5a48dc97a404b80ce152c71f8e3b1c9e19d403382c70d7e12d42dc84db11de23f44769233022e391466c8cd50aaa59543be804b1c7a16548cd404b8d7e12d42dc84db11da48ccb2985e10bb6595447a887910ae23ac08b8031092a057c05690a5019a1dac2a8835f043653b44938823009a012c0f388288ceb1afc25a85b910be136c00494048a97019c38580670eb2019c3a882df0d7e00bc24a80670626025c6728ce1096a1dbc27287bd0b42141ca0188ed11d6))) (q (ReplayFast.packedGroup 6 0x949e791c1092a40c42a79560878b431c1e290c2837702740dd44f185864c4a203d71f11b506ee04781bb00ce00541088f350056101c27885458bea14fe37396d488b706b43d384fb0af9101e03380150376084479a8043004a5d1420386f729b6129c7b586e709ca05f42d886950efa3dac29f89010ad5101e01585d90bea3db40ea91912c2109f630094da84230b9c300918129b506ee047801503763dbc4ef845a83cf0a442fd96648377023c0dd8f6f1e6a12f401282cb092a079c00a8025009213ec9ce8f0f07865d9c44988d712d506ee00a81bb011e009424a8f6f03cf3dac3c4817d01fd06ee0338143a49a1bdc2fd84ca823700ec03f404dad520a4469c401580ce00540f3804d02364d3c748411b809a079c00a811b269e3e7208dc015028606ec0f3804d023646e401584b90092125415c82ed05d241bc33b820b041e3fe48e68199211a166c2a192b32602235447692750d4e136a08dd34f20a501360f381bb0286005403385451d06082c16384071d06395c01886bf00ee0c4c7438361042217642ef85e11d1e46f425981312d663a54375804d13e6028c08d884f12ae222c3ad8c090cce195c5878c050c2609f22a2c42502850d7e26591bc86a3595449988f31f290a563c49655267224aa108d653110a08920f3c1bb0286005403381e7052a02741a8835f096e08442a8435fa69e3b8a108c49500ce473401f91b902ba0ae417682e9042219dc1af8e7d1f7a3b74282d2b3082323b47ca435f8b963afa1a8c0670a090a560f381bb02860054033809d052a0d4473291cd23720b1c25b85df121a0ba4b2985b51cba24ac73191a903325d9c1e18e5486a3019c00a81430376079c04e829506a246e417484cb08210d4625a91cd0cde12540cc82c70b52558c4d28e7a852b027435f866f092a019c72c8351239a066414a41e78286005403381e706be02742a28551a69e399a2a2c49500ce15140bb95288a8b4d3c76e4505a69e3a8a1afc1e70376050c00a80670cde1afc1af84b906a2141473191b9058e0ba492b8e5c8a0b00540dd81e70cde050c35f835f09720d4425984070823125403391b9237a0ae42ec9653125624bc2ae8031041608941b093391d790d7e0338015028606ec0f3835f013a398c72c91b9058e0ba41ae8e5c86bf1afc337809d06a20d7c203c2e923710d7e033809d0cea3af4142c54305090d7635f85b50f12598426d435180ce3a7c8dc82b905d2495c74c41e7828612d40f3420d8786489a0f3c015200a06ec0a1806703ce083472c8e5d0586473428281991cce395435f85b90786136ca859766841b079c00a81bb041a47340ae819900ce0d441ae90050a0a173c75f435d8a0a3a8a1a8c5051cf9083600a91cd002a050c0dd81e70d7e19bc8028067062605740cc820d11da48cc42b835100620d7405691b905721a142ec91bd1366095427292c686bb19d473943518cde125414ad5631cdd083635f947683cf02740a141bd878246a480d4143802a019c0dd8295037a050c7308fd71f4609ac9a78fd882870a540de801500ce050c0f38ed31da219dc8dc82b905da0ba476a97510049079e0a18295037a06ec00a8495005204548e691b902ba0bb4174802503ce099c8ae83ab22a9079e0f390c682870a540dd801500ce083400a9005004a0a540de81bb092a01240148115239a46e40cc82b90286099c107903282870454014804902ea12546da8db1218a400c0ea83c311aa21a491385510aa6050a14ac1bb002a12540338f991d1636546cc904d009200a433b820b239a00fc8dc815d05720bb41749085004a0d841078ff51f7a42042a18789214a4c04983892b10f622e4055967f044229e4203420f84161ada0dec015092a06f410791b905d200941768fd9239a05741d58fd4841f00540de81bb1f4646e41748025057247340ae81991f1a0f0cbb3889510da545a0dec1bb002a125403381bd041e0a54768817723720bb41748ed50756009214ac4b30376005424a8029022a47348dc91e9237a057415c82ed05d213942ec802506a20a54863435183ce0a561b080d710ba220c1058224841f019c25e820d9d3a18248e641bd8376005424a8067037a47348dc815d05720bb41748025041a3b441d58ed4841b00940148115041a431c8ab83610cee167c2a1820f0bb2141cbaf420f805226cc27280d72bbe463c42a420d804a12540f38361022a00a4024820b08220d4410680d709ca47a44d986590ca2176409885c3009a27cc4f8957f044a27b4353887b0aae46a4aa4420d8092125442a80af231e1d1ca1f41e78756430a0dec1bb002a019c80291cd2372141415c81bd0c123a720dec199004a12540248029022a079c08a8029009205d424a820d037a0d840148049092a35dc6b9820b015e035c27289b30bb208948c895de841b400ca75886b11ae577a0f3d0c7206a06f610580ad082106ee6f3801583ce019c1af8e4903763db425f8efb1e46045430580150262132c504946706e106ee0f3835f002a1d0c2a24143878602b442b886911762094aec81430e560d74106820f037a06ec14a474385223bec6978f231a6601142fd84a709e61d0c0ae817502be009478782e306d60f349b381588e87011425384f300ce04c47248efb1e46045428685a50a0e26e42b78a188a8b079c1af80671c9212f40f3835f1ed6) (q (ReplayFast.packedGroup 6 0x1bf61f983e117b11ade01f82f30a991a9e25786a7009e1842353c09f19c519361f393e4895f12bc03386a70c9a1adc04e934f1b451b8e2ae82208d6f12bc03386a70c9a4d3c68346a78d4e338c04b8cd68d4f02740498d148c9b12bc033864d1bce361c04e8ce88c9b12bc033864d19c619c430891b9007e0ba467a8cef0d4e55cc67f46a780ce33d424a8047058e082c7de91c119be33741e180310ceb02b432bd37127c9193625782c7041619c404e802b0c2246e48e6803f008e0ba40ae8d911b1a12543268d65289a0f0c2a493e51b3a224c8e08827015a353a326cd911f7a3674324c59b0f125072308c03f24a1182610585e380625d822e7c2e90365155e02184fb2c41154e173854c8aa31e74215454d86ae0d4c300824a8a8f0d5c1a993b4851f0a3cba44235873e0f6c90282348a832a2c1f38a7689eb1c9c39444af9b120274675847f809e2302043c2f5010d0f168bb8b7e875703bc1d880f487370b24b46435d85c61e9ca1c40b1816200540338097013a391a006c00d214902c600a806701610d4649589010d0a15942ec84e509490d3605a83cd2b4104ae0be812a852b1e7c012428585c655f213ec2e12d0909e600395b684e7167c8ad40ff8bf64afa07ec0971c8d02c6762808f1ebd01fe4438278802b019c24a8015016203fc8e0803b00fe4f3407e8e8b1d1a3a1c74882cb052903f607f801500764f3403f91c1016212546f391b9279e0ae4139906f211a414c07e8ff884e703fc8e6815d002a4f3c01d807f238202c424a842521020094af18ff4837741b4af18ff681ff02c400a806701fe3a2c71f82731d1e0a140dd8e83005e09f4748845b05d6536c74694672d8612dc3058b932706126c374868d17363a545da8cf10ac2597a13ec4b70d8a182c16f8648837709cc07f80b1002a019c13e80ff00ce02c400a8285008609cc17181bb1d163a3c71f82cd096e182c9a442858162019c07f8e8b04e63a3c25b86c51c7e005474382851d064b54746818509a637b420842859d163a3c25b86c50c164b54746828504fb09f4748428585c218543c480012caa48a4257427380ce02c407f8e3f1d16005413989df1d1a019c0f38e830a8a3a4416f86bf0cde00bc24a828511da12d435f8f94850b37b491988ab25da524a139c067016203fc71f8e8b002a3a1c1398e910dce010c2fa86f7094e3a3427285ad030a4cec34a8e830efa134c8d2856a84e7019c05880ff1c7e3a2c00a86bf05c2010c13985d90bf6594c7418935005e49cc30a8bd31d1a39b427d828484e71afc37b8e8d0f1212d41a840ff81fe09cc04980b1002a1254033908303aa23541a6802506ba421422d941121010d761358299209a150c0a19080869b02c484181d511aa21f4013801500ce0d3484294db0bb21804826827505b64f7a1a6d08304d61504826427381fe02c400a80671e463c9c25c81d511ae23bc1398f2904d6548c78d81430b363c92139cf2703aa236c4168f230d8a3fc4a6d8f1b0bb209d4afa40ff81fe024c1394285816a49f40ca938d12c109ce0588d9b1b2e03fc0138015092a19dc13981e70a8a277c82696bf210a42041058543214a22a4980892b1082225c181967f29265d9c844815d02de0f04375847f1fea0d14a63828905364b4a139c027092a00941648273210a17d437b828484e700941648027092a09cc142d68d210109ce01282c909f61bdc9ce85d90bf64a8c1cd904c81ff02c479184b9002a125433b82731e521afc07f89df1e4a5d049e8841084e712e42fa86f704e63c9207fcf1f092a1afc27a80ff052a3c9207fc4f51e3e19dc27d86f7273a17642fd8f070d0a3c6c1e1864d125502c600a849500ce02c407f91c1007601fc9e68de7239a46e49e7815d05720eac142834d096a16d435f849506ba136c73995b711d50d3635f8e9f069a12d42dc977287573b440128ed52b2a39da142c03b279a019c33b91c11dba01fc75f93cf1cfa15241e188e91d76226400794fe81ff02c400a80ff096a12cc0338e49050a320476942858086019c14294d91da90a16166866f00ce4934768817b050a17ec74e802f0a8d0a1602184a281ff02c400a83ab01fe025c0338e4d0a9a392c2da83c481ff025c2a8849500ce392c1428e4f0bea1b9c2a28e4502fa1a543be80fe850b019c2a882851c95154603384fb0dee17642fa85fb012e393c72085b90cde1afc26d88ed24661a1434182dd0efa39140d6857c875702c400a80671c920eac769854d1da205ec2a88ed50b2a3a7416280671c923b44017807d10821254a8c4551859a1b8c0bd807d0002150c7df454d80ce4b52284c00100f90eae03380b11c92005424a85091da205ec1d58e9d005e153476a85452d8a5a34012454d805e19bc16f85478bc601f21d5c06703ce0eac99d8ed4875700940bd84950755142603380b1002a1bdc2fa8ed51c9217ec74e82df005e176427d89df273a0094951839b89a60e6c42443c5aa46142447541bb8556519c8ef8246816306ec00a803b279a01fc6f3809d097a00948dc82b9279e470424a83c5016240d48ab80fd8cee1532058c02523720ae48e6815d279e03042a887890056012424a820b2b2a35cc6bb85b10aa615ac2b384e509ce13ac2a389b30bb20e6c46d882b27c612bc07e80b10c221bf22a9c66f121224044998897231e1a1c4a693a28aa3) (ReplayFast.packedGroup 6 0x141c4a794032d9a44420f2ceb721fa33546719105239e0792671ceb703ca43f40498f4f007e53cc040901702ba2872670ca27264a4f2250ec0ad0a9200a450e4cd9812e41920f2c1e51e9e419404b90fc83cb47348dc948920ca030487e8cd92216444437a86c519c244142da85c9022e13042768a2b18ca321c09880692362126c5a48cb10c7a0792670d1cd035e0a7401f8fbd202e43f466c910b20ca16e4260975521e5336687e9111239a05748dc82b9007e419404e8eb709924d7c5029441009e4a0c8f4910f21561764036826909ca00c4b298113125e4a142ae92f1019d33560498f4e99a7045c9ca4ca382d605dc0c0901720ca1ef47a74ca185ea4c625bcd1cd237210060d182f887e30fc45bc840107f62f9a5bcc3f117160ffc5b643f187ea0fe41f88b788ef30ebca5b46558caa0aaa237c353075e0e72235c4550ef10dde237837708d52f563ed8cba87d70ff41f58bd4900320043e34c858e42487c6444c51a41232225eec7d70fb62d6a5dad1f923ed0f761ee83f707de2f6a4aec96123aa25746274ba994323cc44c08f40974713942b14b9b84da09dc07b49618f6a25822a8c0450aa113d61f384f4972f1b54b3e4b93892a546a5c2c6d92c452d1e04c92ce96830264b0a4b3f8db25642599c6d92b2d219e014886695bb12bcaa74acb892a4db255bc2bb29051dbe0d1876e8a8f01142a3454d808a1532551c6e928550446028811095170b9ca1c4a77895e365a536c1b51c252966014946486d756b41b54a578cee4f4c0ea474183aa182c3a088da944f12f4aef42678056099a50cc02514323afc04e809f012641bc8718f59239e53cc6f391cd2256408485a91c902ba15240158fc3015a28762768a1b275e583250dc5ad29ed286650c91cd02ba019c88c90e3092a028483791cf23921ef48958fc3204216b49e48549096a141c480890710a6463c47884ab09b61a8489b4a199eb2026403390e2941300e42fd8297094a006ca60925a940f1664a384a05899249a2501c66f27b2462a4fac7170c0927ce3058305141d27c6232829c93df1c5c381850093d346aca71928693bf07fc10183b70269275e62b8a150a7232324e4c2d92c2526d600c93149363049c0cf81fc935f06048d392f4935b149450549a58eae12ec63a4999830a134a4c8c5070da632524c7c4bb167d26263ab8b9693032ccc55b4453888e114c102496f92ba47544b6c95d12d925864b791d512ba25824b7c7d30fb61f3c628496d8fce333a4aec7ed0fae25724b0c7d30f9a31324aec7e31999256e1c7871b0a2125361c18471089a48524a5c3352bd1251e0ca8576928b25ac999912e927700e405a819509f64e7c209c413233524861e28900922f26cc96e86930af9244617a942491ef06a449448f58cde1b04ac448e1806644e2462c19728f9230e1e194a71172100a209c1ad016a104c9d548bf857657e226ec4dd0a25223652c8c85111a29941ee8a66911b0fbc1f18a7690f321e44468c410fb632e2446c7d90fe2314a43cc7ed0fd61f4c622404180820da41254107872e502a06ec107029a03749914877806e4e64038486d833a4b623d9c7310ec5154e43888992db110c602282910a8d06d6257847f036a1ecc436809f086234fc8e48d5e886310c4687934f1aa110c6257835306b2480402191c91a6a230421885531a4e3484ba1820b092a054c6888549078621dc4b682b490ef19dc6a2415386aa0d640a9486d99ae472466e47b3836a11fc257835506a60d6404c80931a0e33ac66e9201008633fc2188cef030a154467484d310821ecc66f8153838a06240a947b3a8ea34222a8c35310da1eca218c19f10ed06d623f81b50132024c6838ceb08620b241628cef0d4e33a2218c4af0aa21fec2188cdf19de1ade1e1854f16f5154601684af19fe4bd4420884722ee241c2a88cdf0ed633bc6848cf5092a0e6a2a8ccff095e0d541a9813b015a2dfc677847d05d610ac2a8877d10f106d623f88bf036a12bc46086110d6e20a48e791cd2372011c461818b0572082c01888c5013e33bc67f888d19bd23166e38dd71ad222361e1888c9187434c6d448c19a36027c66b41b5a69e06d42a980451a2d06d6257934f19ae00a40da88c10092349a460c4311a420d841aa83530ff634441e189912e86083c6a241b5895e0d541ac96951a6a12bc1aa83531a2215240b581b508fa0bac21585510efa352c6a285b30cee159c4808853092a349a0dacd351a2205ac060835506a634840da898e917f11fc2578d071a7e027c0148611239e47348dc8ddb008e38940d1818b05ca380c6f78d7f1b7e1254056820b104e21ac5bf48bb84160f0c018888d815a13349d49230910f00d48d1487999fe337cb378d0c90ef0d541a9847d05d610a2218c2eb086121b617382910bee006a42fc27504de33aa414c1a32895208e1b08b0e8ff7063ca8a47c9854601aa3b7c35506a60ba43b747bd83164b622a9d34f0aa6345a3d9c38d070215343d982e7055115461aa835305d615423d9c35706a61804124478b8e0e1c6c2fd850113651dbe23e842880b7002c02d476b86aa0d640e2818d02a510c61aa83530f4e069c218475b857e0b146d44759857e34fa3a8c7c9102d0196032806300451d0e2fa86948d4f0114178854c895f1a9c25780a101323452394c3f1160d1a9e25780a10d4d)))) (q (q (ReplayFast.packedGroup 6 0x1e345798b4b0836077c529478d8e4e0e946448c8512aa247c5238ae716422c6c20d8769148a157c3c64a4789ea05dc523841b0b3e2bba523c59f14951dc601287cb06aa0d4c5818a4709021ffc4058a7716ca2c7c5898af516c21dc4220841b074a322452a8c8512a6057ca584a47960600943e5835506a62ba45848b15165e2cb43cf84270fee0e946448e09148e2cc4642895302d61dc422094b0938b2bec4e28ac9160720444018b2e95932bec57189c507b21c54383835506a6161c8f88b2f10121ec42b991e08b0f0f641c5838106aa0d4c3ff880b102a122c5b28b1f16262d341f28a5503d6161c56449c587b20e2c1c08b0110222054245835506a627145838b0d16220fb4521853703ea270a4e2c3e707fe2c6c58e8a4503ea14dc4e24b0186aa0d4c58483e716292b8e70c8afb0dca2b8c7074aff86aa0d4c91c8afd86aa0d4c1f083f3160d2b8e372870f0e0e0e341c58381060a0c445718aff0d1e2bf4311876516012bee38a838d07160e043e286f30cf206d470c8dd11c3e0c441828b0315c636cc178848d15f60092581c6b9071a0e2c1828ab706222b8c58291a90d22227458187d106552bee22f8afa9b3b0114ad64d99836a37426cbd23d245d365601e95ac9b232e4c475478b895e10068e491cf239a46e43c584009183230468d8d8f9ba236360498cea9183363404c88c09b1b34bc0488cfa9b13068c8e64a93896a136a524c6870c8f253c4954141904a05049f2464580a601ba320c64114a62a4c3228abc8c83191c524864114a1191e3238643152118ae315905c9b0f0e441514d838dea17dc3794d7f8f9e2b126bec1b918dd35c686482c51ee135ae04c809f1ca51c363868500976b0b045da4d658892111c6374b4180ee2d046368b472c71357e82f90f7012e3d2265fc0931e8d32f60338f4698e731cc7a38f2501423daa639c43f20ba02648404c71888e097a55ac2bf17692ac601b92a500dd293e04a9082887f025404b90f4878f10fc1e34a4d80b204d2313ca4d0c4e2ad2526cab1149a188c5274ab18c6218f45584c6f809e0232636cc6d168e2d0482d4c6d9e3a38fc04f8f228c57167c2cd905a8c4b18943154c6b84261c725d4c025030605c47c64b8f9cf2392c0b68ebc96b30cb40c281711e112d56164964e96a318ec3ef87cd15812b1e7898f5702e23dd2561c0151d112afe79580151e412aee0b68185207528fe7e08f57030244a251ec74b0e9a205a31dcabf15861f4c56346338c665be45ac862f0c8e2d5a31bc1ef293518ceb7c8b59198618cc5ad413783f604da312c6250c6e31cc31a8c708c5718ec3158cbd0c8232fa315c62f0c56330231dcc6f18d618a463646378c6e18ec66146279576189c5294a3b96a245cc6608b55197d259e22283d08b07160c4b38a9b0b1a2aba4b3c5870b0a2a9a2c1ca3d1476160c51f425b80ae0c3404640e780ae023206dc0e701b5095e12d825688871dc44b3830508852a3e01484ed2c190cb61969057151e3aa45c791cf239a472486f815d03163eac8048029015a046427680cf10aa463c51390da971f2a3c754911f1e812a3e547804f175200e40374a8f804a2a3c14b8b8e951f2a3c5d4c02509922e3e86d90e129424392547c025009e00e40368a8f21b65dac8728507096a5284870935f06022ea45c74c63ab6e24acb294a8f865a415c96d90df0f7a40242a491c91f5647340ae90db004a141c2cd84b514362404483918f11ca23c4255858f1f2a1a94872432d865a2a3c7a0432d804a16e419690df239a06648048c6321b6357c64d959e98c7009404e8ea88d431b0c3ab8cca865b009404e80971d523d048e690db02ba0cb426490e10d424f3c4a290088d43025c7a08d65239a057486d85b51f56045c276933d0a0e4c12196c1d30aaa027475480971e82359486d91cd02ba16d494191e9237a439427286530b864cf46318901120e253c350832c9acb12d486d4d618b5e1e04aa54d5f8066449404091c1201205746f48faa91871d7c8d5872d0d2922f644893d1060a004c9e0425784ae008a371c5d30045100e10583c31186100c18c86e31179355e28385a30a7517a637285e89a9f4bcca10871d0e7e092a6a0cd41269e28626a0c6711d7212546a08d4f002a3b026a7d1cf28193506429892b1a82379c74c4d41a69e28640128313058e09548de85d92ca63b022f9c3b92d4117a634c869b0be617a4b5e4d3b8786573c10592cb27c925162d2854f037e12ecacf8945121e0024aed4d378e02479a698c5d30429345660083db188534461dc8764940300acb0849bf8ce210820f0ca0103b607844df4b558c5a2d525a8cb511a222d4c3118b569a2318f43188cbc99e318f46784b518c8618a431a8b508bab09842ea821499e3087407b4ca183523282673c8f705f127ce33b86c713e53396bac8885231133662a9890a83cb07948794ca38a862544ab841e599463d3c66c9111092a07947dc93cf2372473447b90170572057414e86770786338e2a988e899b3328c7a781e51f72150c8e09104922f13ec0d58916994743f40f28fb919b2024c75b911d19c644420f2d11103ca328c87e90f319c71324a50910a994743f40f28ca3220a43cc28384b500721284279850d22225284885935f221e1bcc66ac6bf18b9328e87e84ed03ca328c9888901120e463c47890f3096a) (q (ReplayFast.packedGroup 6 0x11a60498cf488c712dc8be4443834a019c26544419c1e37dc0d2806719f60e9433786b903aa09ac46a8db324664a741ef443b80ee0d541a98679292647d417f815d2c0d10d68e28db287bf01146ce833b2aa50e961d2847f1a110e9670c83a507a7024c6a243a59c3206d425781a50d721dbc6f88de71b8253cc3388d8129ba082c1e18e2f27ca1bac8d48e371256561a1cfc0911a0d0d8e2ef8ce484832e4c42041df807a0bbcaa941a5834a0e341c081df034a090432d847f237a2302120c38d070219940efc2a304820aa20d2c47f034a06d433c86f1118206d433c878a834b06940ef836308fe33ea1b1c27704da383c2a38db284f30d4c1ac8886834b1ae46ef8dd1095e06d433c866f0de61bc41cf81a51aa20e944958363034206740c48dd71a3635a413c8614874b1a1c34287890bb21bdc6eb43639ba212bc1a9835924020f640da86790e2a1c1c3d88b6b0a8e473418041a58d7237440da86790de61bc41cf83d91bbe1c543838353018206941b18dd70f621e240c18a730a8e2e421b1c0c1036a19bc25795150b7e35a4056816906c64b6c67580292eee595449792850a8e2e44b7480d486c754546b4816907b206d433c8d1b005a21fc3be82fd16d5069606086b91ba206d433c86f3073e0f646ef866f095e1c1c1c0835706aa0d4c0ae83a51bae16fc3fd81a506c635a468d80ad248a00b42ec887f00fa4b943be88451b522e44936928517560354408852916ed0e960da84af0f125954495893524e64bd468d818b28ea35a21cfcdd1095e0cb426c84811bae0e7c0ae81a3031a067c68d8d691aa2152497a8847120e286a1cfcdd1036a0d541a9842d0efa377c33783d283bf1ae41aa835315f61f2c0ef8ddf1ba212bc0da866f073e0cb426c84811bae0e94216877d07a729246e543a5865a06d433784af03a633441a4815d034606340cf8d1b1ad235442a492f5248a00b45bd884110fe56dc391876d0932125c4bf892711920dda1cfc1df1ba206d433c8afb0e2a1c1c1ec839f07be0d8c6eb87b10f1210d21b1cdd1036a19e425781a505f9077e57d86b90e2a1c1c1a981df095e06d433c86f106c60e941ec83d3042e0f7c18081a5033a1ec457f843516021e24408881503ea35741b08b11161a14dc4e1443595fe161c59743df86aa0d4c5738ae507b60f9c2c38ae887a70f4c2a38dc087a706d4257866f01320c141e985471a2d0f4e1ec86790e2a1c1c0d287b115fe0cac44f92332b121a146dc85d91b290e961d2847f013e33ba1d2c4af034611fc4604363836a0e7c3388362873f0d541a983df23e2161c1cf83e707da290a1cfc35506a62c1c1ff8a4486c7187c3e5835506a60e7c1b18b15160e29143ff8811101620545908b1d163e2c6c3b487211912157ca524363873e187c0da84af0f961ae41e9843b074a11a41b1843d08820cac44f8891086a2cb43ff8b62886b4c4c46743a58d721df440587f70d0e25fc2318b3086c70e7c25783d30876187c0da86790f960d541a98469086a0e9464488cf12a62554450844315d22cbc216836288871f2c35c84810ffe37c42218b6506c62bda221c443156e49bc19544358f961ae45968983086a2d843ff895f0eda2d8c221922d0656546c44e44699022203c2d08b288877187c3e588b3116e255c4b28c89087610d6596880b086910ee3e58811101e2c0c59485ad09e910d63e58b2d14a62d8440a84f50abe2d2a1e9c3531612120421a439f86aa0d4c22c839f07a610b421acdf1071a0e2c1a9830506222be21e9c8090b422c321cfc4590c3e12bc0e981b50f961ae41cf83d3086a11a446588c71192228c4ab88af123e322421d877d0fee200c343898316c6118e495951b233910ee0da87cb06aa0d4c2168df1087613d4a8a898514aa35b409f8914887719e421d876d297a0d8c916816b148110ee4c28a5516c22454407855916990d8e3938363042e0be21e9c4590c3e12bc0e9838d07160e041c7835506a629141e98b1f085a118c21d8dea88c70d5425785bf0b422c6a21dc35512fa1ae41c7855f0ab615849f68b1b162e203c8f58b1d0a422c621e9c39f0f961fdc401843a83bf2bec3e586b906aa0d4c70c8ae314da1bc4337861f03be116433183d303a6118c1ef802509b210b470487f710061a1c4958729073e1dc421dcb21163a314421d4771873e10d423488cb12ae32244c194d08e530d4c4bd94d087bf0d541a9877107be1ca23b8c35506a6290c1ed8a4488c729b438a870702ba1dc40128aff0f6206840d284628ee305740d1819f08c734bc6ac802d10fd0f4e0ef8a7708ba0094231845915c61bc430f8afb0f960d541a983d3085a1e7c40488031c1216c45868b4b149605dc642466383be116457d835506a61df457e8025085a198c1e9c771035e0f4a3b8ca770e0e0e0438d838f1c120f4c0d48d590266140408b84ed1395198e26c81a3033e38246978f391ab10f4e697809514ed077e57186f10c3e2bec38383810e360e3c1aa8353138a00943b8877d03be198c408880f164610b459485270a6a2c946cb89c683bf187c3b880251c321f2c35c87070e360d541a981df16122c544bf8b2d0eda0e946448c8512a62554060891f09ea15543c68b310ffa2ca41e9850116491e36221832b267222720efc7cb06a612043ff881514ee1e345728b0d0836077c521478d86aa) (ReplayFast.packedGroup 6 0x5bc1cf920119fd0a3e42081b50ce22e4a0a9ce0f086236cc0d28cfb004e01dc1a9835915ba054c6ba83d31c1248046ac835502ce29b4147807d108219c41d243d382a635d40b782c500fa210470c8677074b2e4c6fb415382a61fec6fb8d591c120b1424a92f51c324ce4420439f99be059c66e43559ab210c46d98cfb07020e3c1aa83530eaa009409a8361078604644f24357804e00bc67443498a0e3292150c09319bd09ae1aa83592d29077e02681df19ea12ec1359251008e25ac46b88ef19f606d4368940283bf06940ef80931bed09ae38c861f071a186438383810eca00f402282a709965be20efc95b0e32187c1c68619098e1c1c1c08765007a141c2658c5b18ba18a462f41a5834a34bc01f87150e0e0d541a981df269e1dbc8e78de72392020453680251c121ec46d98d5903161e241b08d7507862f6a0efcdf7002a38620d2c1a503be12bc8dc82b91bce0f7c0da41df9a4e06960d28039007e335c0da84251a89069624a81b5034a019c0ef8cd7097209ac69a859b0a86351414cc6bf2b6909ae0d281df1a2e494402384af071a0e2c1c0838f06a60d6490087fb1a1e344c056806719ae00ac24a81b50a9e4c1a0efd251008e12bca79926723921dbc040815d05321c5438381b50cf21ec401e83530542077c1358d6d1a9a0d843c48c0a854300f41c6838b07020e3c1aa83531b7237ac6ae8c471af50a660da86bf1b02389c135c1df0a9212540da93eb289a354a0efc495036a36acaf18d66834b494402384af1bce10c469c84b7036a0e341c58381071e077c69a87fb1a26153c0d241df8a8606d425b81a59f7e3512026c04d1b52374425781b51b96125402281a51a3653cc93391c91ad2375ca2b8d510a9205aca268dc6834b374423f8d8c809b11fc0268dd91ba212bc0da86791b1e100468d412f92c225bc62a404d842e1c64383861f009a09ac302404d809a177c6cc404d9b32217c01e838d042e0e041508b530da2374201ec04d025e0d5c6ed83491bb2069415c82991b520b341658d1b065a00f40ef865b2d510d5e026812f04d719e46cc412f834a0aec1358679036a04bc6d9426b834a0b04536412f834a04bc33c91c5036a0afc697412f84d6069409782d9073d04be135812f034a0ae41ab835307a6196c1d2824a87a7069415c835706a6090c1d2c03d058234fa097c04d034a0ae41c68381055204ba135c349034a0ae401b96a9052e0e9471582d904d634e21d2c3490cf206d47074349874a01341a481a5057215343ad43a5869201340d283a5059a376a1d2c34900ee069416c87588693187c14c834914da01340d282b9071a0e0416082cb1a3636a4196812f0552521c2578dd086930a6433c81b5086a34ba14cc04d034a0a6433c81b505763742097c35706a60114121404d834a1c54383838d07160e041c7804d069219e437386e9036a1c3c70c87c50ec2387c7078db3058a0b0c6978025283e1dbc6508cfb054e29dc6ac812f04ea04544e689d313a21abc3eb89c1066e271a1a4c1a5049a013453681a505320cf61668d16853306941638a6c851f36cc16f8d2e84d709340d2404d886209ac1478a6d034a0ae40228de7059a0132147c6ed051e0cf414c8de707a50a3e53681a505720a3c6f382cd19ad0a66536833d095e12240d282b9071a0e2c1c0838f06aa0d4c6f380930596348426c84291a6a063468985490532349a19eca6d034a379c1668d2e84d7069415c828f0aa1069619e81a504d606d40338cfb074a1ae453686e70dd2383c3a08e1e867b09ac0da8df684d7069403383a5067a0d24135842b08c60d2425a826a885712bc03386110ede53cc8e483df008e125425c8d4119d2337466f8031041d09ae0d283a504d600546fb426b834a019c1358cfb067a36cc01586eb1c3e0e9433786790d721104012847d0ede1dac2158d2f1aea37dc24a843a8883019c67d802b0cde0d4c1ac8441088634ba220c06719f600ac30894f32392473c0238d751ab23824266820e86930cf40d283a504d61bac03386b9069233ec6fb8db30092125400a802b088234bc3b794f3239200946ba820f1ab111060d2806704d61ae41d286eb067a0d2467d8db3005637dc00a8e1f0cde0d4c1ac8441004a110eb3686151ab248047044441834a019c13586b9074a1bac19e834919f636cc0158df7002a1254337867908fa1dac6ba842b0877546c4958841087510ae38a870706aa0d4c2158429034e1ea21a4c067095e0d2423183df8c221dbca7991c9239e011c6f18d6f1aaa37f46d684cd27d50d262578067092a0d246868dc50092024c0158d4b0ede53cc8e4829d1b0a083c6b14349892a12bc033838d07160e041c784ad069236e467f802b0092024c69a876f29e647246f58d7b041e35721a4c4af0cde019c1c6838b07020e3c1a98359239e1fec90083490126344c2a785a72b690d2666b8ce919ba2b3c66f433d834a10c4135c4410cf21bb43e581a504d60cc419d833d0e1e019c1d283df2426110c27a84630c161c6c1c78511095e074c1a48c27166a316c5e487490a1629e227ac4c5096e33d2231c4691a4d0f7e38c870705ca00fc302892c84d706948dc8067071a0e2c1c0838f088209ac68180931a7109ae22081a52372019c1d2846319ae349c0ea826b11aa345c91983df0bb2594a231c70f034a019c1d2844308c6))) (q (ReplayFast.packedGroup 6 0x4a1c393879d0f2a1df423e82b51cde0da49d996a52a6e0f5a15ace7f0cee3a04364847d09ca16cc10b82c504160ad40fe94270a8650243db898c856b11f46338429078239d415a835d896a5dca138c7950f464d3430084f718d618620b3ce7d02ce1afc73f4167821e39e473e85ad0e82156c73f8e75092a12d4ada410f815639540ae810f1cf6059c73e86d10dee49342ec84b304e23a04a9e88ed246615e4345878306b915e673e815d05c20d7638c8e7284e3493425986f70bb213ec36885bf230e58c4739877d05c25df43454167813239c40b38e810b7e1224374879b0af1059e27d8e7b0b6e1b6c260940311e624742be8e7b0eae1df43f987b71cfd043e08780ab1a463952087c0ab1caa39f403d8e7f0d7e1bdc92685d909665dfa055c15d018205cc0b38401015609c41ae95411cee1ccc393810f0efa1e9c3cf8e811cfa1b542db8768821f11f43aa8e7d0b421d2421692f905c6043c3ac8e810daa39fc73a84b509b623ac472857d02c6319c0dc81fc8ed339f43a0d1f512661d023adccb119661f8c61f47598b7e1bac41047498e921ca47404749878239f416685a10f961b54901875926c6551c1718e6f04161d249f247599cfa1b5416685a108fa39fc3db870905c639bcbb38749912e1d0647984db096a39d2399c0ab02ce0d74060954104e205cc200815d0e321e9c399847d05d610cc97c938b1292480c7408e7f0f6e01ec38447339cee1c9e04c8e708e3339dc38c87290e4e3a02394c5bf29451c9e73d8e771cfa1b44260940311de23f427287571aae39d238cce7d1cf61304368857d0efa500c263c8ed246647d21aec35d02ce019c0bf80251af235d413881730802057426390390b7e101c9c587188e431cc4a40471989021e7c2df86f10af1131e3e5835d02ce019c806817f004a35e46ba827102e610040ae84c7206600e49af84c92882101c25090350bb213cc16c86d7206e1bcc3db918b1256013c473806d204e143496f81fb0a0e0c7461a44ef864e30d2263c61f0f960d740b38067007210f43ab900d0dba131c3e590370dea575442c44c78c3e1f2c1ae816702ba05cc2008067007210f43ab900d0dba409c28384ef03fa043426344efaed6131e37a8ca487970f2c216435d80ce0d7221ed1ab29c6129a203c0390992510425085eb09e61e942bd435d86ba059c04c9013009e00e480584b50a0e0c1c80884c928821284036806f23da196c66a901486bb059c04c835c86cf0724761435da6be40448058307a9424052138c18102ce40c40558e790132019c80741458f6e0416305840703a902ae38c809302e6059c200817f02ba02440a98d79004a403423e84c7206640dc055900306ba0b8c148854b206a496481c830f061a0b341b39249073a409c0fe810528b6141c0a240ab804a02ac813847d023200b402484bd144e235446e8891107e01841348755067e58dc81a40aba06e35dc0128d73023200b415c82eb206a082c8138495009212f451388d511ba02ac41f827100c102ae44893d1104a4f9497f8773015610f491683071161131e0b38093098e409a1b3c47d05c60d9c39044c7898e187c048809302ce40340bf80250232016426590370c16099c80182e300f613bc95f46ef8f4e1e7c37747218852551c3cb83d68e330604049816720611c563ce86e50d2d1c3e3878b8b0f9a2e22387c7d70fa22ef2384cbc1171a1f8c5df4707acf203ba209c04309f6104a357c4c10b5a548a0d4c1a928f9199630594671985198e33882c70d09186617880408c23150c3c0938689eb0aec27a45cf832e3e9a0eec25106360772071c0e328f1161eaf881c5003a02322bfc60b01ed15860568a8e8abf0b4c196455998da2d047a2809d1c85154609c89b288770afc1268f28886b10d456287dd155910d63eb87ef155d1006200843b1fde0afc16082bb1e0e10d47fc440188023fd22a6ca27264a4c42215cb9525822cda200c43b1fde3fcc2008fed08563fdc36f850b1ff5151e94b84da8a17182c27ac30528d1100621d8fef080247142158ff708763fbc36f8ff91fe612dc7fd84d98c160c1409143f98a864c441fc8562895b250c8d044698a0e16842c8442b88d23fe4215843b095a3fba234c4691fea12d47f9446988763fbc2348e6d095b027c7fa44699ff611a478394410bb213248f48ff3092a00fc21d8fef0d824a0c0278ff50cb601b4b2991ed125624cc8528c5d11e615fc26d446988763fbc04c8ff488c7040c0994443899203fa220c67105964aea21dcffb002a3fca21ad1c51fd910c68dc85cf239910ae9af8e6c8803026478343df88aa1f0a1e9c3b90ec10ece398895886f70ea4431837a874b0ea445288a110620dee464837b023d043e39983b306e504260878108873f483434d438f8f1259521c6c2bd274d0e2e9b58601269a15cca744357a37256ac8e64355835e1e9c2bd433d8a0e134425a85a1067a244c2c786a30d56500c9ee84aa867b12d428388d911e2445a150c2a100a60144afb42a180da01bc1459178834b168c0d2428f8cee23a2135c6c30e81077e148801a82a701340338152834b12f4384415383be01340d2838d07160e041c7815304d6024c681426b809a077c0a981b5034a01dc218826b05be0cf2135c04d034a077c0a9843106ae12bc13582a106aa0a3c2344355895e0d4c1ac807d0126) (q (ReplayFast.packedGroup 6 0x4d7c8dc82b9028e204c833904b20f241dc33b830509e2082c1378543112622fc2ae8007099a08842008361279e3e5a409c6cd238a4d7c8dc82b9092a19dc40980f7209e12dc4e34147807e44e49af91cd02ba46e415c907d0cea423c838909504161b7c13784b7139a10041e185491f2a23b44758869294e051c1818d7c939b46e415c93cf1f3e3e5401883612dad272e8e6815d23720ae401f80dd1d0a3a4c7448e910d9a471489c8e831d0e2adc2858893112e3a3c94288f30bea128c25384b309ca3e5474691c11f7a395c20080ad259108b601883610459271e33b84950a09271650c8a050e52424c448860b1272555a496c85710fa4c32462c677092a418482e935f20be12dc362850486ff414c17c88bf032e0dfa409cab70a16225c97d908a8c932adc3949048882f23b447592332b6e110420088c51d0d083e372933681bb016404980dd102506ee482928501a103761078417125a037402484951bce415401582c7041600fc8dc91cd05d205748388649211e47047de81bb1f3d19263388648925b083c04f8417084a418a344d3c31259083e049805910261a2420b820f01ba4d3c84c420f8056027c024849520c2418c01f9139065a271482e91c11f7a083c7c949c5a0c6270e33b8420841f083c20049c18cee15241e18553051d1a2604980590d12204e55f8c6c8d13027c32680dd0ceb41548e290988c9b41848e290468bc70ba4a1241bb88020f0c33a41a9858618220c8c15d035206440dd42118422482a2eac6010d2d12be36c86cd213112160c2919288eb1e24b008686844b1a243268224882f105c06e907c882f027c82c437f8a92100206ec015138603746f3904a81bb005406e9079138653749a7907a81bb00544e289c32372379c17682e9209641ec833802b06fe17648de84b301b90dfe1059653125624bc8d4855d2ece178c1e18f97279e100206ec01523720bb483d86bf05d2419c6f3904b007e47344e091bd13665acc83f86eb01ba09a419c866706fe23b426d85970b5a20842b9907686ff082c919887d112259541bf822081bb0054b59907f0dd6364c2578345090a11d49d080152d6641fc3758345082e1afc825808d01ba008ca0185a10baa23b433492331122204cb2a976707ce2ff24e2c24d1387024c55f49c1a372005433b898d06060ae4198832f01262afc17282ed05d2412c83d906727461afc8d48891125624e48e696532d0a595422086b50bb241fc3be90770f6a26cc2b7881c931b019c5618e92875f063c2be41898312531a1b9c73f075e0dca4c2d2852af1260e98792468e671cfc90345798f1215e21e3c5992279035e2b7856d0865034606b800301a108e61d782392a0d099609e81870e660f1a130c26104ca008a31fc63f235a18ca4bfc02d015601f247cc4950a8623e24bec1f118dd103e20794c092f71204410455f85ba157a4b7d1692292182c8b6496d870e4a2a4b2c5430b3250224afc389072a12324adc5f70bcd255e9628024810f065c0434955876a1d2411b8d86888b0f0c806443b85ae10ea206c777088a10341e84953aa720b0c79e4937924643dc5c2915c92472cfc5999106923f43dc874860b21f5247682e809d1d5d245682e90eb2eb6403a473c1fb2329233e35f8f4c8e9b1d2c3a6881885530e1c1cb82a8895312a489f472580621c92453c2e1114d17260fb85c88a831b842a04729857a5822321c1a70e51077632181dc91970baca4c48c987464882147c495051d230625f89f2916f019c6a04137876e04da1f5c3f707d5227e3ed889e916b05ac50e47fb805a1fea31bc3b70c6d200622588008f8b1cb43e240af858e02ba10cc5a1043122ce163931c80b7000402d420f8586083a2e5c15f0b9522c60169644915f150ca22472585b61c92453c02d2cd92296016962891471324504489f8d7225b2443c177272521d636295f48163074c058484b898254323fdc2e1124510263a595bc875b1254aeb4227859e089a1bcc7fb109509fe22283ad0812123213dc27f06f209ea431c3852385100e39f8374847b003c110422d8786082c2018327063a0884a53887a83b3024476c411f845a08f401140f981f2076408f451180a2144242fcf6b1e4a028465e4831a79614f2408cf0f1df605ac7b545418daa1b2488643f18a820f6c1f98a7c83d31c2414e83f114b6298c0f4480b89be1402403c17f09a51c4e3828712900715240b58a1a8fff13b408c84c30b5a14f23fbc6db03c91fce04890f48f8b201c1e9478d8f1a1f145d887d3175d1f163ec87eb177d1e365db8bbb0faa2eb23b9c4270ee51e2e8f491bd09ca1764b0185688ee715cc99740e581ca45d23b8c65128cd17262b785c88edf03e421c88a68ed703dc173915c8b274dd42c947318e621cbc24f47698776040c0328134846708cca2c475983ea49ea3a4c3b50672122a3a0c34f0d2d1cce43a88b48e4f15ec09c4437a3be008a1d3c43704a20e9c9cb46f980924d4a2f3c6e50f1e1a522f2c5e50df2179a38cd4f1156d1c3e5da8ab5126e3cea384c70f0e1118661cb82a28af315240b882dd2c06159a2adc79d06d20bc4a2a410f821e39da1ebc2f10d2d0ad627d963082cf0bc4b5d410f821e025c200410f821e39e40c28e7302ce0ad41758726856b059c0878e79030a39cc0558e5502ba0ad42fa8e7b1cfe528473a42b58d3a) (ReplayFast.packedGroup 6 0x318e72d80931de9316e3eb8ac0845b0aec1164c519cc2024477d4c479e723e62613c0a101b920ae018820b07860b0c55f80ad10552b768078add15c52f6e017802d1f452f260b88f0e94d7141c5354bc186ea1cfc3d0857c810b06640424bbf815605b47c644fd8072049c0d080b709f61bdc28684fc977b04242894baf9ab6356438e404185e203b40108040975707140c44b91834600921fcc59907f12e3e1cb838500a602fc12f487d90ae21f411e4b89971e00925bbcb7717123b4a5c7c1472bba416a5c5c507186128ee12491df14752e265bb8ead04de3a725bbcb9b21ee09d4850473d8e7a441a5b5c5491cf52d9672e81851cc52d8e99d8ff087af18041eb4b61821e05bc5c74b5382de043a558c4c90bf62ac2076c369033e03b2118c23101e92d3692489b0969706141964b35869a20f4a874ae7a4220604b3942718c0209c2542cae70d3110d621a8a849663049caae4ae795ce1a721ebc7a707ad2cbe02282e303365a7c0aa81570be2008405e83cd1a9d1a0ea69934c8bbb1e1c2ee8682965b1d5c6524b298b3659c2592c19f01e12c8e2a495f2964306341e68156963f13cc9a64b1d803250c258dc6772b012c66a698c94962f1b1436f8f4c962b019c7284b1380ce3a9227ec5ed09f92c46456856d0032129a584c2eb25f92c1e27d9186960b17d4373933696070bdc34c4b018e7e140257fc1cb18dd2bf60c28ffe95f712d45ca4af9935a31d257aceb30bea3ac2579c20b0cad2bbe0d792d889eb182c27a4ae98c16272a573c79d0de92b8e88091c5214525be8b6896f13952b7605683c304162afc415c82b09a2517a564c54910d24f44564473d8da21b1488645b58b6a037211ec03103060b3c1b0823d059e0d84986431b8e7a26ca157c20b006202b41e18b7f06c221bc441889704420c6c1574acf80624fda564cb7f14312b0e0338e58957f05a4056820b0786209c4359226956b1134150487583aa362c43a4a8f9aca4b0a53ec1272bf640924e0c1711381228e9af82fd114529de178948c94c700149304a558d924b5a529c6e50b8d1186bad9010828f051c0f2846106591d266b287489497250c96b48cf8db2233a0a0c20b058e19c444881411155292633882cb1489291e03392d92b5e4d1a522c789007e47a425184e50bb24b440954a43832e47321c7c2dd071d29063c4926a943b0c149e04a09802a45b24f2c36109da27924f8c36101a1279608b80d086ff00c4669414788ba27c206ec37f01ba3a24033814706fe3c8404c9058898f59ac3c184c686fb0b7c1be498d89364cda1bfc37f01ba2632138c2f104e21a72335c74f0e9619aa1bfc37f028e2824636809920c61afc25a89d3009e00e426489e500dd28261bf814718da0264830906326be274ea508d5e8c9719c4acd927706f90dfe32589d3028e3cac78e86d901ba38fc02789f306fe3c9a4f9c4c91eb9192e0a38f1d13a63cac78d864b13e63c9a325c2d30cde1b6425b860b06fa177c13789250c9527ce06e81471c7e013c4e98f1d0db200e4264806f096a2796a2084a129a6196c95549d3828e3ca40a38f1d01ba38fc9af8f270dbe12dc795860b13a61804aab89cb10863c7c47982f11f2a5aec79249d381ba051c71f935f1e4e3cac3058f1d0dbe13d478d49d19866210c18e86b2939b3e5494984408bff166c84841b1a51201aa05dc0bb0bfd05460a881b093970af4182867726b52716a2c9732918b0264196437d8da20df2304d6fb0c11204e2a185468c9b188c29d44cf8026133c69682228c930c1400293c089e31b6416b87890f1512be2a484cd001e4c0220bc4b51f29051e06e898d028d06462a1859b0acd051e8e6803f028e19e420b819120b241f436c84af20ee3ef41ab81af0802281483390792d2e1ca2257c6d9239a05748dc82b90a8622f447684af0802065c8338f950f1212cc3c544af857206cc83388f705de3e5c8258ab7112a241c40141b3899a56620c8d1cd02ba00fc33c849503223ef41ab81af0802281459981b3095e528482f44af892a0dfcadd906c836756ec8384191892a47340ae91b90322418c82e81b30802065c457832c83670ae4acc8c63065a17641779441208e177c82f4191892a47340ae91b90cf21b642578191032e0be4502864906fe22bc83641918db2125415c803f0802064417781b32b6e318c47585d909e2128a0d9c495209e153c45f41918802125433c82f90366281432495b7032223ac35746498db20dfc84544af8db212548e6815d23720ae401f908f0ce2150c2cd8505129e0d462598350882f47340ae91b9007e051c06e8e851d263a2436c849506fe3a3c20b8e8d23823ef40d78e5708023a1c05695b0882f3a1436c8679095e10040cb82f924d2105c278c4b31f2912beacc85491d0e22fc1778e8286ff0b0425b84d8828f00fc8e689cb028e41ec83084af21320dfc7de8357035e2714200437f892a41848e691b9211a0dfc8468677092a281484984b70a09051e4e591cd02ba46e415c803f2272051c82c90630c9a0cb446291c11f7a3e4c20080ad07865d9c9659512828f00fc89c91c513964d7c8e6815d23720ae40a391c11f7a100427886cd0c92224c448855d1272555c409860b20ce412c7cb820b04de00c4ae5481381ee41b41168f9a8ceb23545a244f18cea41c41168f9e828f00fc89c91c51396)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd5454b47db85d646e43ed4c25a12a02747724a97a12a025c7bf47db8d921f6c04b8b148fcf1b240e99527269e1f6e36d87db1e5642549af8d508fb71f2c175839f152e1f9c3ed85c108fa0bac2d38cbb113e1f2c1a384d723fe199c6344a978f96169c2e08a9697bb02ac7bc816b1e2d2a5e3e582eb073e11f444f874b05d619e40da806701760d1c1a184d704b20ef4153866718490fae3e58aab07d62a5c1d989ba8e77573c96583088b27153c0df859288f31f2c175839f0f4e54bc1a0857519761cec3ef86a7197211e43b14741a2b21b2c87a43418f962f7465a8459241a21943ad87410681355604780671dad2ec61cf8bb09aa7171c0a343558b8e0d520a3c48f028e30fa58ac09d162935460498e929a9f05b416483c316aa01f41818849108231bc44b917703725bd26a6c04f1a9757ac1154d45860a2b426a0c5430a9e40c269fcab71e6534ee10b82f705862eea57fd20d0d292afe1cf8bba90df1f1c4328afe8f2b3b0473f822d1cd10a0604f8e508457359424640bb96120c3c175847d068e0a0402a86990d3608ac3ca80ba80b70d84161854f157e0f0c0b4922710de016c4354c5381263d32610d1ff1a592b4633b8ad1156d2f7665a95d5187d2f661b08c0c95a3250c35a43ef97760d1c1f78c4e8ef300bc16d96d087df0fbc3bc8c0c956319dc4584a9996562f745af47f78fee2ac469d90f694f70bac34d48798f9a2ee22fbccb515b6163464a43e9937a2af42988a9887c70f8c5308b7507ca2df21f1c3e307f60fa45ec43e394f60f8c5374037806e17dc14b919f26c630822fbd1ff18a500de01b85f70d260d3c90c894915a11fbe5db87d78fae2e1a3eed51b203d1f5643c889f0faa1fbc3ee8cca8fab227c43c8c4f0faa312a609c3f507d2304a69dc6cb22bd34e608391ca9a6b06340ab4c6998ca30943ed8c688fb30b9c8bd43eb87d61fac3ec8ac48b3b16748ac4d2da49e170444f4c5b957a316c5444d27979e0c645a44bb58aea07e42be4b658ea62af2568cad12bd5175617385d496c331d463c87cd18ed2ac636186dd21f51fde37087f70d9244223b0c7c70f820e0c380876094d3538c9a6473d96661cf2533c07716c12556a628b6492a71b1cad448a3940a228a31fc61f0c7d23261ec89528fe30ce44aa44d985821362285c2bb0a151cae8d58a688df31f943f846a78fce299a325c297156109c6353827087530b1c32540f9875203e22f7c4bd0df1175e39588c8874f17bc2eb41e9886607a210cc4c104310c5e18b83a696a319e45da44d98d821362285c6c70a15295e24a8a568b970b0c2e546f980521be23b7c3a90edd1d4e3a98b509a2b0b1c69d4d099e723f2267fc1f700e531560fe95010405307660e818518a933be0498cfe98ab05c478647118e061c443d64c53806e252490c9433077e01aa610d4332bd530767a8901902de4452580c29325c241a206fcb1d01be2c0260ac0dd20e92d2e7a18b4b21d53046049954097cf33bc7af4ae789664d92556c3d3155929a64a491bb003509ce13985a715cd17fe6588a69196509ce2ff827321112b9e2d5859d21012ab61a78346952b527c40c462b8b7218aa0eccd6b03b11f4665a8cb30fa230fa53fc037091649eca88431f863e2ab2539c88d004929a63e68cb492c325840124a3f92da5b8a3f6ca3f15ce3bfc0c18f748eb71d6c5348cb70fda310a534c7e70fca1f7c62047f18fe21f6462a4a678f9e1f946224a658f9e1f9460143f1952a29a453f43e187e2299453983e114cd0c7e9278bc8863b27845db852517490c5618e832506460c545e2431d863e2da418e8b86863f0ca418f8b6697af009419680991ead2f265638d1518392b1e56383f307ce3042563cbd707c22f82556caad004907660ec8f728dfb1bf460583db184122e645c80931a112aee5638abb203e05bc894495d92ba0092556c821065a0a7437085a70eb525864b08f6b03063bea4b0c18502fe3f524aed34b17923daa44fc87923b232c43eb8c3e87d72ab43e98aae87bb0f7493683eb17ce0f8c60a412f92c204bc4ae889f0fbe314a1eec45907ba49b22ffc5a90bfd34867d781692019346e0f2875721fd345e04e956e9a273abc7388cd11cb5343e2db81e480b7220c942805a9a1b3e8434a4d0981323ac2683c7571186340e2e08cb099ff02647554cf5812e0372677ce47013e3d0a676c09d01b933ae050909e99d34454b1e902899cb4d7c8764cdf8142025c7a14cdd9eda1d5c7b94cdb806a490266bc1170a793356b55865f1031021e019808699a7334c79982c92159334e16297468fef1b7c3fb4cd1815a3342202c3c3080922e67a4809f1c9915962e08c64880b0af40b884052c7a22e20a4c5430306151a001c5490b5a1594480890b22ee49cc0a4800300f92ca634a877d165108b60b4822c94d733546698a6b19d933566998dd5012233f2669c09f0132336a535c0931a3d0cae22f832a93130b144c448e38a2629aa304c5a10306150c27693c90a8e2424441820b05860d84018860889cf13ac27388e299a324844014add86ea1cfc2fe942c930b0d844038725130a2112440cfb115ba00c4571422780620d84113888101a9330ea69857c997b16cc36d84da991324b446a47f38fe63daa642c03f227131ae5a08c6d0ab2026c0508e48913715240b7889a98c7318c04f80991c75) (q (ReplayFast.packedGroup 6 0xe7c34b8355197617f43ef83d3197100de3e5807f07de0944906803726be051c13282810f6e2ab43d38d230f4215c42b68c6315824d3464780cb06ea30320a3c0370bea4d7c3e58251241a0fbc03f85a7196a1edc140803f237247344d991390ee615cc09c819d028e037201bc7cb006e171c01b87cb04a248341f7807f04fe1edc185803903de2ab42b8856d158250b43498abf009e0fa462781fb246a08aa1f4c32307ea0cb2185c07f07de094401b827f0f6e1f2c132920d1172132c6408c7884ff1f2c132920d0cf206d4140803903de2ab42b8856d087a4d34a16869304fe07ec4af841909fa0c2c1f4887900f602644f08b75018a3eda185cabd18122edc1fd807b1eb509fe3ed8c5b00f6199c7bf41ef8f4e170201bc7cb04a2483403f8037007e46e48e691390d26129c2b9932f29c61f5424791c90aa100de2d383ef01161edc3e58251241a01fc33c81b50502187413f8037295e32c43ea895f03de1e4c185857709e64f0c581430b83ea15cc5158531190d07bea578cb1241a485c28685f7192a07bc2928a2a806f1f2c9068037009e352c3ea427f8f961e8c3af8cb10faa107c20e8aab175a01ec43c426584ca1a4c8dc4265807e129c2b685c084a31d0c1f7807f0b4e1f2c23987b7011609442e391cf1559094604587cb0b8e022c31887cb03a61f9c2aa82510fc657540f981f903f6332c6668a3915822b841858c0d04fe308c1f6876d118a09923f3caad011518c664287cb0b8e1f2c55683d704a21f8caea840d19960a9431888b88fc71adc3f1463196be18c434a9467198d1f8e45c87cb025e1f1c57f8391235a1d84332860b18921f8c662476199de2f9a239c3ef00fe169c3e584730ec2123c2e387108ec3169c03f83ef08e61f2c3b091cf0f7317043e847618f960a0401c87d111861adc0fd822b009e48d236dc2f70d2d1ade3e5886f025d11ce2398c850c3b037404b80a11e9911ce3e5882907fe2ab41eb81a711860a04206812f08a2509c21681fd18ce15f2206c03908e207cc0fd8c6f0363013c0d84281881a0264140440dac8e3d321ffc7cb1966022c38887cd068232c21f7c07f0f961b843fb86c926be17d475a83ef07fe027404990631e9a47248e794d513650fae0bf83ea87ff4d7c75a8093190a3d321f7d35f1d6a17d434b82b907de0cb487884950092024c7a68ced0cf253cc8e491cf202a220445a8fb687df0bd4629407f8b4e1f2c03f83ef0d4e171c2068cb50f6e0ffa206c07f0d920ffa1f7c07f0b4e1f2c1f7840d0f6e171c045440d80fe0ffe9a78a7a87df01fc36486db0fce507c61243e58f9e1f4c65b434187a617f434a407f86820c4c2d387cb00fe1edc36483ef26be17d43538cb50e862ab469187a10ae215b45608b11269a127c8f7837504aa308c1f28c0c87df01fc36487b7269e0d042d387cb01160ffc90694af199610343ec856d191e0fbc0fd853114710fbe2b88ac10ada1f2ca578ccb07de1a4c57e43ef97760fbc03d87571ead103603f87b70d921f2c2d385c101150ffe3e583ff054f57541cf876105ce0a9a1ffcccd155a0944665812f090607e40fd8b6514720c2c606869507431804a83430b87fe03142988757191e13ec7e042518f96230a045c7cb196a575490686b680ff4d3c1a083130f961874206935f0bea1a9c99d807f0e862ab469187a10ae215b41ba8b11094e127c8f7801704aa0f8c045825118b607cc197808c84a3304478181691e2d022ea5a8c55236e022a02dc02b00b501fe9a7933b119217d430f85a7175a32d465587b90d2a01fc239889e80ff0c4c197833908322f3c5a48bfd04a20c2c1d0821d00fd11ce3e594b5233e143c10283bd0117022c1a2440d8c3a0d042d387cb081a11cc906869313262ab42b68afda85a132c24f4a97ad223dfa4c9c69305ce1f2c65588c319621f5419c8419169233c45fe44738b4e0d0430e840d05ce19e40da87cb0fa2230c153848308e607cc197833900ce023412d861b099601543198e3107390a9e3e5812f0f8e21941c88383068a019c15347d18f961c44aea91bf0bfd1c463e58710881b4d3c3e587d122f6264c55687a10ae21d7c4648a610fb607cc20c840d159a055c5be83e3152d2ab63e585c0952f04f48114993a69e45ec4648bac90f31d5c7bf47d18f961a5c30085fd155a23245db8879157d1c463e886b78ec21d6a333cf5b07ea1d5c625461da69e0d042d386db0fce4d7c2fa8a9705720b9c30e8d230e861e841ba86671e7a39447ad8f0300561adc2b88b111e2e3d9c24a805a8d6f0d840158d4906f2264c02d8f168ccf024c3338d0b031e2c441bc466781263b0473486b71cfd18769a787cb0db61f9c54b86a7068217049a787cb0db61f9c9af82b905ce2bf47bc85431ca217d426b85a70d2a1c4433383391ece52d4334861d04b62c560dc933495fb024c7608edf1d4a061457e802f2aa1199e3e5889f18d2199c1a2850f0116081254bd34f0db64ca43f348c9919254e47ad47e79efe024c0338ee48d4f48343a143558d4e2f5462143418b4e1f2c17583550fce2a5c3db85c706812a5e3f382eb237229ee53d80970126019c7494a7b962a3caa3f7d1ff068d1f9e23e95270f960bac1cf87e70bea54d434b919f1a591f9e23e82eb068e549c3e5839f184229ea3edc7cb0fde2afa1aac7cb0d921b6c3f387db0eaa) (ReplayFast.packedGroup 6 0x3b4464a854307e9169e03c8b790b4d18c689e8fc9204e18762b093af279117e68e78ed08b4f01e42d3809b182a4134513826d11aa2374481883f0bde3e648e088f7279e420401284010b322c8a2d3c30b00f23b142fc91c10b4d17e68dc91cd02ba3b446738e61279217de29c89008bcb05d4a1a45a79d1616947628507007e39840e6951e8aa3534c24d8c9088f30ae416b8b9125b9107e3389583115101e6185841f08f201142fd81d900f202447af8495144e141c46a85a70fe61bdc253850f29a600947b882d70d8225a203cc0451c923b1416c84950a0e01e476886f7094e143c62894d3004a3b5c0bf86c10cde2a84458962e80f3392416c8f390a7231444808551000201e498884e5248619c425988f888f3107c18581d908f2024479a8f5f04da125451388d511ba20fc2f78efb0b4e16743f945a78a864f4223cc39b1c923b1474e802f08f21544768859d89f606842df85768aa314e4420807d02de246473b45398ce2253a23ccec50a0e392474e839b18a23ce4768850f004a0c041b084790a2b13e4a69837516dd143e2df81a709021e7cb2c820710420efc09a448d8b7e00bc2ec85f90c860094180837506c20fbc392880716e2002c28a884088f316fc7248889230e39dc01284738a9e4aa45bd441f861631aa20cc11d022e3982185c30b140a2de414f830a87ff141c85c429f899246f45028039009e4a0c46f806d05160a7c698846287f7170c1ed43f58cf63242185c4c92c4a0c2a1f7c17f13090c2e1f7830b0d823dc21f7c39b06160fbc3608039099243248b38e1d1c3200bc1fa81271fb63ce48ac92470b7e12842ec85eb0bf21394279871d0c861e4401294f9177e26121fac0390992435a1f7c30b0d824a6a185c4c92c4a0c2a1f6d1591e723f6a1dec5bf19290d5662e8a1f0a723292185c39b077a00e4264804f00da5dac1aa83eb061645121aac4c9223a0e6c1f683eb06a90fb689e83eb8a0e0fa617d8ba487cb210497a43bd807213241de85fb052e514433689f329ce4634a1983bf01d2118a1edd081227a1694bb643bd899200e41de92a1009e4a64925948b18dd0f4e633837300e10ef61de9081087e3daa1dec39b0b8616641cfc2fb17590e6e16982d91e690d567af89c91a110d0621591bc86730bec5ca430b8b7e190c7988301175a2e54185852717390c2e2df864306023cc45ca8bad0a6a146c4f091ed17490a9e276854684ff46e46c48a0505f10996502835684a303549d78568843b359453f41ef8f62478c4a041dd85fa2ee20a3caad00ff00dc3e5807f26be1a9c0a381dd1a4607bc3db87430f4e08742d18cb5145e1b2c75681191f5d08763e5850f0faa0edc2468393026907be03f81dd1a461f2c35385f526be00dc76b8fdb0b4604643a187a70f42009434c81ef05e64d347b884e50ae60faa0f7c02506ea09420eec7cb249e051c3e5807f0d4e00dc0ee87b7196a1d042a1807f26be00dc0a387cb0d4e1edc65a86cb1d5a069487441dd83ba051c3e5807f0d4e4d7c01b90fb1dae4c9c0f78025242e117c28691430a0e326464a8c310fa652d464b41ef8f960bc420e90c90faa09b48cf83bd2d6907763a1807e828f168c0a3803700fe1d0c3d08755004a348c3e586a70bea4d7c30f867903de0b9c1ba82510f6e32d46568c0304ca32e43ea8339065e2d3c5e8821d03ba1a7c2f24265a96a467c622838307b6234460f42518f963b5c7ed90c902320d844f68c0317fa143c3e98bfe83df4c9c03f41478f96493c01b807f028e1edc3e586a70bea4d7c0f78cad1356094417582e705da0094132833908322d3c601821d1e6a430c74e8027073509963e587d5188a1cb4a4e87ad18061ddc1ed8c1e84a34ca403f4147828e4ca20f7ca8b0d2e0bac01281470f6e32d46568cbb06aa1f7c3c283391972430c5a7949d043a300a0a3c2ed22b209447b8407f8f9601fc3fb814701171edc2d1808a828f051c03f80370b46457c87d87cb0fee0ffc3d3802508be30fc3e2930a828f1f2c03f87f7028e1edc927808a828f1f2c03f87f7006e457c2ce8d0680ff00dc9a7827f03de1edc03f85a30f4e00943d087cb241a19e404586c31eda051c17386930ed61bdc7eb83751461051e8bd96c7176101fe0f787b7269e09fc01b87cb00fe0a9c3e581470fca1be43f58341199d01fe3e5847900fe0ffc01282e70d8603dc2ba84f909f6538c7eb83750eb60d84aea8c0283df4d3c13f80370f960c2c90685a30f4e00943d0915f0f9607bc173869321921bdc7ed837506c22fe45fe86350c722ffc8ff8b0c83df4d3c7b8826508b207ba185c03722be4d3c13f87cb0aea549c27c84fb004a538c7ed86950b461d5c30083ff0eb632dc86483752baa0d84532427f8f96493c3e5830b241a09fc3db80370cf2022c4d586c322aa3db41cf82eb0ed60094017839a873f1f2c9068bb104ca01ec557841f004a45ecb63430b8f96493c13f87b7006e19e4045807f0d860bac3b591551eda0094017878513520e6a13fc0370f963dc48ac859d04a20e7c03f82650f8a1e3413f8d55210d09fe8bd90c908fa5baa132c7cb0fde1f52128c2eb05ce00943bc90c883df1e9c012917b21920b6c3c687c5170501fe34b85fd0f960e7c03f871107a617fa03fc6970bfa1f2c1cf807f06aa0f4c1f241478f9633343f487e1189e0d04665407f8f96))) (q (ReplayFast.packedGroup 6 0x9206fc1271bf637dc24080ed01be0a0c1498b4c84f301e406c80630ac60f6c185942d057212cc2838c9d04f2049c0349491168632941de863d1ed909e603c80d900c6158c1ed84b3061650b417e8507193a0d9413c8f6d09b23dc21b2c74f0e96199c708427987b2141c50f8c9d057201640e983bd018213dc0cf80ed06d209e406f8bf316020e8c1b2847111420dec61a43bd8c6213641f6431d9ebe1214484893311ea450a185c49b0c060c2c18e82d905ae3dcc3218024863b126c18e86030bb210a428383bd19062d0c8d78ca5064e14a4b214429a28a3d7c2df91d3111215d42e98fc8877b141c2148a1f190646ac29583bc8ba71df4ad9897e86170c2c1d2c2c1174a2e7428c89e1024e141c281430b8bb20ae41d281270a06174c18586308a073d7c684913c874b08fc15c85d900b2074c34b91ab0eca121c28183d9074a141c34f43a5943e320c5f98c350bae03241d24503804a140c2838a1f19062fcc61a852b07e632544028ca68d2f0ae434b84290d3f3d7c89e8f39164a3f2234bc0250852140e7af913d078e150cafe925509090c76034865f046e0c7416c84291ebd0f6e01c94d30a26014425383b7a9a6140c16083b707b5158e0318079073618cc2b182fb0c5f2e943178507227d18fe2df879f12f5158e034839b0c7e52fc2b14667994a188c64f463f87360bec31acb9d13c214645d246338072144cbb58387072e01443e4462f95e22e9413783fe8ba344fc214c507143e32942988c82861710a41f642618e0a27d2031d24700f2036403185d10072180c039976b024e46bc317830b0a02137c31982611ed918ce16c86348617180c8d78039061618cc8b0913f0b7e141c62e8ca50a66325231ac5010c62137c130c63304c218fa317c0390941174e20c85071905174601c86392ed6491c254d279046e194c1608b9517662edc5d2862f0951018e923839b00f218d438b87030ba2143403185d3235e18cc1f5913e8ba701cc031c6350ba61c5c03c803901b2199c9268639024a018c8cb87691b76039e05f81c501cd199e31a803901b218e409389ef094119162838f5e8c7300e486b463580f200e44c14631a2aa3ce47eb456385f60c7220ccf6b09da3bea072c1c7079234d206cc07901b2039426591e909ca534c1fd84190da6420c7698635227d106662e83f50ac6493409884191415158e2e185a518c90fee6408ed3097a44fa0f1d13f22aa12542a193da81cb01e45c280d900f2158c30284b307f6181424d84b329a6013c8dc91cd007e039427c8fbd0ade06bc012845d0c62078c03584ef292248fc2fc8a3b07fe30d20f1c0690c72078c54789fc81cb013c2e185a50c7201ac5a48327187e039420d896c8c7301a45159593076a106c6b2848a8c0b013c8dc803f237a237c941806d249608dc1cb91968ac746e48e6803f136647a425983fb0966013c2b18fbd238206bc012845d0c0a01acbb586310bf22cac61a831904de0ffc5e2822f2572118a318ca29227d181632f80690fe230b4625853113f9158e02785c30b4a158c0358b49064e30fc20d85f99aca1d622b1c0691456564c20d87f089df177c86644e9818a2fa208fc521146903666358079023e0364a6984fb09d23db47918f5f1df61b4c25d8507022e317450f849b292201a464e8ca50c7a2d0a274c0952106305425d83fb982a420c26c9086876f1434382871707f6181206cc11f007201e423f804f0ac63db47b98d331ebe1b4c28383b709d20b049748039094e0f6c1fd8ba526d208bc11b9421004601ac3c880d90af913a67b68039094212cc25385d90bf10ede79185a51ebe141c7b686d31df6073478783b705ae13a401243b79e463d7c2838efb022e3db425084b3094e176431892e907b60fec5d28a1f045e08dc2318b43076e13ba318cf5f0bf33cd41378f710b4f3c2c5a245638072129c2ec8079012a420c60a908705b210a6516918a87f75dac289838702121d941178bb70a6227821edcb9d190608bcac2411f80f2047c2e194d307b616641fd8f6d13223d7a1fdd4d307b616642e18a4f0da6325404a83f58a0e30521edd1550da60fea08fc5c3007201e41fa811f0b320f6c2148f6d1ebe1b4c2838c87192a5dac286851314561c141c385310eca32c2214c04f05b202548418c150da6141c5d68c952ed6138411492b487b7047c2cc85c3073610a41ed8f6c88530e6c08f85990b86025484183db8da60e7a08fc04f0b8645547b590810da60f6c16c85a5175a5dac28984e10e0e514c08f830087eb170c1fa859908520b6404a8c4688533db477d86d309da321a1fac5c322aa42047ea86d307b6169408b976b14550c2e8d686530c8908362148a7280f301e418585a707ea473c2fd940f09ca0fd42b1820d239a47240ae818b0c6108362fd940f09ca0fd42b19457004a289c46a890310d217dc8e691c929e605747ea8d41041a40c22fbc5430b3218e22b1d457004a3b142fc85430b321e242fb856287eb17ec93484b3007e0fd43339485004a0b5c04d91cd1f7a30540ae8401144e19c41e1854f0cf7154c46e4635944e141c46c88ff0c69199e1fa866701363052333d40f09ca026c8e6908102ba153231cc7890ac518d608e85a50a790fd6a0794d309ca3b1474584950a0e0fd4a428143004a04c473081752eb6045c73b819913710fd674585a50b86) (q (ReplayFast.packedGroup 6 0x7be321802f07de286209cc5331759037e031805100eb026404f8e4e80a72e6c7a98ee280a3018c06f836500a24b6c613405180c6309c06f836504fe018c61380df00c60d945bc8c27007e1b648e691c90f7a515c8dc85a1077a1764301823f046e0e8c47684db096647a403a806f19fe01cc09c83a50a021d9402980511a4e07d40f783d50e360c7cac5839c877b1ef4a2b91cd02ba46e42d086d9237a12cc26d88f3108623b4448890311d626cc27282b9262219c41de83db060a1ca4aab8ce90c1640ea1edd14b172640fa1ded12d222a528489443a58dfe1c321d1d2330db246221b2c0df00c60d941bdd1cf184d0d960318c2700c6037c1b28b790db249a42fd84b313661394050809f239a51fc06e85a102ba062c40980f286cb037c031836501422de406e4365984e1b64a2b809f239a05740c580f30b36150c26591e909e2139475c84b50a8d0a4e8de89b309ca12cc2a340f39d8e39e475e84952b75037e0318c2701e6018c06f8099021200e436c82fb0e1e16845d6821d0a0e2e94286810d177a1c5c9eb8c6e843b3da42df8f608213150c36c82fb0e1e262c08484c9172a12d479988bf1ecd042636c825d0ce2141206fc06301e60264221829301321684221825d0db2500c475918f11da2244919821d0a9e04244b5800b143a3e1c7bc85bf0c86037a084cf691ec23c3408495c8863b12d4955429384ba150c10e425d896a13047b1421d8db2500c476821d092a4f4210ec8bd1ecd07667c385bf1ef103ce63581d900c61b640798099013e39041698be7092a12d4a0188ed24664f4426885430a9e1a1c7258e3d02131df42df94f881e7018c36c804501e617ec04c809f0b422f9c24a84b50a0e500c47693d10a86392c2df8b19094d03ce031809917ce22e4a50828081bf0b0406cc2fd175901e67ca92950321018e03180d900f24214084821d01be09948a0803f22ba47347de815d128a40d206fc29f0b86450428390850b4a457406f80f31929087603180792acd04268429567140a45748a084bb02125214012975b2e9904268a090850a0e169401f85c3009e4d1ca3f8109004a117410e8c3080f30364031825d239a47243de92db02ba068c7ec903522ae0094056914100f2431c149827f22b90a4e01f826f10fa235447d85070b3213b425d84ab0c9a089a03cd1c91fb21ef481a80ad239a068c01292db22ae28148ae8079215e2dfa12ec0d916f2018c06c91cf22823b548ab825d0bf649a44d984b309ca141c2cc8a2711b223fc29e811923923f6212ed1411daa4574460916281b3018c7b7961f00c63dbc06c90c705a2459412e915722820a4c76a80390a0e0c7495084c91fb21284321802506020d061b08514863b09748ab91410a0e3dbc86382d122ba08cc185830101e62e92185c5bf034e120431f8721230d0a4e03192b084bb3dbc86382d12c4e09742648f39223a3f6212ecf6f2c4e450486382d122ba141c79c8fd903c6049c7b790c705a203cc7b78ba5060212040cf965b2d722a82079c6c722c503660318f6f01b2110cb1340d9a282457403c88db1086254c8b14079968a458a031c07901b2018c18580f30da60c748e7913f092a45542a19457004a53cc8e48ba9068103ce06c80f3239e0364079830b28ae018c1498ec51da20974338864685270c2c06c80f300c601e4a2b802508f253cc8e68d410526057424a82a90683513481942a984ee12fc265834084f302fc12b425d804a110476840f381e6018c06c807904ba009416b82791eda3dcc72482770b7e474c77d811905fa2bc469c89e084f3036403180f304ba009416b80911db216fc8e98e61004a05fc17e8a61031e11cc73b425d84ba02443218ed884bb190c7b940f380f2018c18580f3004a0b5c26583fb2c1503ce13c804509960fec0798277166e0aa493c851318ba097416c864484bb31d459b842b0c4a09748e589ac81e73b141b2850706d23174a6984e12ed603ca1b2ce491d8a3b4473082d925ea14e4420430b80c6036403c830b16f20c7636982788617018c03c82a516ee0364185847915e2362417c430b80f2018c5bb82a507360bec5784295a1860d847ea42799da602447b6406380f22e140314233a9a61434130942c83c7144c1c384dc80c700e406c807900c647348e487bd25b6068c8dc8025057208cc084829303c626cc09c81ef07aa141c6538c1b0f124a9a0f1c5d90c0608dc13c81e2852744f40d9902684f312ec2838c5d1686126c1938c3503f207d468887be8213534c28989b3045e0422119c02501be09e44d9813923c608cc1ff8507227e44f41e390270bbe15e213cc0250bb21cd411983ff0a0e44f41e38579204d08ce0128ca70f1245548618fd504de0d845a1823317e503b601c91e913de260a06fd4d30a1a09844d9406381b201e4031856307b60c2c06f942d01da09e428391451ebe16fc16c8bad0a3a147c5db949113c109e664e8ba50d020b6416b8ca7052a3dca076c0d901be03b413c914481db01e406c806301da037a13cc64305f903b625982fd01da190c26c916681db190c8b040df80f20364031856307b60c2c06f83a501da3d7c16c8ba50a06049c4f08525176e527c8ed801a81db139424a8507193a2e9433e868105b225947b540df80f20364031856307b60c2c15c942d04f2451489e83c70a06150c27b80df063a) (ReplayFast.packedGroup 6 0x9fc59944298966135c3c540ef81de3ab48e791cd239243d40ae818b1f5e4f24806890504334a142b040efa5b643d46c487bd065a036680690e9092a566203cc05103ca01e406c80ef04323c742d48f4326ba12d4467940303ae23ac47785c311ca23f43cf96411e12104c8cd8ef509ca335a0ebcc952ed6043451581d715b508660778cf501b103be07780d900a2086472183679e86233c10f421981de036403c805103ca086404987611d5e168424a84b50a860a6414040ef80a2079403c80d901de054c1b3814b1e8d0d9e06c805103ca01e407780590902074c1ec815326ba028c42888cd06ee0d9c77a84ed119e104661a94d318590d9e9ae8d1f136254cc0868367295a30d20fbc113140d03be0a980ef029712043cf874d029503be01c80ef03ee43ac20890ff0992435c881976b0d7e0c720fbc0390852132422190d72ed607dc84f8fad05be3ce20fbc59b0a86125428384b518b20a640fb8fb703022a32214c543166610a42598f9511da240c2258fad075a3eda225c181143510a6599859b0a86435cbb5831d21da43c4260899f053107c602790d700de36ec8cc8c6f072207c491d40efa23a13240778341a1d6081e20890fe81df150c88e84b3090226c40e281b916663e5447588e508d2402c878816f0cde499206cc07900a2079406c8c6b20b63d14027803921d203bc3cf85a50a0e081c7d78173022e0734806819b2336330c5508aa5137219fcb818a9d0936492a077d0e90072416c7a290f502f6167c1a084b3099243dc2e189450a0e40340778faf022e4f24204d2eb140d0d062a190e90072416c7a290fb0942254427289012a49081e926841309664ee480640ef832602d454d976b29a603ba06cc05100f2079406c820721ea08668c384fb0a1d081e75689bf21d1071e0cf820681b301447a28dd500f2054c0f280d921ea052e2df81a7080e0c2a06cc03903ca12046ea815321d2141c06c90f709920a840a58faf1e720ae416f864b2141052e2cc8543024e067c4d889b50372071c0778591201a1394487816f12064c4206cd0e90a0e01640f2848103a60f640538851119a0ddc06c8faf030213b44c790fa81b3049c0cf89b12cb60434806816f150501e602881e500f2052c06c8c6b065a013c06e80971e8612d4bad8f0904623bd408b82191e92110c2648301119e10245ca42199a32347410c40d9829601e406c834117ce1104784854f0856390a1a0c441012639c4225876081b301e42df814b065a10a42d082cb068252b406c4429859a0d0459982cd0b4203621a5c5a117410d0622184c9060213520a5c079085231ac1968f4520b605e4166803921d2141c1a08507009e169425d8945201a08c47d7834b022e052a118c0390dee24ec27d8195016a08c21a0d0f7088613249508301214212841a08fae88533d142148441201a112c87444418b7e24640c781c5088257c2225c4952d0e0cb2220c1ff0406121c8f944298b7e3d14166832d21d20f6c06083d51082463c87d8b4521ee110ca20848d21410f6e8e98fae87ab00b4b33407980f20f6c67a8f1d065a3d1ca2389010a860f547a143db865a43d482d8543288e240487483d5892a4f5203cc3d500f20f6c2148e4317ce26fc7a3442b892a289c9e888d488530cb4264840908860c044678afb1e85102615c82dd0c963cba1edc3d5065a0b341ed80931d5e150c3c4859b090a242449996551d690f6e166807907aa0cb40a984c90072110c88e90d70602271426a81fb03ee07c4204888d156a31ba03cc3d500f23d243688f47065a13044e64079865a0f6c36884c100f243ac208d4a122050f6e87f90ed0a86166c24a848527aa24021eac32d21ea3d142a18789030a0b341ea83db030a150c26485991e7212147d7890b024e49cca7384d321410f567a282cd065a43d41ea90f687b73ab4013807d108e241c2cc856687ab06142a190e90b3212ec24289011216463c939850912d50ef635d861480f31e240c28078874b063c0e2954518de4d04a7c43a396a20bec566436596a20bec0dc92e32c660e8c9018bbb0b1a0d921d1c1b925c616fc5d6858506cb13845d241efa7a6289a06fcbad172a14d428d852713c22e948f68b9c80c712d428240539042112c40b405180c6014402980df06f6309c01c83650746132495094410942176427294d303de02647c285bf142107be7b29153217e07bc7e743a384664a0404c8f851efa16fc2d085070dbe32521b2c44301323e147b28f7d167e16fc2d085071f063254305850d0a2646d465740df80c6309c031805100a6037c0ce8b7885531b7c153419d940a02848e6947f01ba06740c58a190b420aa425a8b3f12de150c8e6815d28fe46e401c8293046e0c7e027806b0bf207dcaf642a9a2923f3c668902c81bf014c028806301be02647b28f771e7612542a188bf1f05037e221807581323d947be94a11f05014e028806300a60dec03a405380a2018c06f8053184e2de493485fb096626cc27285a105521b3404f8ee8855351fc50c83a3013e0c7a029c0df00a2018c1b286df05520e8c02983650dbe00fc05080dd1b12286404f8ecb1dba399c75184b710fa1042154c2a90747472461342a981420374a2b94f30552027c7658ee31cce39f424a84b7015a2b2420842a9a3720ae476e9169055245221b2c09f1dc50c7e76e81491ccd)))) (q (q (ReplayFast.packedGroup 6 0x16fc3cd814a83b315547c38f7f03b23d9c2d085070f361b7c0a5cb190ae9007e07c800300f24d7c00f81119e923d34a508f42803f0444001807901f24d7c0da86cd003e3d8c7b48ef91ec2168427684c10d5e05244768f5111221e7434a86011a7d007e366935f0072121c283814b0c16135c64f801f177906d67c38f031efe3de47b385a10982141c27686df0a863e542a3814911de2f747ad88fd090207dcb2d411180f2078c093800301f219e40da935f02961b7c08881f51ec2168426085430d5e23b447988eb120620b488e92b504d20aac12c836f250e176432785170a4a28521b7c4e509362ca212cc9a3193e41ac355885283eb1b7c3058507193e0aac95a4111824e030402c8d491f0e351c6a18f791ece168426085431f2a141c47588e5009e4ad423482ab037211e4088808d02ba096492981fc82973dfc7b18f750b42097423b40f9800601e47b88f4526be3db42808f5e800701e433c814b036a000c04c81f503c9000e0a5807926be02640018325098203e48758fad21e2150c3579295089503e6a508fb72206168428384ed0a86112c0c08901120a151c8c788fd095618a429d400380f2078c0a5809903ca4d7c19284c1000643ac87885a10a861abc476890301f24d342ad84e516964c4207cd0f10d5e23b46f686c51b9a372409380c100b2427c95a89190556402c0b78bd30a8e03e41968519033e26f2001c079029602649af832503c60794a50935f064a130409380c100b2440c6f08ddd256a24642d0850704d20aac80a816f08f20dbc854934d0ab6139419683c30592000a1b7c2c509090c9688490ff21da07e62d08472829701e40fc814b03ca01340fa414b80f207e419284f108fe0dbc7e491450b7e1e6c0a58575074a009427280ab204e4cdc05685d90c02089c85c436f86de14065a288db1086254a278c07926be383c8b081f582964ddc99b860105ed07c686b81f503e10dbe192935f22ce457c70c8fdb0b7e1e6c0a5857529f2009427280ab206e4cdc05685d90c02089c86443258dee049c9c784fb0aae06842fe84fd01e20e243a58e210c7e0dba0fcc07926be07e487d90f521ee150c2cc83251f5e0604276898f21d10c9687d935f21ee247c87481e3092a141c5a288d511b222ac489858f0d461ab464f8263179907e603c935f007207e424383ed009e137419284f122a90c9603c81f909ba4d7c1f6804f0072121c19284f18d8e135a26ec2bf0a05135e283860b193e1236bb585130d0601ac1c38618864b458489f86311fae141c16a832309da0c94012848108210fb615f83ec890f519c30b89ef094d07e603c812703c64d7c24392b512320aac6a081f922aa44f4363860b0a0e327a0fcd35f024e4ad41558269223a12cc48c847f018201642cc81f9227e409c6fa8df91bf61b1c0b780f9091a12fc85c934d0c020e9c41e86950f1e4512246c849108e20b4483931109ca145c957928681f3325450f8c9f1542183407c41f98b32125428381f90d8e40cc0b7848d1082240498884e5269a03dc25fc02f05a201f2246c8e52c3a546a0fccc95143e327c3a386130c163834819816f154203e60f681f901f1121e09380c126be01648b38e1722be386c70e8e19057e45642cc911d256a24648a184b304d20aac81b850702de078c23c848521924d3430083a70d2a1e3c41e44858a0e00bc03e88491082220c8c7896b0956002c31041e3a9a64d340f14479992a327c50f8aa103da07e430780f995b230d43b7886101f111ce28384b508e511de2838473867a12542a185052566235448784ab0d4a163a230c54f0b1d06fe6a7901480a7014c3a840ef88ee07ac944808c80f301e402880ef21f206fc8308461013a3aca230d0ef037e43e414f8307a20e528488641bfa39e43e488081bf007e3acc04091c90316075e7da88b5202506fe87c910123921ef46c48fb52026334419640ef80a201e487c8f4b2c1e01e402881e501de43e42df8f4b02a643bc24a961702960cb41d290130a9e443419e94a111d2441c939844317a6429a077c07900a2440487c8f4b21de1254b0b80ef2026443419e94a129a2441c48084c9100644747da40ef892a150c0e2910d25ee0cf47da94d11202112a03cc05100f203bc0df81d7239a06bc196803f1f7a037404e83071a2e09fc738430781ba47340d7832d238200fc7de82650c0a12cc20486d128ee23b4475886911ca586cb20830688131184876427f896a5d6a0ebc1bf00f203bc02881e50c56170c8e680dd013a075c48e8d17092a141c33895b92ae639c40cb832c83af03748dc91cd053e1814259827f08120cb40cb841b084e20743da8b330ce2075c4d385930a0e402a204c4090da251dc0eb88ed1206511c28390ea881343fc8768fb3288e141c08b840884ff0a7c30284b301ba23dc9e7832d122a511c48388f1166651da0dfc079007e03bc028905b04fe3ef48e0900d1f5e153c0df931b10d2243cb2090e884ff03bc028807921ea170c82d859f21d226fc2838ead03ae0a7c87b86bb21f503be03c805101de473c6c494f321d60cb48e6900f092a0574add40ef80a201e4077859b0a8609fc6c491cd23720cb40ae82b90f12159c48489011266463cb2a8a2721e109fe07785551b1247348e4832d0316344c07785431b120cb43c491cd02ba46e415c84290b36159c48388f11f2a) (q (ReplayFast.packedGroup 6 0x16bc3e58393084643a2062c7cb21ee523c4d24073818a01cc00186d700721f2c0848f33062b141c09684c901ee0b4e21e8233165904b625094d30639042608480c500e6000c36b82d308fe04b425984c9046654f4479882d062a0fac7b1412d8dae00e43e5924d0942013c86b83d3076616dc096886f067212d46958f67069e1edc69d8f50867331942b68b60825b435c027825d1b7625f46324109818a01cc09681091e6d0c5636b826f0eae13042ef864e825b031403980030dae1f2c18a84c9025a3dd42db87570b8213bc8db8cb0862b031403980030dae1f2c0968f61096a037a096c0730212031604c807380061b5c01c87cb00e6132421e80c51e6a3db466e83cb09de126c0348484818b01cc264803900061f2c21e86d70736144400186d700e6132418a8339018a01a40968363034e049c01c87cb06ca129c13091fb22e214cc89f8fd70a0e2fcc64180cb15410d9600186d700e6132418a8339018a01a40968363034e049c01c87cb087a126c63383cb15663f5c05581c506ca0e8a1b1c39b0dae1f2c012830108be2bc418c8b872bc22da2062c073099200e400187cb062a0ce421e86d707360d8c0d38485018a144607b87570a130bec5db44858f9610f42538261083314342e88757146a323428c8ca4818b132401c87cb087a1b5c24d84fb079644fc7eb804f00d6534c1b98507143e2fcc0628aa087971d5c2ef8cc086c70e6c36b802506021e0c4f08bb7177214dc2988bad0ada2e7219cc6d71ed6430c8aa802f027309bc1b140738736000c36b80730671037e927856480e70c5400186d70072037c6978d331ed6128409c807318ce0d3c7b684bb1ebd0d3e0d38039094213cc1e5924680e700e425084f3248e01cc00140df80721214250834f00060e6c20c81390f960ecc0d386d710de13a42b680df09e310743ea44e996ca04bc05581fb29f10f2e2f58407093a0a843d281fb07950d3e24280030072128436b84f3248e01ce3e5806d00e614441a7811e86ab069c01c874b087a4d8c3d9838108f6101c17d80d6823f0d54291811e82730e6c36b8025060204e422f8783177252d45c34485862a000c36b87cb0c72049489e924f08471704289976c88330c5400186d70832493401c84a10f963f24a698fdb10de13c209cc02506021e0c5dc8bb70ada04e220cd11d1fa90c561cd80030dae142418a84b309090c5628480c100061e042aa839b0dae1f2c28d84190b5e0c5463b8c572852319218ac0030f02142421181130736146c2aa80c1083216bc79a803109d21b5c28a8d331a5e00e47af831509760a847b644e9818215544088f0f0ad602b49d8431588e2063417d894d0629108e28480030dae0e6c2aa85150f0213a421184858992149c27684848847282c5ca842318ed146e36b848525ea139442494511266176498b450980061b5c3e5851b0a12049c7d185af0a3a13240348fd70a671d5c277451d8aaa000c36b87cb0ac9142628d80030dae0e6c2aa85150a123e8c31c84c91fae09bc3ab851c8a131e042aa839b0dae16bc0cf87cb0b8232cc0ff8bad038e1124284452787361b5c3e58f351eda3374137851d8bbe193c492931689df09bc27791ab16b5146e2aa80030dae1f2c27481270b5e5dac7e485c12ed913a625986388847109c21184e9152114563e580250f0612be18084ae89af177c26b45098f965b74a2787c30fa913c6283974a89af1b543c095e5197912be3d78bb8890b06043c092f5114a211c268967a88f329845d2964901550d360cf80b5069a493c2e08aed0f5232ca23bc7d717750e9621484c10a924042155d59d248d071e09381c682971b1c49b40638cee0c1425792248007052c03c80030066020c15c92d90346057496d886d238a1ef433c8063065a0aac57191031f62403c2a79762849f0f0c12742ab865a4d7c15382ab063e43b484f84c10c110c7e4e094a120210aae6689014854f3edc7d994a11f59018e03c814b00064b640d192db006621b48e287bd26be121c03180ef03e20a9c88a82a9a17608b481442a7854e42c42859128854f1b3402784d708e507c67e58fa50a163f7a077d12d21a23f8c116903e80c74d7c4368033238a4b640d18add01060ae40ae87bd01de018c154829d0b36150c366815d03e212cc15342a98d9a0aa42a183a5099a26541b0900085531b3425a814989da0522031c0631f7652847e040638d9a018c7c58543099a0e92031c4950cee018a077d35f25b2068c0ae87bd01de0aac88d91330a86166c25a82a885570aac25a8cd109da410c36f81498b5a0522077d35f0066020c96c81a302ba21b48e28fd11fd63f9c2a1859b0a0e12d436f829320d617f434987b5009e07c418f93c501de2062239d03b045a03da1d2c677060a22fc9809001001e56c2155ccd1205d052e03c800325b2068c0ae92db10da47143de8025029643ec850900d1f5e11146a09460829701e400192d90346009496d886d238a1ef49af814b05560dbe7e49027045a42e2155c2ab22aa142c86142ab83b207d412cc6c70c1612ec4e541f5803e40ca0eccfd70a163e8a0a5cfdb01f340dc11690c8803f02b4912400380f203e4001935f003e07640f28f4926ba16fc3cd8b170b42052a0ecc55526be076436681f51ec63da410e879b0b4213040fbc575131a31920fac6cd26be168428394a11f02) (ReplayFast.packedGroup 6 0x10f496d80c90dc201cc04c886f2966332c3db8f8281b301d496d80c900e64a0403a92db00060324370807300721f2c04c8507025a132421e94b30466329203ac0c900e603640ce807481b32de403ac00301921b8403987cb01323d9425a80750992037a064c003243601cc01c80030f960324221915d087a1d5c4378ccb0f6e458a064c07301924b6c70a8a6d0072000c3e580d9034e039c26492a1080e0a84a2084a10ada0e0c2388355025e47ecb3a40e780e6450401c80030f9604248ae40d980e6032496d8f6f218e0b4470a8a6d0072000c3e58a190602117c5c38863009e08ac6b28387076a4af4289862e819301cc00187cb22ae03248e68d8914321ebc3c2845f189a48ac11140c980e6455c01c80030f96032407385af22ba1d5c16981dc819301cc7b791571c2a29b401c80030f96431c16880d901921324150838308e20bf43d987630e5e514217ec0030f960d32064c00300e6455c2d787cb22ba09bc3ab81dd23624d8c8dd94e322462c3c4e78b3b01923f620eec0030f96340a06cc7cb14321e1425740738072000c3e5807303ba4b6c8e687bd28ae28148dc82d302ba1ebc15c82fd065a1e0c06c86d51a1e332468d83a50189036606c90f485fb01cc0ee92db00061f2ca2b87af0072281416986d70b460bf43c08783069e44a217ec0030f960c52111c5af196507760ee831d0072000c3e58073088610f497482fd0daa013c43785b72bd60c9c1a4877d025e17fc6b282228693110c01c87cb087a1b541b281a70b6e21bc1b1834886cb1f2c43790ed0eae21648784363834e16dc36a80390f96110c21e8a9311da48cc1b1875723ea3d221b1cabd196215b425385d90d1659dc03d8f4c86933324661812f0bfe329c0fd8525146d0c9e36a80390f960cb41158783025e227c3d585710ada1ddc62d84a1094e304c25985d92bcd0bf60ee803900061f2c0398443087a43dc367875710de332c3db90fa83bb07743be8003063a00e43e58073088610f4027886f2bd604bc1158d65034e088c2bd41dd83ba000c36b80730886026412e834883bb000c18e80390f9601cc221843d03ba1df43c18025034e15ec027886f025e11c4111c1fb03e601ac6378283062107760ee80030dae0c7401c87cb00e6110c21e82fd10de088c66e8ccb0f6e3dc2111c7cb10de013c2218039087a088c36b82d906c615b425385d9076e1a2c498891b064e0d9420e81fb0c690d963e5886f034e316c23b81a7082a29f4b1580ab0eae3f5a193cbb70fea107411b832715310d8e2788bac85fb000c039831d088600e43e5843d03ba088c2cb886f0faa1074160878c8447069c36b87cb1986329c1b18cb310de04bc66681f30b1a2b7a0eec073063a110c01c80030f9610f436b822325d21eac3ba87770e26009422f82d703ba0bf4027962b2bd608ac3ea8b870ae215b453e8bbf15110bf63e58cdd1962312c2b681fb0831088e001802508be1f2c11141dd804a0b5c18e803900061f2c0398443087a4ba42cb81dd0f561dd417e878c83bb000c36b81dc86c7165c2bd434f8eae340a18ec003063a1f2c03980e7069e1b5401c82d31a1e1704658875706490d3e00187cb00e6039c18e80391e8a43d487b87810d9e1d5c1a782d319922af43d78427059a2eda1a7c16f030206148068faf1662009218ec073063a1df400187cb01ce1b5c2d187b8863b000c3e5807301ce0c7404c825d0dae0d26a9e88ed24665722073c4c901cd077616081dc863b000c36b8073063a1e041a484b3099244f48aa84d922b10d263e580e7291e45543ab8c75097644f218ec0030dae1f2c18e8349099252bc160924f0b822eb4a27834d90de34b21a4c00300e60c7436b80390f96039c160804f21ae4474037924f0b825dac5d684a90452129426f8736863b1b5c3e5924f062b170465942d3a3624d8c8dd91ab285d088e6a68c4c81cf0a5c2fd931f0cda4d8c1d9887680e72de403940c588ea1344a3784da80e7000c03980c50daa039c01c87cb1e864d7409684c905a63d22073c003018a1b5403980390f96039c18a909e81cf0c7400180c50daa01cc01c87cb05be00bc2db804f01ce132495094410942435c03785d910de13cc09283b304d20a2c111877d025e07ec2ff4223809e1a2c497855d0446082401180bf2c560714ac78c6e81cf16dc36a82df0466039c25983e90a0e0ce648690ec81cf013c01c924d248e435c8cc8dbb00de098409280e704ad0c7600180c50daa01cc3e58d0f06723cbc7a38f43152623b4481923316a21e0436a8039063a1a2c3438f490bb213442648ba309490ce6062807300061f2c68783392146427c25a84950a860a6485443398006031436a80730f96343c16f85c1073d0c7625b84d6818b01cc001831d00e643a401c80030f96031426490f7021310f43ab823306910316084807321d23d14850802f05be00e4926924709423ebc2ec84e507de009419c897f24be031219cc10900e642847a2802f248e17649268faf0072128427283ef004a069c87482df00061f2c42488411266239434586850efa13441aa8cc30b46141c2c787cd19490426039800302120c7635e90fa821301cc8508f4521d243d4001878105be00e43e585150212031426490f70bbe1a2c4988935120e49cc6b092f5201a3ebc093834c818b3754026800305420312084c00321ea))) (q (ReplayFast.packedGroup 6 0x190c1688503227a0f1c0938919033e26c42a19027037205bc07c84be80eb03246c480d91e8a3db47b880ef00e9036606480030dea036487b90fb168a2354092864321e904962a18aca81b3032400186f50c860364077c0030de2032430082f11509036606c91552186142c8ac40d98006125406486f5090200e406c82bf01de04941f68ab1044504960b782bf0a86049c88e819f038e26c42598597037203e403e84bf0002432433b88f881f305bc420884722ee241c75040efa06e40cc285900281b3000c3788919038a095c1f68c6f09660c0c15f81d90b1218c206ad3d51082524a064c0390006013c07780d925b6000c37a85bf01921bc43cd94f901aa03e419681251e86402c7d6802d1a9d049601c804f028e0b4c96d81251e9a3d249ae860b0b42324a0a3d4670c3610dc253839726450496153802d024a52840df41259a9e404207cc0d501b2000c37a85bf0de2013c16992db01f24a4404c8bd71eb6182c9fe8507192619541318b3d06322f2a07cc0d501b2000c37a85bf0de21e6ca7c80c925b603e404c8f671e1a3be4084c169029103e600186b901b24b6c37886f50b7e1e6ca7c80d501f24d9425980c90132051c974804f2bd61d949a682d302122ba42598f170b42141c0b4854f0786154464b92270c4642cc435410981aa026406c80030dea1bc407c92e9009e57ac3b285bf0f3653e458f82d301924b6c01c8d3d1efe3c4c18283c30b42141c5e58c172b162e3cac740f98b7e1e6ca7c80c925b600e456e80f9021202647b18ef91e661684167826f06c22dc4586868f0caa129c5fc8bfb297e188c5ff4109a5b616fc064804f05a602643cd94f901f212cc35c82f702120b3c1a540d581b2000c37a85bf0de21e6ca7c80c9004a035487b83db21f63484874900d168a153c46a8869088a489a06ac02501b2000c37a85bf0de21e6ca7c80c925b61ae406a9365096608ac5df8125204e3f240a49142824b2efc092823315d200b46a790368467457c81981498e52153c12741259fb62ba47eb40d5804a036400186f50b7e1bc43cd94f9009e0b4c0648add01f216fc3cd94f901924b6c01c812501aa0dba092cf6d1ee23d7c77d8f0f1e6a2d140b480ad059e09bc1b08c8881ab03245ed85bf0f3653e45df82d5096600e40928507029201f42838841108a463c9428b4512d603dc0048361019a2fb429580d4829312cc8af9037219202b41378361125a2dbc58588d50d1e12ac2538bef0c4652fc5fa41259fb63f5c7d18b4511aa37b426940f9809e00e486b806f0942466409284f304f103262df81270342032415a40d9809e00e400180d901df1324a6440d980061ae437880d9065a03bc07c825709660d041968149054d07ae27681ea81f303e41a041f1a94243fa07cd11d096624648e486b916b203e49a684e503d7166c40940f9a39207ac19640ef809e000c37882d30dea1ae40e980591ba6373c87a90f7123e43a487d85430b32141c5a288d511b623644818843122616442c781b90f7631bc18182630d66324c3398815014e30cc42784e707f1036600186f10d7203648e687bd239247149a3815d04ae1a3c25980f901de07b4894912d222a13d485840ef83da03bc0f882a915d211ca0fac3610a0e2fc20f6c59b0a860a4a07cc02503da03e48138fc9003e450a07cc22301f22ba40fa40d9809e000c37882d30dea03641198257096608e401c84870f961ae404c81b505420a0a169c03909190a8604c8f9511d6463c15087ed03062d1477c42a19f2a23b448182a129424f2477c42a1a7923bfa119c0d900061bc437a8233047302647ad8f5129423d5a119d5330caa447425981e312321ae404c82830b363e542a188eb231e07ac9a684e50a8e30740b88abb168a3c5a0f5c6b9123244742599533024e00e417b823318de0f3c0dc8f950a8623ac47281eb08d230720f5cf9511da240c2a1859b0a8e0644272877d094e08e407881eb07b90a0e35c8f611ef23dd42d08507168a182c19e8c9311b620544e840d980061bc435c802501b2095c25982830455095e027803921ae01bc92384a126ca465c2fe880b04ad0a0e16a84dd0c622ba41f640d9804a000c35c911d123212cc4ae81ed01b208ae7b88f6d15d23d7a0f6d13d22aa2ba48ac40d9800654cc32a86f103c6246409386f5009e00f40f6934d2bd60e9c14184e509ee13fc115871d01b249243c787fd18de563c3bd422b9c3a38444c78dfa83db150c00186f10dea00e417b823318de0f3c0f69331142d07b60dc80250456139425387bf0d1a08e440a81ed07c108ce9448383129508ae2cc93111202242c47292730b22134c1ff422383b23f6a0eec7890b5a03120cec54f201d051e77c8ef71e062ba477f412d92c64b5a084cf331e7a2ba407b40e78f6e318206fc36102fe033206cd5330506013caf5924918de114c18840c9901251ea039c7b71a89000e0398003006e01cc00187cb26be03249a68a69009e21bcaf5814707ae08ac35b856d0fa9032603980030f964d7c3fb8039028e10f4064886f01b21e9c097840d00fd036623f87cb10de4d7c01c843d26fe00949af8e1101ee13f43db8add17b23f5a064c07326be000c3e587f7007210f48a1915f0eae141c3198ca480eb142c79a407380e601d487c800321de0c1c01c84c90a8204b203ac0750072000c3e580d90886) (q (ReplayFast.packedGroup 6 0x79e1158ee882e304442aa8a6716c65b140fc8ea51cfe00bc269859b0ef22d5442488471dda0c0c441890709121ba4aa583450efa09a46864111892a39447228e3d02e2152408880ef1d762b2c727800911aa0844a678e4c8193001c24a855501760324166891912aa079c760940d1cba42941f240c9819209e60fc8ec0819303245b1859b030a07140fc8ea50416134c3bc8543108e3bb448386e90ace1df434a85d90e4a4bdc73441e78f1222bc73485430b3626ba064c1f91dd102ee0fc8e50800f391c0a98ecd019239d467a815303a609e41ec847d01763b2c0f38e9b008a0b8c2d682cd02de1524141800712e6524c0cf88471cbe241c22542838cde1afc2a495b706a20a620f3c2cd0cde1afc0b78cf719e600bc141887f29261e1c3c0877f1082079cadb4283805e0b7c0f1887f1d921e043758ece817709e40b7854919f219dc1418ae701764d3435c86e909ca3b3c2d9854685070bac23e816f0a9233e42aa8e9b005e0b1403e88491082225c932927f10a64c4c0dc83c112e60c0c12d808d033e5a6c584833f00aa397c37396db23ae11bcb4489ae84f33ae411cc16f0a9208e2064ce47019233d467c8555038a11f412d81c71d960b3479c8e5f016a45fc09041c7831a071423e82030b82086c3ce86e90baa071a064cecd1c8e3ae40c282791d96032400388ae84f3391c75c81851d9a025c06e81c504c62d8c74d42638592134c8c1815a84af12cc5224127824e3ba2127ce7d0a92093a088ce3d02223912127c5551c9e286473e8a67047319dc16483c3099a338a119ccd11ccd08ae0778e7e83d723b491988eb2b8a51d473e4127943239f40938ea283cf126424b81ea83c700bc16f828706f906fe175879d0dd22a542194111824e3902040c081022105269d79576810333b40df91b905d20ae40f381e329e6020425c84950d7e19bc2cd8f9501b211d43ee88ea810306fc8dc82b91bce078c0498081029106fe0f180930456109435f81be8457270c0f180b101ba11f41ec81e70d7e19bc0498f631a4a34a426284cb0b5a1abc47692330a8617749e886790932125c4cf899d132e1bb440487cb13420ddc3bf8832840f19bc28241e783ce10940f141e799da024c0f181e723720ba415c8de70d7e0524115893311e6130c7ca4081807e02040ae820684571afc3378685071e5382103c54300561afc2cd81ed0bb2594c495893327aa23cc267805f09b5079e35f81bf0d7e130c7ca88ed2466240c47580b101ba4ce4103814903ce152c77c8f6909da1842103c4970932037423e83d91a52349435f82c70cc659fcb2a87231ed21dfc37581eb906a266c463837683c7270c0f591b905d2078c67641eb83d6024c7b280931ec6131435784cb11d616b436285552672267c4ce86e90b8107ae4e1809319da07ac0f18f651ea24cec7998cd3024e3c340e2815b112a241c2a189191df2060c50d41eb99da36242a28f6483c7379c9a794f3217e2864093902c82b719dc989976706060f04046801d02b506fe7a884c31399052679991b929e6362415c8149200106ce0219287033b12842fa84ca822333b40a98093037e078c8dc8d891bce4724a7991cd057205740d98495009204440ce80ef27d63f12088c54320464f543c48110836706cc81741e3937e3d9a0dfc093037e379c5b18f82837f06fc04981d9009212540f1934f1e7a3c5c0f58a97040e3d6c464882b1e06536c2ec8a0110f6088e8c78a26840f4d3c0498f3d03d6150c2cd8b1508fa3cf4105802b1a92012425c849504b6081c1878121116a3c0a103c2eb08fa2c2419f86b927023e540fe88ed033e20940568f0283d74d3c02484950dce17d401b8f8715463d6c0b8882b1e0606ec94341e3a08a43647c18d89239228644158fe883b33d9c9a79150837f024ca798f671f0612e404994f3037e2a5ca798555038e3d6c79e89190c123c0a0e3c1c504b611f40c6965b04064e04b5585c0837f012425c81c529e61b9c2fa80371f0e179c55181bf061e0f445d5896b0a0e3c0c46c88ff0ffd06fe2fa808d0d2a007400b88ad094e05740ddc4e50a9906d601b829c824b049452041b38366446a0cec0ef216d05260d990ac825705dc0dd812a824f152433b83090586225c26688a8824b0f0c66c411192020642077c2cb036503660ea93dd2a45032635f861480eb013c3a485f900d500f616a82d71edd000e01e8003099200e402794c8807b032400186f50c86049401e80750192000c37a87cb1b1200e435c80d9090e097408881b5009e03bc1698283024e3e5447688911a7d049e6c4825d138d049600186f501922c1c064803d00ea362408880750192362401e80d900061bd40f1855b04ba120435c9533038e26c432a859703720a0c26d88ed11d6224447296571a7e3d9a06cc6f1000500f606480030dea190c09280d900061bd406486f100ea1ae41538257096600f4875818103d500f61928257096600e424382a70d72081c0c08127090200f40e2818d2cb631bc101806901ca551442d880f06220f3405e862707324f0a093c2a7015607aa092c00301921bd406c807509021ae488e8919038e26c425985970372136c47588e5024a43c4875900b0cee05bc932412588d2150c0ce40f9859a3ce206cc09900eb03640648d8900ea3d7a06cc0750192000c37a84811b1200e487480ef2172) (ReplayFast.packedGroup 6 0x25fa0fbc2cd0cde077475c847d034e07dc0e285870882056c1818a4b1d9d07de1668cf719e619bc73a80ab12fe24fc4588849038225cc4ba8979112e0cecacd831712e1077600b817f1cea07660e28262837739ec08781e2827f4934259819082473b1c76f8123237247349a782e902ba3b7400a94f301e5048e76f8e4b012e3a340918edd027e3b6ca508ec6827f4cec2fa8e9f0a7e3af400b8e79038a24644aa8262802f005c5e941239d8e3b7c09194a11db5048e76f8e4b059a19bc35f8ec7012e3a340a984b5027e085c02285fb0522048c263953f1d7a23b417192591122091c18196348247187c7468ec71a023b8424486eb068a0c0c18681230c0e184c334875d2492129c28384e529a610445a18ad908721d1209fce4b059a19bc35f80971d1a125474f813f1cc606ec0e2815b0b420d720ddc8b11cf104fe04b8e8d005e12d416686bf092a1684549829911da22446f689192ece01f409f8e7883470b841ea404b9ca21afca0188ed246616847208e4505ba5accb2a81bb1ca5003600680070096068c9a791b905d228646f39149219e12540248a0929e6472481e882b1fc1012e0d1804a82830dd427c831a809733b46f3804b21a2109485d404b9bce47240a094f323720ba40ec804b222a44b480e8255092a012435f80ad237a1764459404ba9e647248dc82b9239a05746f3814103b2012c8148425207d012e1b0820b015a0f0c9f28893250a157402580cc83b33f2c2128fe28347473c6764141805600a47d24107805600a47d440d986c2275200dc4670405005e8c18308801b001c04980d9001a33b400b8b631e7a19e40ec8a2711ba20fc00d84cb1efe493413a85ef1e05006e58286e7006e3e1a00bc01b009212e424a8b63020e132c92680172be2161c22080a9067a0c0c0d191b30c1603dc77f8105944e2b3c46a4017892a041c92684b9067a050436281050f6e005c79f85a103b9005e36284b90c16283c18181d511b2244c926826704ea21d42ec84a3002e02340dc81f702323bba0fbc54f08d10506024849501ee3bfc789802b144e082c4174107960a348c3aa85f50dce06d4083962b0b0e4d0434a4107806e3cfc782805b1e31006e5b18f3300363d8c13a86c5098a132c9268ef9023216840ee8f690eae041c398875e820f2ce450681072701006e58286e7006e3da2006cced001a006c7c18f7f0da2087c7b3401b801a036400d8143008a132c95f84a128ce534c0a08f7d26123d920a0c0450996128427284250d7e19bc26184cb1df23d8ca0185a1023223ac47788fd10963da410e8441133a546c786401b8996493400d8f7d1eca3cec780811904cd006e2128f3329ba3d8a006c0d9001a3e0c7b3849500363cf40a185fb0522503c33880d31e2e153c0f7401b81b200ac7b38049092a3e0c513821f11aa1b547c3844102823c5a006c00d008a050c2fd829101fe503c25984e50036109478085a10232079e51381698a0e20c200dcf650cde1afc00d40d3831e57c40e281c32d3e2c742e6873303f9006e77c94030052046447688571122298c00d8f0d2c5650dc2c3401b815a033c069816906b63d44171801a801b003479d802b1eca012424a8a2711aa22441058825015257c478a854f061202b40d28a191e022c1c7c2400d8d7e087c35f866f1a4a34a4799802b058e130ca01820b032223b447988eb11de3be49198891108620ec08c96530d0e0ac4bb385db0bc21db418185871e1a153ca8d8309001a125ca768061124e094c4f34191832224cc47995c123a506460d081c681b3024c0f38f611ef206447ba80d903ee2d8c79b41f79ec23dd4133827510ea1764a6d81191df9036625c8f7701b219bc082858114ad079e04981e70dce3d847bc801526763cdc01b8f7b04363d540fb889311ae289a0fbc2c306123c440f5c1c502b5079e0f380931eed079e0498f61084a3de20efc7a7034e15f20eec79b0dd216fc0fb41d7834e0b8c931847d2cb217340ef41bb8efa1bac0dd41c789f61bdc1b6857c837712242df881d10421144a4e8bc883471ae40d186c52e71068e01b8f8083233de43628f7482e31144a2d879d085d0596056816906c2296205dc4fb128d02769ea93011082001403e4007800e027405d412784ae11d205dceb503f23aaa04ec007024e02748dc91cd01ba0ae40ae81a3239253cc1968165097205c405d81d70d7e07720b8d1cd03460cb4a7991c902ba46e415c80bb063e17d40dd89b282cb53cc8e48fad116a402a093c76103f20a02092c1650a920b2c09240c9a5e60daa05dcfb7116a4052040c6b90daa01e2003c081000e02ec064801501ba46e417488b7269e3ba4088c6712ae5032605d94f323720ba445b82b9269e379c09381eb03cd02ee8dc82e9116e0ae49a78ecb0ce202ec06e85b5149212cc23a86bf1d9902ee8dc82e9116e4724a798e5f19a239d2003c0070176005453d40bb800e032408880bb03f239fc0b88ee91cfe05bc2a4847d092a071c58993d50ce20b34420890111d2154c4bf8191078239a43be8284838f05bc2a48495005e0b7c03e93d5108105c60b88b63162505c60b7802f05d60b1403e8ded11da232c9948eed1dca12dc65e4111892a15540e280bb03f2071c2a18ee9096a0b3433888f90016000400493028193001c0648279022205c40f3824f059a07ae35f81eb082d))))) (q (q (q (ReplayFast.packedGroup 6 0x37404991c5239220a406b80a3239a062c04f80630f2a3a92031d1b9057247340c5800701ce3a640318e6e81cf12542858b6b117d035e003837b0125028e00380a101ba024c41491c9238a012c8e691b90bea062c15c809f0146001c3668ea51cd23b041578e7e8147024c8e6815d03d9024e00380990096028c36680d70c024d9425980931c963fc410783050cee06f46b540938186035c0518543000e4d9425986cd0125035e00380c30132012c0518e4101ae142c72640d78096001c04c80d71c82028c366830515a21edc6b5879b0dca1d0a06bc04b000e030c04c8e41014612547258543117d034e3478b568187034c8e2804b01a600fc0038ecd0d9a0c4c74d80c31d920a9413780d71d8e245c488835f1cbe3ae40a08361059e2c3c3478ae481af001c02580c31d9209bc069803f1d9a2adc44980a1250a157489c80dd1d72472411e8e5e8187012c069800701860dec76340c38096034c06184b3000e3b343668f9511da224455b40d38096391c04c800681470a041898006813f39e475e8e9f045a398a049cf95159623b2025c09f000d011e17581710f3a1ba466a8aa2806f153ca0c400d8ce20492003c00d006e011c01f80071d5e3aac7de804b238a3acc75a866f239e3a148e08e5b092a558c738404b801a00dc75a800d006e3a5c0038eaf008e473c742803f00963acc48b89111cb60cb47de85cb1ce1012e0068007006e3abc023867906ad011e0068037000e3abc75a804b01263acc30083711d56083c0f286c9008d024e00680371d6a1afc0238eaa8097003401b8eb500963aac0068037000e3abc6358eb329423ac457a8d23008e1ae436481e50f36143c36d4047806e00342d0833d096a125463580071d5e500c9f688f311d6153c421918f1ce225ac22081c5008e0794682808c8097003401b80071d5e390c75a8e9705be31ac75584950cde1afc33c84b50a0e168414c81910a9e318c7388441031e1bcc17d8478806f00dc01f804b24ce33b2025c037001a001c881891d239a47246c494f302ba3ec4196900f015a43ac24a95b0806f00dc006804b01260a043b084251e963fc4300820f03ca1b2410f404b806e0034025809305021d847978f4b014622e496a82670232318a051c00d0ec212e401b85f5144e235c477820f2a7e0792025c09306cd00de0068007197d00360068007024600dc8e780dd007e178c6f388b723823ef4025801504fe39fa025cecd1d36397c2e58e74806f003401b80dd14f6005407e4037801a001c091804b014639447668ee916c63a9401b8a9725aa12dc73480d3031e57c422081c30996144c00c8eed0eae141c21e8c5e81a70b1473f897f0a9e37b45bd88ed07865a4c76086431dd900de58286e7006e3bb2051c007001a012c091810f01a604fc96a80a316c6035cb1595f10882132c25a845109c2528428380e71dcd035e09e833d092a035c07b8e7b058a22c206bc6c501ad04fe09f8b631a462c143aa86e7036a00dc7358ea702fe005c0ec8e80827f125433b813f1cce06ec2c3844106063bac25a86c9037b540ca9f41bb8cee12540558e7d0a9e02b4458828f159656c416288711272286475192270a960ab452a8eea827f493448c84b31cfa16842a791d327da16fcb5b40d3821e393c0698b050dce00dc729410f9c8e3b2c5b18e9b058a043c96a8e5f03ba3ae423e81a705d61e9c0ef937902e2538c3848ece821f348c3aa8e5f03ba3ae206bc495096a16849f6854f294239ea051d4a11dc5012e091804b1ca23b3433882cd021e035c0518e68821f19c4b15858708820f041818eed096a0acc36a950b2a79035e73f824112fd028e09f86d50b3a3bb2025c1230cf21afc337804b25aa028c06980d7021e125496a821b06e2176435f813d0156234a09ed4a11cc9035e35f867901ae043eb1595f1038a110426584b508a213843768c5d18f2163456940d78cde04f40dd40d3a9423932051ce471d920b3472f80a31d360dc42ec88d30d0a02ac495962b037a161a051c3a903c60c0c2c380aa80971afc0a9812303ee012c08780a303ae063cb1595f1038a161c2208451003202f4069847d079a596c10191f3077e0ec41c4829b093a2cbc2538ac31d4e15b406b833109d1034e0e2825b2be202e422085872c5619e4166934104220ebc2fd829101a5075e05184950cde1afc10e847d034e086c02285fb052212d41719259281e091c18181d70412165c2b684db085e23b41e08891056d086e33782cd0435087605184950cde1afc1669541043603fc25a82552b763954a03897e843739bc4588ac2821f1afc33c821705be043c48c818f2c5657c40e285870882114400c80bd0172096c108847d079a596c10191f30b2e0e2424e84a30966136c476889102b50846226818f05fe0f449a0870123fa0dd424181fd022625640f4410f805e1afc09e810f08da524a09ec2df005e19bc5c9854f10822b2c147807d121e2264bb3813d08d1028e33786bf027d012e09181f70cde1afc0e980a3027e213471d8873009639042fd8291096a503c06994031b2238f2025c1d300960f640d382111c7a061cb1595f10882114427092e71ca5084601882c70416125433780ad0a9e2b2c981890f037211a2025c217096a012a0fbc61f0cde1afc723813f059a397c0fb8e9b01fe17ec14884b3281e500c06988ed1bda) (q (ReplayFast.packedGroup 6 0x1c8ac425d800e459a12bc00720b50956003903284a7001c8444251800e4202127c0071f1909060039034847b001c81b4233800e400a115c0072061087e0039038843b001c73b421b800e409a108c0072019081e00390f683f3001c76941f7800e420a0f8c00722c107b6003914283c7001c7e441df800e3b120eec00721710766003913e83af001c7af41cf800e44f20dec00721d106ee0038dfa836b001c8a241af800e3b420d4c0071db106460038e8a8317001c7564165800e428209fc007219504f60038e9c8257001c8264127800e430a092c0071f45048e0038f34821f001c86440a7800e029a052c007014903f60038f4481e7001c7b640ed800e34ca073c11902c90376003800320b5030e44181a88143205437a409f8eae1edc562409989da073a04bc3610a9202b41284081833215ea036c4ed06c2045c0954063910a198a003c099012e01b4003809900c6020401c80a11222027a050c0070006030a04fc0070006037405090f1065a3d3425a91252eb64052036c099012e027c00380990006018c040806d290a030eaad8f4c813f026400380c308861bc400180dd01421cf404f40c3813201b404bc007000633d2036c0070132000c04080dd00c602841ab8f4c80c7001c04080390186018c9af809900060374050806d1222274a036c0c3000e026400180dd012e0284031935f010201b49b2934d238a4e3c25984e51abe3bd42dc811726ba20c45a2406d8186001c04c800301ba0284196809700c64d7c040806d238224ec12e975b1e1101b6003809900060374050832d00c64d7c0408add01da473489291b90c0a12cc20480c30c161b1403180070072020404c800301ba013c9af80a1028e16e4079806d06c25d6c7c4406d82ba4d7c0738bfb0d1e01b2079d75b1ff903b600380810186018c04c800301ba02841968add012e4d7c6af825d1e5e3bd4362860b0b720d840ba80e70dea1e6c17b869d28ce2dcc6038bfb07ee20545f140e7855630145fe8a6f0ee201b62b7942c80c7030c00380810132000c06e806d239a06bc07384430de2018c04fc0070006027a073c0c3013202041ab806d800e000c06e8097014200e47a5804f0d7e12d42dc84db11de23f4a508d5f0992128403684e526ba5caa062d37d06ea13e4a1640c38102026406291c101850316062809901ce471406140e78102031404c80e7000e000c06e80c306f6449484f8fad2016172c19640e7800e00e448880c2818b001c04c800301ba569c04c8081000e039c22186f1018a52141bd91b921da0cb415c84c12d6601e2073c09901020d5c06240d7835e4732062c0990187001c0018cdf01b9012e02585c6813f01e43e585bd1aa5026603380068103001c033800301ba020404c80a122050266040800700ce000c06e8099087e028442f81f1000e019c001829e8133020400380670006037405090ea8103001c033800301ba00e404f808126be030c050809722123d3425b91c5227242a4196975b0c1240549e78fb68103027c003806700060374050910d0102027c00380670006037406180a1221a02641968789012e3d348e6815d23720ae42da829f018a12dc88440998186027c00380670006037405080971e9a44342da947f2152035c04c91088187027c00380670006037405090f0813f07e400380670006037466f800701864d7c033809f000616d48dc91cd0b86057430284b309b623ac0f693390d1e269a061c00700ce000c06e8cdf000e019c04f80c3000616d406e91b90572028419690ef0cde049a061c00700ce000c2da80dd0072030c24a80a101ce4d7c89c8d5f096e548c99c88ea81cf001c033800301ba030c04b80a1092a16d402780e701da27cc031947f092a001c03380031abe3d2c25b820681db001c0338039214e3cbc8dc91cd148e0ae40ae82831ff9039e0038067000603740618097014212542da821701ae039c47b8a4701da12cc03184db11da19dc8899011121a404a073c0070006357c04c8f4a81af001c0338003053e001c01c804f099201bc033800305f61c3ca2085c30cb61352061c00700ce000c06e80970185027e36686bf013e43ba061c0c3000e019c00180dd01ae51fc67540c3800e00e4061913901ad030e003806701ce018c0038067000616d406186050966136c4768891156e0ce487740e7800e019c001829f0187030c00340d7800e019c061c0032ad60372051c0470b81027e00386cd0d8a339204cc4b71219018e362892280971f2c03c4007800e026404f804b1c8e125403180070db2394433780a31c7a546c4759403013e012c25a8e468147018c003809f0096030c72282d71ca2028c7258e47014203742208d6b096a5aca061c09f0096394406b85a10185035e04f804b0146392c00380a101ba39441898e4700c61b6433c854f0c8638f46b586f32c5657c428387b708a2138465440c3813e012c723849500c612d414c40a38096027c2a1859b1c8e125403180070db219c425a93ec813f16840318007014203746c491cd031605741bd804b01e6001c8e6809f092a018c36c815d0a860a4c2ec93da813f001c05080dd239a062c0ae91b9057236241bd804b00c61b647638eb91cea1e242a484290189024e1e1855280c7012c03180070142037404c8e4f29e639f46c48a1906f63b748e4823280c7012c00380c30142) (ReplayFast.packedGroup 6 0xd54a7980e781de08f200fc02501a6000c073801f01fa0eac13f82b529e6046427680290cde08442a4840c803f009400f878911ea24c44838107065a0a1ca7984ed03060fb2083c02511ea24c4483892f250a24ac8d482d7020e53cc2388284820f041c12784ed084a003c8d04107827615841da401f856e0cfca79801f0481039e8e4833f01ce246419240e7a39203f401288f528ea24aa069c0030612009406983ab056a009c30a86b90d7a01e2069c0250006024417f88f50d8224ac30a91a90c91025e012800301a6039c16d818504f2043c1a083550532041ca7987890306025c11e42db96f20aa20c2c025030a03f40b283ab04fe0ad4a79802b03061e2404b8210830b000c5bc8025067e048c196828511ea0464276892f250a0faa073c0030932039c08782db0531039e03b83a9073e2604012807d109224cc07388f502ca0b6c13f40e7856e0b6c17e40d3804a034c8e4833f02460d0415480fd11ea24ac8d48ab681a7009400189810612000c24c800301a60bfc09e818b0d8200bc30a40d3830a009c03e88491266024415a861504fa1ae403c4017804a000c00b91c501ce0d04154832d01fa034c14283a9023213b40148677060a0af40eb832b11aa289a195c8571122448406740d3a38a03f40768003065a0d241a0860126ca4d34259830503ae536c19583250e521014449831f11ae256c069943e86570714195818881cf000c073849886570f0451396ed0719039e00180e7061309e4167c091055d039e01281850006039c0ef8495269a139433b93be81cf00940c2934d09ca02442a681bc81a7181c1d3883c802f0094001801704f20abc1318091068253cc8e4823d053202b42b083c510a9005e012801701a6049c091816529e64724119801f0249034e012800301a60aa415681af039e53cc8e4826d097a012411580e70525034e012800301a60b3c196818b050e53cc00f821c859f009401582cf29e646e41b782b90612086c1278211097a012408c826d111e2ada184c67707860c242a48553112623749428561144e078a167c0fd050a075c136811909da17bc94783ea81a7009400191c906920cb407680fd03ae0b3c13684bd01a617d494384f705ee2adc18285e90d3246a418f86b9113a0caa069c1d701fa03cc15284cb29b61b1c3058aeb28ce034a0f5c5f50dca4a1c2148742802f0094001848d09320b244cc8849002e225c55b81eb04211236001848c894b246410d4499855a125e04881ae891b0594048813c890b4cec2ca4483a49a348c2654445888a01e2240c0250abe0b5c0b2444588de111223ccfbd08010f960c783e5271610f223bc361180111d68dc8d89057222ec01244739bce0ab204bc4ed012d11c627685f688df1ae436b807888db1e0c3c4829c858f082c1638656882721549ff84e508310eae001818a86d312ec47c42498d9e229a05bc50d2ed602da109c1d904de0772032c0b500862cd41b4955d0be2084c0328248832b010c27d8195016a104cb25814301eb03d41d594b688d70f0c012446986aa043c0128d15047904462ef82c7140101b6088806c88cf003411e406d8b62078c03681dc889700ac0148ef2888b1b3c103443f83ee0f6c60a4439a38a0a5e9af812b03ee142c60a40e9899217ec98f82971eba539c0749432886f47140b2442989ca10a2219d37d06ea1cfc4d9442f85ba003410d44298efa15aa028c6b924360142212c1830831108e6c48024815f02bc068441b8386277a03ac41b00e9107625d85a683df12540f7441980524fca20bc18313c9047e259811e81e346c4078405186260142125d20d0ae9091e12393510495104607c828688134f24480890508124ce2206c789030615a4480890510a610269428011019d101e2fe84ff250d0ffe40f846b10410fee4a8890087f319bc21043ef8a0e236447f8a0687db5bbc10e41bf82e216640df831f073227a42e0946a85b7009416d8f3887d70ea44f8802480f701ec56240f19292538c07843e98efa570a06fc02f01bd0f960c7938b038605fc1b08a710eae238c0da42e185c201f20ccc199004a17941ba87390e7e55b21f0c11d022e0a1a1edc4bb09b1036608b80d88797215c4488a6305610f1e136812a876f06f425e818a807b00f451343b58e52093a01ec8dd107e17ba003c00700790ece00383fa841b001c1064295800e0a521d7c00712b90ea60038960874b001c5df43a3800e2dda1cfc00717b50e6e0038b888733001c66e438f800e2eba1bec007123d0dee003929e86ef001c4ab4371800e20421b7c00717510db60038d7086d7001cb704367800e55521b2c0071aed0d8e0038d7286bb001c67d4355800e458a1a8c00722bd0d3e0038cfc869b001c70a434b800e382a012c00700490d260038d2e8683001c7b8433f800e3dba19ec0071bf10cee00390868673001c6fa432d800e3922193c0071e450c960038f0e863f001c7b9431d800e3f5a18dc0071c410c5e0038e1c862b001c6cd4307800e457217fc0071da90bf600390c685bb001c8a042d3800e4592165c00721090ade0038fd8856b001c87c42af800e43ea156c00721e90aae0038dd48553001c7b542a7800e455a150c00722a90a76003915a8533001c7ed4293800e3f52143c0071cc10a160038efa8507001c7ee4281800e3e6213fc0071f5d09e60038ed684c7))) (q (ReplayFast.packedGroup 6 0x254142832503ae13b42a483fb2aed004619d82cb00220a7c21f401185020044193401f800e31ac521800d005216c400f82790532026411e401f800e0024006802903060b0409883e118d616c401582ef01360a1c10e813d09da007c1bf409989da05242b0402b8b862772014c00718d600a452184008053003419d8191050200a408c84ed02d61022006c007005623dc0068097812a0d02006c009001a001c47b802b0b6211fc027809719b601442e18209013219bc16080a102f603b403283050a860bec4c393008143336c05a819314be2aac17d82290de2019411784c90cd502661a6833f00ca05ec08382fc812f23dc01a809505b603a40eb83db01e5010604a8122806b025419f402b8012003423f800706760c5416588f7064e0afc182802b02de1004032812b05f6170c2cc8543130e535a015c8f7064e041c09580e9087d003600388f718d5002600482af04ae003413f84ed02ee01049af80d30379003600482ab04ae0abc0038ca101fa05ec1388165005e19dc162807d1082253c0de4009800e00340158035008223849af82850682075c079860b0d8e12ec182867712a646cc49c80010012215c4434041800e32146354035812a00ae003802b190a0c9a015c00d0502004615f8f38801b001c650801126be00341a080ed01e609c4091850b03ad003604a800c8023001c6508c6a801b001c19d8315001a09c414b400d994231b2003c025008200ac00382af01fa095c15a85b10f1219bc006827f013224244998011053e4d1c10382b90d761a1a008c02b000e0ad401282570b62003413f8099120a4a142768901055e19bc0c5842500225342006c041000e03f401582570b62009415a8257001a4f3c1084007805601040128007006a16c422e8097027600cc050413b804a052c0c185b111ea24c4483809901360a1a04bc33f06820a1447a9255013100d6165813b050224c427689070bed001e0158041004a010c01a85b108ba001c04b80a1a5b20a7c8dc86f100ea170c0508c3e8307026c17f417d88ce0d5204bc041005600d401280970297026c13c409781360bfc16b80968143052c5c28354800f0cfc1a08007012f19bc3609256806b0094193833b059610ec3c493cf182a100424a95fe80570104012802b055e03f412b803504fe025c8e28165037a105c42a918f053e2d1410340978056095c01a827f008203f4012818b037a10dc20b822310a900d6020802b01fa095c1578025238a4f3c0b2873b042100ae0208025005616c422e8035012e02849a3803325b2471403a85c3053e10cc2438be1187a03ac1b0810f0afe0772075c299024a078c285831c8143009422e817d0b620d040db828509da045c07589ef26be185c07981d70d8e182c05040eb936e28fc5404097806a00940158c6b013647141438279027a007c20b40358056009404b8183279e170c01a823d03da590464d95ce806b009422e85b1125200d49a38075279e013c20388df053e12cc0f586c7187e1a3c34886f5285a310c8e380eb158e4ad411d8a17103507ae12a975b03b1060e0158097004a01041a0935f01e609640eb40a195722a1c0508aa8812f026c0128c6b04f24f3cab4821c80570104193833b005647140958183156e224449c809683070094140812b06c2060c27681910232034400fc01f10b900ae02083270676009401d8309032247149e7808302560ddc20082b9005609b4182872907864894a5384051126002441b887b1202094c46b93df0bb246f425984cb182a01849f1851f03d50c2621c833a808301040128309055e095c15a8ca303790c26012809506760b2c09d8c150cde191a09dc33b11ea0b2a069c98f040d0106012804101a60abc0c581bd0cee0b249af820723ba0da2069c025012a2d1c19d935f182a09640fb4097867630549af895303ed010602c8b40802f005c02080d31b120aa2020c0170082025c09d83090006362419643099b120d040c2c66f03090b3e33782ce85b70c9409181d70a92125445f42cfa392061621081d68277362419f40978082000c04b813b05fe062c14382d91e7104ee0138091030a0aba04ed2850152106204bc9190006025c0c58279060a0bfc166867716a608742a481df092a027204bc2cf1232024415a82cd004e08442a4816f00fa21044a881bc8083005c001882900820d04196809705e218049b281d70996150c0d28715063d025e41480fd00060cb41a0812304da025c1428ab7112620ec2f781d6812f20a4001832d01fa048c136802b0682067c0218ab70576082c449855d27be08842ec835b094612cc0eb883b092a0124413927100c101060018309002e025c02083ab004e0614155827080830bc400180410c024d3402284e501220a1c0c0802d0cee0c1415f92f51092211444b92850562003c104957a80830bc42ad860126ca09c453b8041072a0c6ca119289060a0afc3658b68812f025c0b283ab005e04ec0c2c27f023213b40c08408827704ec48c821082770594017854902de0b1403e9273051e06f204bc0030276024409e828705a2025c97a413b8006024409d891916a504ee09e8107897e025e424801f912e2ada00bc003004a005c04b801f054e098c15681af05ae034c15494f323924734115829302ba02b40e788c1060a0a84b1e841281a70ab40018496803f0094069801f0682) (q (ReplayFast.packedGroup 6 0x51601c84a10992019c0018757012a07da086c039094213243e5843d285a043401c843d00ce1bd40018c1503ee199419d410d80ce1f2c37a80030b76171c65840f980ce1f2c37a800307320c9c07e80f30b7603e436e8cb11896323408688e7194a146451a413b8e1e142209cc6dd0d9e0ad2093c127064e02ac1404127824e0c940af8284824f02ac0b0824e823700e425084c900ce144c08d81270f7e15dc2ba81ad22ea1e7c3d3920d0dde04a63ea809c824f10f43cf85748243019c07e821101ba058408f411b80ce000c2e3879f0072013c637857d035a046c03596e70621047e033821101ba081c4a281bc8237019c9448c6e820f046c28c851713c627fc0838a328237046c2928c8b173e041c617411b93ee2764509810786460df2080cc1503ee04ac285833a81f303f4232831e81df1b4c09c40e98ce2082c1124087810e224c46b935f040e2d140de4087810e03f4162820b005e0374a7a84e5033653fc1e093ab02b209fc054817326be06f41038b45022e44d446a40e7813609fa072c1e3002a0a6206ac0950659034e51b87cd1469032608f8af918b903064eb80c118ea14c450540c18a5a14bc51a40b584de1072057c2bf095a254a051c6cb2abd02663378098814309bc0fb409d8de201e204cc6bd25ad025e07f82fc80cb19bc35d81448057000c13c4007800e0c4c033802b04c606bc03281cf092a005402494f308e608ac09391c9052620ac211406580ce06bc1a582630626054c1548027039e005403281c512320a4c04b82a7059a289c46a88dd1bda224441f81a32926056c2f7802502ba049c1348b2110b60b8c02280bd0191025e0e78015038a019c0d78a2711aa22442428127058a056a032c1cf00ce06bc11580650526025c0568067035e04640e78049002a1254242812704ce20ac56782a1004a20e4373847d05d65a9c2f740658456073c03381af00ca025e153866f006901960e78067035e12f4154834b0cee0194175854504e2232c15084cb024e0a744f4898880cb08ac0e782a900ce06bc01283af05920f0c026c54f0cf6289a01ac54f03dd00ae0038001269e00ac01a94f3000a379c2e7802500da011e1aa801505b900d60038001005600d40e98430806b001c000802b269e019c0028d891bce46e4012836f057200d43c48047043a08f41b18365049e086c119811909da12540248361015d011e2a4804709da02b44908568808f0a644e081e2806b0bfc12082b705ba0bf4024847480574d3c9e7811b004a472400285b1085e00540be40018002001a014c067016209e2000c001003f00140088017811e004e1a0801503ad00460338279002a077a002c33b002a3052000c067000200140098017038a004419f8341030a0cb2008c01f002200a407c8354805306042768027164200d4a49884501ca0274b8a401780ce005c142832d064a0dc430e401780ce005c00fc41105fd005e00b801109da4f242a689050432086a008c299056e0fe40f14005802611f400281c5031a0042002c00100ce0014142832d064a158442a918f144e075a002c01700ce001200bc18102de093a002c005050e09e40ef84ed0cee00aa002c005053233840f640058cee009c210800503c5004e0008067004a0ea40098285065a075c08c84bd07de289a009c0670592004c79c82868027009c03e8841231e289c79c81e2800b13b408c840880030c4c0a98067002e00a423e8001038a06241e4825b02420c5c1a6834f07f206ea000c0170052019c000833f06820b3c1964001833e11f406081d300ce000413c8355137e07b2000c54300260bfc5a981df0cde0b342cc8507092a2b2c14780d511aa243c44c8005000212c4080858e802700d4337801302de007a009c0350cde150c210821b006a19bc01383130b32108419c833d059a0354a49889b002625d44bb89731092210427585c105c6220c44b927f24ca1f2c0ee82b1046a070453c8220806b270c16e402992320094014833f01de0c92014c02500ce00a401a80e706a900d633b8239003f108410d4017880e007c23e819f008e005c01a4047803e067c23e854506820bac0df403585d6067c23e8067008e05c401a924f0b8206a413c8b5327e900d6175819f08fa011c0b8924f0b825b3c09487632ed600d40b7823d1386086a01ac4351536141c0da401f923200941d7801f064a0f0c2a483410cee019c19681d7034a289c18f88dd0dd2154c3ec8008803f0094033801f005309e411c821c803f009c1d78025059201f4420918f003e289c0f6401f804a0b2403e92730a860a3c01282390949005e0e280118146080a004c2c90586048a003c017000e098c1568c7300120a7c8dc81cf054212ec008802505ea0f6c1534011855a098c150800d8d8e2ba2004c251055a026c0d74007802e002400682b5000e09fc12b817709da0abc337802b0379001e00482b5055e001c00882110b864f3c0c982570b6219bc155804d01fa15640bd806512ee0594a6882df005e505a008c54904ae0abc0de83ad121e5902006c017000e007c014800d032e4b62006c0170012003400f8011012e005c004800d003e004401a866f012a0a140eb84ed02ee00ae24a93be8053001c004800d003e00442d8802925b20a7c8dc84270de201442e187d100f100a6004800d003e004404b8009001a007c00880350b62) (ReplayFast.packedGroup 6 0x110c06c40c38cf200a403380fd01b200a402780390046012c003924709e60d240768011004a074c24e80c3024e0f3494c955881870d240038029248e03b401184f3093a013c01c804b042e0f4c0038011004a1e5c014804b050a045c01185a503ae534c28381cd064a066c1e68157137218dc2164083857e0b3415a404b8052010601184fb000d00a60088025000e010480280288083074c6358011004a035c003402f8cb2012a008c1d300220034003802f027a062c020838b01a901060068279005e04f402282ff00824ffc25081f90966062c26c81de808300340c5827905fe0b5c017813d008a001c27284fb07c20a1c0ba80410106243c7de821d001a59040ef4083860a19bc44886490655010607c800d805e0f64033804f000e010404180c3001a228c04a80d983ae034619f80f307b60d02006c04115ce030c0418095009e0f6403388a3068203cc00681d68187008c27d806704fe0f640618067055e008c272804f11464d9410381bd0966045c2d281691689030e041806701fa008c02783d9056a228c27d820704fe19c4124809c8107019c01191c1224a4b648e2837b0ade15cc132811f00ce1bc403c80510b761f42020c06702ca010489282332ad2043a020c067008101d616482bd01f900be00381d3020e008c033802f2382449496c80330ade15cc041807507b2085c0118403018616945e440c3879e525c637402f804613ec03382c307b2085c011840305ee03a401780d902f213949af810d04fe0d8408b936f01a21764061885c821b0f6410b840305ee025407440d987b2074c15b80d9056900be0bc802e81d30b0c1ec81d3050a03f406cc36101b2117451f8b6c805f019c01782e1109224cc441889701d217642ef9441012a081a074c02f01d1042e0179492820f074c008810703a6042c8e08c6a8217085c1ec81d307c204c4143819918d5041e13c821d020e55a40c5410783a6004207cc1d318d5038eb69815881c319e423740738d9601ca062c095067502ee07e82c1067d008e011800680e300e493c872f235e01c2034c06913b62e9c2988b9880d301a44ec8525173d01a628c851713c501060208164804700e4a1684a10992008c034843d01764d341c3806700060e4c24886f50f8e171c09440bb870e019c0018393092200e421e85d900ce1bd400187c70b8e1f540da81f103ca04fc05a825c80d31f2c011839700721284264942d00ce02749a685ed00d208540858c6e80d3019ca45402380721284264806700d2008c3e5809d00d71e6c2ba402380721284264843d00ce1bd403480230a260e0c001824b0f7e04cc6b280bb0faa15dc12981b503e2087c0ae894480d3019c00185c700d2008c3e58383072200e425084c900ce000c027809d269a116c151973c80d3008c1c1803909421324a168067004a01a40358513018a0274070845901c61e6ca1685fd070600e425084c90eca206422a8c6e81c30e0c01c84a1099250b4035806900ce02742fe876507224d34151879b235a041c6b280e101f2124a083c03909421324034806b018a0e0ca168067013a0094071c0e3089a31ba07cc213037903160358069004a00e425084c9285a0e0c033844908ae113c062809d01c720241d0811a818b01e43cd85fd0eca2062035c0670006171a011c03909421324033800301f2008c3e5848f07361bd421e87f7185a171c03380030f96123c1cd8c4b0a5230fa034c06700061f2c2e3402381f2009401c84a1099250b423f80670006013c08680230a260744892823109c601a4083934d0f3617b42fe8771018a15f40a7811b0d3601d43a6871d0ef61fe40a4806b065206f41be827f03ea0592035c02500ce000c03580e107ea038c0de41498dfa01ac61685171895046e347881507b9041e03380390942132404e4069809e08c48928039285a176423f80670aea15dc3c887990f3605740a680790dc61ae438e838f069a234c076402381f200e42508513004605240128067037a000c60a845d00721284264942d269a17f41098c6f020e49ec03491af0925041e03381b081c702540eb40238a26043407c803909421324a1685d900ce000c011810701c6009428984c90966019c001804f08ba5d6c2838211224a08c407e836704fe045c08d96e7235a076c1be8ad6823726e42b88a2307ee0fcc4ed89eb047e0312083c1070b4a141c0ed8ad4820f00e425084c9285a1764033800301c703740fb80e30139008e01c84a1099250b42ec80670006008c06e81f70292038e9a6833b025602d636380b4804700e425084c9285a019c001804f023605249a6879b0ee2008c070927b246a122a070c0250afa141c61a8c3300d61fe432f8c3b164e1a94316835080d730e440c8451181e01ac1f380e317bd008ea1685fd0bda1e6c9a6868f102a203c9a3802318dd01ae61b89f90a6230a2011c0250072019c001804f00d615f407183dd27ae03840a8802280d700e4250942d0ee20094264804f00ce01ac9c4810703c22e041fe8bde82931324033809c8237019c00181490b4a046a0a4d27b09160ee43df411b985630c428b8519188252a44fd410d81f2019c001848f0736094c0da85130b8e16945c540f9823603e457780670006043418f81e5028b0254129410d8f3e466c0e840f995de00e425084c900ce1f2c21e80f90fee04340a28757040d)))) (q (q (ReplayFast.packedGroup 6 0x161c19883352be2008400c81c5031e0cdc0fe80b900ce246409a83b104861b9c054962b078253cc0088495009202f419f844b058e048a05ec09f0b0e57c400c81c5031e0cdc0fe80b90406019c48c813507120c4c0a980bd2c56030c064c58706620cd4af88021003207140c7833703fa02e40338919026a0ec412183bf0226007cb1592032a8e0dac0f440c38ada1ddc24e84a681630d54087836d15e5005e00b8004813f00140038017803e019c00885c7013e005a053c01f04a602c412e406396c2018c63f87d318f5018e3e787df18f9007e00393bd003d00de0338011023a004c098803700c5007e00f81c50912001c0c785bf0405027e802941a809707dc025812a80f70ffcb2e92ac8037019c00d4063850202c414c404b8bbe018c088401b811e004613c800700360044068832d03160bfc16c800f0322012c337807b1112087404f80a7050d027e03d8007001e474c0c8407b80360044068832d03160bfc16c804b00f608742a780c3050e4a1c2ec809f1405030e03d821d0036004417f866f01a20cb40c582d9014f22c404fc49503bd01ee0038011001e06442df80850f6e006c37980d1065a062c17f82d901c2012c0ca962b031e0a1c228857d0ff62eec20a80248097006c008804b000e03240ef8495001e0bfc13c80e103220b6433794d30a0e13ec14388b1043a58ac0e2845100f616fc379974b010901ee0c7841a8097006c0c5403782e626ea00dc01105fe001c18980d1003600dc025830310ca0cc419a827900f6187c196800f010a0b343db809915ee24e40538891109e566c445827a80f700dc00886ed0035012e0618587043a077c13c84950a9e03441968037010a19bc3db8951075a24ac487827d004a069c23e81630372080c2cb8507009500de00d86eb001e07e413c8191088208742a781df075a19d200dc0d1065a003c0c8801b0882122410e82790cde01ec18182cd001e0644220821d03be190c24a8037004901ee068832d06860d140ef82b9092a22c4143924d0dee1984265401b83be021413c86bd0f6e19bc007819101a20cb41ae834f092a01ec1bc821d0a9e546c454892b108609f404c86b1004a0c0c30581a708fa07e4b2c801b068901ee24a808504f21af43db866f001e06442cb85070096153c10e818f038a161c38f88651951004600880c280171b1c33b83050c16002a008c0d100f6001c1968279004a027c2df879b29f20874008818b0102474c143409f810a09e43db807b004a03441968007059200440c586cb163624e44488729274e0ccc10e401180222d8c09e407b800e069c9c58007002204f417881a70f4e09e4068832d010a516c3db83d7013e062c99d847d03f21cac384875700f5027e1898011027a0bc400387a71b061a72008c09f031609e4068832d000e0044691828701ae1b94039808481af17d469180d701b31e9c3a140d7842e009436d817f06c21e6c90680fb010a035603f87b70ae229d204fc00f032209e400380110dce348c2fa8755050e0094bb2821d2c56161c22696ca802300440688007065a0d3c007835d004a064422d8287013e02ac0e295f11642006405e8688813f003c0c88011004a001c13c81a703f2085c04f82eb03160a941d186c714a2190c37a409f8f4e069c321857d010a516ca71809e8023004413c81f9000e03241ec821709060a1cbb2821d2be2063c00c8bc107c90326068832c81830324a6980c081a3030c067d1cf000d030e007819081774ffc37d40b581220cfa041c083017502be3e587f70dea2bc204dc17f12320a0a042c1a9001e000c1294081805a0c145aa400b815e002c8d9404ba6ea163a001c06700050046008819080530f1c12b400d800e473c0068029224a0214348868f0102294c1af4029a38a021c1ec8007239a06ac0a080c309ca473c9a780b500220164098804b0052039c2e5809a816b001c8e681ab239e021c19d828102565d94200400d800e473c9a78087239a030c2b991b905e602d402c800d019d02d60438007239a46e417980c30ae6473c9a780cf002202d404dc09b055d033e12b8743020102d69a78007016a47340d580c30ae646e41798087239e033c09883d90282139402585cb0051033e13f874301d5030e01f89b30046067205ad3bd000d021e01f913900490176043805d01a628e2043cb5f16b61f345ae40718136003a025c00f0466093c08a836101360b0c4ea82ed042100a600788670249003e05a80950052001c03880c300ce02d40258011004a0abc13f811702e6003c04381650c02059a007c067005a008c272808300fa21244228897250a033c054800f01c5030e0148067016a01dc025802309ca074c09380c3042209fc0568117005a033c42a917729d5030e04a80b480e302d40148011004a001c0cd80710992025403b812080e300a492380290046012c05a815d00220094003819b0ade030c033804f03a600e49b2935f00e2534c51096e72331030e92380670bb2030c2218095056a0abc103870b04fd030e033802309ca030c04a82b5042209fc085880d06fd030e0b282fd021e049436088d2816b00a40088025000e2bbc1a0802900ce03f400380230022009405a84c9093603cc0eb80d102ce142c09140b580520d0403380fd248e1764061833f26be4d940798123016a075a061c02900ce03f433c80c30246) (q (ReplayFast.packedGroup 6 0x1e9401b80df01ea007401080b300d2036c09b820c8097001c27d8003036600ec0018011016a026a01dc03b24cd010602580410161001600280e0805f00140174029800a00a203ac00500e902be00280ae81cb001409c4083800a020a071c00502750276002809c81bf001424040dd800a1112015c0050055035e00283aa81ab00141db40d3800a0372068c0052875033e00286da80f3001403c40cd800a1fda064c005074502f60028a6a817700141cd40b1800a31aa054c00506ad029e00281e4813f0014a45409b800a0ad204cc0050de9024e00282ae811f0014156408b800a09fa03ec0050de101ee00286f280ef001412b4067800a0c42031c00504210186002848e80b70014103404d800a0bda023c00505f100de0028300806b001417d4027800a06f200fc0050549006e00280fc802f00140068b7880271f3c0694005803e001c00d87a7004a1e6c90680050dce009c00980171a4603ec1d28035047a08cc127821f06c2035201ac54f006a007c003801b0f36009c0338011021e07740d2813e806b004c00b801f000e006c3d38025000a348c1d2836b00ce004401a81ed0532125402d4035878619dcbb2804d03c5006e00f80050dce1d0a002c0350a9e009c00f80070026005c033801109960014087806303ba493451381a5024a235409f80ab10d21ba4913830b08d5001603384cb000e493401a80670022001418e81d9015a12540248104800b019c0088275000a07b401e8298800b00d42a7801f000e004c0338011000a03940f18a2704ce069446e811305061ba4b92830b02ba0b1433b80930049001603384cb076600d400980170156007c00382c52eca006c0128005034e0bac52e4035804e001c00b8067002208f412a82330996086c92682670232093a013c485003f019c0088027003e00d401b4027804e006c60a4027806e004c166801f008e01840f180ad00ce004408c8013002e02ac0f680070a9e00dc013897f16f6212442283c112664a1420c80cd09ca0d6c03681dd01be009423e81a7230e10b41f481b480c300dc02381ed0cde06ec003801f0626054c03380110026009c021924d0dee050c0d084fb099617ac0ee80b705be474c2be93690b7e1df43d281b5004a1af4b314047803e00dc0338011006b19c401a401f802e086c00f803700ce10ac008401f802e00dc00980670022009c268801f0436289c04788d5080237b4919823d008e08cc16f807d12fe057412791d3038e16fc35e821e808f005c01b801300ce00440138143049e02aca49403786aa01842a78013002e019c00882dd000e289c0d288d511ba0b4c42b8891107e00dc37584cb060e493415b80ab015a046420c826700ed00de00380470b7e1224033801105ba12f4024834d0626054c045803727e20d1415c8303061e0c3403d867727460ac40e482fd041208140228102806f019c0088013004e00da045c0610026019c00884cb0616493450c82b702da02b408c841901be01de27282fd00db011405d4061802e090200fc5430a9e08aa00dc01b002500563a9863b1afe2af2009c013003e033c6f38047002e00148dc82e9004a11a400a806080c7043c00a81dc80c3305410d8d1503b9012e8e08006806f09a414d828900c24924946401f83ae019c0088a2711aa005c192854f092a004c9e8833e8027001c00b800d064a153c1a080670022075c00986e90033069418f401380ce004400681d70092125400b83250026153ca93802500320c7c9bc938b05ce0684091882b050900660d28340802700340094017813e012c48c809f002e009404c801f00ce00dc00385872c5657c40c78b6310ca4d0400c8bc10766132c21e80c90d36018c197809b07e100de0338011004e00dc00b8099003e01b41d4802506d601f442488471266241c068807701ae02f203bc29d03e20ef412e406d813e071400f80990dda096c01b8017004a019c00885872c5657c40c781c306060c3c43283c12682006405484e106d60ecc265843d07a247f40588063051a07c404d8640806f005c0128099003e019c008800d29e646e417293bd279e10cc3d785c504e601dc2368c01052a01b401b407785a60bf415382b70f0a11da00bc077002e173c0094077802e012e04c801f00ce0044a79831f01e6075c1358340806f094c0fb86cf0095005e03b8099003e001c0cd8017038a038c37680a701ae171c2d1808b06a20cec3ab803701e232c2071c017038a30640034017800e066c0aa84e1017202a400f955924060f04b5680770132019c008801708fa161cb2d8303026a0ec41dd94ab0dda59441a382b90161035e5cb83550d860c1a04cc099000d03461698fff054d02f623691f48133027c0e2825b123258acaf88587031e006401080b9061e02f404c82912ca24ffc2fd8247163a500420781fc8133035c04f8587060657c4054891929e6007c033801101a2125402480e3063e0d0419f828502460264567893881c7035c05e809f0b0e0c3c18195f109c202e4054801f2c56480c1e081c504b60c4c0a994f300ce004405882b9059a54d41a6839c81af02f404f8587061e58ac2fa96ca8163009c0688495009202c407180d715e604fa071c2fd0cee082c9b882b281af1edc35e809915c232a449c858b075903460f681b505ba077404c89432b3502f604f94f301a202f40eb40d1813e) (ReplayFast.packedGroup 6 0x23540d38ded004a0b541ea401fa9a601aa00ec10904a9006601c85f50162128a00ac00d00260024000800f0676305400a86e500310056007833b0cee00041828c15002a0214004833b0d72171c28392d70f6e168cb88893d0802244c2304015801a004c00480150dca0004007833b182a00660fb84bb001500560308001001e0cec05d80850b8e0c143db85a31786219462240138026075c00080f30a020d02009c1d7002600243728085016a0d043db800f0002013c35c85550032141c268854f064a063caf881c52c56138404683c108a20c0c55380a50d6a213449c887311220e340c340138012004c372831f06821ae40eb8001007a0694513831909a204b2009c0f303ae023c1a0400980120f640438001003a005401d814500120f64043801500760004062800100120f640438015007602540008015002601cc0954015803a00241ec8087002a0f5c0174015803a0004023801d003e575400481a70f4e00b423d8767002a0f5c0009495081658ac05580a8805f000418f834100e6048a00fc01f005b0364004401f805a002400e800107b2021c3d394950d2a0bc48d585d9025e007c042402d8012069c00e80030f4e480ca2d87c7085a0bc434a838323f5007e18f825d027e2e6c034806c803b00243218031016e00241ec8087064e00bc016801d07ae007c095403180121e9c34a401f8676000418286772626224c2ae85d90bea02849ef401387ae002605b801326ca0034004804d0d35004e01f803100a6000c01980250012180424d937d002600040fb802f067604ac02483610d8e194c602860b1829004e00085bf003e01dc22f807100260d84031806480272fac5f28c091816016c0fd8531002501c603b80f700c71d5c5da8c4a80b72f944008c0c80930124000405380660094000949f007e180432f91ab0b7e01260fb802f067604ac363826f104500fe0048694806700243a1403180121d0c0048001001a0094018834100960c9ca7c8109064900c603f8025001a00c400480630d2a15d427280030bb218042f6849b28ce534c019872702ba022c01f8049261200ac19d4049800230540ee94f9044e02b410d403f804e4c2402d403389f228f49fc83810eca014a018c0090002003401281f706a203cc03294f901020952004c0090f36003403f806280131e6c004801f814e0034024400980121e4c3cd87c10ae215b43d08003001a009403a934d06ea013400f94b512ce00fc03b83e2803f0004012845f01362e345b38a5b170e1aa40bf805a80131e843cd83df0ae215b40018001004a117c9a683750062002401f95010be6467c063838700b6144c0194009801a4d340048077003e00e401584a70f6e1a4c5dd401f80ee52bc0048001003e2e6c0578a9916b62944a5d81f30732055c0494031800201c4018403fa7f6003401f80a301160c7c03f93650bea127c2b680ce814717d401c84a2807f00fc058800d000217d43348269012200f6025803d03ad026e012800108be028c1a040638092000201fc651266e0004006803f00930c7c023c091010900fe32886950d32003403f856d281e0132019c0010f6e1b2c6478a390a3232a2018c00100c202ec19d80a304a500a60199266802f02dc05c8017007e018c8e691b90136011c12881970802152460a802f025600c400080ef03ee02b41058495017a176425180b100520124a8285ee817b12540178031083e000205cc03f016e000400391cf290a00bc19d8025021211e2031c0b70002018c1658d8929e6473c0128241054e02b49128354816f01c40004083849a020a05ac00f064d019e1c2838300cd016602c84ca803f016400f4011a1ae0042037c06f002102ce145801081631324008403980720042019c0330021013e02780108153000c075406d85761c62009c77d0025008e011806c81370034054401d803a0002028c0510001024e00183a4811f2304000408b81220002037c04f00dd0016002800080ef1f2c066406980060e7a032c0030639018e00182b680b7000c14c404b80060a12017c0030501009e00181e2804309dc000401b801e0b2a000c003011600bc03b80d301ae024c01080630036026c000808f2c5657c40c78451017213849c58119014e1edc2d1802701aa141c0f38aa7144a032c09a83b117ed000601780770042018ca7985550001006e003802f00ee008403194f3003607140498003011658acaf8818f08a2138402580250ff605fc05385bf0b05012e01780770042018caf884e12c56114433c80930c86029c03d86bd0f6e32a428380268043001c017854f0096026c01080d31fe2024c02d802f00ee035c01381d511ba20fc0698003011603242f74021805e01dc2fa8027041e0082025c02f00ee153c04980d70cde07bc013402f800e003c02c81d30162000c045800f007e00bc27288671f7a018a017c003001e01640e98131004e26cc8f4800d012600bc32c807c805f026c001808b001e04540e9807900ca1af42d5805b005e28aa021c0590161010635c80dd060e1ae407280788077006c0388326803b0afc19340038082001c00e800302850066001801100320d02010c0030022024c0d280a6803b001c01d8003009602f4010924d0086068400184cb016e0072010c35906a6480200ed24d0dee19742f5867909f6010c01d81a1000615f48e993690186))) (q (ReplayFast.packedGroup 4 0xf2002c039000a002403e800b001a129ca6980050012010403c87cb087a1f2c027802b001e509c432808c801f1edc3508ca90a0e0762006c00d0016001400480410936008c69b82610a1a01f404e800f0f9610f2007c7cb00561f043db8ccb1952145c647400d80160014004804100521284251806f002247b432f800d0026020c0074013846e00d2007cb95174a14845db400d801201f2002c00b0052002400080b10006128425180ff00de0044279865f0cb60dcc8b88005012e0b7419f82d10a0e014400740058162002c279917101fe00040148009000a0032007c009001601e401587b70b461f2c0148c95174a32a42e4856d03f659d401b400d858200d40718b950a422e92005c0390006002c05884a301fe01bc00885eb077602cc10a8462801700240078001003607dc60a83db06750026004800d0116004a004c019002a002404c879b0b7e53e40158001001a004c00585070039002e00a8009013216fc3cd94f900560004006801300160076013821b0c860204012400b802a002404c85bf0072007c02780030f3653e40a3802b00020034009802d26ca12cc3218025003a002c032401d8002002c00e8000805b002404c879b0b7e53e400080a9005a03dc12a822d0c860092016c79b0b7e53e40068013015600043058b45153e) (q (ReplayFast.packedGroup 3 0x473c00780010006002c02284f3002215bc0c78067013e293405f845304bd00460058045001a494400291cf001e00240288001002216fc2b6807b00f221940018067013e1ecc52680c1025e017402c844704890046279800d000a473c00780010006002c0228067013e293400880bf04be31c40e58200802307140ff400d8016008c000808900ae0154001800501a2019c52682050ade07f2000d1cf00160014000802329a6003402280050232002402884e501220cfc01e81d7068209a4010805f06420c6451385070cde03cc5e688d5178e19641e5400f80020244076400d8122012a005d1cf000a0004048812304da) (ReplayFast.packedGroup 0 0x38001000a010c00480168003002c011800d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42557 : (runProg 6 (evenMask 217) (s42557,get4 s42557 0) p42557).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 50] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h44 h47 h71 h85 h98 h103 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u104 := (R u103 (R u101 (R u71 Z1988 71) 101) 103)
  have u99 := (R u103 (R u101 (R u71 Z1997 71) 101) 103)
  have u111 := (R u103 (R u101 (R u71 Z1999 71) 101) 103)
  have u119 := (R u103 (R u101 (R u71 Z2000 71) 101) 103)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s42557 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3300,(R Z7311 u99 99),(R u1 Z3 1)⟩,⟨Z826,Z5010,Z826,Z826⟩,⟨Z1520,Z5636,Z1520,Z1520⟩,⟨(R u98 Z2586 98),(R Z6588 u99 99),(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3493,(R Z7462 u104 104),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1016,Z5139,Z1016,Z1016⟩,⟨Z1648,Z5789,Z1648,Z1648⟩,⟨Z2771,Z6778,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z544 91),Z3742,Z7675,(R u91 Z544 91)⟩,⟨Z1147,Z5337,Z1147,Z1147⟩,⟨(R Z2166 u108 108),Z6008,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2931 121),Z6914,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z689,Z4287,Z689,Z689⟩,⟨(R u91 Z1378 91),Z5456,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u47 Z2385 47),(R Z6286 u119 119),(R u47 Z2385 47),(R u47 Z2385 47)⟩,⟨Z3172,Z7033,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3316,Z7350,(R u65 Z31 65)⟩,⟨Z904,Z5033,Z904,Z904⟩,⟨Z1543,Z5703,Z1543,Z1543⟩,⟨Z2648,(R Z6628 u104 104),Z2648,Z2648⟩⟩,⟨⟨(R u8 Z373 8),Z3564,(R Z7504 u104 104),(R u8 Z373 8)⟩,⟨Z1036,Z5168,Z1036,Z1036⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5829,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2807,Z6802,Z2807,Z2807⟩⟩,⟨⟨Z592,Z3778,(R Z7708 u104 104),Z592⟩,⟨(R u8 Z1213 8),Z5362,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u44 Z2231 44),Z6058,(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨(R u57 Z2950 57),(R Z6937 u99 99),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z710,Z4583,Z710,Z710⟩,⟨(R u27 Z1396 27),Z5481,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u47 (R u44 Z2440 44) 47),Z6336,(R u47 (R u44 Z2440 44) 47),(R u47 (R u44 Z2440 44) 47)⟩,⟨Z3201,(R Z7206 u99 99),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3372,Z7392,(R u65 Z69 65)⟩,⟨Z929,Z5073,Z929,Z929⟩,⟨(R u27 Z1566 27),Z5735,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2664,Z6717,Z2664,Z2664⟩⟩,⟨⟨Z459,Z3603,(R (R Z7537 u99 99) u119 119),Z459⟩,⟨(R u21 Z1099 21),Z5189,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u44 Z1835 44),Z5857,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2863,(R Z6837 u119 119),Z2863,Z2863⟩⟩,⟨⟨Z637,Z3824,(R (R Z7773 u99 99) u104 104),Z637⟩,⟨Z1249,Z5392,Z1249,Z1249⟩,⟨(R u44 Z2249 44),Z6092,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z2999,Z6971,Z2999,Z2999⟩⟩,⟨⟨(R u47 Z737 47),Z4938,(R u47 Z737 47),(R u47 Z737 47)⟩,⟨Z1447,Z5508,Z1447,Z1447⟩,⟨(R (R (R Z2482 u104 104) u108 108) u111 111),(R Z6394 u119 119),(R (R (R Z2482 u104 104) u108 108) u111 111),(R (R (R Z2482 u104 104) u108 108) u111 111)⟩,⟨(R (R Z3258 u111 111) u119 119),Z7244,(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨Z165,Z3432,Z7431,Z165⟩,⟨(R u91 Z977 91),Z5098,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1622,Z5767,Z1622,Z1622⟩,⟨Z2689,(R Z6756 u104 104),Z2689,Z2689⟩⟩,⟨⟨Z496,Z3663,Z7639,Z496⟩,⟨Z1115,Z5309,Z1115,Z1115⟩,⟨(R u121 Z2106 121),Z5969,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2879,Z6873,Z2879,Z2879⟩⟩,⟨⟨Z673,Z3874,(R Z7814 u104 104),Z673⟩,⟨Z1324,Z5415,Z1324,Z1324⟩,⟨Z2348,(R Z6228 u119 119),Z2348,Z2348⟩,⟨Z3100,(R Z7003 u99 99),Z3100,Z3100⟩⟩,⟨⟨(R u8 Z794 8),Z4962,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1504,Z5601,Z1504,Z1504⟩,⟨Z2559,(R Z6487 u119 119),Z2559,Z2559⟩,⟨Z3276,Z7280,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3304,Z7332,(R u1 Z9 1)⟩,⟨Z830,Z5016,Z830,Z830⟩,⟨Z1527,Z5647,Z1527,Z1527⟩,⟨Z2597,(R Z6606 u104 104),Z2597,Z2597⟩⟩,⟨⟨(R u71 Z343 71),Z3509,(R Z7467 u104 104),(R u71 Z343 71)⟩,⟨Z1022,Z5144,Z1022,Z1022⟩,⟨Z1652,Z5799,Z1652,Z1652⟩,⟨(R Z2778 u38 38),(R Z6784 u99 99),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z554 91),Z3747,(R Z7683 u119 119),(R u91 Z554 91)⟩,⟨(R u21 Z1163 21),Z5341,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u47 (R u44 Z2177 44) 47),(R Z6022 u119 119),(R u47 (R u44 Z2177 44) 47),(R u47 (R u44 Z2177 44) 47)⟩,⟨(R u121 Z2935 121),Z6920,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z698,Z4351,Z698,Z698⟩,⟨(R u91 Z1382 91),Z5461,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u47 Z2394 47),Z6302,(R u47 Z2394 47),(R u47 Z2394 47)⟩,⟨Z3178,Z7176,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3323,(R Z7364 u99 99),(R u1 Z37 1)⟩,⟨Z910,Z5037,Z910,Z910⟩,⟨Z1547,Z5717,Z1547,Z1547⟩,⟨Z2652,(R Z6668 u119 119),Z2652,Z2652⟩⟩,⟨⟨Z406,Z3574,(R Z7510 u119 119),Z406⟩,⟨Z1040,Z5173,Z1040,Z1040⟩,⟨Z1773,Z5834,Z1773,Z1773⟩,⟨Z2815,Z6818,Z2815,Z2815⟩⟩,⟨⟨Z603,Z3799,Z7719,Z603⟩,⟨(R u8 Z1221 8),Z5366,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u44 Z2235 44),(R Z6067 u99 99),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2955 57),Z6943,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z714,Z4667,Z714,Z714⟩,⟨(R u27 Z1400 27),Z5487,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u47 Z2444 47),Z6354,(R u47 Z2444 47),(R u47 Z2444 47)⟩,⟨Z3205,(R Z7213 u119 119),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3378,Z7400,(R u1 Z92 1)⟩,⟨Z933,Z5078,Z933,Z933⟩,⟨(R u91 Z1585 91),Z5743,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2668,(R Z6723 u104 104),Z2668,Z2668⟩⟩,⟨⟨Z475,Z3615,(R (R Z7544 u104 104) u119 119),Z475⟩,⟨(R u21 Z1103 21),Z5206,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u98 Z1860 98),Z5869,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2867,(R Z6852 u99 99),Z2867,Z2867⟩⟩,⟨⟨(R Z643 u5 5),Z3833,(R Z7784 u99 99),(R Z643 u5 5)⟩,⟨Z1254,Z5399,Z1254,Z1254⟩,⟨(R u37 Z2285 37),(R Z6096 u119 119),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6978,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u71 Z755 71),Z4942,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1476,Z5546,Z1476,Z1476⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6457 u99 99),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨(R (R Z3263 u111 111) u119 119),(R (R Z7257 u99 99) u104 104),(R (R Z3263 u111 111) u119 119),(R (R Z3263 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨Z187,Z3443,(R Z7436 u104 104),Z187⟩,⟨Z989,Z5117,Z989,Z989⟩,⟨Z1629,Z5773,Z1629,Z1629⟩,⟨Z2695,(R Z6762 u119 119),Z2695,Z2695⟩⟩,⟨⟨Z501,Z3670,(R (R Z7652 u99 99) u104 104),Z501⟩,⟨Z1135,Z5316,Z1135,Z1135⟩,⟨(R u44 Z2121 44),Z5974,(R u44 Z2121 44),(R u44 Z2121 44)⟩,⟨Z2900,(R Z6881 u119 119),Z2900,Z2900⟩⟩,⟨⟨Z677,Z3881,Z7837,Z677⟩,⟨Z1350,Z5427,Z1350,Z1350⟩,⟨(R Z2354 u38 38),Z6246,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z3106 57),(R Z7008 u99 99),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z804,Z4981,Z804,Z804⟩,⟨Z1508,Z5613,Z1508,Z1508⟩,⟨Z2568,(R Z6504 u104 104),Z2568,Z2568⟩,⟨Z3280,(R Z7290 u119 119),Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3308,Z7339,(R u1 Z16 1)⟩,⟨(R u65 Z859 65),Z5022,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1532,Z5656,Z1532,Z1532⟩,⟨Z2606,(R Z6616 u104 104),Z2606,Z2606⟩⟩,⟨⟨(R u8 Z365 8),Z3519,Z7478,(R u8 Z365 8)⟩,⟨Z1028,Z5153,Z1028,Z1028⟩,⟨Z1657,Z5817,Z1657,Z1657⟩,⟨Z2794,Z6790,Z2794,Z2794⟩⟩,⟨⟨Z560,Z3753,(R Z7687 u119 119),Z560⟩,⟨(R (R Z1196 u85 85) u119 119),Z5349,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R (R Z2220 u99 99) u108 108),Z6038,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2939 121),Z6926,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z702,Z4423,Z702,Z702⟩,⟨(R u91 Z1387 91),Z5466,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u47 (R Z2404 u39 39) 47),(R Z6314 u99 99),(R u47 (R Z2404 u39 39) 47),(R u47 (R Z2404 u39 39) 47)⟩,⟨Z3187,(R Z7186 u119 119),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3337,(R Z7371 u104 104),(R u1 Z43 1)⟩,⟨Z918,Z5047,Z918,Z918⟩,⟨Z1551,Z5725,Z1551,Z1551⟩,⟨Z2656,(R Z6696 u119 119),Z2656,Z2656⟩⟩,⟨⟨Z429,Z3591,Z7516,Z429⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5178,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z1791 u39 39),Z5847,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2827 u39 39),Z6825,(R Z2827 u39 39),(R Z2827 u39 39)⟩⟩,⟨⟨(R Z613 u108 108),Z3814,Z7727,(R Z613 u108 108)⟩,⟨Z1231,Z5372,Z1231,Z1231⟩,⟨(R u44 Z2239 44),(R Z6071 u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2975 121),Z6948,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z718,Z4908,Z718,Z718⟩,⟨(R u91 Z1423 91),Z5493,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2448 44),(R Z6369 u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3209,Z7232,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3397,Z7407,(R u65 Z116 65)⟩,⟨(R u27 Z941 27),Z5084,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1592 91),Z5750,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2676,(R Z6729 u119 119),Z2676,Z2676⟩⟩,⟨⟨Z482,Z3620,(R Z7555 u119 119),Z482⟩,⟨Z1107,Z5266,Z1107,Z1107⟩,⟨(R u37 Z1885 37),Z5907,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2871,(R Z6857 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z650,Z3854,(R (R Z7794 u99 99) u119 119),Z650⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5403,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2294 37),Z6186,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6983 u99 99),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z773 u111 111),Z4949,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R Z1495 u85 85),Z5571,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u121 Z2516 121),(R Z6462 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3268,(R (R Z7263 u99 99) u119 119),Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z191,Z3449,(R Z7442 u119 119),Z191⟩,⟨Z1003,Z5124,Z1003,Z1003⟩,⟨Z1635,Z5779,Z1635,Z1635⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6767,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z508,Z3692,(R (R Z7658 u99 99) u119 119),Z508⟩,⟨Z1139,Z5323,Z1139,Z1139⟩,⟨(R Z2142 u34 34),Z5988,(R Z2142 u34 34),(R Z2142 u34 34)⟩,⟨(R (R Z2908 u104 104) u119 119),Z6902,(R (R Z2908 u104 104) u119 119),(R (R Z2908 u104 104) u119 119)⟩⟩,⟨⟨Z681,Z4127,Z681,Z681⟩,⟨Z1356,Z5436,Z1356,Z1356⟩,⟨Z2371,(R Z6260 u99 99),Z2371,Z2371⟩,⟨(R u57 Z3118 57),(R (R Z7014 u104 104) u119 119),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z810,Z4986,Z810,Z810⟩,⟨Z1512,Z5627,Z1512,Z1512⟩,⟨(R u98 Z2577 98),(R Z6526 u119 119),(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3284,Z7296,Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3312,(R Z7344 u99 99),(R u65 Z21 65)⟩,⟨Z885,Z5029,Z885,Z885⟩,⟨Z1539,Z5682,Z1539,Z1539⟩,⟨(R Z2642 u119 119),(R (R Z6622 u104 104) u119 119),(R Z2642 u119 119),(R Z2642 u119 119)⟩⟩,⟨⟨(R u8 Z369 8),Z3525,(R Z7486 u119 119),(R u8 Z369 8)⟩,⟨Z1032,Z5161,Z1032,Z1032⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5822,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2802 u102 102) u117 117),Z6795,(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩⟩,⟨⟨(R u44 Z580 44),Z3763,(R Z7702 u99 99),(R u44 Z580 44)⟩,⟨(R u8 Z1207 8),Z5355,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u44 Z2227 44),Z6053,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2943 121),Z6931,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z706,Z4527,Z706,Z706⟩,⟨(R u91 Z1391 91),Z5473,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u47 (R u44 Z2436 44) 47),(R Z6319 u104 104),(R u47 (R u44 Z2436 44) 47),(R u47 (R u44 Z2436 44) 47)⟩,⟨Z3196,(R Z7194 u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3352,(R Z7376 u104 104),(R u98 (R u65 Z65 65) 98)⟩,⟨Z924,Z5053,Z924,Z924⟩,⟨(R u27 Z1559 27),Z5730,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2660,(R Z6712 u119 119),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z443 65),Z3598,(R (R Z7531 u99 99) u104 104),(R u65 Z443 65)⟩,⟨Z1095,Z5183,Z1095,Z1095⟩,⟨Z1825,Z5851,Z1825,Z1825⟩,⟨Z2859,(R Z6830 u99 99),Z2859,Z2859⟩⟩,⟨⟨(R Z617 u108 108),Z3820,Z7731,(R Z617 u108 108)⟩,⟨Z1238,Z5379,Z1238,Z1238⟩,⟨(R u44 Z2243 44),Z6086,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u121 Z2979 121),Z6955,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z724,Z4913,Z724,Z724⟩,⟨(R u91 Z1427 91),Z5504,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2453 44),Z6378,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨(R u47 Z3221 47),Z7237,(R u47 Z3221 47),(R u47 Z3221 47)⟩⟩⟩,⟨⟨⟨Z141,Z3415,(R Z7425 u99 99),Z141⟩,⟨(R u91 Z967 91),Z5090,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1606,Z5761,Z1606,Z1606⟩,⟨Z2685,Z6750,Z2685,Z2685⟩⟩,⟨⟨Z486,Z3647,(R Z7564 u119 119),Z486⟩,⟨Z1111,Z5288,Z1111,Z1111⟩,⟨(R u8 Z2031 8),Z5955,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2875,(R Z6862 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z3861,(R (R Z7806 u104 104) u119 119),(R (R Z669 u69 69) u109 109)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5409,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2333,(R Z6202 u104 104),Z2333,Z2333⟩,⟨(R u44 Z3072 44),Z6989,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z783,Z4957,Z783,Z783⟩,⟨Z1500,Z5594,Z1500,Z1500⟩,⟨Z2541,Z6478,Z2541,Z2541⟩,⟨Z3272,(R Z7269 u104 104),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u8 Z258 8),Z3475,(R Z7457 u99 99),(R u8 Z258 8)⟩,⟨Z1011,Z5132,Z1011,Z1011⟩,⟨Z1643,Z5785,Z1643,Z1643⟩,⟨Z2753,Z6773,Z2753,Z2753⟩⟩,⟨⟨(R u27 Z518 27),Z3725,(R Z7664 u104 104),(R u27 Z518 27)⟩,⟨(R Z1143 u85 85),Z5327,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u98 Z2160 98),(R Z5996 u99 99),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u57 Z2916 57),(R Z6908 u99 99),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z685,Z4175,Z685,Z685⟩,⟨(R u27 Z1364 27),Z5441,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2378 u109 109),(R Z6264 u104 104),(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨(R u121 Z3144 121),(R Z7025 u119 119),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z819,Z5004,Z819,Z819⟩,⟨Z1516,Z5632,Z1516,Z1516⟩,⟨(R u98 Z2581 98),(R (R Z6571 u99 99) u104 104),(R u98 Z2581 98),(R u98 Z2581 98)⟩,⟨Z3296,Z7304,Z3296,Z3296⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3301,(R Z7312 u104 104),(R u1 Z5 1)⟩,⟨(R Z827 u72 72),Z5013,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1521,Z5637,Z1521,Z1521⟩,⟨(R u98 Z2587 98),(R Z6590 u99 99),(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3495,(R Z7464 u104 104),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1018,Z5140,Z1018,Z1018⟩,⟨Z1649,Z5792,Z1649,Z1649⟩,⟨(R Z2774 u38 38),Z6779,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u91 Z546 91),Z3743,(R Z7676 u119 119),(R u91 Z546 91)⟩,⟨Z1148,Z5338,Z1148,Z1148⟩,⟨Z2170,Z6014,Z2170,Z2170⟩,⟨(R u121 Z2932 121),(R Z6915 u119 119),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z690,Z4303,Z690,Z690⟩,⟨(R u91 Z1379 91),Z5457,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u47 Z2388 47),(R Z6288 u119 119),(R u47 Z2388 47),(R u47 Z2388 47)⟩,⟨Z3173,(R Z7034 u119 119),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3317,(R Z7351 u119 119),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z906,Z5034,Z906,Z906⟩,⟨Z1544,Z5704,Z1544,Z1544⟩,⟨Z2649,Z6660,Z2649,Z2649⟩⟩,⟨⟨(R u8 (R Z374 u7 7) 8),Z3566,Z7506,(R u8 (R Z374 u7 7) 8)⟩,⟨Z1037,Z5169,Z1037,Z1037⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5831,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2808,Z6803,Z2808,Z2808⟩⟩,⟨⟨Z593,Z3786,(R Z7709 u104 104),Z593⟩,⟨(R u8 Z1215 8),Z5363,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u44 Z2232 44),Z6060,(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨(R u57 Z2951 57),(R Z6938 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z711,Z4635,Z711,Z711⟩,⟨(R u27 Z1397 27),Z5483,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u47 (R u44 Z2441 44) 47),Z6338,(R u47 (R u44 Z2441 44) 47),(R u47 (R u44 Z2441 44) 47)⟩,⟨Z3202,(R Z7207 u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3373,(R Z7393 u119 119),(R u98 (R u65 Z70 65) 98)⟩,⟨Z930,Z5075,Z930,Z930⟩,⟨(R u27 Z1571 27),Z5736,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2665,Z6719,Z2665,Z2665⟩⟩,⟨⟨Z462,Z3604,(R Z7540 u104 104),Z462⟩,⟨(R u21 Z1100 21),Z5190,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u44 Z1836 44),Z5863,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2864,Z6838,Z2864,Z2864⟩⟩,⟨⟨(R Z639 u5 5),Z3825,(R (R (R Z7774 u99 99) u104 104) u119 119),(R Z639 u5 5)⟩,⟨(R Z1251 u72 72),Z5393,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u47 (R u37 Z2278 37) 47),(R Z6093 u119 119),(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6973 u99 99),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z751,Z4939,Z751,Z751⟩,⟨(R u21 Z1455 21),Z5535,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R (R (R Z2483 u104 104) u108 108) u111 111),(R Z6396 u119 119),(R (R (R Z2483 u104 104) u108 108) u111 111),(R (R (R Z2483 u104 104) u108 108) u111 111)⟩,⟨(R Z3259 u119 119),Z7245,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨Z175,Z3433,(R Z7432 u119 119),Z175⟩,⟨(R u91 Z980 91),Z5100,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1623,Z5769,Z1623,Z1623⟩,⟨Z2690,Z6758,Z2690,Z2690⟩⟩,⟨⟨Z497,Z3665,Z7640,Z497⟩,⟨Z1132,Z5313,Z1132,Z1132⟩,⟨(R (R Z2112 u97 97) u109 109),Z5970,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨Z2885,Z6878,Z2885,Z2885⟩⟩,⟨⟨Z674,Z3875,(R (R Z7815 u104 104) u119 119),Z674⟩,⟨Z1329,Z5416,Z1329,Z1329⟩,⟨(R Z2350 u38 38),Z6230,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3101 u108 108),(R Z7005 u99 99),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u8 Z795 8),Z4963,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1505,Z5603,Z1505,Z1505⟩,⟨(R Z2562 u34 34),(R Z6498 u99 99),(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3277,(R Z7281 u119 119),Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3305,(R Z7334 u99 99),(R u1 Z10 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z5017,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1528,Z5648,Z1528,Z1528⟩,⟨Z2600,(R Z6608 u104 104),Z2600,Z2600⟩⟩,⟨⟨(R u103 (R u71 Z346 71) 103),Z3510,Z7475,(R u103 (R u71 Z346 71) 103)⟩,⟨Z1025,Z5146,Z1025,Z1025⟩,⟨Z1653,Z5808,Z1653,Z1653⟩,⟨(R Z2779 u38 38),(R Z6785 u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u91 Z555 91),Z3749,Z7684,(R u91 Z555 91)⟩,⟨(R Z1173 u7 7),Z5344,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u47 Z2188 47),(R Z6024 u119 119),(R u47 Z2188 47),(R u47 Z2188 47)⟩,⟨(R u121 Z2936 121),Z6921,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z699,Z4355,Z699,Z699⟩,⟨(R u91 Z1383 91),Z5462,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u47 Z2395 47),Z6305,(R u47 Z2395 47),(R u47 Z2395 47)⟩,⟨Z3179,(R Z7179 u99 99),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3325,(R Z7366 u99 99),(R u1 Z38 1)⟩,⟨Z913,Z5038,Z913,Z913⟩,⟨Z1548,Z5718,Z1548,Z1548⟩,⟨Z2653,Z6690,Z2653,Z2653⟩⟩,⟨⟨(R u1 Z408 1),Z3575,Z7511,(R u1 Z408 1)⟩,⟨Z1041,Z5174,Z1041,Z1041⟩,⟨(R Z1786 u39 39),Z5839,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2817,(R Z6820 u99 99),Z2817,Z2817⟩⟩,⟨⟨Z605,Z3810,Z7720,Z605⟩,⟨Z1223,Z5369,Z1223,Z1223⟩,⟨(R u44 Z2236 44),(R Z6068 u99 99),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2956 57),(R Z6944 u119 119),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z715,Z4671,Z715,Z715⟩,⟨(R u27 Z1403 27),Z5488,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u47 Z2445 47),Z6358,(R u47 Z2445 47),(R u47 Z2445 47)⟩,⟨Z3206,Z7227,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3380,(R Z7402 u99 99),(R u1 Z103 1)⟩,⟨Z934,Z5081,Z934,Z934⟩,⟨(R u91 Z1586 91),Z5747,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2670,Z6725,Z2670,Z2670⟩⟩,⟨⟨Z478,Z3616,(R Z7545 u104 104),Z478⟩,⟨(R u21 Z1104 21),Z5217,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),Z5870,(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨Z2868,(R Z6853 u99 99),Z2868,Z2868⟩⟩,⟨⟨(R Z644 u5 5),Z3835,(R (R Z7785 u99 99) u119 119),(R Z644 u5 5)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5400,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u47 (R u37 Z2287 37) 47),Z6098,(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6979,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u71 Z758 71),Z4943,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1477,Z5559,Z1477,Z1477⟩,⟨Z2488,(R Z6458 u99 99),Z2488,Z2488⟩,⟨Z3264,(R Z7259 u99 99),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3445,Z7438,(R Z188 u72 72)⟩,⟨Z992,Z5119,Z992,Z992⟩,⟨Z1630,Z5774,Z1630,Z1630⟩,⟨Z2697,Z6763,Z2697,Z2697⟩⟩,⟨⟨Z504,Z3689,(R Z7654 u99 99),Z504⟩,⟨Z1136,Z5317,Z1136,Z1136⟩,⟨(R u44 Z2129 44),Z5982,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2903,Z6882,Z2903,Z2903⟩⟩,⟨⟨Z678,Z3890,(R Z7838 u119 119),Z678⟩,⟨Z1351,Z5431,Z1351,Z1351⟩,⟨(R Z2355 u38 38),Z6249,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z3111 57),(R Z7010 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z806,Z4983,Z806,Z806⟩,⟨Z1509,Z5621,Z1509,Z1509⟩,⟨(R u98 Z2570 98),Z6510,(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨Z3281,(R Z7292 u119 119),Z3281,Z3281⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3309,Z7340,(R u1 Z17 1)⟩,⟨(R u65 Z866 65),Z5024,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1533,Z5659,Z1533,Z1533⟩,⟨Z2613,(R Z6618 u104 104),Z2613,Z2613⟩⟩,⟨⟨(R u8 Z366 8),Z3521,Z7483,(R u8 Z366 8)⟩,⟨Z1029,Z5154,Z1029,Z1029⟩,⟨Z1658,Z5818,Z1658,Z1658⟩,⟨Z2797,(R Z6791 u119 119),Z2797,Z2797⟩⟩,⟨⟨Z565,Z3754,(R (R Z7697 u99 99) u104 104),Z565⟩,⟨Z1201,Z5350,Z1201,Z1201⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),Z6040,(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩,⟨(R u121 Z2940 121),Z6928,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z703,Z4443,Z703,Z703⟩,⟨(R u91 Z1388 91),Z5468,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u47 (R Z2406 u39 39) 47),(R Z6316 u99 99),(R u47 (R Z2406 u39 39) 47),(R u47 (R Z2406 u39 39) 47)⟩,⟨Z3192,Z7190,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3339,(R Z7373 u104 104),(R u65 Z62 65)⟩,⟨Z920,Z5048,Z920,Z920⟩,⟨Z1552,Z5727,Z1552,Z1552⟩,⟨Z2657,Z6700,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z434 65),Z3593,Z7518,(R u65 Z434 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5179,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1818,Z5848,Z1818,Z1818⟩,⟨(R Z2829 u39 39),Z6826,(R Z2829 u39 39),(R Z2829 u39 39)⟩⟩,⟨⟨(R Z614 u108 108),Z3816,(R Z7728 u119 119),(R Z614 u108 108)⟩,⟨Z1232,Z5376,Z1232,Z1232⟩,⟨(R u44 Z2240 44),(R Z6072 u104 104),(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨(R u121 Z2976 121),(R Z6950 u99 99),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z720,Z4910,Z720,Z720⟩,⟨(R u91 Z1424 91),Z5499,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2449,(R Z6370 u104 104),Z2449,Z2449⟩,⟨Z3210,Z7234,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3410,Z7408,(R u65 Z117 65)⟩,⟨(R u27 Z945 27),Z5085,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1596 91),Z5751,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2677,Z6730,Z2677,Z2677⟩⟩,⟨⟨Z483,Z3642,Z7561,Z483⟩,⟨Z1108,Z5273,Z1108,Z1108⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R Z5946 u119 119),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨Z2872,(R Z6859 u104 104),Z2872,Z2872⟩⟩,⟨⟨(R Z665 u69 69),Z3858,(R Z7795 u99 99),(R Z665 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5404,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2296 37),Z6190,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3052,(R Z6984 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z777,Z4951,Z777,Z777⟩,⟨Z1496,Z5577,Z1496,Z1496⟩,⟨(R u121 Z2523 121),(R Z6463 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3269,(R Z7264 u99 99),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3452,Z7443,(R Z192 u72 72)⟩,⟨Z1004,Z5125,Z1004,Z1004⟩,⟨Z1640,Z5780,Z1640,Z1640⟩,⟨(R u37 Z2712 37),Z6768,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z509,Z3694,(R Z7659 u99 99),Z509⟩,⟨Z1140,Z5324,Z1140,Z1140⟩,⟨(R u98 Z2148 98),(R Z5993 u99 99),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R (R Z2909 u104 104) u119 119),Z6903,(R (R Z2909 u104 104) u119 119),(R (R Z2909 u104 104) u119 119)⟩⟩,⟨⟨Z682,Z4131,Z682,Z682⟩,⟨Z1357,Z5438,Z1357,Z1357⟩,⟨Z2374,(R Z6261 u104 104),Z2374,Z2374⟩,⟨(R u57 Z3124 57),(R Z7015 u104 104),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z813,Z4987,Z813,Z813⟩,⟨Z1513,Z5628,Z1513,Z1513⟩,⟨Z2578,(R Z6528 u119 119),Z2578,Z2578⟩,⟨Z3285,(R Z7298 u99 99),Z3285,Z3285⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3313,(R Z7345 u104 104),(R u65 Z22 65)⟩,⟨Z892,Z5030,Z892,Z892⟩,⟨Z1540,Z5683,Z1540,Z1540⟩,⟨(R (R Z2645 u99 99) u119 119),(R (R Z6623 u104 104) u119 119),(R (R Z2645 u99 99) u119 119),(R (R Z2645 u99 99) u119 119)⟩⟩,⟨⟨(R u8 Z370 8),Z3536,(R Z7488 u119 119),(R u8 Z370 8)⟩,⟨Z1033,Z5165,Z1033,Z1033⟩,⟨(R u98 Z1752 98),Z5823,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R (R Z2803 u102 102) u117 117),(R Z6797 u99 99),(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩⟩,⟨⟨(R u44 Z581 44),Z3767,(R (R Z7703 u99 99) u119 119),(R u44 Z581 44)⟩,⟨Z1208,Z5356,Z1208,Z1208⟩,⟨(R u44 Z2228 44),Z6054,(R u44 Z2228 44),(R u44 Z2228 44)⟩,⟨(R u121 Z2944 121),Z6932,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z707,Z4539,Z707,Z707⟩,⟨(R u91 Z1392 91),Z5476,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u47 Z2437 47),(R Z6320 u104 104),(R u47 Z2437 47),(R u47 Z2437 47)⟩,⟨Z3198,Z7198,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3353,Z7384,(R u65 Z66 65)⟩,⟨Z925,Z5065,Z925,Z925⟩,⟨(R u27 Z1560 27),Z5731,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2661,Z6714,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z447 65),Z3599,(R Z7533 u99 99),(R u65 Z447 65)⟩,⟨(R u21 Z1096 21),Z5184,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u44 Z1826 44),Z5852,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2860,(R Z6831 u104 104),Z2860,Z2860⟩⟩,⟨⟨Z618,Z3821,(R Z7732 u119 119),Z618⟩,⟨Z1240,Z5386,Z1240,Z1240⟩,⟨(R u44 Z2244 44),Z6087,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u121 Z2980 121),Z6956,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z725,Z4914,Z725,Z725⟩,⟨(R u91 Z1428 91),Z5505,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2454 44),Z6386,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R u47 Z3225 47),(R Z7239 u99 99),(R u47 Z3225 47),(R u47 Z3225 47)⟩⟩⟩,⟨⟨⟨Z149,Z3417,(R Z7426 u104 104),Z149⟩,⟨(R u91 Z970 91),Z5091,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1616,Z5763,Z1616,Z1616⟩,⟨Z2686,Z6752,Z2686,Z2686⟩⟩,⟨⟨Z488,Z3649,(R Z7634 u99 99),Z488⟩,⟨Z1112,Z5294,Z1112,Z1112⟩,⟨(R (R Z2032 u38 38) u39 39),Z5956,(R (R Z2032 u38 38) u39 39),(R (R Z2032 u38 38) u39 39)⟩,⟨Z2876,Z6870,Z2876,Z2876⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z3866,(R Z7807 u104 104),(R (R Z670 u69 69) u109 109)⟩,⟨Z1307,Z5412,Z1307,Z1307⟩,⟨Z2339,(R Z6204 u104 104),Z2339,Z2339⟩,⟨Z3074,(R Z6990 u119 119),Z3074,Z3074⟩⟩,⟨⟨(R u8 Z785 8),Z4958,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1501,Z5596,Z1501,Z1501⟩,⟨Z2548,Z6482,Z2548,Z2548⟩,⟨Z3273,(R (R Z7270 u104 104) u119 119),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3488,(R Z7458 u99 99),(R u8 Z261 8)⟩,⟨Z1012,Z5134,Z1012,Z1012⟩,⟨Z1644,Z5786,Z1644,Z1644⟩,⟨Z2754,Z6775,Z2754,Z2754⟩⟩,⟨⟨(R u27 Z522 27),Z3726,(R (R Z7665 u104 104) u119 119),(R u27 Z522 27)⟩,⟨(R Z1144 u85 85),Z5329,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u98 Z2161 98),(R Z5998 u104 104),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u57 Z2923 57),(R Z6909 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z686,Z4263,Z686,Z686⟩,⟨(R u27 Z1365 27),Z5443,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2379 u102 102) u109 109),Z6270,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨(R (R Z3155 u109 109) u117 117),Z7026,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z822,Z5005,Z822,Z822⟩,⟨Z1517,Z5633,Z1517,Z1517⟩,⟨(R u98 Z2583 98),(R (R Z6572 u99 99) u104 104),(R u98 Z2583 98),(R u98 Z2583 98)⟩,⟨Z3297,(R Z7305 u119 119),Z3297,Z3297⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3302,Z7316,(R u1 Z6 1)⟩,⟨(R Z828 u72 72),Z5014,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1524,Z5643,Z1524,Z1524⟩,⟨Z2589,(R Z6592 u99 99),Z2589,Z2589⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3496,(R Z7465 u104 104),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1019,Z5141,Z1019,Z1019⟩,⟨Z1650,Z5793,Z1650,Z1650⟩,⟨(R Z2776 u38 38),Z6781,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u91 Z548 91),Z3745,Z7677,(R u91 Z548 91)⟩,⟨(R u21 Z1152 21),Z5339,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2172 44),Z6016,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2933 121),Z6916,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z691,Z4307,Z691,Z691⟩,⟨(R u91 Z1380 91),Z5459,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u47 Z2389 47),Z6290,(R u47 Z2389 47),(R u47 Z2389 47)⟩,⟨Z3174,Z7035,Z3174,Z3174⟩⟩⟩,⟨⟨⟨Z35,Z3319,Z7352,Z35⟩,⟨Z908,Z5035,Z908,Z908⟩,⟨Z1545,Z5710,Z1545,Z1545⟩,⟨Z2650,Z6662,Z2650,Z2650⟩⟩,⟨⟨(R u8 (R Z375 u7 7) 8),Z3569,Z7508,(R u8 (R Z375 u7 7) 8)⟩,⟨Z1038,Z5170,Z1038,Z1038⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5832,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2811,(R Z6804 u119 119),Z2811,Z2811⟩⟩,⟨⟨Z596,Z3794,(R (R Z7710 u104 104) u119 119),Z596⟩,⟨(R u8 Z1217 8),Z5364,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u44 Z2233 44),(R Z6065 u99 99),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2952 57),Z6940,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z712,Z4655,Z712,Z712⟩,⟨(R u27 Z1398 27),Z5484,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u47 (R u44 Z2442 44) 47),Z6340,(R u47 (R u44 Z2442 44) 47),(R u47 (R u44 Z2442 44) 47)⟩,⟨Z3203,Z7209,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3375,(R Z7395 u119 119),(R u98 (R u65 Z71 65) 98)⟩,⟨Z931,Z5076,Z931,Z931⟩,⟨(R u91 Z1580 91),Z5737,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2666,Z6720,Z2666,Z2666⟩⟩,⟨⟨Z471,Z3613,(R Z7542 u104 104),Z471⟩,⟨(R u21 Z1101 21),Z5191,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1837,Z5864,Z1837,Z1837⟩,⟨Z2865,(R (R Z6848 u99 99) u104 104),Z2865,Z2865⟩⟩,⟨⟨(R Z640 u5 5),Z3827,(R (R Z7775 u99 99) u104 104),(R Z640 u5 5)⟩,⟨(R Z1252 u72 72),Z5394,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z2281 37),(R Z6094 u119 119),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6974 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u71 Z752 71),Z4940,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u21 Z1456 21),Z5538,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R (R Z2485 u104 104) u111 111),Z6398,(R (R Z2485 u104 104) u111 111),(R (R Z2485 u104 104) u111 111)⟩,⟨(R Z3260 u111 111),(R Z7246 u119 119),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨Z181,Z3437,Z7433,Z181⟩,⟨(R u91 Z982 91),Z5115,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1626,Z5770,Z1626,Z1626⟩,⟨Z2692,Z6760,Z2692,Z2692⟩⟩,⟨⟨Z498,Z3666,(R Z7641 u119 119),Z498⟩,⟨Z1133,Z5314,Z1133,Z1133⟩,⟨Z2117,Z5971,Z2117,Z2117⟩,⟨Z2896,(R Z6879 u119 119),Z2896,Z2896⟩⟩,⟨⟨Z675,Z3879,(R Z7816 u104 104),Z675⟩,⟨Z1330,Z5417,Z1330,Z1330⟩,⟨(R Z2351 u38 38),Z6234,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3102 u108 108),(R Z7006 u99 99),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u8 Z797 8),Z4979,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1506,Z5604,Z1506,Z1506⟩,⟨(R Z2564 u34 34),(R Z6500 u99 99),(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3278,Z7287,Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3306,(R Z7335 u104 104),(R u1 Z11 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z5018,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1530,Z5649,Z1530,Z1530⟩,⟨Z2601,(R Z6613 u104 104),Z2601,Z2601⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z3515,Z7476,(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨Z1026,Z5149,Z1026,Z1026⟩,⟨Z1654,Z5811,Z1654,Z1654⟩,⟨Z2790,Z6787,Z2790,Z2790⟩⟩,⟨⟨(R u91 Z557 91),Z3750,(R Z7685 u119 119),(R u91 Z557 91)⟩,⟨(R u71 Z1180 71),Z5345,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),Z6026,(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩,⟨(R u121 Z2937 121),(R Z6923 u99 99),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z700,Z4367,Z700,Z700⟩,⟨(R u91 Z1384 91),Z5463,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u47 Z2401 47),Z6306,(R u47 Z2401 47),(R u47 Z2401 47)⟩,⟨Z3181,(R Z7180 u104 104),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3326,(R Z7367 u99 99),(R u1 Z40 1)⟩,⟨Z914,Z5039,Z914,Z914⟩,⟨Z1549,Z5721,Z1549,Z1549⟩,⟨Z2654,Z6692,Z2654,Z2654⟩⟩,⟨⟨(R u1 Z411 1),Z3579,(R Z7513 u99 99),(R u1 Z411 1)⟩,⟨(R u21 Z1044 21),Z5175,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1787 u39 39),Z5842,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2821,(R Z6821 u104 104),Z2821,Z2821⟩⟩,⟨⟨Z608,Z3811,(R Z7721 u119 119),Z608⟩,⟨Z1228,Z5370,Z1228,Z1228⟩,⟨(R u44 Z2237 44),(R Z6069 u104 104),(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨(R u121 Z2973 121),Z6945,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z716,Z4695,Z716,Z716⟩,⟨(R u91 Z1421 91),Z5490,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2446 44),(R Z6366 u99 99),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3207,(R Z7229 u99 99),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3393,(R Z7403 u104 104),(R u1 Z104 1)⟩,⟨Z935,Z5082,Z935,Z935⟩,⟨(R u91 Z1590 91),Z5748,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2672,Z6727,Z2672,Z2672⟩⟩,⟨⟨Z480,Z3618,Z7553,Z480⟩,⟨(R u21 Z1105 21),Z5218,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1882 37),Z5871,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2869,(R (R Z6854 u99 99) u119 119),Z2869,Z2869⟩⟩,⟨⟨Z645,Z3837,(R Z7791 u99 99),Z645⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5401,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u47 (R u37 Z2290 37) 47),Z6170,(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6980 u119 119),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u71 Z761 71),Z4947,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1483,Z5562,Z1483,Z1483⟩,⟨(R u57 Z2490 57),(R Z6459 u99 99),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3265,(R Z7261 u99 99),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3446,Z7440,(R Z189 u72 72)⟩,⟨Z1001,Z5121,Z1001,Z1001⟩,⟨Z1631,Z5775,Z1631,Z1631⟩,⟨Z2699,Z6764,Z2699,Z2699⟩⟩,⟨⟨Z506,Z3690,(R Z7656 u99 99),Z506⟩,⟨Z1137,Z5319,Z1137,Z1137⟩,⟨(R u44 Z2130 44),Z5984,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R (R Z2906 u104 104) u119 119),(R Z6883 u119 119),(R (R Z2906 u104 104) u119 119),(R (R Z2906 u104 104) u119 119)⟩⟩,⟨⟨Z679,Z3891,(R Z7840 u119 119),Z679⟩,⟨Z1354,Z5432,Z1354,Z1354⟩,⟨Z2367,Z6250,Z2367,Z2367⟩,⟨(R u57 Z3112 57),(R Z7012 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z807,Z4984,Z807,Z807⟩,⟨Z1510,Z5625,Z1510,Z1510⟩,⟨(R u98 Z2573 98),Z6512,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3282,Z7293,Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3310,(R Z7341 u119 119),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z878 u85 85),Z5025,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1535,Z5661,Z1535,Z1535⟩,⟨Z2618,(R Z6620 u104 104),Z2618,Z2618⟩⟩,⟨⟨(R u8 Z367 8),Z3522,(R Z7484 u119 119),(R u8 Z367 8)⟩,⟨Z1030,Z5155,Z1030,Z1030⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5819,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2800 u102 102) u117 117),Z6792,(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩⟩,⟨⟨Z576,Z3756,(R Z7699 u99 99),Z576⟩,⟨(R u8 Z1204 8),Z5352,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u44 Z2224 44),Z6042,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2941 121),Z6929,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z704,Z4455,Z704,Z704⟩,⟨(R u91 Z1389 91),Z5469,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u47 (R Z2407 u39 39) 47),(R Z6317 u104 104),(R u47 (R Z2407 u39 39) 47),(R u47 (R Z2407 u39 39) 47)⟩,⟨Z3193,Z7191,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3341,(R Z7374 u104 104),(R u65 Z63 65)⟩,⟨Z921,Z5051,Z921,Z921⟩,⟨(R u27 Z1554 27),Z5728,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2658,(R Z6704 u119 119),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z437 65),Z3595,Z7519,(R u65 Z437 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5180,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u44 Z1823 44),Z5849,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2830 u39 39),(R Z6827 u119 119),(R Z2830 u39 39),(R Z2830 u39 39)⟩⟩,⟨⟨(R Z615 u108 108),Z3817,Z7729,(R Z615 u108 108)⟩,⟨Z1234,Z5377,Z1234,Z1234⟩,⟨(R u44 Z2241 44),Z6078,(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨(R u121 Z2977 121),(R Z6951 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z722,Z4911,Z722,Z722⟩,⟨(R u91 Z1425 91),Z5501,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2450,(R Z6371 u104 104),Z2450,Z2450⟩,⟨Z3211,Z7235,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3412,(R Z7409 u119 119),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z954 27),Z5086,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1597 91),Z5752,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2680,Z6748,Z2680,Z2680⟩⟩,⟨⟨Z484,Z3644,(R Z7562 u119 119),Z484⟩,⟨Z1109,Z5285,Z1109,Z1109⟩,⟨(R u8 Z2029 8),Z5953,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2873,(R Z6860 u104 104),Z2873,Z2873⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z3859,(R Z7804 u104 104),(R (R Z666 u69 69) u109 109)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5405,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2329,(R Z6198 u99 99),Z2329,Z2329⟩,⟨(R u44 Z3066 44),Z6986,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u8 Z779 8),Z4953,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R Z1498 u85 85),Z5587,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2529 121),(R Z6464 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3270,(R Z7266 u104 104),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3456,(R (R Z7453 u99 99) u104 104),(R Z193 u72 72)⟩,⟨Z1005,Z5126,Z1005,Z1005⟩,⟨Z1641,Z5783,Z1641,Z1641⟩,⟨(R u37 Z2714 37),(R Z6770 u99 99),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z510,Z3696,(R Z7661 u104 104),Z510⟩,⟨Z1141,Z5325,Z1141,Z1141⟩,⟨Z2150,(R Z5994 u99 99),Z2150,Z2150⟩,⟨(R (R Z2910 u104 104) u119 119),Z6905,(R (R Z2910 u104 104) u119 119),(R (R Z2910 u104 104) u119 119)⟩⟩,⟨⟨Z683,Z4147,Z683,Z683⟩,⟨Z1358,Z5439,Z1358,Z1358⟩,⟨(R (R Z2376 u102 102) u109 109),(R Z6262 u104 104),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨(R u121 Z3132 121),Z7023,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z815,Z4989,Z815,Z815⟩,⟨Z1514,Z5629,Z1514,Z1514⟩,⟨(R u98 Z2579 98),(R (R Z6569 u99 99) u104 104),(R u98 Z2579 98),(R u98 Z2579 98)⟩,⟨Z3290,(R Z7299 u104 104),Z3290,Z3290⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3314,Z7347,(R u65 Z25 65)⟩,⟨Z898,Z5031,Z898,Z898⟩,⟨Z1541,Z5691,Z1541,Z1541⟩,⟨(R (R Z2646 u99 99) u119 119),(R (R Z6624 u104 104) u119 119),(R (R Z2646 u99 99) u119 119),(R (R Z2646 u99 99) u119 119)⟩⟩,⟨⟨(R u8 Z371 8),Z3545,Z7501,(R u8 Z371 8)⟩,⟨Z1034,Z5166,Z1034,Z1034⟩,⟨(R u98 Z1753 98),Z5824,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R (R Z2804 u102 102) u117 117),(R Z6798 u104 104),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩⟩,⟨⟨(R u44 Z583 44),Z3773,(R Z7704 u99 99),(R u44 Z583 44)⟩,⟨(R u8 Z1209 8),Z5360,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u44 Z2229 44),Z6055,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2945 121),Z6934,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z708,Z4563,Z708,Z708⟩,⟨(R u91 Z1393 91),Z5477,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u47 Z2438 47),Z6326,(R u47 Z2438 47),(R u47 Z2438 47)⟩,⟨Z3199,Z7199,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3355,Z7385,(R u65 Z67 65)⟩,⟨Z926,Z5066,Z926,Z926⟩,⟨(R u27 Z1564 27),Z5733,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2662,Z6715,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z450 65),Z3601,(R Z7535 u99 99),(R u65 Z450 65)⟩,⟨(R u21 Z1097 21),Z5187,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u44 Z1827 44),Z5853,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2861,Z6833,Z2861,Z2861⟩⟩,⟨⟨Z621,Z3822,(R (R Z7770 u99 99) u104 104),Z621⟩,⟨Z1242,Z5390,Z1242,Z1242⟩,⟨(R u44 Z2245 44),Z6088,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u121 Z2981 121),(R Z6957 u119 119),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z727,Z4917,Z727,Z727⟩,⟨(R u91 Z1429 91),Z5506,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2455,Z6388,Z2455,Z2455⟩,⟨(R u47 Z3231 47),(R Z7240 u104 104),(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3418,Z7428,(R u8 Z158 8)⟩,⟨(R u91 Z971 91),Z5092,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1620,Z5764,Z1620,Z1620⟩,⟨Z2687,Z6753,Z2687,Z2687⟩⟩,⟨⟨Z492,Z3651,(R Z7635 u104 104),Z492⟩,⟨Z1113,Z5303,Z1113,Z1113⟩,⟨(R u121 Z2093 121),Z5962,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2877,Z6871,Z2877,Z2877⟩⟩,⟨⟨Z671,Z3868,(R Z7812 u104 104),Z671⟩,⟨Z1319,Z5413,Z1319,Z1319⟩,⟨Z2341,Z6210,Z2341,Z2341⟩,⟨Z3096,Z6991,Z3096,Z3096⟩⟩,⟨⟨(R u8 Z788 8),Z4959,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1502,Z5599,Z1502,Z1502⟩,⟨Z2552,(R Z6485 u119 119),Z2552,Z2552⟩,⟨Z3274,(R Z7271 u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3489,(R (R Z7459 u99 99) u119 119),(R (R Z272 u5 5) u38 38)⟩,⟨Z1014,Z5136,Z1014,Z1014⟩,⟨Z1646,Z5787,Z1646,Z1646⟩,⟨Z2760,Z6776,Z2760,Z2760⟩⟩,⟨⟨(R u27 Z528 27),Z3727,(R Z7666 u104 104),(R u27 Z528 27)⟩,⟨(R Z1145 u85 85),Z5334,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2162,(R Z6000 u104 104),Z2162,Z2162⟩,⟨(R u57 Z2929 57),Z6911,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z687,Z4267,Z687,Z687⟩,⟨(R u27 Z1372 27),Z5450,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R (R Z2380 u102 102) u109 109),Z6280,(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨Z3158,Z7031,Z3158,Z3158⟩⟩,⟨⟨(R Z824 u72 72),Z5008,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1518,Z5634,Z1518,Z1518⟩,⟨(R u98 Z2584 98),(R Z6578 u99 99),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3298,Z7308,Z3298,Z3298⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3303,(R Z7318 u119 119),(R u1 Z7 1)⟩,⟨(R Z829 u72 72),Z5015,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1526,Z5645,Z1526,Z1526⟩,⟨Z2594,(R (R Z6596 u99 99) u119 119),Z2594,Z2594⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3508,(R (R Z7466 u104 104) u119 119),(R (R Z298 u69 69) u102 102)⟩,⟨Z1021,Z5143,Z1021,Z1021⟩,⟨Z1651,Z5798,Z1651,Z1651⟩,⟨(R Z2777 u38 38),Z6782,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u91 Z550 91),Z3746,Z7682,(R u91 Z550 91)⟩,⟨(R u21 Z1161 21),Z5340,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u47 (R u44 Z2175 44) 47),Z6018,(R u47 (R u44 Z2175 44) 47),(R u47 (R u44 Z2175 44) 47)⟩,⟨(R u121 Z2934 121),Z6917,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z695,Z4343,Z695,Z695⟩,⟨(R u91 Z1381 91),Z5460,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u47 Z2392 47),Z6294,(R u47 Z2392 47),(R u47 Z2392 47)⟩,⟨Z3175,(R Z7036 u119 119),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3321,(R (R Z7362 u99 99) u104 104),(R u1 Z36 1)⟩,⟨Z909,Z5036,Z909,Z909⟩,⟨Z1546,Z5712,Z1546,Z1546⟩,⟨Z2651,(R Z6666 u119 119),Z2651,Z2651⟩⟩,⟨⟨(R u8 (R Z378 u7 7) 8),Z3572,Z7509,(R u8 (R Z378 u7 7) 8)⟩,⟨Z1039,Z5171,Z1039,Z1039⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5833,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2813,Z6805,Z2813,Z2813⟩⟩,⟨⟨Z602,Z3795,(R Z7711 u104 104),Z602⟩,⟨(R u8 Z1218 8),Z5365,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u44 Z2234 44),(R Z6066 u99 99),(R u44 Z2234 44),(R u44 Z2234 44)⟩,⟨(R u57 Z2953 57),Z6942,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z713,Z4659,Z713,Z713⟩,⟨(R u27 Z1399 27),Z5485,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u47 Z2443 47),(R Z6344 u119 119),(R u47 Z2443 47),(R u47 Z2443 47)⟩,⟨Z3204,Z7211,Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z88,Z3376,Z7399,Z88⟩,⟨Z932,Z5077,Z932,Z932⟩,⟨(R u91 Z1584 91),Z5739,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2667,(R Z6722 u99 99),Z2667,Z2667⟩⟩,⟨⟨Z472,Z3614,(R Z7543 u104 104),Z472⟩,⟨(R u21 Z1102 21),Z5192,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u44 Z1838 44),Z5865,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2866,(R Z6850 u99 99),Z2866,Z2866⟩⟩,⟨⟨(R Z642 u5 5),Z3828,(R Z7783 u99 99),(R Z642 u5 5)⟩,⟨(R Z1253 u72 72),Z5398,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u37 Z2284 37),(R Z6095 u119 119),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6976,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z753,Z4941,Z753,Z753⟩,⟨Z1470,Z5543,Z1470,Z1470⟩,⟨(R (R (R Z2486 u104 104) u108 108) u111 111),Z6450,(R (R (R Z2486 u104 104) u108 108) u111 111),(R (R (R Z2486 u104 104) u108 108) u111 111)⟩,⟨(R (R Z3262 u111 111) u119 119),Z7247,(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨Z182,Z3441,(R Z7435 u99 99),Z182⟩,⟨Z985,Z5116,Z985,Z985⟩,⟨Z1628,Z5771,Z1628,Z1628⟩,⟨Z2693,Z6761,Z2693,Z2693⟩⟩,⟨⟨Z499,Z3668,Z7642,Z499⟩,⟨Z1134,Z5315,Z1134,Z1134⟩,⟨(R u44 Z2118 44),Z5972,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2898,Z6880,Z2898,Z2898⟩⟩,⟨⟨Z676,Z3880,(R (R Z7817 u104 104) u119 119),Z676⟩,⟨Z1344,Z5420,Z1344,Z1344⟩,⟨(R Z2353 u38 38),Z6238,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3103 u108 108),(R (R Z7007 u99 99) u119 119),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z800,Z4980,Z800,Z800⟩,⟨Z1507,Z5606,Z1507,Z1507⟩,⟨(R Z2567 u34 34),(R Z6502 u104 104),(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨Z3279,(R Z7288 u119 119),Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3307,Z7337,(R u1 Z15 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z5021,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1531,Z5655,Z1531,Z1531⟩,⟨Z2604,(R Z6614 u104 104),Z2604,Z2604⟩⟩,⟨⟨(R u8 Z364 8),Z3517,(R Z7477 u119 119),(R u8 Z364 8)⟩,⟨Z1027,Z5150,Z1027,Z1027⟩,⟨Z1656,Z5813,Z1656,Z1656⟩,⟨Z2792,Z6789,Z2792,Z2792⟩⟩,⟨⟨(R u91 Z558 91),Z3752,Z7686,(R u91 Z558 91)⟩,⟨(R u71 Z1182 71),Z5348,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R (R Z2219 u108 108) u111 111),Z6034,(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨(R u121 Z2938 121),(R Z6924 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z701,Z4395,Z701,Z701⟩,⟨(R u91 Z1385 91),Z5465,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u47 (R Z2403 u39 39) 47),Z6307,(R u47 (R Z2403 u39 39) 47),(R u47 (R Z2403 u39 39) 47)⟩,⟨Z3186,Z7184,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3327,(R (R Z7368 u99 99) u119 119),(R u1 Z41 1)⟩,⟨Z916,Z5041,Z916,Z916⟩,⟨Z1550,Z5722,Z1550,Z1550⟩,⟨Z2655,(R Z6694 u119 119),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z415 1),Z3589,(R Z7514 u104 104),(R u1 Z415 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5177,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z1788 u39 39),Z5843,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2824,Z6823,Z2824,Z2824⟩⟩,⟨⟨Z612,Z3813,Z7722,Z612⟩,⟨Z1229,Z5371,Z1229,Z1229⟩,⟨(R u44 Z2238 44),(R Z6070 u104 104),(R u44 Z2238 44),(R u44 Z2238 44)⟩,⟨(R u121 Z2974 121),Z6947,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z717,Z4906,Z717,Z717⟩,⟨(R u91 Z1422 91),Z5491,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2447 44),(R Z6368 u99 99),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3208,(R Z7230 u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3394,Z7405,(R u71 (R u65 Z115 65) 71)⟩,⟨Z936,Z5083,Z936,Z936⟩,⟨(R u91 Z1591 91),Z5749,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2673,Z6728,Z2673,Z2673⟩⟩,⟨⟨Z481,Z3619,Z7554,Z481⟩,⟨Z1106,Z5243,Z1106,Z1106⟩,⟨(R u37 Z1883 37),Z5872,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2870,(R Z6855 u99 99),Z2870,Z2870⟩⟩,⟨⟨Z647,Z3841,(R (R Z7792 u99 99) u119 119),Z647⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5402,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u47 (R u37 Z2291 37) 47),Z6174,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6981,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u71 Z764 71),Z4948,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R Z1494 u85 85),Z5568,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2511,(R Z6461 u104 104),Z2511,Z2511⟩,⟨Z3266,(R Z7262 u99 99),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3447,Z7441,(R Z190 u72 72)⟩,⟨Z1002,Z5123,Z1002,Z1002⟩,⟨Z1632,Z5776,Z1632,Z1632⟩,⟨(R u37 Z2703 37),Z6765,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z507,Z3691,(R Z7657 u99 99),Z507⟩,⟨Z1138,Z5320,Z1138,Z1138⟩,⟨(R u44 Z2133 44),Z5986,(R u44 Z2133 44),(R u44 Z2133 44)⟩,⟨(R Z2907 u119 119),Z6901,(R Z2907 u119 119),(R Z2907 u119 119)⟩⟩,⟨⟨Z680,Z3892,(R Z7849 u119 119),Z680⟩,⟨Z1355,Z5435,Z1355,Z1355⟩,⟨Z2368,(R Z6258 u99 99),Z2368,Z2368⟩,⟨(R u57 Z3117 57),(R Z7013 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z809,Z4985,Z809,Z809⟩,⟨Z1511,Z5626,Z1511,Z1511⟩,⟨Z2574,Z6522,Z2574,Z2574⟩,⟨Z3283,Z7295,Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3311,Z7342,(R u65 Z19 65)⟩,⟨Z883,Z5026,Z883,Z883⟩,⟨Z1538,Z5680,Z1538,Z1538⟩,⟨(R (R Z2641 u99 99) u119 119),(R (R Z6621 u104 104) u119 119),(R (R Z2641 u99 99) u119 119),(R (R Z2641 u99 99) u119 119)⟩⟩,⟨⟨(R u8 Z368 8),Z3524,Z7485,(R u8 Z368 8)⟩,⟨Z1031,Z5158,Z1031,Z1031⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5820,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2801 u117 117),Z6794,(R Z2801 u117 117),(R Z2801 u117 117)⟩⟩,⟨⟨(R u44 Z578 44),Z3757,(R Z7701 u99 99),(R u44 Z578 44)⟩,⟨Z1206,Z5354,Z1206,Z1206⟩,⟨(R u44 Z2226 44),Z6046,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2942 121),(R Z6930 u119 119),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z705,Z4515,Z705,Z705⟩,⟨(R u91 Z1390 91),Z5470,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2435,(R Z6318 u104 104),Z2435,Z2435⟩,⟨Z3194,(R Z7193 u99 99),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3351,(R (R Z7375 u104 104) u119 119),(R u65 Z64 65)⟩,⟨Z922,Z5052,Z922,Z922⟩,⟨(R u27 Z1558 27),Z5729,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2659,(R Z6710 u119 119),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z441 65),Z3596,(R Z7520 u119 119),(R u65 Z441 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5181,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1824,Z5850,Z1824,Z1824⟩,⟨(R Z2832 u39 39),Z6828,(R Z2832 u39 39),(R Z2832 u39 39)⟩⟩,⟨⟨(R Z616 u108 108),Z3818,(R Z7730 u119 119),(R Z616 u108 108)⟩,⟨Z1236,Z5378,Z1236,Z1236⟩,⟨(R u44 Z2242 44),Z6085,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2978 121),Z6953,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z723,Z4912,Z723,Z723⟩,⟨(R u91 Z1426 91),Z5503,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2452 44),(R Z6372 u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R u47 Z3219 47),(R Z7236 u119 119),(R u47 Z3219 47),(R u47 Z3219 47)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3413,Z7423,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z964 91),Z5089,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1598 91),Z5757,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2681,Z6749,Z2681,Z2681⟩⟩,⟨⟨Z485,Z3645,Z7563,Z485⟩,⟨Z1110,Z5287,Z1110,Z1110⟩,⟨(R u8 Z2030 8),Z5954,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2874,(R (R Z6861 u104 104) u119 119),Z2874,Z2874⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z3860,(R Z7805 u104 104),(R (R Z668 u69 69) u109 109)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5408,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2330,(R Z6200 u99 99),Z2330,Z2330⟩,⟨(R u44 Z3069 44),Z6988,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u8 Z782 8),Z4956,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R Z1499 u85 85),Z5591,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2537 u97 97) u117 117),Z6470,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3271,(R Z7268 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z247,Z3472,(R Z7455 u99 99),Z247⟩,⟨Z1008,Z5127,Z1008,Z1008⟩,⟨Z1642,Z5784,Z1642,Z1642⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6771 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z511,Z3707,(R Z7663 u104 104),Z511⟩,⟨(R Z1142 u85 85),Z5326,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u98 Z2152 98),(R Z5995 u99 99),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R Z2911 u104 104),Z6906,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z684,Z4163,Z684,Z684⟩,⟨(R u27 Z1363 27),Z5440,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2377 u102 102) u109 109),(R Z6263 u104 104),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨(R u121 Z3138 121),Z7024,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z816,Z5003,Z816,Z816⟩,⟨Z1515,Z5631,Z1515,Z1515⟩,⟨Z2580,(R (R Z6570 u99 99) u104 104),Z2580,Z2580⟩,⟨Z3292,Z7303,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3315,Z7349,(R u65 Z26 65)⟩,⟨Z901,Z5032,Z901,Z901⟩,⟨Z1542,Z5692,Z1542,Z1542⟩,⟨Z2647,(R Z6626 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u8 Z372 8),Z3546,(R Z7503 u99 99),(R u8 Z372 8)⟩,⟨Z1035,Z5167,Z1035,Z1035⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5828,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R Z2805 u102 102),Z6800,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z586,Z3776,(R Z7706 u104 104),Z586⟩,⟨(R u8 Z1211 8),Z5361,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u44 Z2230 44),Z6056,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2949 57),Z6935,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z709,Z4575,Z709,Z709⟩,⟨(R u27 Z1395 27),Z5478,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u47 Z2439 47),Z6334,(R u47 Z2439 47),(R u47 Z2439 47)⟩,⟨Z3200,(R Z7200 u119 119),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3359,(R Z7386 u119 119),(R u98 (R u65 Z68 65) 98)⟩,⟨Z927,Z5072,Z927,Z927⟩,⟨(R u27 Z1565 27),Z5734,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2663,Z6716,Z2663,Z2663⟩⟩,⟨⟨Z455,Z3602,(R Z7536 u99 99),Z455⟩,⟨(R u21 Z1098 21),Z5188,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1828,Z5854,Z1828,Z1828⟩,⟨Z2862,Z6836,Z2862,Z2862⟩⟩,⟨⟨Z628,Z3823,(R (R Z7772 u99 99) u104 104),Z628⟩,⟨(R Z1248 u72 72),Z5391,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2248 44),Z6090,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u121 Z2982 121),Z6958,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u47 Z728 47),Z4935,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u91 Z1430 91),Z5507,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2477,Z6390,Z2477,Z2477⟩,⟨Z3233,Z7242,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3420,Z7430,(R u8 Z160 8)⟩,⟨(R u91 Z973 91),Z5095,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1621,Z5765,Z1621,Z1621⟩,⟨Z2688,(R Z6755 u99 99),Z2688,Z2688⟩⟩,⟨⟨Z495,Z3661,Z7637,Z495⟩,⟨Z1114,Z5308,Z1114,Z1114⟩,⟨(R u121 Z2100 121),Z5966,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2878,(R Z6872 u119 119),Z2878,Z2878⟩⟩,⟨⟨Z672,Z3873,(R (R Z7813 u104 104) u119 119),Z672⟩,⟨Z1321,Z5414,Z1321,Z1321⟩,⟨Z2345,Z6222,Z2345,Z2345⟩,⟨(R Z3099 u108 108),(R (R Z7001 u99 99) u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u8 Z792 8),Z4961,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1503,Z5600,Z1503,Z1503⟩,⟨Z2554,(R Z6486 u119 119),Z2554,Z2554⟩,⟨Z3275,Z7279,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3491,(R Z7460 u99 99),(R (R Z294 u69 69) u72 72)⟩,⟨Z1015,Z5138,Z1015,Z1015⟩,⟨Z1647,Z5788,Z1647,Z1647⟩,⟨Z2764,(R Z6777 u119 119),Z2764,Z2764⟩⟩,⟨⟨(R u91 Z541 91),Z3729,Z7674,(R u91 Z541 91)⟩,⟨(R Z1146 u85 85),Z5335,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u98 Z2163 98),Z6006,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2930 121),Z6913,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z688,Z4271,Z688,Z688⟩,⟨(R u27 Z1377 27),Z5452,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u47 Z2383 47),Z6282,(R u47 Z2383 47),(R u47 Z2383 47)⟩,⟨Z3166,(R Z7032 u119 119),Z3166,Z3166⟩⟩,⟨⟨(R Z825 u72 72),Z5009,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1519,Z5635,Z1519,Z1519⟩,⟨Z2585,(R Z6580 u99 99),Z2585,Z2585⟩,⟨Z3299,Z7309,Z3299,Z3299⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42557 ok42557)
