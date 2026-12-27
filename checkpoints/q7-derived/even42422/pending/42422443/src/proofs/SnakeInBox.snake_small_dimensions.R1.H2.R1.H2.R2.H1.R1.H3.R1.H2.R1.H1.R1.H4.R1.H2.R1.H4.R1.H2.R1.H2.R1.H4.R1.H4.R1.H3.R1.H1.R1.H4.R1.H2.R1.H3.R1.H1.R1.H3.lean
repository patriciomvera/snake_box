import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s36701 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889525345) (lf 999887084515098656) (lf 57349)) (node (lf 1368103) (lf 1135014319085289502) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 8855464061865049227292) (lf 4899528773) (lf 4899528773)) (node (lf 1108016365720617126) (lf 13288529990) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 927837191354310794) (lf 3244331) (lf 8707755018878469062716) (lf 927837191354310794)) (node (lf 1466531) (lf 1116991672963498036) (lf 1466531) (lf 1466531)) (node (lf 14027448519) (lf 9298113870836938735660) (lf 14027448519) (lf 14027448519)) (node (lf 69826572574767) (lf 84671925010446) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12416393365) (lf 3244381) (lf 12416393365) (lf 12416393365)) (node (lf 1126004373065261234) (lf 1135023667417153620) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14430036119) (lf 9297996781644673400884) (lf 14430036119) (lf 14430036119)) (node (lf 2023635) (lf 12616957994) (lf 2023635) (lf 2023635))) (node (node (lf 122606218076303) (lf 878288798956634136) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575583) (lf 9297996766251510611992) (lf 12953575583) (lf 12953575583)) (node (lf 105785658228184424395685918) (lf 1144024264971386952) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889492541) (lf 8117288046444081840142) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1138823) (lf 141304224751857) (lf 8707755003485306273824) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 1026927928967725100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 647235) (lf 9371720695450234617886) (lf 647235) (lf 647235)) (node (lf 1621361844068057160) (lf 17181335680) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 7748434236364146507923) (lf 3522871) (lf 8707863110767084290118) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 1035930178205564986) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7584096337) (lf 9371981911925203976236) (lf 7584096337) (lf 7584096337)) (node (lf 8855513644349823500462) (lf 90169885884436) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 8043618172539944263818) (lf 3211625) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738221977629) (lf 136348770959456) (lf 35738221977629) (lf 35738221977629)) (node (lf 136353804779672) (lf 8855473082258443518004) (lf 136353804779672) (lf 136353804779672)) (node (lf 8389566517) (lf 15972810800) (lf 8389566517) (lf 8389566517))) (node (node (lf 53328528793625) (lf 1080971123154092056) (lf 53328528793625) (lf 53328528793625)) (node (lf 96718788228421268288176160) (lf 6641602571436743295004) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 70925010313297) (lf 9298276022413756923988) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224719085) (lf 8117504219226196017166) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1613957) (lf 3514795) (lf 103358119936042) (lf 1613957)) (node (lf 15839109284) (lf 878307492130979886) (lf 15839109284) (lf 15839109284)) (node (lf 1695883) (lf 8855220876281263800364) (lf 1695883) (lf 1695883)) (node (lf 68727060930667) (lf 1112497970349654048) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7822230220957885309074) (lf 3178821) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564823) (lf 1026927930309902400) (lf 1564823) (lf 1564823)) (node (lf 14698569875) (lf 8855301942174068244526) (lf 14698569875) (lf 14698569875)) (node (lf 7584194641) (lf 103364428267546) (lf 7584194641) (lf 7584194641))) (node (node (lf 103914654638235) (lf 3482023) (lf 103914654638235) (lf 103914654638235)) (node (lf 103916399665309) (lf 1144039662764933220) (lf 103916399665309) (lf 103916399665309)) (node (lf 9224371956933029675162) (lf 1080966172667281466) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974935) (lf 140750642741316) (lf 974935) (lf 974935))) (node (node (lf 106113677893785) (lf 878307490923020316) (lf 106113677893785) (lf 106113677893785)) (node (lf 581699) (lf 9297969746852769595420) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 9298240002412830916708) (lf 1876069) (lf 1876069)) (node (lf 2089087) (lf 882786895388868628) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1646727) (lf 3490073) (lf 1153029265336860720) (lf 1646727)) (node (lf 130854635823246) (lf 1144009972192886830) (lf 130854635823246) (lf 130854635823246)) (node (lf 15906513101) (lf 9297996777246626889772) (lf 15906513101) (lf 15906513101)) (node (lf 132507057823917) (lf 130853897093168) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14429642887) (lf 3293515) (lf 14429642887) (lf 14429642887)) (node (lf 1581241) (lf 1035937872303685643) (lf 1581241) (lf 1581241)) (node (lf 14832803989) (lf 8855464071760653877294) (lf 14832803989) (lf 14832803989)) (node (lf 1153054011731837136) (lf 122056528871456) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 52229017165851) (lf 3391869) (lf 52229017165851) (lf 52229017165851)) (node (lf 9298023808194401697964) (lf 1144050657881211000) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1135028616763703452) (lf 9298185939426093072448) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8523833403) (lf 129757271130206) (lf 8523833403) (lf 8523833403))) (node (node (lf 10773348927598900822020) (lf 1144021518205829148) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670170696942895236) (lf 9150485866255372320796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 134705543946405) (lf 12013748250) (lf 134705543946405) (lf 134705543946405)) (node (lf 9445881518900173848766) (lf 891797393312710682) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 155655) (lf 70926621089857) (lf 7305757417884556427296) (lf 155655)) (node (lf 1368199) (lf 878297596391964716) (lf 1368199) (lf 1368199)) (node (lf 114912455614661) (lf 9298194926834138529820) (lf 114912455614661) (lf 114912455614661)) (node (lf 6913040457) (lf 13959618640) (lf 6913040457) (lf 6913040457))) (node (node (lf 5436219407) (lf 3359023) (lf 8191291225207982391364) (lf 5436219407)) (node (lf 33538661720085) (lf 1144013270727770164) (lf 33538661720085) (lf 33538661720085)) (node (lf 14966972615) (lf 9371909854331165917228) (lf 14966972615) (lf 14966972615)) (node (lf 110621361578709332567638062) (lf 9529851918) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1319065) (lf 3162463) (lf 1319065) (lf 1319065)) (node (lf 1548349) (lf 1035945575126450262) (lf 1548349) (lf 1548349)) (node (lf 14430150809) (lf 864790090944610356) (lf 14430150809) (lf 14430150809)) (node (lf 2056371) (lf 14764703786) (lf 2056371) (lf 2056371))) (node (node (lf 7010483411371519295630) (lf 837753102903230488) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325179) (lf 8855401009271242670104) (lf 17114325179) (lf 17114325179)) (node (lf 1144036915530088654) (lf 9371972920119112007752) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 114852675792889672658419804) (lf 936826793187688462) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1204363) (lf 1157564759124410608) (lf 8781587015776552484896) (lf 1204363)) (node (lf 26941055131685) (lf 1080958476085649452) (lf 26941055131685) (lf 26941055131685)) (node (lf 745539) (lf 9371846796239801221150) (lf 745539) (lf 745539)) (node (lf 8255283307) (lf 1071955127135223822) (lf 8255283307) (lf 8255283307))) (node (node (lf 46731190542357) (lf 3522875) (lf 9445795924111591833670) (lf 46731190542357)) (node (lf 466967) (lf 1116994971498381370) (lf 466967) (lf 466967)) (node (lf 114912791199944) (lf 9298276000423524368428) (lf 114912791199944) (lf 114912791199944)) (node (lf 1974385) (lf 107762072190996) (lf 1974385) (lf 1974385))) (node (node (lf 18143888236565) (lf 3178861) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723839311901) (lf 139647305891936) (lf 68723839311901) (lf 68723839311901)) (node (lf 6241869851) (lf 9372026952319524274228) (lf 6241869851) (lf 6241869851)) (node (lf 16712114405) (lf 114361826410556) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214830105) (lf 1135014318682636312) (lf 2214830105) (lf 2214830105)) (node (lf 141300197744829) (lf 7822194192156302082076) (lf 141300197744829) (lf 141300197744829)) (node (lf 12986944728738600452128) (lf 1135032458745249888) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 141304224653501) (lf 693635709696950292) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1105927) (lf 3211535) (lf 936856480001851434) (lf 1105927)) (node (lf 26941189349391) (lf 963877534318641198) (lf 26941189349391) (lf 26941189349391)) (node (lf 1794187) (lf 7084360466799689891884) (lf 1794187) (lf 1794187)) (node (lf 68726792429613) (lf 1112511164489383968) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1237015) (lf 3293509) (lf 1237015) (lf 1237015)) (node (lf 2023575) (lf 1080971125838446656) (lf 2023575) (lf 2023575)) (node (lf 46734814781461) (lf 8855337970971087274030) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129722499121) (lf 120956614574106) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 121508719730843) (lf 3506547) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021021) (lf 1117019164512288870) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332555767837) (lf 9150666026733141884986) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023639) (lf 129755660517446) (lf 2023639) (lf 2023639))) (node (node (lf 105563922088092) (lf 963877533110681628) (lf 105563922088092) (lf 105563922088092)) (node (lf 1859779) (lf 8412553052910864777244) (lf 1859779) (lf 1859779)) (node (lf 7315693605) (lf 9372026979807314968678) (lf 7315693605) (lf 7315693605)) (node (lf 115457138711704186634616894) (lf 7674728321559367811092) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 122891) (lf 3244315) (lf 990906273405468720) (lf 122891)) (node (lf 3288719405) (lf 864790093830291508) (lf 3288719405) (lf 3288719405)) (node (lf 1062970472298815684) (lf 8412580083304722071596) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139104127590605) (lf 1062957276212330564) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10330428900450345598996) (lf 3244369) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2039993) (lf 1117002668079775816) (lf 2039993) (lf 2039993)) (node (lf 121510330671253) (lf 8855473078959908634670) (lf 121510330671253) (lf 121510330671253)) (node (lf 958547) (lf 11006197796) (lf 958547) (lf 958547))) (node (node (lf 88521357615255) (lf 3539325) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808193998979228) (lf 7084252369413516525592) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1826911) (lf 9298239982621621616704) (lf 1826911) (lf 1826911)) (node (lf 16980598971) (lf 140753327095916) (lf 16980598971) (lf 16980598971))) (node (node (lf 12148056227) (lf 878300893987373086) (lf 12148056227) (lf 12148056227)) (node (lf 56630687899719) (lf 8412670146501176623132) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099004218327990436) (lf 12013830180) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 70927023841393) (lf 8191201130125690634266) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 548883) (lf 116061638510494949099438144) (lf 7674728328156437577760) (lf 548883)) (node (lf 15503515783) (lf 864785695783780396) (lf 15503515783) (lf 15503515783)) (node (lf 14027399367) (lf 9298275991627431346204) (lf 14027399367) (lf 14027399367)) (node (lf 8121098341) (lf 14899634270) (lf 8121098341) (lf 8121098341))) (node (node (lf 1812111379) (lf 3211569) (lf 8707854102468317904964) (lf 1812111379)) (node (lf 93091568007182266614972436) (lf 900827140340645946) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14966972559) (lf 1135001672419639340) (lf 14966972559) (lf 14966972559)) (node (lf 132507192090799) (lf 114358739402766) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 85232590831888008332066826) (lf 3375457) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723839311931) (lf 1144031966183538774) (lf 68723839311931) (lf 68723839311931)) (node (lf 16711852233) (lf 9298023803242437673012) (lf 16711852233) (lf 16711852233)) (node (lf 9224480056518695862450) (lf 17180917802) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8191210140627843072142) (lf 954870333587488792) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1581121) (lf 8855473066865280729112) (lf 1581121) (lf 1581121)) (node (lf 1144036915261587614) (lf 9298239987019668127816) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 114852565098911132447113276) (lf 999877188910448654) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597587) (lf 1157564758855909568) (lf 9445732852826087604256) (lf 1597587)) (node (lf 59926403964965) (lf 1135001673426501676) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695949) (lf 8855473070163815612446) (lf 1695949) (lf 1695949)) (node (lf 7449960491) (lf 135799618535444) (lf 7449960491) (lf 7449960491))) (node (node (lf 83418980840616371454885892) (lf 3326269) (lf 8707863116264642429008) (lf 83418980840616371454885892)) (node (lf 1564857) (lf 1144016569262653498) (lf 1564857) (lf 1564857)) (node (lf 131955422757064) (lf 8412526041208705155118) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856946225) (lf 122055723565076) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 51129237069845) (lf 3309933) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570745373) (lf 1080989262411497483) (lf 68723570745373) (lf 68723570745373)) (node (lf 14832853203) (lf 8855301948771138011194) (lf 14832853203) (lf 14832853203)) (node (lf 16980549845) (lf 130854501072956) (lf 16980549845) (lf 16980549845))) (node (node (lf 53330676293661) (lf 774704907143184412) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197695649) (lf 8855211860285916020764) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913040483) (lf 1135039055815114848) (lf 6913040483) (lf 6913040483)) (node (lf 139104664395965) (lf 720657307461222420) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1368199) (lf 3440913) (lf 1062963868517138474) (lf 1368199)) (node (lf 61026049810447) (lf 1026927929101942830) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436448837) (lf 8412526040109193527340) (lf 5436448837) (lf 5436448837)) (node (lf 110016824881924623630434348) (lf 140749501890602) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10268893331) (lf 3227975) (lf 10268893331) (lf 10268893331)) (node (lf 8120639541) (lf 1135014321366990912) (lf 8120639541) (lf 8120639541)) (node (lf 12544308438262509879364) (lf 954858784957300782) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 70926083956785) (lf 90170691190816) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 121508719730837) (lf 3408249) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557073053) (lf 1117024662070427760) (lf 106115557073053) (lf 106115557073053)) (node (lf 105180088500219139439820828) (lf 8855337980866691924032) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 17249018101) (lf 122059750096976) (lf 17249018101) (lf 17249018101))) (node (node (lf 2885984291) (lf 1026927927893983260) (lf 2885984291) (lf 2885984291)) (node (lf 97926090784102505085681668) (lf 8855301932278463594524) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 64328208785445) (lf 9372081032898448162936) (lf 64328208785445) (lf 64328208785445)) (node (lf 141304358887647) (lf 8707854076080038838292) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1269899) (lf 3391773) (lf 999920069864292400) (lf 1269899)) (node (lf 62126769446957) (lf 954870335466537012) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449747535) (lf 9298023798844391161900) (lf 7449747535) (lf 7449747535)) (node (lf 9298240007368016167084) (lf 1112511167039520838) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10268893333) (lf 3490133) (lf 10268893333) (lf 10268893333)) (node (lf 67624059232299) (lf 963886881576763476) (lf 67624059232299) (lf 67624059232299)) (node (lf 12618104422856248672278) (lf 9298239972726016966702) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 111830139851395718072385586) (lf 108862657576996) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521357582479) (lf 3441023) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523358271) (lf 774702705234247704) (lf 8523358271) (lf 8523358271)) (node (lf 69825498701911) (lf 9372081002112122585152) (lf 69825498701911) (lf 69825498701911)) (node (lf 16846250171) (lf 6936642382528994508814) (lf 16846250171) (lf 16846250171))) (node (node (lf 12148121765) (lf 900827138461597726) (lf 12148121765) (lf 12148121765)) (node (lf 127008023060679) (lf 963856088607408156) (lf 127008023060679) (lf 127008023060679)) (node (lf 6913024071) (lf 1466416) (lf 6913024071) (lf 6913024071)) (node (lf 70927023808609) (lf 87964151791648) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1138821) (lf 141304359002305) (lf 8781532972581023940640) (lf 1138821)) (node (lf 32438747504683) (lf 963877534184423468) (lf 32438747504683) (lf 32438747504683)) (node (lf 1646789) (lf 7895981169550786134046) (lf 1646789) (lf 1646789)) (node (lf 13282196226605658701896) (lf 15972810803) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 14161191059) (lf 3506485) (lf 8191291226307494019142) (lf 14161191059)) (node (lf 134702859460757) (lf 102263910301754) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510223439) (lf 9150611975841031946284) (lf 6510223439) (lf 6510223439)) (node (lf 140203907735727) (lf 130851414065166) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 102815008792731) (lf 3514795) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064438813) (lf 126456924258400) (lf 33539064438813) (lf 33539064438813)) (node (lf 136353804878024) (lf 9371846808334429126708) (lf 136353804878024) (lf 136353804878024)) (node (lf 8121131093) (lf 13959299120) (lf 8121131093) (lf 8121131093))) (node (node (lf 35736342749213) (lf 1026904287253135384) (lf 35736342749213) (lf 35736342749213)) (node (lf 70922862469153) (lf 7895918118056491204636) (lf 70922862469153) (lf 70922862469153)) (node (lf 53332690051105) (lf 1026937269984690260) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224768189) (lf 8117414147233648443406) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 7674728330355460833316) (lf 4630683653)) (node (lf 59927477755949) (lf 810743599766863918) (lf 59927477755949) (lf 59927477755949)) (node (lf 1679499) (lf 7379481350381815316524) (lf 1679499) (lf 1679499)) (node (lf 16846266603) (lf 806232304564568090) (lf 16846266603) (lf 16846266603))) (node (node (lf 117110136316053) (lf 3440961) (lf 9445804936808404729936) (lf 117110136316053)) (node (lf 1564851) (lf 963877535526600768) (lf 1564851) (lf 1564851)) (node (lf 14698586323) (lf 8855274920576303972398) (lf 14698586323) (lf 14698586323)) (node (lf 70926084202577) (lf 87971265249306) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 51131384602653) (lf 3244399) (lf 51131384602653) (lf 51131384602653)) (node (lf 106115557187765) (lf 1117018065000661092) (lf 106115557187765) (lf 106115557187765)) (node (lf 16846151899) (lf 9298059835337991585850) (lf 16846151899) (lf 16846151899)) (node (lf 16443416757) (lf 120959433146436) (lf 16443416757) (lf 16443416757))) (node (node (lf 6510092321) (lf 878300893853155356) (lf 6510092321) (lf 6510092321)) (node (lf 1153027620231151776) (lf 9297942725255005323292) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15772475619) (lf 1144052852273938528) (lf 15772475619) (lf 15772475619)) (node (lf 9445872513900345000124) (lf 7674584206371291693076) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13355835527) (lf 3375385) (lf 891820483057057840) (lf 13355835527)) (node (lf 131404458745999) (lf 1116988374428614702) (lf 131404458745999) (lf 131404458745999)) (node (lf 7315497029) (lf 7084387488397454164012) (lf 7315497029) (lf 7315497029)) (node (lf 139104127639781) (lf 135803645329456) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10671546515) (lf 3162443) (lf 10671546515) (lf 10671546515)) (node (lf 12953526453) (lf 963880284506996808) (lf 12953526453) (lf 12953526453)) (node (lf 14295916693) (lf 1035923578652721198) (lf 14295916693) (lf 14295916693)) (node (lf 141303419347153) (lf 107762877497376) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 990895282651873428) (lf 3539321) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139100905971885) (lf 1144046259834699888) (lf 139100905971885) (lf 139100905971885)) (node (lf 139103053766813) (lf 1116998268757999680) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056315) (lf 122060555403356) (lf 2056315) (lf 2056315))) (node (node (lf 1351717) (lf 1116999920441557020) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 900805693824106524) (lf 117111747322053) (lf 117111747322053)) (node (lf 125909316706469) (lf 16577052686) (lf 125909316706469) (lf 125909316706469)) (node (lf 140203773386943) (lf 7674566195271317061658) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 81605370723245044522893318) (lf 3309861) (lf 7305793462074738245692) (lf 81605370723245044522893318)) (node (lf 434227) (lf 1026919680415924276) (lf 434227) (lf 434227)) (node (lf 5302181903) (lf 9371846803936382615596) (lf 5302181903) (lf 5302181903)) (node (lf 9298240007367613317292) (lf 1112519963803762768) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1253527) (lf 3490135) (lf 1253527) (lf 1253527)) (node (lf 105016045559963) (lf 1026937276360065108) (lf 105016045559963) (lf 105016045559963)) (node (lf 14430134471) (lf 7896044232040197341236) (lf 14430134471) (lf 14430134471)) (node (lf 2007251) (lf 129753378816036) (lf 2007251) (lf 2007251))) (node (node (lf 122608365609119) (lf 3277185) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523341871) (lf 8855220865286147522584) (lf 8523341871) (lf 8523341871)) (node (lf 69825364418591) (lf 1026930672914923592) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889607277) (lf 8117261024846317568014) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 15369412773) (lf 1026907585788018718) (lf 15369412773) (lf 15369412773)) (node (lf 8486466154191170060422) (lf 1080949679992864796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 13154803780) (lf 131407143297191) (lf 131407143297191)) (node (lf 70927023611969) (lf 846764694902800416) (lf 70927023611969) (lf 70927023611969)))))) (node (node (node (node (node (lf 90117) (lf 70926889525313) (lf 1062937480237809696) (lf 90117)) (node (lf 6912598055) (lf 1144001176099864606) (lf 6912598055) (lf 6912598055)) (node (lf 5436416071) (lf 9298185919634883772444) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 16577511494) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7600842271574514024582) (lf 3260715) (lf 8707800054874742849596) (lf 7600842271574514024582)) (node (lf 1466515) (lf 1116999922052169780) (lf 1466515) (lf 1466515)) (node (lf 14966989007) (lf 9371900847131911159852) (lf 14966989007) (lf 14966989007)) (node (lf 69826438291503) (lf 87970459942926) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1253525) (lf 3277149) (lf 1253525) (lf 1253525)) (node (lf 9224227824150620029082) (lf 1144030866671910996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076798001593970114710) (lf 9371783757939645825076) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023603) (lf 13153894442) (lf 2023603) (lf 2023603))) (node (node (lf 122608365592731) (lf 878296495538143256) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114341567) (lf 7822284261949826400280) (lf 17114341567) (lf 17114341567)) (node (lf 140202699612319) (lf 8486529204579442917448) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889361469) (lf 8191075022739054264334) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1204359) (lf 141304224751809) (lf 8117504229121800667168) (lf 1204359)) (node (lf 90068884532267570048622602) (lf 1035922481624170540) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 745551) (lf 8855301933377975222302) (lf 745551) (lf 745551)) (node (lf 1925227) (lf 17181892736) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 3359035) (lf 8781650087062056714310) (lf 1220629)) (node (lf 9002839869819446395028) (lf 1035935129162006586) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 101553901350691461298487368) (lf 9150666019036560490540) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9372026984762365821102) (lf 9932455956) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 8043618171440365453450) (lf 3228009) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311925) (lf 136352529055840) (lf 68723839311925) (lf 68723839311925)) (node (lf 136353670561944) (lf 9298194940028278063156) (lf 136353670561944) (lf 136353670561944)) (node (lf 7852564533) (lf 17180917808) (lf 7852564533) (lf 7852564533))) (node (node (lf 4362346527) (lf 1116976279800709144) (lf 4362346527) (lf 4362346527)) (node (lf 96718788228421268019740704) (lf 6862963500321660567580) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 53332555735073) (lf 1080981565830070358) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224719069) (lf 8781587005880947834894) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 114354578391082) (lf 11074183301)) (node (lf 15839232173) (lf 900827139535339566) (lf 15839232173) (lf 15839232173)) (node (lf 1794243) (lf 9150368781461153497132) (lf 1794243) (lf 1794243)) (node (lf 68727060930661) (lf 936847139521822752) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7822230218758660702340) (lf 3195205) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2023615) (lf 1035933476740448320) (lf 2023615) (lf 2023615)) (node (lf 8043744303020015894674) (lf 900815589428756526) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584194609) (lf 107762474844186) (lf 7584194609) (lf 7584194609))) (node (node (lf 121506840682651) (lf 3359091) (lf 121506840682651) (lf 121506840682651)) (node (lf 139100906021045) (lf 1080990361923141643) (lf 139100906021045) (lf 139100906021045)) (node (lf 1810525) (lf 1135009369001033786) (lf 1810525) (lf 1810525)) (node (lf 2040055) (lf 114362497499206) (lf 2040055) (lf 2040055))) (node (node (lf 864779649745649816) (lf 900805696709787676) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1614019) (lf 7084387479601361141788) (lf 1614019) (lf 1614019)) (node (lf 6778806341) (lf 9372026978707803340900) (lf 6778806341) (lf 6778806341)) (node (lf 70927023726687) (lf 891794094777827348) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1253509) (lf 3522841) (lf 936857579513495600) (lf 1253509)) (node (lf 1071961176664227982) (lf 1144021519413788718) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832738501) (lf 9371783753541599313964) (lf 14832738501) (lf 14832738501)) (node (lf 139104396091597) (lf 1112497972765573188) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7895918115861830975622) (lf 3342667) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526425) (lf 1035937878545055816) (lf 12953526425) (lf 12953526425)) (node (lf 16443416773) (lf 9150611976940543574062) (lf 16443416773) (lf 16443416773)) (node (lf 140753663541456) (lf 129753110380576) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 52229017165839) (lf 3416479) (lf 52229017165839) (lf 52229017165839)) (node (lf 9298023808194401697948) (lf 1144052853146370172) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1135028616763637916) (lf 8855473088855513284672) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17114833147) (lf 130856782774366) (lf 17114833147) (lf 17114833147))) (node (node (lf 88255274414894044026257412) (lf 774706006654812190) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172895966150788) (lf 9298059818845317169180) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099008066820260036) (lf 16577151002) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 9408965512754617893054) (lf 936833390257504282) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 286727) (lf 70926620958785) (lf 8191201133424225517600) (lf 286727)) (node (lf 1892519) (lf 878300894926897196) (lf 1892519) (lf 1892519)) (node (lf 13490512069) (lf 9150666010240467468316) (lf 13490512069) (lf 13490512069)) (node (lf 8121098343) (lf 16577593424) (lf 8121098343) (lf 8121098343))) (node (node (lf 5436219425) (lf 3408175) (lf 8707800059272789360708) (lf 5436219425)) (node (lf 93089501971846011145191444) (lf 1144021519816441908) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040714439) (lf 1026915279752134700) (lf 16040714439) (lf 16040714439)) (node (lf 110621361578709332299202606) (lf 103363622961166) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1515673) (lf 3211615) (lf 1515673) (lf 1515673)) (node (lf 35738222026805) (lf 1117010364661170262) (lf 35738222026805) (lf 35738222026805)) (node (lf 16711868617) (lf 8412580087702768582708) (lf 16711868617) (lf 16711868617)) (node (lf 1859795) (lf 14898937898) (lf 1859795) (lf 1859795))) (node (node (lf 8191075032088930599054) (lf 878304192119652376) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819226783) (lf 1035911484024815640) (lf 12819226783) (lf 12819226783)) (node (lf 1004422578034032798) (lf 8855473093253559795784) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 114852675792889672658419772) (lf 891790796242944014) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1335435) (lf 9482770506747171700928) (lf 9445669802431304302624) (lf 1335435)) (node (lf 33538393350187) (lf 1080971124496269356) (lf 33538393350187) (lf 33538393350187)) (node (lf 876611) (lf 1026907583170740254) (lf 876611) (lf 876611)) (node (lf 7315742763) (lf 806234503185203220) (lf 7315742763) (lf 7315742763))) (node (node (lf 46732801155093) (lf 3178813) (lf 8191345275000580702288) (lf 46732801155093)) (node (lf 516119) (lf 1116999922454822970) (lf 516119) (lf 516119)) (node (lf 1080978823360118984) (lf 9372062976718496792620) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7584211053) (lf 108861583835156) (lf 7584211053) (lf 7584211053))) (node (node (lf 33537319477275) (lf 3195245) (lf 33537319477275) (lf 33537319477275)) (node (lf 33538661785629) (lf 139651063988320) (lf 33538661785629) (lf 33538661785629)) (node (lf 8255168603) (lf 7896071256936496496698) (lf 8255168603) (lf 8255168603)) (node (lf 16712114389) (lf 120958896275516) (lf 16712114389) (lf 16712114389))) (node (node (lf 35736342732825) (lf 1144021517937393688) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197744801) (lf 774704904257503260) (lf 141300197744801) (lf 141300197744801)) (node (lf 12987084341976450695200) (lf 1080990361923141728) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224522429) (lf 7674539170375017906196) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4764852231) (lf 3260687) (lf 1071964470836232234) (lf 4764852231)) (node (lf 61026184060971) (lf 95666840535086) (lf 61026184060971) (lf 61026184060971)) (node (lf 1925259) (lf 7379508371979579588652) (lf 1925259) (lf 1925259)) (node (lf 110016824881924623630630988) (lf 12012879914) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 2080579607) (lf 3342661) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361316282518) (lf 1116998270033264704) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 64327672045637) (lf 9150485876150976970798) (lf 64327672045637) (lf 64327672045637)) (node (lf 8657969233) (lf 122056126218266) (lf 8657969233) (lf 8657969233))) (node (node (lf 103914654638229) (lf 3539315) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557138605) (lf 1135033563021803622) (lf 106115557138605) (lf 106115557138605)) (node (lf 68725987057693) (lf 9298239979323086733370) (lf 68725987057693) (lf 68725987057693)) (node (lf 2039929) (lf 130855172161606) (lf 2039929) (lf 2039929))) (node (node (lf 105563922088088) (lf 85771235885084) (lf 105563922088088) (lf 105563922088088)) (node (lf 1613893) (lf 9297996768450533867548) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 9298276037806919712880) (lf 7852564549) (lf 7852564549)) (node (lf 141304358985967) (lf 8117450179329202356244) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 221195) (lf 3277083) (lf 999913472794427440) (lf 221195)) (node (lf 4362477615) (lf 878307492533633076) (lf 4362477615) (lf 4362477615)) (node (lf 1695823) (lf 8486367059599694495788) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 1112518863486812228) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1261038683667218452) (lf 3260753) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 16711622809) (lf 1117002671837872200) (lf 16711622809) (lf 16711622809)) (node (lf 9003002017000365523092) (lf 9150620984139798331438) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958515) (lf 11006246948) (lf 958515) (lf 958515))) (node (node (lf 88521357615247) (lf 3359103) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592315) (lf 702645111196188696) (lf 4362592315) (lf 4362592315)) (node (lf 53332690034775) (lf 9372026958916594040896) (lf 53332690034775) (lf 53332690034775)) (node (lf 17114816747) (lf 140753461313646) (lf 17114816747) (lf 17114816747))) (node (node (lf 15369281699) (lf 837756401438113822) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768226848834) (lf 8486457122796149047324) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9003074083391570215076) (lf 16577232932) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 70927023841377) (lf 7674737332057157451802) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 548899) (lf 116061638501487749844697152) (lf 8117450185926272122912) (lf 548899)) (node (lf 1368229) (lf 878307491996762156) (lf 1368229) (lf 1368229)) (node (lf 1646791) (lf 6641602572536254922782) (lf 1646791) (lf 1646791)) (node (lf 7584129097) (lf 16577708126) (lf 7584129097) (lf 7584129097))) (node (node (lf 5570256915) (lf 3375413) (lf 8781713136357328388164) (lf 5570256915)) (node (lf 103916265447573) (lf 954865384912748602) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040714383) (lf 1144008871808598060) (lf 16040714383) (lf 16040714383)) (node (lf 140203907735783) (lf 120955809267726) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 85232590957989897477251082) (lf 3408225) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 33539064504365) (lf 125353654517856) (lf 33539064504365) (lf 33539064504365)) (node (lf 14295834777) (lf 8486403092794760036404) (lf 14295834777) (lf 14295834777)) (node (lf 2007157) (lf 12616958000) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140077751713934) (lf 963877532842246168) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738221944865) (lf 9298239960631389061144) (lf 35738221944865) (lf 35738221944865)) (node (lf 9371950412022486253726) (lf 9372026963314640552008) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 114852675792886373586534460) (lf 1062927584633159694) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1597603) (lf 1157563659344281792) (lf 990882084149395492) (lf 1597603)) (node (lf 59927477723179) (lf 1135014320024813612) (lf 59927477723179) (lf 59927477723179)) (node (lf 1679555) (lf 9298239963929923944478) (lf 1679555) (lf 1679555)) (node (lf 109412288176133265261609002) (lf 882803943187972116) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 99516071190675) (lf 3350935) (lf 8781650092559614853200) (lf 99516071190675)) (node (lf 1515687) (lf 1144021520219095098) (lf 1515687) (lf 1515687)) (node (lf 1728595) (lf 8486313017503677579310) (lf 1728595) (lf 1728595)) (node (lf 8657969263) (lf 129752305074196) (lf 8657969263) (lf 8657969263))) (node (node (lf 51131384569883) (lf 3342701) (lf 51131384569883) (lf 51131384569883)) (node (lf 95507501207548606221221916) (lf 1080989264223535204) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16846135515) (lf 9298023806540972556346) (lf 16846135515) (lf 16846135515)) (node (lf 16980549813) (lf 140750105870396) (lf 16980549813) (lf 16980549813))) (node (node (lf 4362346521) (lf 878296495806578716) (lf 4362346521) (lf 4362346521)) (node (lf 869299194305118368) (lf 9150359765465805717532) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7181492323) (lf 1144046255204073568) (lf 7181492323) (lf 7181492323)) (node (lf 139104127525053) (lf 7231844334202947633172) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1630343) (lf 3195157) (lf 882808885621522480) (lf 1630343)) (node (lf 91277957943850287122169894) (lf 1035923581135798318) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6241787981) (lf 8855247897879028072492) (lf 6241787981) (lf 6241787981)) (node (lf 110016824868412175078228012) (lf 107764152565808) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10671562903) (lf 3293511) (lf 10671562903) (lf 10671562903)) (node (lf 4362543129) (lf 1144019867797536832) (lf 4362543129) (lf 4362543129)) (node (lf 12544308438262509879316) (lf 8412670156396781273134) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303419363565) (lf 10737762336) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 846764701413228692) (lf 3424633) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 139101174472877) (lf 1135039056821846128) (lf 139101174472877) (lf 139101174472877)) (node (lf 105181121531399715726917660) (lf 9298059838636526469184) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16712114361) (lf 129756331606096) (lf 16712114361) (lf 16712114361))) (node (node (lf 11208532131) (lf 1035913685531148316) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 9150449837458353291292) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076771388835266596) (lf 9529876494) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 141304358887615) (lf 720660605593452570) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1171471) (lf 3178789) (lf 1071977664975962160) (lf 1171471)) (node (lf 7583703085) (lf 963877534721294388) (lf 7583703085) (lf 7583703085)) (node (lf 5436465167) (lf 9371810775139363586092) (lf 5436465167) (lf 5436465167)) (node (lf 8855504637150434525356) (lf 990906279244038224) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268893333) (lf 3359063) (lf 10268893333) (lf 10268893333)) (node (lf 67624059232283) (lf 116557561462868) (lf 67624059232283) (lf 67624059232283)) (node (lf 12618104419007622332438) (lf 9372026949020989390894) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023669) (lf 114360215797796) (lf 2023669) (lf 2023669))) (node (node (lf 122606352326807) (lf 3506559) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228341807) (lf 8412490000317058220056) (lf 4228341807) (lf 4228341807)) (node (lf 53332690001951) (lf 954873078608461896) (lf 53332690001951) (lf 53332690001951)) (node (lf 16846119099) (lf 8117234003248553295886) (lf 16846119099) (lf 16846119099))) (node (node (lf 11611185285) (lf 954870333990141982) (lf 11611185285) (lf 11611185285)) (node (lf 8486466157489772093634) (lf 9371909845535072895004) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449927751) (lf 2023472) (lf 7449927751) (lf 7449927751)) (node (lf 70927023808577) (lf 891800691847544864) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1204357) (lf 141304358969585) (lf 7674737335355692335136) (lf 1204357)) (node (lf 58827026554915) (lf 94567328907308) (lf 58827026554915) (lf 58827026554915)) (node (lf 1712329) (lf 774706003769131038) (lf 1712329) (lf 1712329)) (node (lf 1621361844068073572) (lf 15973376110) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 10403111059) (lf 3522869) (lf 8707800060372300988486) (lf 10403111059)) (node (lf 134702322458773) (lf 107214866743354) (lf 134702322458773) (lf 134702322458773)) (node (lf 7583965263) (lf 9298185928430976794668) (lf 7583965263) (lf 7583965263)) (node (lf 140203773452463) (lf 140747018862606) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 120407194820755) (lf 3539297) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723570860077) (lf 131948912312331) (lf 68723570860077) (lf 68723570860077)) (node (lf 117661972889752) (lf 9298122882434240004148) (lf 117661972889752) (lf 117661972889752)) (node (lf 8121131061) (lf 14764703792) (lf 8121131061) (lf 8121131061))) (node (node (lf 53328528793629) (lf 1026927927625547800) (lf 53328528793629) (lf 53328528793629)) (node (lf 96716463925156082222497824) (lf 711654509474201628) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 70925010329681) (lf 9298185950421209350228) (lf 70925010329681) (lf 70925010329681)) (node (lf 139105067180253) (lf 7674728318260832927758) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4630814725) (lf 3326211) (lf 8117450188125295378468) (lf 4630814725)) (node (lf 59927477723173) (lf 878300895061114926) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695939) (lf 783720899605282860) (lf 1695939) (lf 1695939)) (node (lf 16040943843) (lf 98417028448288) (lf 16040943843) (lf 16040943843))) (node (node (lf 117110136348821) (lf 3506497) (lf 9445732885811436437596) (lf 117110136348821)) (node (lf 1466535) (lf 105562445185088) (lf 1466535) (lf 1466535)) (node (lf 14295916691) (lf 7379562416274619760686) (lf 14295916691) (lf 14295916691)) (node (lf 70926084202545) (lf 90170288537626) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 51131384569877) (lf 3285391) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557187757) (lf 1135032459752079460) (lf 106115557187757) (lf 106115557187757)) (node (lf 14967070875) (lf 9371846811632964010042) (lf 14967070875) (lf 14967070875)) (node (lf 991351) (lf 122058944790596) (lf 991351) (lf 991351))) (node (node (lf 88521357631641) (lf 837755301926486044) (lf 88521357631641) (lf 88521357631641)) (node (lf 1153027620231119008) (lf 6862999529118679597084) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15504007331) (lf 8855473108646722584676) (lf 15504007331) (lf 15504007331)) (node (lf 9445872513899808129212) (lf 8117306064141126238228) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13355901063) (lf 3408153) (lf 936856480001851440) (lf 13355901063)) (node (lf 104465350049934) (lf 1116999921649516590) (lf 104465350049934) (lf 104465350049934)) (node (lf 7315628109) (lf 837764095133827116) (lf 7315628109) (lf 7315628109)) (node (lf 139104127639725) (lf 120958292295728) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14429642899) (lf 3195211) (lf 14429642899) (lf 14429642899)) (node (lf 1515701) (lf 109964249792584) (lf 1515701) (lf 1515701)) (node (lf 121510330785941) (lf 1080959575597514798) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153054011731837136) (lf 108862389141536) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 990895282853224596) (lf 3187075) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 139100905971869) (lf 1135043454868357240) (lf 139100905971869) (lf 139100905971869)) (node (lf 139103053717661) (lf 1135012667535917120) (lf 139103053717661) (lf 139103053717661)) (node (lf 8523849851) (lf 129757136912476) (lf 8523849851) (lf 8523849851))) (node (node (lf 55528894341157) (lf 1134992877333479452) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377247941) (lf 8412616103305648078876) (lf 125908377247941) (lf 125908377247941)) (node (lf 134706081079493) (lf 9932529684) (lf 134706081079493) (lf 134706081079493)) (node (lf 9445881521099734106334) (lf 8191075029336124031002) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 783713206178758790) (lf 3326245) (lf 8117450201319434911804) (lf 783713206178758790)) (node (lf 483379) (lf 1026927929504596020) (lf 483379) (lf 483379)) (node (lf 7449862223) (lf 954857685445673004) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 1112519964743286878) (lf 1957999) (lf 1957999))) (node (node (lf 10805780629) (lf 3539287) (lf 10805780629) (lf 10805780629)) (node (lf 138001394393243) (lf 1080980471888609364) (lf 138001394393243) (lf 138001394393243)) (node (lf 14430134423) (lf 837768493180338228) (lf 14430134423) (lf 14430134423)) (node (lf 2007219) (lf 130852890460196) (lf 2007219) (lf 2007219))) (node (node (lf 87421577519247) (lf 3309953) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341855) (lf 6862999526919656341528) (lf 8523341855) (lf 8523341855)) (node (lf 105785658228184424664186958) (lf 1035937872303882312) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889607261) (lf 720654008523685902) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 15369281669) (lf 1035935127282958366) (lf 15369281669) (lf 15369281669)) (node (lf 8486466157489704943750) (lf 1116978477548699676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720846534) (lf 16577495108) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 70926889590897) (lf 882793492458635296) (lf 70926889590897) (lf 70926889590897)))))) (node (node (node (node (node (lf 155653) (lf 70926889394241) (lf 1071944679626768416) (lf 155653)) (node (lf 1368227) (lf 1144021518340046878) (lf 1368227) (lf 1368227)) (node (lf 5436416069) (lf 9371972895929856196636) (lf 5436416069) (lf 5436416069)) (node (lf 7584145509) (lf 13959299123) (lf 7584145509) (lf 7584145509))) (node (node (lf 3288604687) (lf 3309867) (lf 7674737355146901635140) (lf 3288604687)) (node (lf 1482805) (lf 1135006071473012788) (lf 1482805) (lf 1482805)) (node (lf 16040730831) (lf 963864884700430380) (lf 16040730831) (lf 16040730831)) (node (lf 110621361578709332567834702) (lf 90169483231246) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 12416393365) (lf 3293533) (lf 12416393365) (lf 12416393365)) (node (lf 1126003273486450842) (lf 117660831187030) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14430150857) (lf 7379562419573154644020) (lf 14430150857) (lf 14430150857)) (node (lf 2056419) (lf 13288128554) (lf 2056419) (lf 2056419))) (node (node (lf 122606218043535) (lf 878297595049787416) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325103) (lf 8855337958876459368472) (lf 12819325103) (lf 12819325103)) (node (lf 140202699579599) (lf 8855464086054305038408) (lf 140202699579599) (lf 140202699579599)) (node (lf 68727329366077) (lf 7674584203072756809742) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1335431) (lf 141304224686273) (lf 8191291205416773091360) (lf 1335431)) (node (lf 90068884532266470469812234) (lf 1035935128222482476) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 876623) (lf 9298023791147809767454) (lf 876623) (lf 876623)) (node (lf 7449976939) (lf 98415820488718) (lf 7449976939) (lf 7449976939))) (node (node (lf 29138736029715) (lf 3391803) (lf 9445732873716808532038) (lf 29138736029715)) (node (lf 9002857884217955877012) (lf 1080966174479351866) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132505178579145) (lf 9298239971626505338924) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762097385646) (lf 9932505108) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 8043618172539877081226) (lf 3309929) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738221912093) (lf 138547794247776) (lf 35738221912093) (lf 35738221912093)) (node (lf 1794139) (lf 9150666023434607001652) (lf 1794139) (lf 1794139)) (node (lf 7852433461) (lf 107764756545596) (lf 7852433461) (lf 7852433461))) (node (node (lf 6509830175) (lf 1116999920173121560) (lf 6509830175) (lf 6509830175)) (node (lf 96718788228420168508112928) (lf 7084324429206577840156) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 70925010313249) (lf 1035953265466703968) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224719037) (lf 8781641049076476379150) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 891816085010481194) (lf 13221666949)) (node (lf 129754989961380) (lf 954858787842981934) (lf 129754989961380) (lf 129754989961380)) (node (lf 1925315) (lf 9371729710346070769708) (lf 1925315) (lf 1925315)) (node (lf 62129722662957) (lf 990879885126164512) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 7822230220957683957892) (lf 3227973) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1368215) (lf 1035935129564659776) (lf 1368215) (lf 1368215)) (node (lf 1744981) (lf 8412616113201252728878) (lf 1744981) (lf 1744981)) (node (lf 70926084186193) (lf 108861986488346) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 103914386186389) (lf 3391859) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399599773) (lf 1080990367493259366) (lf 103916399599773) (lf 103916399599773)) (node (lf 68725718605909) (lf 9298185936127558189114) (lf 68725718605909) (lf 68725718605909)) (node (lf 2089207) (lf 120959567364166) (lf 2089207) (lf 2089207))) (node (node (lf 88521290514584) (lf 900827138327379996) (lf 88521290514584) (lf 88521290514584)) (node (lf 1630403) (lf 7379535384781250838556) (lf 1630403) (lf 1630403)) (node (lf 6778806309) (lf 9150666050922397696102) (lf 6778806309) (lf 6778806309)) (node (lf 115457138711704186634747998) (lf 990873288056373268) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1646745) (lf 3162395) (lf 990900775847247920) (lf 1646745)) (node (lf 1071961176664227982) (lf 837768496066019380) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15906480325) (lf 7379562415175108132908) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091565) (lf 936856486645727300) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1253401) (lf 3178833) (lf 1253401) (lf 1253401)) (node (lf 16711688377) (lf 1080973871060746312) (lf 16711688377) (lf 16711688377)) (node (lf 14295802005) (lf 9298185929530488422446) (lf 14295802005) (lf 14295802005)) (node (lf 140753663525072) (lf 130852622024736) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 52228882915343) (lf 3441021) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808194401632412) (lf 1144052856904466556) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9298154428528259072156) (lf 9298194946625347829824) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16980599019) (lf 140752387571806) (lf 16980599019) (lf 16980599019))) (node (node (lf 10773348927599370608644) (lf 878296495940796446) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1630279) (lf 9371846795140289593372) (lf 1630279) (lf 1630279)) (node (lf 1099008066820260004) (lf 12013797408) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 2105473) (lf 990876586591256602) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 548871) (lf 70926084087873) (lf 8707709967489032486944) (lf 548871)) (node (lf 15503515811) (lf 837764098019508268) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 9298239962830412316700) (lf 13490512069) (lf 13490512069)) (node (lf 7584145481) (lf 14765416540) (lf 7584145481) (lf 7584145481))) (node (node (lf 149536802865166) (lf 3440943) (lf 8781587035567761784900) (lf 149536802865166)) (node (lf 93091568025198314593337380) (lf 864793392365174842) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 13893165199) (lf 1080958476085887020) (lf 13893165199) (lf 13893165199)) (node (lf 132507192090855) (lf 107761669537806) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1269787) (lf 3318163) (lf 1269787) (lf 1269787)) (node (lf 35738222026797) (lf 1117010368419266646) (lf 35738222026797) (lf 35738222026797)) (node (lf 14430052505) (lf 8486367063997741006900) (lf 14430052505) (lf 14430052505)) (node (lf 1859763) (lf 15838576682) (lf 1859763) (lf 1859763))) (node (node (lf 8191210140627843104918) (lf 864774700667502616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 1080947480969609240) (lf 17114325167) (lf 17114325167)) (node (lf 1144036915530088606) (lf 9150620998433449492552) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 114852675792889672658288700) (lf 936826793187737614) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597579) (lf 1157564759124410560) (lf 8191345248612301635616) (lf 1597579)) (node (lf 59926672416811) (lf 1116987274916986924) (lf 59926672416811) (lf 59926672416811)) (node (lf 876635) (lf 1035914782559698974) (lf 876635) (lf 876635)) (node (lf 7449960547) (lf 1112479277846396948) (lf 7449960547) (lf 7449960547))) (node (node (lf 46732801187861) (lf 3244349) (lf 8781641085360360095824) (lf 46732801187861)) (node (lf 93696104730989123072213014) (lf 1135009370007896122) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 131955422773452) (lf 9372080991117006307372) (lf 131955422773452) (lf 131955422773452)) (node (lf 70926084202605) (lf 114359142055956) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 51129505521691) (lf 3244397) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570810925) (lf 1035953267949748324) (lf 68723570810925) (lf 68723570810925)) (node (lf 6376087579) (lf 864793389479493690) (lf 6376087579) (lf 6376087579)) (node (lf 16712114357) (lf 122058407919676) (lf 16712114357) (lf 16712114357))) (node (node (lf 4362346525) (lf 711654512359882780) (lf 4362346525) (lf 4362346525)) (node (lf 106115557171361) (lf 8412490002516081475612) (lf 106115557171361) (lf 106115557171361)) (node (lf 12987084341976450596896) (lf 1135033558256894048) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 139104664527069) (lf 8191048004439824875540) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1171591) (lf 3293455) (lf 936857579513495594) (lf 1171591)) (node (lf 61026184060967) (lf 107214061436974) (lf 61026184060967) (lf 61026184060967)) (node (lf 8634058124478226382986) (lf 7822230229749414133804) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 110016824881924623630630956) (lf 135803645329450) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5838675991) (lf 3162439) (lf 5838675991) (lf 5838675991)) (node (lf 4362543157) (lf 1116999922857476160) (lf 4362543157) (lf 4362543157)) (node (lf 51132995510293) (lf 9298059828740921819182) (lf 51132995510293) (lf 51132995510293)) (node (lf 8657969201) (lf 129752707727386) (lf 8657969201) (lf 8657969201))) (node (node (lf 121506840682645) (lf 3252619) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115557138589) (lf 1144040762276560998) (lf 106115557138589) (lf 106115557138589)) (node (lf 68725718556701) (lf 9372026955618059157562) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034745) (lf 140750776959046) (lf 8658034745) (lf 8658034745))) (node (node (lf 105563922071704) (lf 107212853477404) (lf 105563922071704) (lf 105563922071704)) (node (lf 55531042054213) (lf 7822284264148849655836) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778560549) (lf 9372063014101892137072) (lf 6778560549) (lf 6778560549)) (node (lf 141304358985951) (lf 8117504222524730900500) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 352267) (lf 3293467) (lf 1062963868517138480) (lf 352267)) (node (lf 7583703087) (lf 900827139937992756) (lf 7583703087) (lf 7583703087)) (node (lf 5436465223) (lf 8855301941074556616748) (lf 5436465223) (lf 5436465223)) (node (lf 130307497500845) (lf 1112519962998456388) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1261038684137005078) (lf 3293521) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1531963) (lf 1135017070347386952) (lf 1531963) (lf 1531963)) (node (lf 1761367) (lf 9298194936729743179822) (lf 1761367) (lf 1761367)) (node (lf 1007699) (lf 103365099356196) (lf 1007699) (lf 1007699))) (node (node (lf 105014166282395) (lf 3383707) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592303) (lf 6641602569237720039448) (lf 4362592303) (lf 4362592303)) (node (lf 69825498701915) (lf 9298276011418640646208) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114816731) (lf 5682263785514463297550) (lf 17114816731) (lf 17114816731))) (node (node (lf 125905692565667) (lf 864777999202385950) (lf 125905692565667) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 9150539909450900865052) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099008066820014244) (lf 1466410) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 70927023841345) (lf 8117504225823265783834) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304359002361) (lf 8191237162221244547104) (lf 77978150488493595035746308)) (node (lf 1515685) (lf 900827139401121836) (lf 1515685) (lf 1515685)) (node (lf 14027399365) (lf 7379472335485979164702) (lf 14027399365) (lf 14027399365)) (node (lf 8121000009) (lf 15839158380) (lf 8121000009) (lf 8121000009))) (node (node (lf 10134659219) (lf 3391797) (lf 9445795923012080205892) (lf 10134659219)) (node (lf 101716973625493) (lf 954870335869190202) (lf 101716973625493) (lf 101716973625493)) (node (lf 8781650092566125265038) (lf 8486529189186280128556) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192058031) (lf 122055320911886) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 85232590957988797898440714) (lf 3440993) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 33539064504349) (lf 125357412614240) (lf 33539064504349) (lf 33539064504349)) (node (lf 16711852185) (lf 8855337974269622157364) (lf 16711852185) (lf 16711852185)) (node (lf 8389599349) (lf 13153894448) (lf 8389599349) (lf 8389599349))) (node (node (lf 1318945) (lf 83572212629528) (lf 1318945) (lf 1318945)) (node (lf 70922862567473) (lf 9372026936926361485336) (lf 70922862567473) (lf 70922862567473)) (node (lf 53332690051153) (lf 9372062992111659581512) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224768237) (lf 1071934784022118414) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 7158066364012550996100) (lf 3227907) (lf 7231970443788607258660) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 1144008872681259052) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794253) (lf 6862972516317008347180) (lf 1794253) (lf 1794253)) (node (lf 16040960235) (lf 1062947928283119636) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339658901) (lf 3375425) (lf 9445732879214366670928) (lf 99516339658901)) (node (lf 1515671) (lf 900827140743299136) (lf 1515671) (lf 1515671)) (node (lf 5839167571) (lf 9297969756748374245422) (lf 5839167571) (lf 5839167571)) (node (lf 7584211025) (lf 130851816718356) (lf 7584211025) (lf 7584211025))) (node (node (lf 33537319477269) (lf 3162479) (lf 33537319477269) (lf 33537319477269)) (node (lf 95509714830349899919622172) (lf 1080989267981631588) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 14832853147) (lf 9371810782835944980538) (lf 14832853147) (lf 14832853147)) (node (lf 16443547861) (lf 108864805060676) (lf 16443547861) (lf 16443547861))) (node (node (lf 6509830169) (lf 878297595318222876) (lf 6509830169) (lf 6509830169)) (node (lf 1153027620231151800) (lf 9297933718055750565916) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15504023779) (lf 1135043453861691488) (lf 15504023779) (lf 15504023779)) (node (lf 9445872513900345131228) (lf 8117288049742616723476) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10134610055) (lf 3227925) (lf 936852081955274800) (lf 10134610055)) (node (lf 91277957943850287122137102) (lf 1035935128356700206) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7315529805) (lf 9297969755648862617644) (lf 7315529805) (lf 7315529805)) (node (lf 110016824881924623227781164) (lf 135802839924784) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10268893319) (lf 3342663) (lf 10268893319) (lf 10268893319)) (node (lf 8120705081) (lf 1144021520621748288) (lf 8120705081) (lf 8120705081)) (node (lf 14832804051) (lf 9298113871936450363438) (lf 14832804051) (lf 14832804051)) (node (lf 132507192107217) (lf 10737811488) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 990879889489084564) (lf 3449251) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 139101174472861) (lf 1135039060579942512) (lf 139101174472861) (lf 139101174472861)) (node (lf 105181121517887267174711324) (lf 9371846814931498893376) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 17249018041) (lf 130855843250256) (lf 17249018041) (lf 17249018041))) (node (node (lf 15235063971) (lf 1080971123422527516) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115941660810297348) (lf 9298023790048298139676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307497681093) (lf 12013649934) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304358756543) (lf 6936696432321592819738) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 3154370575) (lf 3195173) (lf 1153042459476590640) (lf 3154370575)) (node (lf 7583834161) (lf 98965375418420) (lf 7583834161) (lf 7583834161)) (node (lf 6375989319) (lf 8412616112101741101100) (lf 6375989319) (lf 6375989319)) (node (lf 9298240007368015970476) (lf 1062963873282097232) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10805780631) (lf 3408215) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665770) (lf 116561319559252) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12618104422856248573974) (lf 7084387492795500675124) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056437) (lf 120957285662756) (lf 2056437) (lf 2056437))) (node (node (lf 105014166282383) (lf 3539327) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341791) (lf 8855211858086892765208) (lf 4228341791) (lf 4228341791)) (node (lf 69825498701855) (lf 9371900862525073948744) (lf 69825498701855) (lf 69825498701855)) (node (lf 9372081034554964132026) (lf 693632411162066958) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 15369347237) (lf 86870747512862) (lf 15369347237) (lf 15369347237)) (node (lf 7896134315035445444742) (lf 1026906483659112476) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6912794663) (lf 12617932860) (lf 6912794663) (lf 6912794663)) (node (lf 70927023743073) (lf 936836688792338464) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1335429) (lf 141304358969537) (lf 8117459193125526880288) (lf 1335429)) (node (lf 58827831861283) (lf 107213927219244) (lf 58827831861283) (lf 58827831861283)) (node (lf 647245) (lf 8412490003615593103390) (lf 647245) (lf 647245)) (node (lf 1621357445350457416) (lf 15972884590) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 14161207443) (lf 3359031) (lf 8781587036667273412678) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 1026922978950807610) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62128917192777) (lf 9371972904725949218860) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017742) (lf 84672327663636) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6862900449933387776138) (lf 3539301) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570860061) (lf 131950724382816) (lf 68723570860061) (lf 68723570860061)) (node (lf 136353804877976) (lf 1080962874132398132) (lf 136353804877976) (lf 136353804877976)) (node (lf 8389566565) (lf 14898937904) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214846489) (lf 1035911486507892760) (lf 2214846489) (lf 2214846489)) (node (lf 96718788228421268288241712) (lf 8412426952121298173980) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 53332689952801) (lf 8855473099850629562452) (lf 53332689952801) (lf 53332689952801)) (node (lf 139105067180221) (lf 8781532962685419290638) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1220741) (lf 3416479) (lf 8707745998485074772004) (lf 1220741)) (node (lf 130304812884133) (lf 837765197531136046) (lf 130304812884133) (lf 130304812884133)) (node (lf 1794255) (lf 8412499018511429255212) (lf 1794255) (lf 1794255)) (node (lf 16846282987) (lf 98417028497440) (lf 16846282987) (lf 16846282987))) (node (node (lf 6641530511650192507012) (lf 3522881) (lf 8781713150650979549278) (lf 6641530511650192507012)) (node (lf 1466519) (lf 107215269396544) (lf 1466519) (lf 1466519)) (node (lf 14698602707) (lf 8412580084404233699374) (lf 14698602707) (lf 14698602707)) (node (lf 62129856716849) (lf 10335109146) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10478164998020239958036) (lf 3309935) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 106115557187741) (lf 1135032463510175844) (lf 106115557187741) (lf 106115557187741)) (node (lf 14698569883) (lf 9298122885732774887482) (lf 14698569883) (lf 14698569883)) (node (lf 1040503) (lf 129755526299716) (lf 1040503) (lf 1040503))) (node (node (lf 106113677910173) (lf 878304192388087836) (lf 106113677910173) (lf 106113677910173)) (node (lf 1153027620096901280) (lf 7084360458003596869660) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 15772442787) (lf 9150621013826612281444) (lf 15772442787) (lf 15772442787)) (node (lf 9335178535360133824700) (lf 81367082024980) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13356032135) (lf 3424537) (lf 1062957271447273520) (lf 13356032135)) (node (lf 130854635823270) (lf 1135002772938129454) (lf 130854635823270) (lf 130854635823270)) (node (lf 14027432133) (lf 8412553061706957799468) (lf 14027432133) (lf 14027432133)) (node (lf 139104396091621) (lf 135804450734128) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671546503) (lf 3244363) (lf 10671546503) (lf 10671546503)) (node (lf 12416622745) (lf 1026930675532202056) (lf 12416622745) (lf 12416622745)) (node (lf 14832804037) (lf 1135002771931267118) (lf 14832804037) (lf 14832804037)) (node (lf 140753663541484) (lf 114359947362336) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1302559) (lf 3219847) (lf 1302559) (lf 1302559)) (node (lf 139100905906333) (lf 1135043458626453624) (lf 139100905906333) (lf 139100905906333)) (node (lf 1135028616763703500) (lf 1144019866924875840) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 8389615723) (lf 130856648556636) (lf 8389615723) (lf 8389615723))) (node (node (lf 10773132750418740527108) (lf 1135014318951071772) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7822338331541218279556) (lf 8486403079600620503068) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 134706081079461) (lf 12013699092) (lf 134706081079461) (lf 134706081079461)) (node (lf 9445881521099734106302) (lf 846761396367867930) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 927828394254614662) (lf 3162411) (lf 8781532987974186729532) (lf 927828394254614662)) (node (lf 1482931) (lf 1035926879670681652) (lf 1482931) (lf 1482931)) (node (lf 6375989263) (lf 8412670155297269645356) (lf 6375989263) (lf 6375989263)) (node (lf 69826572574823) (lf 1153057309192093790) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 101715631349909) (lf 3178845) (lf 101715631349909) (lf 101715631349909)) (node (lf 138001528610971) (lf 1117009268907638868) (lf 138001528610971) (lf 138001528610971)) (node (lf 14967038151) (lf 8486340042399976734772) (lf 14967038151) (lf 14967038151)) (node (lf 2056439) (lf 140748495257636) (lf 2056439) (lf 2056439))) (node (node (lf 122606218076311) (lf 878287699444989976) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953575611) (lf 7084360455804573614104) (lf 12953575611) (lf 12953575611)) (node (lf 105784551419033653416149022) (lf 1080973869248675912) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889558109) (lf 6936696425724523053070) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 125906229436549) (lf 1116979578335592478) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 1134992876326617116) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846502) (lf 13288128563) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 70926889590881) (lf 936836688792387616) (lf 70926889590881) (lf 70926889590881)))))) (node (node (node (node (node (lf 286725) (lf 70926621089889) (lf 7231970441589584003104) (lf 286725)) (node (lf 1433767) (lf 783720902490964012) (lf 1433767) (lf 1433767)) (node (lf 1477224663142154308) (lf 8855473069064303984668) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 8121016421) (lf 13960110160) (lf 8121016421) (lf 8121016421))) (node (node (lf 5436088335) (lf 3326251) (lf 8117504248913009967172) (lf 5436088335)) (node (lf 33538930286613) (lf 1135014320561684532) (lf 33538930286613) (lf 33538930286613)) (node (lf 14027448463) (lf 8855401020266358947884) (lf 14027448463) (lf 14027448463)) (node (lf 110620845065368920025317422) (lf 9529802766) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12416458905) (lf 3342685) (lf 12416458905) (lf 12416458905)) (node (lf 1126004372998078618) (lf 1026938372113596502) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711868629) (lf 7822284277342989189172) (lf 16711868629) (lf 16711868629)) (node (lf 2056403) (lf 13959299114) (lf 2056403) (lf 2056403))) (node (node (lf 122608365592719) (lf 878300893584719896) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325087) (lf 9371846792941266337816) (lf 12819325087) (lf 12819325087)) (node (lf 140202699579551) (lf 9150611991234194735176) (lf 140202699579551) (lf 140202699579551)) (node (lf 68726792364093) (lf 78068547141646) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1597575) (lf 141303956250817) (lf 8707800039481580060704) (lf 1597575)) (node (lf 1417261) (lf 1080958477897957420) (lf 1417261) (lf 1417261)) (node (lf 647179) (lf 8855337962174994251806) (lf 647179) (lf 647179)) (node (lf 7315742819) (lf 98415820537870) (lf 7315742819) (lf 7315742819))) (node (node (lf 29139004497941) (lf 3440955) (lf 8781713137456840015942) (lf 29139004497941)) (node (lf 516153) (lf 1080971125435793466) (lf 516153) (lf 516153)) (node (lf 1080978823360118984) (lf 9372026947921477763116) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9372022478413690945710) (lf 103364025614356) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1286173) (lf 3441003) (lf 1286173) (lf 1286173)) (node (lf 68723839311917) (lf 138551552344160) (lf 68723839311917) (lf 68723839311917)) (node (lf 6376104027) (lf 9298239976024551850036) (lf 6376104027) (lf 6376104027)) (node (lf 16980582645) (lf 108864268189756) (lf 16980582645) (lf 16980582645))) (node (node (lf 53330676293663) (lf 1134990678310223896) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691421857) (lf 7379472334386467536924) (lf 106115691421857) (lf 106115691421857)) (node (lf 70925010214945) (lf 1080989262411497568) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224653533) (lf 9445723835731228196878) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13221798021) (lf 3162383) (lf 891820483057057834) (lf 13221798021)) (node (lf 1433647) (lf 954870335063883822) (lf 1433647) (lf 1433647)) (node (lf 1925339) (lf 6862999537914772619308) (lf 1925339) (lf 1925339)) (node (lf 68727060930605) (lf 1112510064977739808) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7822230220957885309060) (lf 3260741) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2023591) (lf 1080969473014235200) (lf 2023591) (lf 2023591)) (node (lf 51132995625029) (lf 8486403089496225153070) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926084186161) (lf 114359544709146) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 121506572230805) (lf 3424627) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100906021037) (lf 1117019160754192486) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725987057749) (lf 9298194943326812946490) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023655) (lf 122059079008326) (lf 2023655) (lf 2023655))) (node (node (lf 864779649745649816) (lf 954870333855924252) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1728707) (lf 7822257242551085383708) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 9298240003512342544486) (lf 7315693637) (lf 7315693637)) (node (lf 115457138711704186634747966) (lf 7231970434992514236436) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 109961364422788) (lf 3195163) (lf 999907975236206640) (lf 109961364422788)) (node (lf 35737416622125) (lf 878304193998700596) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906611405) (lf 864785692898099244) (lf 15906611405) (lf 15906611405)) (node (lf 132507057627309) (lf 1112503470323793988) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1261025489527685140) (lf 3211601) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1515673) (lf 1080973874818842696) (lf 1515673) (lf 1515673)) (node (lf 16443416725) (lf 9371972905825460846638) (lf 16443416725) (lf 16443416725)) (node (lf 1007733) (lf 140748226822176) (lf 1007733) (lf 1007733))) (node (node (lf 52231030431759) (lf 3506557) (lf 52231030431759) (lf 52231030431759)) (node (lf 9298010295745849426076) (lf 6346382606463792283672) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1135028616360984732) (lf 9150666030031676768320) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 16980599003) (lf 130857722298476) (lf 16980599003) (lf 16980599003))) (node (node (lf 11611185315) (lf 810734803673841694) (lf 11611185315) (lf 11611185315)) (node (lf 56630151028807) (lf 954848889352650780) (lf 56630151028807) (lf 56630151028807)) (node (lf 1062975421309026468) (lf 16577200160) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 70927023841401) (lf 1071941381091885082) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 286739) (lf 116061638510497148122693696) (lf 7305793446681575456800) (lf 286739)) (node (lf 15503581351) (lf 878304193461829676) (lf 15503581351) (lf 15503581351)) (node (lf 14027399367) (lf 9372026939125384740892) (lf 14027399367) (lf 14027399367)) (node (lf 8121016393) (lf 16577691740) (lf 8121016393) (lf 8121016393))) (node (node (lf 1204243) (lf 3178801) (lf 9445669822222513602628) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 878307492936286266) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040845519) (lf 1116987273641721900) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735787) (lf 108861181181966) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 32437673631771) (lf 3342687) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738222026781) (lf 1135024766928781398) (lf 35738222026781) (lf 35738222026781)) (node (lf 16711868569) (lf 8855301945472603127860) (lf 16711868569) (lf 16711868569)) (node (lf 1728691) (lf 15972810794) (lf 1728691) (lf 1728691))) (node (node (lf 8191210140627843104910) (lf 878307490654584856) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 8855464059666025971736) (lf 17114325151) (lf 17114325151)) (node (lf 1144036915530023070) (lf 9150666034429723279432) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 114852675792889672121417788) (lf 990869989521489934) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1335443) (lf 1157564759124345024) (lf 9445723845626832846880) (lf 1335443)) (node (lf 33538124898341) (lf 1116999921515298860) (lf 33538124898341) (lf 33538124898341)) (node (lf 99740291233317385855844362) (lf 1080950779504492574) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 8255299691) (lf 98416223191060) (lf 8255299691) (lf 8255299691))) (node (node (lf 83418980732527781374738436) (lf 3277117) (lf 9445723872015111913552) (lf 83418980732527781374738436)) (node (lf 1515699) (lf 1135014320964337722) (lf 1515699) (lf 1515699)) (node (lf 131955422773448) (lf 7379508373079091216430) (lf 131955422773448) (lf 131955422773448)) (node (lf 62129856946257) (lf 120956211920916) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 33537051025429) (lf 3260781) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570810909) (lf 1035953271707844708) (lf 68723570810909) (lf 68723570810909)) (node (lf 14967087323) (lf 8486367067296275890234) (lf 14967087323) (lf 14967087323)) (node (lf 16980549861) (lf 129754989428796) (lf 16980549861) (lf 16980549861))) (node (node (lf 6509830173) (lf 878288799225069596) (lf 6509830173) (lf 6509830173)) (node (lf 141300197728417) (lf 8486276978811053899804) (lf 141300197728417) (lf 141300197728417)) (node (lf 12987084341976316379168) (lf 1117024657037197408) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 139104664527037) (lf 8781343814799604269076) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1237127) (lf 3326223) (lf 1062958370958917674) (lf 1237127)) (node (lf 61026184060943) (lf 1026916381881040942) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679437) (lf 810742497369554988) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 130853897093162) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5838725143) (lf 3211591) (lf 5838725143) (lf 5838725143)) (node (lf 3825639449) (lf 1135012668542779456) (lf 3825639449) (lf 3825639449)) (node (lf 64327135043605) (lf 9371846805035894243374) (lf 64327135043605) (lf 64327135043605)) (node (lf 7583965233) (lf 130852219371546) (lf 7583965233) (lf 7583965233))) (node (node (lf 121508719763613) (lf 3375481) (lf 121508719763613) (lf 121508719763613)) (node (lf 139101174472885) (lf 1117024658312331376) (lf 139101174472885) (lf 139101174472885)) (node (lf 105181121531399715726983244) (lf 8412616123096857378880) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 13872528070710259515448) (lf 120960238452816) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1335331) (lf 1026906486276390940) (lf 1335331) (lf 1335331)) (node (lf 97926681115943860034904130) (lf 864776896805077020) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 59930162274341) (lf 9372081028500401651824) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304358985919) (lf 8191345242015231868948) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1171595) (lf 3326235) (lf 1071971067906097200) (lf 1171595)) (node (lf 4362477613) (lf 954862086377865268) (lf 4362477613) (lf 4362477613)) (node (lf 6376005711) (lf 9150449846254446313516) (lf 6376005711) (lf 6376005711)) (node (lf 9298240007368016167116) (lf 936857586157355078) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1261038684137005076) (lf 3391829) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 33539064422427) (lf 1144024269602144328) (lf 33539064422427) (lf 33539064422427)) (node (lf 52232641470535) (lf 9371981913024715604014) (lf 52232641470535) (lf 52232641470535)) (node (lf 679987) (lf 107763145932836) (lf 679987) (lf 679987))) (node (node (lf 122606352326811) (lf 3408255) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592287) (lf 7084324427007554584600) (lf 4362592287) (lf 4362592287)) (node (lf 53332690001999) (lf 9372062987713613070400) (lf 53332690001999) (lf 53332690001999)) (node (lf 17114816699) (lf 5903624714399380570126) (lf 17114816699) (lf 17114816699))) (node (node (lf 125906229436579) (lf 878307491057238046) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217785703672605851654) (lf 9298113862040845713436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 2023466) (lf 1892455) (lf 1892455)) (node (lf 70927023808625) (lf 7231862355198526914592) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 1106053) (lf 141304359002353) (lf 8707745996286051516448) (lf 1106053)) (node (lf 12349391012) (lf 954870334929666092) (lf 12349391012) (lf 12349391012)) (node (lf 14027399365) (lf 7822194193255813709854) (lf 14027399365) (lf 14027399365)) (node (lf 8121098313) (lf 16577822828) (lf 8121098313) (lf 8121098313))) (node (node (lf 10403094675) (lf 3424565) (lf 8117504250012521594950) (lf 10403094675)) (node (lf 103915996881045) (lf 963877535123947578) (lf 103915996881045) (lf 103915996881045)) (node (lf 1712209) (lf 8855464070661142249516) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 129751902421006) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 85232590957989897410068490) (lf 3490145) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 68723570860085) (lf 126453166162016) (lf 68723570860085) (lf 68723570860085)) (node (lf 16711753881) (lf 9150485879449511854132) (lf 16711753881) (lf 16711753881)) (node (lf 8121131109) (lf 13288128560) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214846493) (lf 107212585041944) (lf 2214846493) (lf 2214846493)) (node (lf 70922862567457) (lf 6346391615862070296604) (lf 70922862567457) (lf 70922862567457)) (node (lf 70925010329693) (lf 9372081006510169096264) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224768221) (lf 7231970431693979353102) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 2483200005) (lf 3293443) (lf 8191201135623248773156) (lf 2483200005)) (node (lf 59926672416805) (lf 1144021519279570988) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925325) (lf 7084333445201925619756) (lf 1925325) (lf 1925325)) (node (lf 15906726115) (lf 1112518860265586708) (lf 15906726115) (lf 15906726115))) (node (node (lf 117108525703317) (lf 3408193) (lf 8781713142954398154832) (lf 117108525703317)) (node (lf 2023609) (lf 954870336271843392) (lf 2023609) (lf 2023609)) (node (lf 14430150867) (lf 7084387489496965791790) (lf 14430150867) (lf 14430150867)) (node (lf 7584210993) (lf 140747421515796) (lf 7584210993) (lf 7584210993))) (node (node (lf 51129505521685) (lf 3211631) (lf 51129505521685) (lf 51129505521685)) (node (lf 95509714830349899516968988) (lf 1117018061242564708) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 14967070931) (lf 8412616119798322495546) (lf 14967070931) (lf 14967070931)) (node (lf 16443547829) (lf 114362363281476) (lf 16443547829) (lf 16443547829))) (node (node (lf 53330676293657) (lf 810733704162213916) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933595545760) (lf 7822203199355556839452) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369789603) (lf 1144050653250650208) (lf 15369789603) (lf 15369789603)) (node (lf 9445872513900345131196) (lf 8707583860102396117012) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11208351879) (lf 3277077) (lf 1062952873400696880) (lf 11208351879)) (node (lf 131403384938639) (lf 1080971124630487086) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241755205) (lf 9371756731943835041836) (lf 6241755205) (lf 6241755205)) (node (lf 139104396091627) (lf 108863664209968) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14429659287) (lf 3457353) (lf 14429659287) (lf 14429659287)) (node (lf 8120639513) (lf 954873085252239432) (lf 8120639513) (lf 8120639513)) (node (lf 14295916741) (lf 1026916379263762478) (lf 14295916741) (lf 14295916741)) (node (lf 141303419363537) (lf 103364830920736) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 990895282853224602) (lf 3506553) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 103915996946589) (lf 1144046256076603504) (lf 103915996946589) (lf 103915996946589)) (node (lf 105181121531399715324264476) (lf 1080969471202164800) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 1153058410315284664) (lf 140751448047696) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1017911383462019235) (lf 1116978478823964700) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 97926681115943859833552900) (lf 7822320292945868685340) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130307497681061) (lf 9530433550) (lf 130307497681061) (lf 130307497681061)) (node (lf 140204578824415) (lf 7305631313796454940698) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 5301985295) (lf 3227941) (lf 1071986461069115440) (lf 5301985295)) (node (lf 11216124835161333678124) (lf 107214464090164) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7449731143) (lf 8855337969871575646252) (lf 7449731143) (lf 7449731143)) (node (lf 9298226494919463764140) (lf 1112518864292118608) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10805780631) (lf 3424599) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665754) (lf 1026937272601968724) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967038163) (lf 7379535397975390371892) (lf 14967038163) (lf 14967038163)) (node (lf 2007267) (lf 122056797306916) (lf 2007267) (lf 2007267))) (node (node (lf 122606352326799) (lf 3211649) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341883) (lf 7379481339386699038744) (lf 8523341883) (lf 8523341883)) (node (lf 69825364451415) (lf 9371909869724328706120) (lf 69825364451415) (lf 69825364451415)) (node (lf 2072701) (lf 6936669404126758780942) (lf 2072701) (lf 2072701))) (node (node (lf 12148056197) (lf 107212987695134) (lf 12148056197) (lf 12148056197)) (node (lf 8486430125394151096454) (lf 1035913683048071196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526599) (lf 16577429564) (lf 131407143526599) (lf 131407143526599)) (node (lf 70927023743041) (lf 999887084515049504) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 1597573) (lf 141304358904001) (lf 8191246169420499304480) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 1026915282369413164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 876621) (lf 8486276979910565527582) (lf 876621) (lf 876621)) (node (lf 1621361844068073544) (lf 16577839214) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 14161240211) (lf 3424567) (lf 9445669823322025230406) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 1026927929907249210) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223433) (lf 8855473077860397006892) (lf 6510223433) (lf 6510223433)) (node (lf 9372026984762366017710) (lf 87970862596116) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8043492070650799079562) (lf 3178857) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738221977645) (lf 131954482479200) (lf 35738221977645) (lf 35738221977645)) (node (lf 1117010369560772760) (lf 1135006070466150452) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8389566549) (lf 15838576688) (lf 8389566549) (lf 8389566549))) (node (node (lf 35736342749209) (lf 1035935126880305176) (lf 35736342749209) (lf 35736342749209)) (node (lf 96718788228421268288241696) (lf 9371657643955939688476) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 70925010329633) (lf 9298194957620464107604) (lf 70925010329633) (lf 70925010329633)) (node (lf 139105067049149) (lf 7674737325460087685134) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1351813) (lf 3449251) (lf 8117504231320823922724) (lf 1351813)) (node (lf 12617883812) (lf 864786795295408174) (lf 12617883812) (lf 12617883812)) (node (lf 1925327) (lf 8486285994806401679404) (lf 1925327) (lf 1925327)) (node (lf 1941613) (lf 1112496870838009888) (lf 1941613) (lf 1941613))) (node (node (lf 7822122132367603810436) (lf 3547567) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564839) (lf 1026926277485690944) (lf 1564839) (lf 1564839)) (node (lf 14430134419) (lf 8486367060699206123566) (lf 14430134419) (lf 14430134419)) (node (lf 8657969261) (lf 10335158298) (lf 8657969261) (lf 8657969261))) (node (node (lf 88521223397525) (lf 3342703) (lf 88521223397525) (lf 88521223397525)) (node (lf 139101174472891) (lf 1144039659006836836) (lf 139101174472891) (lf 139101174472891)) (node (lf 16846119067) (lf 1026922976333529146) (lf 16846119067) (lf 16846119067)) (node (lf 974951) (lf 130855037943876) (lf 974951) (lf 974951))) (node (node (lf 106113677910169) (lf 864776899690758172) (lf 106113677910169) (lf 106113677910169)) (node (lf 565315) (lf 810733701276532764) (lf 565315) (lf 565315)) (node (lf 8634112179769926238370) (lf 9150666049822886068324) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445872510601273245884) (lf 990873288056324116) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1253511) (lf 3473689) (lf 1071964470836232240) (lf 1253511)) (node (lf 130853629116558) (lf 1135014320159031342) (lf 130853629116558) (lf 130853629116558)) (node (lf 14832771277) (lf 8855274919476792344620) (lf 14832771277) (lf 14832771277)) (node (lf 132507057823949) (lf 122057803939888) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14429708439) (lf 3260747) (lf 14429708439) (lf 14429708439)) (node (lf 16711622837) (lf 1026930679290298440) (lf 16711622837) (lf 16711622837)) (node (lf 16443482325) (lf 8486529190285791756334) (lf 16443482325) (lf 16443482325)) (node (lf 132507124990160) (lf 120957017227296) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 18144022454287) (lf 3375485) (lf 18144022454287) (lf 18144022454287)) (node (lf 7084401006900703232156) (lf 1144050654123114616) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 995415378645057692) (lf 8855464081656258527296) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 8389615675) (lf 140752253354076) (lf 8389615675) (lf 8389615675))) (node (node (lf 10773348923200854310916) (lf 1144000076588236828) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412634141899923931268) (lf 8855337961075482624028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497435301) (lf 16577101844) (lf 130307497435301) (lf 130307497435301)) (node (lf 9445881521099733975230) (lf 1071941381091835930) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 927837190347636870) (lf 3195179) (lf 9445615774628938547260) (lf 927837190347636870)) (node (lf 1532083) (lf 1080971125033140276) (lf 1532083) (lf 1532083)) (node (lf 7449731087) (lf 8855392013067104190508) (lf 7449731087) (lf 7449731087)) (node (lf 62129856897071) (lf 81373390077966) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10805780629) (lf 3195229) (lf 10805780629) (lf 10805780629)) (node (lf 855787295844221082) (lf 1135023663659057236) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14967038103) (lf 8855274923874838855732) (lf 14967038103) (lf 14967038103)) (node (lf 2023651) (lf 393258) (lf 2023651) (lf 2023651))) (node (node (lf 105014032031887) (lf 711652313336627224) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575599) (lf 9297969744653746339864) (lf 12953575599) (lf 12953575599)) (node (lf 105785658228184424664121374) (lf 1135017065582428232) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889492573) (lf 7674566188674247294990) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8412526040113556504708) (lf 1116999920575774750) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 1144000075715575836) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108012517094375590) (lf 13289021510) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 70926889590849) (lf 990879885126139936) (lf 70926889590849) (lf 70926889590849)))))))
set_option maxRecDepth 524288 in
private def p36701 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eec0ab86fd0ec646f481b8ad305c22d5c32e866503fe46061da82bf042d2d5e8cb88070fe22d5a81bc07122461124220802b00322c845548a8116be44343fa81bd169e27f42c7865d0cca15d459b8a2d03fe076c189903695131cc403891230056006454491810ec61edc8e38aa91502275c18a91cb0cba199459b91bf1459472e590844108722d3c25691c989423ca28e3c745237946068c0910d23831d0c8dec2e90ead46061708fdd1fd31d0c3ab4fdd85c21124220807116422aa454089d716be0c541da838113fa163c594c575021e3fa2544c73115121ee43dd876314692a26398918105c201c48918b290ec61e6c4ef8a89237a2a6418a83b504860e041bf8fdd143546f617087f1076a090c1c0837f14052ca639891810f6e471451ac9df146a2a2653a87f1151128d603891230056006459488070fe22d5c558865d0cca0c5451a81ff237a2cfa594c071224600ac00c8a9916520c543f791c0a38b0b848e1c383076946068c08a75101629a28c0cad30ec61edc0389123005600648c08a9915760c2c40491c1963a197433281ff162646f450d518180e2448c0158019100e202c5088ac7044e460432e8abf237f07fc8dec1db1dd946ee224843904fa1ccc16e82a10f7202d45a9c0b90abd23ce5a988f2a3730db41cd518d8e660a8a569d18d15a546de28684a8a36b04bc09d8ec8a2d7272c3fe89da90c345ac430489b8712469a421c84311350a3e13c828ea3671d143b187daa36309a451f48ef92c623ba8d6cedb1db20ffc76e516b80e245ac03891aca35f463c07551ad825204dc76451ab84fa0d3c16c8733054146a63a3914c96a725b44a74acf959e1ffc3fd8ac6959f2d4c4048acea34f01c48d2c27f0ede0c1a8d1c2d9076946860ca80eca33f19943dd4ad395a6202c594519d91722d8e4aa8952964b2d8c59487e716492d8e3fe87f116c5466e8cd8b1d0ffa2d4a8cdc7fb100e2c924efc9cb0fe2277a8ccc72f0f71465e58e87ef16513f764fa8a4b021e3f728cad13b039545f61aa835d22f9464e0d089eca32303b48c7c84112ad0a9613e82a4a31b1fc43f98abaa3171a6412f518980e2456613f9158a30f1d8c3db4a3596ae461451a517384fa0b641504a11942245ca8c2c6650485284640387f110162b4c5088ac70ec619943db51838cba1eda8c0c32b062626ea8bfc34f06b245f6508880b143545ee08782191fa545e653a87fd150945de8a38950a2eb45cc59287ff157545ce3fe880b159d45c6069838f031145be43185a91086246a0c7c4e10189062e0c582c1031d45b676d84011db145ae76f916982623ae2430c07110c1459e397865d0bc61c143da513b871e44ea8b2c0a71d4d458e5908449088201c416c83b707060e045af858f13fa15d40d09161a0163f6e7ed82ef1fed457e39987b8a2bb210c45e515b820602fa430c8611d3921764aa885ca2b30df417f513b80e201bc06f913aa2af028c07451558e861cb416f8756a2a7453c0744943908a250c3785151a24e21628a7d14710b545362da85fea2971a4c3005149916e451e4b188949f771dbc3ef489d908a22741564fb99f7616847dc50e3855a438c42c5145841e1a543004a618e4e1d5a501c07113be280c5308a351562450e08783191fbb08647ee51418e120b2a89fc029004213fc0b980e2a27b2b2c4068b2090c33a7c0968eae90832104430513b8b0e064a89ccb2108921104565910d100a1d145ad87630fb61f741c7858aa26f09fc3a2876f0e2144d613e829e854709f41515133932a269c402898ca2633bac897ceff225b08c478f512b86e60864894c75f05eb09ec17a512792da23ca130c7630fb9097e12f82bf04c1449607f814d0399215e49d88568f7f14d408f429d84fa0a723ddc7bf0dea1eea891c27f0ed20c12890c27f05fd447e39887bc8bdb0db41d182ad21c622d22f3c747041a16ec2fe43bd8bce1bdc2f643b9877a0ac41dc511d9aba36cc4048db6a237359c6e587ed1b99446604b811ea22f1cd42f1511598ce1fcc649511389fa0fd2492c8c90c3a20e641c8924a22324b4887c94d1189227e15f83b489eb1d0427a425584aa0ab44468955113d0fde1e283f6a21b2d7c59087f91595442e17082e703954426105860081a3034c068858b089200d2883c06f00fd441610785b50bf9440e037807d00fe019c06f838b05ce433a880c6c321f908860368220a1ff256c43e50fd88b2171c32750fb9276240a87cc3bf08b2173c01d83d2910b20e444250f78c6a113287ac0fb0179078e01d83bf07a6078c879c8c910f3243443c487f92ba21fa878c53b089943be318824b044143b601d85cd03bd43ae1738216919b256c46650e98d62193a873c62b0c9d4396156889321c725b444e50e188c21b5424284aa908f256c42340f581ea0b2a86fc95b10c94376433895d109121de4a68876a1b7121c03f50d98b92193a258c437087e12a2257c4af086212c286bc2a905560e7a86ac5470e3e1e3248bc919122d434e1b5827b04320c3417a50d1896a13c2867c74704160b2a866c3890ede0c0a865c493010507ee0f581fb006943261b781a707451a6e3a2869b0c07083c3014d8f8c0a18246c750c7841617f2862c50301ae148a861c2cd04f2076c18f828ca18343046d2860b1b4d430630886071b5542fe166830b073907ce0f381f30069) (ReplayFast.packedGroup 6 0xd3c01581ff05c2211410b48618e862982422c44b08820afc163820704161a841308b5714c22d3c41ecb5f0fea2c820ccc1990db61b8a0ccc9df03320d3c1aa8353067e0b8441e802b003221143d9865d0daa07fc10b82bf040e082c1dd8ff102122184444899d112a268c5278a1f1332086405382691f79268e0ed8607144526764db89b103b6273a444c019005607fc44a89a31f7222244e7860713a5225653e860714f12226053899d0c0e2662430caa10c0e2a72422c6e50db7110421c8255883612a20ccc83d1fba277c2258441087201bc016802b0042006456987450ec6462c44d8a1111120ae415f82c1071e066458b8b0b0db61f6412a835f232a199412088950e621ed40fa83f707be280c2df8b2884ab1b6c4ef883d00de3f74569918b1136284444482bf071e066458b8b0b05621d8c1ae89bf0e5e19743da855b04aa218428c46db93be20f40378fdd15a6462c44d8a1111120afc1c78199162e2c2c3b18449088210e48d9858b168e0d7c8be89bf0e5e197436d87b50ab605448db8a69131a2aec51f89ed034221125a3c6650db92c5e3a2844908821a4c8a591b3107f13f42c5419986b645fc41f81c900e2066455d8a3f13da08640cd810f1fa50666038880b13ea292c0cc917a950304240e348899fba2b4c3b18745107a277c2258449088210e4016802b00521f743ef869311122c5c2c58173161609f416d8a810596130c26c821323192c2e7ee8ad311361d8c585835f0cca09040fa89be962f22247ee8ad30ec61d143ee8693107a277c89d81c91617053c7fb89be911300ac01684390892112c4ef8fdd15a61d8c3a287dd0d261f7c22088890b1613dc54082550cca0d743729195158714142544a818ec61d1413e873315021c4432e85be84ab3f7456986930cf6226c508806f23161d8c41e89df088210e41af917d137e1cbc32e87b50dca156c0a891b704aa29a48d84a818ec61d1413e873306b61c443da85bf0abe13740fc83bc84ab0d7c4df872f0f6a156c0a88a69158628fc101825494d301bc4058a7515e626544fa8a4b0156067c03a8f6e84ab09ec39d8a69147e26344f682d100ea0dcc0658254937f268c4058abf0c0e2b0a4d1cb130c0e2c5a444cfdd15a601c4037913b03120ad416280d30a42218644a883d13be00ac00c821708361b943d9865d03fe0d6c14b8861107f272c40589be907b3f744ef830900e201bc5908fad15a62b2c3b1918b14b220fc44d8a11111227f489d838f0312034c4d18521036e20f451688958cca106c37248899fba2c847d68acb034e20fc0378ad3231629643b1874513be112c038802d00562224516866506b20d7412086dd232a275c0fa86930e62043c2df87b51c72223626a8710911301bc422c21900ea3dea41fcfdd00de3eb4569918b14b21d8c4ef8309032a22541ad8359068628b450881c9107b0864565826706da2b4c3a2913b071e44e458587df0cf61a4c3a08569168e080c129888911162234422883d107e22d445288f70736434c15486ed09e122560ca8fdd1f5a2b2c0378ad3231629641b689df06122a0413c82cd208207241c791a706be199412081d903ea2cdc391828d112a20f445b826b0735410656582cd032a0db456987630612053c1ae8349145a2844133839b116a22dc422883d1146225486986e721862cdc7fbc72f0cba1ed27d6cfdd13be0b8419f835306aa0d3c5548a2d13ae41047d6810916be2c84224844107760e041bf858f13fa29642ba819b04323fda7d6ca8113ae0b840148019134602f40538fad227a0e041dd513d80de0e9c73f8ea31d4a092452c910d840e096a7d6cb5f1642112422080710b1e27f42ba810f1f5941067ee8a8113ae0b84037918b070629641dd82191fe204244d180a71d453fe608483ba9fe300a400c90f49407112421c8a0296531c44281879f0a42146408184ea951b008400c8a358212019a501c4d50abd0996103826493bf28d48aa910d146a09f416d8733053e07c415080712246112421c806f13be1d8c8e291bb0f7213842af851d029a44ec508918b140528465548a8d10162a62501ca03142228b44d189fd14b22b2c0cf826b061a3fe2508c80b142227b451f81a5043209a47f84a039576286c525826f061a086482049df946a09f416d8733053e07c41508071224611242208ad307720ed407f82c105860e041bf858f13be02ec0a6913d0e0e1ee24efc4410892163c0388a0322c62ca44ef87f1143627d48a18a4aa2c72aa43f88a98965301c45168b2113fa275c18c8b28a27b148c28e84130a05443651a827d05b61ccc14f81f903e20a8403891230896112421c86730f761edc27087630abe2d5c05a814d22aa2b1c5549163134528d651a8fdd8e860ba45304b1d871a1a8251aca35158e0b847ee8b1d16421fd48e18b5e963b28d456382e116393f7651a8ac705c22d3c58ed1c316ad2b1e7ee8b1d169e202c5634fdda27a3f744038aba9fbb20244058b1c95131cbc8c14a35951228d48e28fdd221a46562248439005200642af80c510c2272c4df880b13ad4436038802900323f740a990378206030a7eec109232a147251aca890056006456982e107720ed415f8a350382148c10b841b0dca197433281fe946b2b4c0389123089210e42af8fdd146a1eea569cad322192a26038802b00321cc4544855b0f72)) (q (ReplayFast.packedGroup 6 0xb8c1d9487d85de2d6c19a887d12b622aa60fc5970aa52ca6793806f14ba109420e8b2516522c5c0b58f431e923b14328892912b621f460f8f93809a436a7bdc76f06012d6e213842516b53dbe50881ca96bf43fc4944b2988d601348838247164a2ca4495895d11223b6c1c982769653109420e86511e91272e213842313952c8607d80669577406c0958fea94bb11cc7478b2108de29740bb8f4694bb01bc5908b2908de11ac0458abb203e402452e8929009a256c03f887d16bd38e6270855e91ff257447f4c1f884e10941238b5b1e09305649790fb0aa52d7e2138425048e3fcc5adc2ef04452d5e297858e968f14bc52c4b29964a42041169044964b08e4115904e964311cc7478b1788d62b3a57fc1390aa52bce03880970f7d2b3e037804d00f92b2e04b853b023d2aee212841d2042402411c865095631d243a28592955b10d42188aa98e921d142c44aa5982a0fc460f4a9985761c342fe4925924a0f4a542c14f039929760bb81811fad21ae49d886a94b31f442c74a4b8f321e943884a3189ca02fa516c697120928461d583b1059528362198439140f0a0c140803493fb05c40ba82ca8d2f2434498458d8b2210f42c6468f8d2e1a3c22649f58e8a0e247dd47df8e8a1f7a4f5c04108320f824f3c27d016a0b7415049e380e20bfe13f82fe93b71b5c25649bb8526040405e49b1959e2b2c5ad8803169d269e15a82b10325238e471842e932b230c47342ff870e0bfa4c4c06f11110e6e36d89891576112421c839b132a158c0848f23003200840148067083214448aa80c31d4a3c6478d8f150b4213345794995873626544c48f231576112c224843900e200ac00c8021005201bc0e081bd00ce470428891550e5215740618159074e0d4488681ff0cee44c44f38a0700ea278a4cac989157600640108029132a07044d380670a22455457f80c3150a02ac7524995821245544dd439b85c23bfc4c48f23157626c4592919b11360e0c1cd83b5132a2ab452e821914620d441a5810913772a144ed80190052269c05e89f4932b0b844c48f2313622c941c183b523360e6c44d8eff1576006401487fd153228441a8834b137645e44f581bf017a26544fac0a71d4926c617089891e462aec224843916b62c843f5880116be2d3c44d838307362aa41da8a591362158c4dd854b1e3527ae038806f0ffa2c944fa889b07362a64525810f00ea3dd24f3cf8f0efe3e4a4d8c06f037a0d444fe89b1145926ee8b589d693132aec1d78f132312262455689b780e23bfc1778ebe936301d410c8f8693132aec1d79189131206f40df89b1047e279c4d88019005207c405e8ea5025e26ec18b89b693132aec4c483af2312112421c856313ce27ac0998f1a93d726ec1778efe936327ac4dd831b136127ae18e83311419279e0388ebe93130ebc03881c11d7e462422484390882279c77f82ef153226245548827103a12b4552858f156212842ba906a931346244f387151311279e4f583170636279c51189e293131cec8c487e512fe3bfc177898901960b5c8c8874e9617096c107869c958f13142ae4abb92fe3b5251fc95d1255225e038806f112d26368a4828e92ff1b6c51f418980e201bc1c080df0311067e4bf8abb033e26524bfcac712fe2632563c1b723252a86290851b10362a4e39591c094fb13840a94a758706207c1dd42f784f6043c17b4a6f84f60bda522c2b5056206224b6c8b512d725b44b54a3f80de3a240438f18947314b40b2811094370b041dd4a119496086450d49cb81220442461c95d1185254e1c6825a917b03342f648978716096c16281888eaf24244ad88e4873701bc8c540d18722226c037918b142203441cd88bd22ea254c44b8a5c873701bc8c5889b0e8a0ba48aa87570e5629144e58a3f059a0e6a4e5c439089215745428a7514de272c51c4a45887211242ae8aad147a2a4c54c89cb84d6151c4029074917b2d6c5908a59100a225e1358f228737034444d806f231628443a28449087201c417491550eae1c4c39587290aba22f452e8aff150a09ac1cd88b912aa225c14780a3015602b44d389db0a2e2a340aa48bd805a10e400c83e30892157413d889b14221d7c53e88bd117e25a44e58a4515ee2bcc135880520c2171c3c549cb917a22fc4b489cb14ea201486a4a7d873e0e6c402826b1495272e1c88071117222f44aa88bf112e25a4147828d014602ac0568a7d226620140848155139529f686a878b0b922c4a4a9c7ff12a503460ca8071005a00ac00c8021088201bc53e818b0b0e0e3c0c480d1036606e44ca4a7d834606e44fa4a698206019a532c955112d28fe1888a3e94c302ac14748a392da228a4bfc1a712fd067e0cf81b713e928fe184830b061a2a145118a3092a70b5439d87150e9e254c4aa88b9073e0c241888323064e29945068a2383e208fa508c36b06da28f2501c1ff042d27b6103825b13bf0ac410b49d38716096a4dfc0710686448a4d1c60f0c2a2cb24cec20b0bfd2256014801901fe02fa444c37f22190a7e39782e104fa0d3c0fc829e908b0d74339483d814e454c1474199833220f47ee8ac6907b066417088450e5e3fa441e8b4f11122d5a41ec2e1108a1cbc7f4819911122d5c41e488988961104037802d00421d143b183830fbe098488686a1041645342099112908b277c0cc83530032) (q (ReplayFast.packedGroup 6 0x5dc040845f0a5e458c256858f156230941c691b087cf01dc23c847514fa3a548bc8a7d00ee11d41f38ee102723d621f3c07714fa3dec03b847508ee29f48bc84211dc23d8c2358425083a08e41f384ad0dae2c9448689310ca21e043c390ba87cf08e403b847508ee29f42108ee11ec60e4c03791bb0772297425283e71f252c964828f59164a3d921f3c695048631ac1f38c64a37710dc11c807708ea11dc53e84211dc23d8c1c9846b0dae446452e83b305c6090c64681b516e944663e982590d450c0e13f838706053dee23a8f6095873b2c12c8f0b05de317a53ec42100ee11dc23c846b14fa2b0c88c8f7b1d0604e47494f7b824e3dec8bfd17f025604e47644f7b8a760604037811f0242163c80f82831ef545fe76f81331d71446677281391eb92b0e093845f0a5e158c2af91190e6245fc3db87d71586162288cc1271dca04ac09a8e990a5e01bc7678eb5030244628d3c6d70fa220bc41887270f7a14e42858588982b1094211841d0f0e3052611c2ef18454266382863d0bfe1a9a827c6990d2216242268abd15aa1fc42858acc984b020434c858e94fb01dc23c8c2514fa3a5a592c423083a1e0c2d2855294fb29f461291a71dc60e4c7d38421164a06040ab91bf07724262592c46b238e0ee459291d70a76055c84c4b25a38e0ee45924a7d984a01dc23c8e97184a3e9c2358421234e309482791bb23960ee40c0806f072614bc22f8a5d14fa474c7b491d523a211328ecc27f0605472e22f89daa3773094771504f884214bc22f8c25234e01dc23c846b168e163c1dc8ee307263a5c8e58fa784563c32612d1a7084201dc23c823923760e4c8bc8c2523b23e9c8d3904f084147661c982390302055c8df83b90f762f543c087871ebd30961c9823908f211ac58b8c2513b63e9e1dc87bb1f4e46f2612c4350b1e1f441dc87bb1f4e30940d28d5a9f4f1e043c38fa6a3af472c2c74b2580de10d42c78b250101475631e82430f6e319c63987270fe231ba8e9c68f23a3090c50951cf9d020bbc7434a7d8a5e158c53e855ca39b13842ae51cb80de2c9404180270d1e2972180c27f060146ee11c91a7084201dc23c91791d062c5c0c08157237e0ee43dd91bb17aa0e5477351bf8dae46fa8e3c7d10dae163c29d8157237f090c5d851bd848631c28ddc7810f0e40ba8d3c07708ee11e48d391791ece057477291bb03023a628ddc3930472109c2128423083a055c7ae87870ca224a4497895b127621944578903066e155414284c51d9e272c0888eb5011e040c0605179a2f210828d8c81704c1469e03b847708f22c5c74c4e398a5e38e28cdc7d70b11108603b847908da108474851978212072a210c42100ee11d42368b1702ee3d4285cc1c9038a0b8c1da50518472414260acc150ca1108603b846d08423ca24a2c9450de1308e2138423184524ae20c83dc901f008c03e442180ee11d42368f5100ee11e42368e9100ee11b47a9807708da108476e8425083a08e4407815d03023d3c3c3892a901f01dc210846d08ee3b747aa846b2276090c12c8239232e0e4c85c81570a762964407519782723d3a85ccba5172e2eac1d981a105c62d9a4bbc12b1d8d108603b842112ed4146115905098470cd408990df115525de23c846d23363a44236852f234e3d4c407c46d084a107411c880f02ba06047ab878112571944494895b10ca465a407c23907260ee423b846d08d6109420e913b0b1e1f0485c87810ca224ac4ae8977101e23140d28699184542e61dc8b252171469e1dc9027205608e41ca86e514b9108603b846d1ea601dc23c846d23361084748519b88ea11b47a8442180ee08e420e842508421944462892912b62194236846b168e05740c08edd232f109c2118ec70256044c89cc2ef1e0d231623b846d1ea9108603b847908da3a4403b84210eee11dc23a846d1ea211ac7aa913903022d1a210c47908da3a4423a846d1ea2118c11c847708da11ac21384250846108420e8edd1eaa3cdc5a3815d03023b1c09584010b8e43f4494892d12b6253443288c5022200141e951498fa245227f9c7d10dae10d421b8a591fe61a740b9820f1421458e22f852f22c615728cac7d70e21464e2a8918d91fe239a8c1c92b12ba239a8a4c82f10520b941d9818704b2163c22386a2a27301bc5a38187229101de03b8f26959701c40b78aca90a7257442950a38302055a03bc077214644e28bfc6d70fa2129c2828588a2fb20bc41482e5076521564a68854a2f72d8c48a50a3a14645e6235917588be09528b5c86512b6230247bc95511ed458e29781770b1614148205153809a441a8a6c52f0ac5452e283882ca29314bc3e8855d0b121d2425b850709be20b41d982af228611341e4871122421dd28a1c63d0c761c4289ec17714b144ee0378080a2733d243c38f44a147428c89c8f4308e644cc74751399e8611bc7a3513388d6434e0bb8acea1473d0c0458edaa133090c5d250759652427423d9098965311c423790a2964b1a6452ec24318d901de7938a5d164a2ca47a18e8f1e921074212865112562574448847f1e9601dc8278f4d072a09da827c6d7208b106c257504188be12a2810c0310899407e3ec858ea0131bdc38287bc98bf090c8908c5e9fe71b5c7ebc7d10d453f4e39387bc9f7b1da41804fbb889a3ee61e4871096b72d6c5af86509f5b) (ReplayFast.packedGroup 6 0x9e4145428d84f20a32148c279052101e6034807887db0f041f6491986d642fa46fc27f1f7911ae46f846a901f124440748df88da2ca245fc48f168d22a645f88a890c722fc43148b392aa237a00ac8b3002922c645988b0910f22cc443487b916621ea437c8b310dd213e459884e91b7257446d487592ba21d247cc91911f123c648c88f091af250446b494592c6251249dc96312c122964b188a490e3258c438490d921a25ea49ac93b12f120d64a688349247253449148d1929a234241dc95b1075249e4ad89349213256c48446f192961bc2470c9490de1237e4a386f08c67249c319442f91be10ba46ec8dd085d236e46d842e91b32384217483b91b210ba00ac83b002920de41b8014906b20d400a507580e201bc0c54abb88b22aea828c04107bd27ae1e189ea933b1d1c4ce42618e8a0982827c74722893fce07b913e9fd7207c8e247bf80e21efa7ecc74722093f4e3a39108824301c4090411d80e20472091c07102450496038812487f70f141fd43f3878a0fca03dc06f00f53e4e03790ca810701bc04147db8e8a1f6a183c27f060d0c1613f83048fc71d143f147dd8e8a1f7208fc071023d130e1e384c287bb0f0c1ee47e18e8a1f82050c28301410a8613e82a08bff1d1c2ff46038e8e180a2fdc7470bf53dee39190c29ef31d1c86345fd8e8e17f2300c7470c010fe61e283f887eb0f141fa45bf879216fa1f1c3c307c50f861e183e087bf0f0c1ef41d78502075a03ec06f00f92a6603790da8a071d24281407f892601fa381c70315313db62438ace9c7320847ee41998fca0662635c1070399317e02980fb007a3096209806681fb0b2c07e82950179308e245844c893714cc24d493d921a24f2592c7c30d1124ae0208463078613744954b17809e014416546198be6186255dc3d31563444432749778786118c26e804707b90cde22f84ac81031e1c2a9407781020cdc03b86c321050cde03b846d0d92420203fc06f00ae095c03f408180ee020419b897708ea1b0c85849db85b20b8c05e49cb85b602f24bbc3370d86426a43ec17b0595126e298871088d741d423a847721650cde236846f0d924282040c46b21a601dc040833708da276a040c46b0102126c43e8127101e2ac243ec077093641440408243162e061c0c0815704ea29745d2408188d6126c0408b47030221f4462c9771db921f6235808100ee1aa48a48b470302126c828887c91432214436487d8eee09d41368f0710fa3b1a040c8c501010ab615688bf1141020624d80770d5211ac0408b4720a245240ae81810eee2aec4e5449b893601da565c82f1fa620c2433c95d10cd2ac6558813302723f62558d02302563fb253ec02f0185297617083b293b73d4c3638f569397406c7f5904d0726308a19bc33721361b4485443378d8e1b2484f40818102426c23890a681031ac4364909c80ef01dc23c8081066e3a2a213c3c308ba0f7219bc08100ee11d47968337024e0204210807708ee11ac52e8127101e3cc42138902901f01bc29d8181101d240e76b8ec1025a3caa19bc08100ee0cdc23a8f2c894b0f1c226433788d6434c2528081084201dc23583371dae3cac797859112060ee43dd8f3307321dfc8de4903a37e428c8e348af8786011c1ef4865a0f61dfc83f44a5810201dc19b846b0a5e01bc210845f095a12944ed83b90952020476b8f330732413c7c94591845a3c0219bc4771e61020603b8081066e11d423c8e9487cf0f9c099813b1ed90f9e7b9812f1ef10cde19b812701020f9c210807708ee11e42358e99084e3a4c099813b1d022b2c73f442788be14bc820914d0abe276c398850523361eda212c27f2199108e55e8ad50fe22b3220ec9031276231a19bc07708f2020474b8a7d00ee11e423b842107ce020474c8427084a108c20e82390b2205740b78ab11d363a041ca87810ca224a4497895b1276219445789031396044419b8e7f011e0a14592845f1c712c96211841d0f763a4c5ea8555037e13140604ab182de057411c8427084a108c20e81bd03763a6c74083950f021944494892f12b624ec43288af1206272c08883371cfe023c142814d0f763a4c6388555048a131402180c28b2311ac55881c521721f6480f8591086a46da558c23908f211ac2128423083a3a6c1ca87810ca224bc49d88af12060cd45588e930aaa131420d81090952148c0e5843505ca407c1da4ab18286473a53ec07708f211dc21083e701023a6423586d713b612bc22f8aad234e37547f9408187ce108403b847708ea11ac53e812714ba2ac47b180811ec201bc7c9823902d6091c5924b5b85c20732592c425083a3d947858ecb0f022d6a040c12700de020412c90b89563049c037846b1ec6276c21a845f156205ac407c80f023d2ac67ac81331d9529760378177010207140e4837f21722ac425684a9103e2972558c4350b1e162c40f850d095d29f621083e700ee29f45588f7a95871db43ef4ab1847211d423b8f63164a01bc235804d159e01fc0ba816b04862b0c3dd8c250d322ac47b24c258486317c5d88ca5037a0c446364ac388d601bc026807f159e05ac36b8ac2964b3d84235845f095a1b5c0378239009a2b3c03f816b048e3d941ca87811d9621f47854ab184720e543c08c71195a32441da87f105ca32a253ed13307cd297628685909263090c65244a580de)))) (q (q (ReplayFast.packedGroup 6 0x216442d9127228e13c4374828ea5bb14ec09047678196068407647658eca1d9c22652db86f21f1a96cc25902ea44ea96bc24b044529be3b08a6ea3ff01648ff52d58eb61f1a969c71f05a60c8c53052d1902e0e3434c8260a59f1c6407492cda31e1d3a965c7ed25930dc41cf52c788ba4142962c35b13cd4b0e39989e6a58302ac07452bf82320c0a3abc46f09461d5c2bd52bd8ffe0b543a7919d073d4aee31a8674a5731d8c3ef4c1f8a4e307a95bc52f091e113294ec3c125394ad62ca84a2a5671f0c6d947e3871e1f8a958c5a10d72128a92cc83b12521942841d25921054abe1c388de8ddf1bbc27852ad888e19ca955c1430a6a157a954c4d5254f137c90952a5811e030a8dec48f23794a8e09f816f21054a86248817700f94a7e123913aa21320ec4724933812214a4884487b90f624ca94ed09b0c4a49e294dc7a70ab94a660e881dea52f14a446d529591d2128a949c03b0b9a4a4687690f307a52aee1df85c70d862aea921d243089907ce10a821303e6025416550a7a14e2362947d1db02294a36904857ca3b31da48ec5283846e4a0a945c1d124c700ec93152838c4a4a0c923526d80d618ac471886f110e49b2929c22d24a5483623b920ca513061403e526da4da0442943c5390a6e4952942c62b045a193c941c69711b14a06248807ca4ff00ec2e783d6a4fb18ac41d527ba4d20014882527991a2237293bc62b11b549d631a86d30fa21a72110c62b045a0882939c62b044149c62098a58a4d3115c93483d094b312340298a58a4df014c1e28413129549b60078220a4d7115c26691e924d310748e852678efe16942ab5265858a0972931d1fd21e643b2930c5c71575497e2be890911f949762b1855f0e621d94388525b812249023b7c76f07121f7292cc387024547a601c91e8a4af24ec3c5453d8a7e14f492ac5d50bb61c42205c40b07b9491e2e790e8a3af437c92050e98c4a43a2085c0410786119482883dd0baa475c92391d481f3042c07c82ca9f771e6c9098fbaa20b14a4920859921be4412929c62b2201494623d883a94b30fd452c83f6a49f095c12c82caa49b042c150524b8a5e157a924c185030e0b2a8e8c59923a1491e29f844ca48b051c04b8122a487048c3b8830083df07bc01a524182c248fe2968110a47b18c4110523b892601f202bc05500ae0b2a43ec17f10f9238647888e0a473484c2265237896a13c426988ef11e948d61c4876f060148ce022846509ca0f72918c5d920a148be8a190f098470f146114d8f828e363a916c05d059548ae04b915b807a13848ad44c389ee130a914c63521e301c48785227840e0972912c38504c5308e31a8c22a4472154434522185c2085a90fc071012e02f490ec1e90069486e05e8739017d48660bb8491159d485e249807f13fa2b3a90ac4e101810fae23b85f307d5484e31c86370e21484605e80bf0e7244d2868c63103a24342907c49b0e2218e4226520d8c62236a905c5c107a5482646d890aa40f0f0c232844ca39711dc8e54a31808a28c28f7c46523dd031e28a81cc8183031c00d80c0a40b14f438844a58f5a1e6c24d84a50e21480e0b590d2a4030e1446f51e988ae47a28ffc48d220d18ce4598632a3fb10048f651bf808246fa84dc477213547ee20c8066a3f31a1c49b893910fe23444a491f780160fba8fac7a10e2147ce3d3866ea3e3119420691ef8bbe41428f6c5cd07a547ae0208109237d47a626683d0a3cf011c2ef83e2a3cb20cc41887630fc5478e1c4876f0fc547864a2885aa3bf16d42fe51dd80fa015416551db90d610ba8ebc6390c6e475626b84e30e21474e2948114a3a3149c2a840f5820e03d28e5c5cd0802472a8e7c8cd1181472e1e985f3118223341f7513f8082139489f51c78e621ee28e2c465008e177c20c83dea337466c8dd51038072440a8dfc40d00a6019a8dec7d10b1146ee0488131022146de16591b181b2037401a51a788b61dfc3638654a33745ac85451798046019a8b1c1d1044145264608529107543c624790f0a28b1cd42f2513f88320f7289ec03703ca02c42e084c507c544ce2238960a25b14241fa511989fa0fca889c87f00d218ac12488db00260882884c62b03a2005447150efa1de0882882c8fd0aa1440e3279111215143be44388e2a1b7111c34e50d3827e420a868c2510441433646c893d0be61a1a865c52711c5431e0e98034a18b14a408950c3915225d285fc13f1b1d17662ec85e10e2142c629d8960a15313341eb40fd808603f2853c93d0d0d428e86f85290222004441d50a18a5242760488114a13717cc1f7509987de1a1c469c93d11a5420e04b811ea103122c1fa507f89262b3a83dc4932275407e08481c49f7b123402c80829b1f025c05f4b478c4a093c3444b29891a016403e4925877e249252cc04d220528e637e909892f71d2486249798fca3fa24b1c493223125862478a5892bb124c89e495b891e407a4aac06b14712536114912c92971224889421f80da087a112c06d04490f461df83d0844701b4111494980da43ba1eac3bf07a90f5e1df83d6879f0efc1e743d3877e0f4a278c74109e1251e3a090d08e9f1cec3a744f38e8213ca3e4c73d0f911f1639e87c48f8f1cf43e3411780d6045a08ac06b0229044e035811287d70f041f543ef87820fba4a0c6071b1d044603581108517) (ReplayFast.packedGroup 6 0x50440cc8b3b282a2cfc8c480d1957e200c0688b32a313505459f941103322cec22584391fd62ccc33787fb28124622a0ad41103322ceca09c7eb16254f2e9e58a9ca82301bc74d8f2301121b6c7ab540f944629e2a06c5150179502e06680e8a813455459b4897912e27e2a03c879106d501612081d9280a0d6440a8a79166e0b34a00540583b22ceca02835714f20b34390828ca80b0e440f88362a7e71c841475055916a25ac9f987c7149e19ec12f49b796664f9c21c8441162612b425089b720a9500e3fe8b12a8031c6c14653ff85b24ff63999134a7f700ac00c8a1f03fe4fa4898518980de22245279189153a090c53c8a1f04320c4c78053f9816a054a9fbc80b27eb1c6c5c153f38d021fdc3b092daa79701c49e553f1871a1f829f7c7ed27db1d6c3e453eb870a0c1a9f3c26d04ea4f9a9f4c26904de4f9e5278989157d4f964208766a7c701c41a39122a7c325ac3e34933806e24ca9efc75b06e2224c8a3884312d622dc4b487c9073e16643c653dda1fe437c111821f085a003c08a52bd8e2a4af29edca4b10594f661c692b8831301c4037818b089211040c488190b114f5e3d58562a7ab1d843e453d385b61cdc0fc82a2a0eb1d842ba87c8833f065483a819ea7a30b7c15053cf85be1cb489a53cd8e7202ec8b953cb870a44829e4c7b30ce94f1e0e881e291bb443c46e51c385ca20748e1530587164c129e2c4e10a3529a601e8a688fab1f540bc858ea1bb05944aa90dd264d4e6e29482ef2736228496b53c38416085a9e0c2e705954efe1a883b8929307444a453bd8f621c429ddc05900694ee628085f905954ede388914307924ada94fc52905de4e6c007929ea76b111435353b382fe025c9214335872a0cd296bc63125ad4ec6246805916520fd40ae84ed0af94ebe41281cca75b0b7414e50178116405a9c7c05911da4e3c49e842d0d0944662449118a613114c98453ab8096426a8c6d18d0aa5442688484a2a75300942f383f6a74f1a1c49fc887127d4e9624084112747014c1fb53a18b6a17ea9cfc0e5039510ae0268a98866b1e0c19a442988520044215939b05de21b49cec88504494e6e177813302294e6604d8169023d4e5e16d829ca72b052c1d78368a727025407880c2a72317742eb8710a71f123447688e5127a24242bf857b02ba13b404183fb048e17bc345538d875e1b8a956c43525594e2e02083e0a71311c422891e9132a4ac29c3c3530f754086038853f05f64082457c45d115d4e16035862b04660bbc21788d910d6221408a800f25d1020609c85990a4e116c040529fa1be43fc089821f02ba4a7a985c4ed26154e0e22f84a6a703119c22386570ac9241e2408906a6ff1ecc0a943d187a210742a7537d8dee13aa9bdd0e525a54de621a84a8a6ef1ea433853758a5e4a6e233929aa5830b3c96040ef819e251a073c0ef0552039a916c75b0f892e0e168874e80b7016c9164b7d97062df29b9c4810906140a82bc41b201b040c2915003805e00740614a7d808629f40ff4b83872e2e0a683c4b509a52f361c182e297070e548014b7da01a0e6482b4b69979a2da405480a71a0d2da65b48b7d015a2e0a9b8c059091a0fd2171c2e3076d40868108122a6df120c254536da2ee0a429b5c04107c54bfe23c92fe979b2da45de80ab17994da63d987b10bc54d9e0a880c0a6cb1c643a75363871e1f829b0c5d9008e0f8a192c32506560c6467a4c47988e4d7c5d0830b17494d7e623830f062a312262cc45908a23d4a0c7c27d0506063a623cba3188e0c8462c535384fe09f49a95331a6623c7c7898c5584663bfa626cc5519021c846264c558e4a1c7c62a535d829e0d929accc6126b24d6e77c822f1e194d66630823b266f08cc7744c61a66e31c462a830b18c14cde99b8c59062e312299bc3110646311a942c06d250948de2b992368cab02e499b464d8c9a107c32a53579bb202247055355829e1eac2b05353829e0ebc3d58362a6a34d146f8534f80724d2a9a6c86b11d5079614481e4a69711642e3840507a54d260448e84a5771b4c95d52cda59a03b29a3d16b02214d1670380891ba94d0e79b80891d194d0643b8868a67f43cc0f2533d8e924cee3a1851ca673036c01a53378e720a8a98ad3151e254cd673f80891d594cce78f8e9701123d4a998d3211e5e08d477c532f89361e8c26f8560a65b137c24d532b90861bc2994c571128d4c9e025847900f14c9601c92eaa6472ec45d6864317694c8611b82391dd94c7e22384350da619ba98ec721065e0a3c3c9931b908625a298cc447087a4c5e3a387450d394c5611d8eeaa627010c05e43f18a060fc42915311890a1b5c253530f8c4a11c441d458182ba13b42c0530d83023db2985c15d0b154c26293846f11b549de03692768acf012c1f745618ac210d42b340dd81ba034c03352bf8ed24afa983c067040e43aa982c067040e03e2957c123255e047a981c48709514c060a187bea5ff012c1f652fd8a7605bc2c552fb8082103452c52f9a14202c418b8554a5ef1e1c2aa51bb8a5246ea97ac41b21c14bce20e8554920f104425448b19162241a978c3af03994bbe4378906a5db0f4420e8550a5d711441e852e98c5608928a9c493220d19e624991528ce319c421b8678a5cf1a5410785fca5cb081c10b52e381da16b4970c86312354b7e06682cf01d2)) (q (ReplayFast.packedGroup 6 0x2ac41e952c5869a4f32961c34f27fd195616e8654a5471ccc962528f8e524702935c43f0ce9498623393c8a4b7100484d5247932a0f4a915c1472455479e24084110955462629a81430ac545fe1bf82629f7f1ecc7df51718d621a1a864c5270af9431e09f816d0b160df40e3494b878a252a85fc03d01f642fa58ecb1d0d39430e58b8066a12f16d47bc4af3828e2bca83ac40d20a1415620b92c6a017117c9814ff1846e491a7eac52f0ab93efe29a81490ac93ee622884710d6a47f45c1c99509452cfe09b926a967705bc29d8141023d2cde22f89069667230494988cd00160fb2590c03d16412cb67b6842b16270e2c12e4a35809a28d2585c5f312492c1e10a921695ef12041fa4add809e4dcc2904abf8be609446634a9d887a01f253cd0ed149f21dc4404a239286257c3c64a1f889a27e61e38fb8939f04a492d49bf8902102425549b78782149c23a883a934714ec951499988ca479a205c041081525fe1df926092a7100c84d4903809a3db4982842a8f8f06fc17146a586ee1d8417a90c30f8d1a7e352843f0d3d226e03582ef0c624a3a2c5c0970239129e1e2805d218d127627f858a873b3f540b2900a84e31d7c3c6426782623d6a126d17f1205067e2b980ee831302b42a48d0681a31ce405c924c80570cb40ed828c803301c406887e5033e2cec00c830922462a740158a1f061a0c4c18c8abf14f2273c4118189279a4b0c59b897115ee26645b181b185ae4d92015c0190612067c59d80d10fca00ac55f8823166e06244b88b6314464fd453c418980e2067c59d80190612448c0c48a9c805701c40cf8b3b00320c248918a9d0616503a00cc0d1036209c455f87e500de006454e836b005622d4451896b049a2cfc3b082f50f8e19ec12f8a4f04a2092c744424d836209c455f8019153a00ac45a88a311722d8c532836b01a2067c59d87a90fca01bc40a8817166e2ccc16a874f280a1b9c3058a1f05ea2cb410c820b12a6293a0d8c19f167603440389123153a06c459f8817136d06c61388abf00e2067c59d9123153a0dac06887e500de1d840d88b3304ce4154126426783624f9c59941b180e2067c59d9123153a1d841388abf06d603443f2806f230a287c78981b104ce22d4527896b04be19ec3e342a989c20a82138c2a901a2067c59d8271153a20944db42a981a2067c59d83530f520d3c9fd427180e20cfc891418981a2067c59d8819167e209459987e503120ddc3b083ab0f8e268c3408a4e83632c4c0cf8b3b01a21f941338271149e2ccc1548821073e0b5459b402b86d62c4c0cf8b3b01a21f941ce802b073e0b3416a8a79166e0d644108a1f04e22cca015c19f167606c415489cf149e0d741338a1e8033067c59d80d100e200ac00c93e3137e448c3b48307143e07fc3d483852262099c527439d833e2cec06887e506d624641d08a7916260d6c0d889ce849b01c40cf8b3b22462a7406887e506d60e7416a82d3166e266471c824c8313067c59d80d10fca20640c48b13167e27e4220c37720e9067e06887e5033e110455f881d103e2cdc5998715094e12744b28b630e9e0b5c30b899900ca2b72253c44b0eee10e40cf80d108822afc40f866f11362a74184831b0486287a24ec19f01a2110455f881d166e1c5422587770872207c3378b331626226c54e875f0fca1e343c5854b0c8e273c50f8351048511060cf889b153a1d7c06887e506220dac589844113320b4c0db839f257a22e445b897f166d1106589819f11362a741b5831100e201bc2208b37257a06540d3917113f11106589819f0eee0344224843900320084220881b0a2a143c28b8b3307c62bdc2ae83f515ba129c2a3849d210e278e200909692ff217449d90d515ee141c583896d819a03b244bcb630e9d09365998b130872110428b8add094e1274794419f849a2afc0cf8a4f112e0c2418893ca912f067c5278b3f049a2afc1b8877701a21f9441689e30eaa225c1668a79040e2e0c4bf83a0912f278c589819f149e093455f8b3f25960aa60ca81a7112d067e1268abf033e0c9c4b68a1e833f03441268777105a2c4c55f8b3f0eb61f940cf82a905a6266428a850f15ee2c1c86a9329224e257a0cfc24d157e09ac0cf49e381a209343bb882d16262cfc55f8371116a278c4b58af727de141c2b88b0692db0c24191940e833f03441268777105a2c4c59f8abf06e21d6c3f2819f15ee278c1ce90c912d9278e59f824d157e0dc43ad80d10fca22d445b896b12764fbc86a857512db0c2418889f913c62a720cfcb13167e2afc1b880d10fca112422085070a2a2c1c2c4819f0ae20e8c4b687c893131d2c416424d9312293c170824c9347112c220806f1616097a126cb3f0eee093459993e7073509363ad877701a2209c59b8715049925e606f8192849b03444138b3716261f941cd824d14f225e496d897116c623dc3a782a905ae26645c1820b13462b74289850d15ee4ca45834b83842e07c49f48a1e92f301bc125824f1d0d09361bc873d01a21f94038806f04f20b445c1894f12d61f1c3e4824d0ad215d444e89f901920e040c940d1a822066459d80d128262cfa068d1892822066459d8449087201bc068888905c20e0c527839b07764fa450f834b06a229e47f89403139e2cdc4bc872b15ee15942a680ad1f7e09247b940d1a82206640688b3aa313) (q (ReplayFast.packedGroup 6 0xf2c7598289077a17349cb8c508dc3042490c8f611c2a385c0a781c5039a05d41d783ad1ed2485c368859b1ece1b843f092b2a94b061470a8e17009a0424a51c213042a27f490b807b039652861bf825ca22304240e2817502e251ca329c45907a64444329549f872a40aaa4ec62508ee236aa4cc2390f0e4962a4bc3830fc1130e26c84c2a8bb1384a2e53b78f2e1e8c9db529f82664a7aa48c771060951a60b0852d0afd50de2ae850710514946177812f2139440604b818c898702642614e7983aa16fa73bc62b045a194272cc06d24a1341e27b91bc91c312d44708d069c9b189432846798b820f3a0c2d101030a50dc73b86791cf23964a348e4c8cf3396473b8679048e48247265437830a379c0458df2830b0614a1b8f18a8d3092c9045459a8b22322904c6c328d1096603592088203040412c52098a5a48242be5437830a50dc7799491220243e446485cf007651647835437830a525c20981d91c0e50daa4bd491030a44047a194971ea252647aa8d8f02063ab4a4dc0392929526602694938926524c8835497830a381c02684912512441c03e838b28e552562f994949b1f11d401f84590be65254000800300724a7475685270a5a3d3c76384e11b1d52562e386b108b22492a49c6c3048e51a47835491830a3d4a5c8cfd3124a2e4401c80e6a61f4c3c251548f8c4a5212932c2c124c9523646486970c99522e31590e7156224a400390ff04415226296889a99c333841358d5ea90f026c01a54858076173c11b8ab0a90707d46c2506788da11bc83354818b8e2cd2a3fc5e30f7a171c3c38b3ca8fb07c416d8357053951ee2f9943ca8f31f444185457807647b20c2c18528ad03c601e80f1012a02faa3bc4c5024e1542a39c21504260b2a897d12f1561519e2488f1ca8330514091515381a60b2a12cc29526250616228804d220251cc76a86c1030a3bac87c88c9221e221447494651e3a1244883824728da3bfa0c2d4730d82519c78b846d1daa44048a98247030a3c8431285f30d0e24dc49c88c311a251da0c2c6c11daa37c4228804d077e124c12b82591dfe01b4315807d042a0b2c43e81851d7e3c74a32941911c9454e026947922a63c82a3cc6c108a2441c2488f1d28ca239c47288c3119a51de9a5800124b551d6466909aa8e71b24880808b28e6091ca348ed2a8e701348808ed30d9251a412591531dc951c60a8855ea8db18ac1189162a8d3171c315822d28d2001c5585467a8ae516c880946d1daa3bac87c910f11d211443609466a8db4404a2d808b28d951be8bb93f4a8db3b4487c803b0b9e2324a2c8ed2a8d714a40999384a8d3494c5af8220a8cf51949378f1ca8cb11bc2ce84a2a8c70e1412e5461842a21f2a1ec6312879517e2c3882ca8bb0a5c9b3545b878a07f401f9270a8571234a155459846e5162873c22d21cd516643c92989f2714a47c954579dc6022c78f5101a202515670394539be2022c6f2545184961a22a27c9050d2e469a92cc6250d624962a26d2350b1d3e4e0968550830f09640c38f92a81f1244026940e8c9f08dc315864ea5070efc941544ba50a3c1aa23c8fd01014c3e98788e48c9f511c327544981163c5aa23cb5f22c504ae115812b05de4b5c45094168afb0584296857ca3b701ac29691db139d510e09b9442a88b025c0a29312a88713348e854418a6a0482946c5270b324a329ffc53b27fd193e2e782370c9d2c4e5948b1323fd50fe0458ed0a87b092c3435101a20250e2a1dc381076550e620284011e854406a1c840521db3c1c7a98f1904620744315910110f643b2a1cc3fd080a50de52c9435807e3bcaa19c92712511ec6996855f0f62126a996c563265a1582253c535094d491629a924483fb01bc026803f140d07be0fe81eea86309f414081fea85f056c9ff8156a5130154944542d886a111c33a542b8e8e1d2402c83faa85305ac090538188ce19c49c08676a84f47a48b591ba9cfb16542d08e7ca84b025407980e2a06316542d09030a8471734a10c1d12521507e3a383faa47b074491e520f88ce483aa0ec4670cde111c2ae526b886249aaa0dc4710d6a128aa0cc46f0a5a20ea928c5270c624942a0bc52d02c2044aa0ac28304fe048aa09c0d901a64c4a85dc59d0b4e42eaa08c491281f060403e47bf828605ac3df802300f950260a787b308ce14d42b15405812e051402182970189481629f9204a807013459053b3886a2bce2238676894f01bc5798147276503f60b684a701f950062488082a7ff025c09253fb886210fc33b53ef86fa237a9f4c73722694f9e37a87050bd147764fe91dca7c71d2406f82caa7bf0d8408c8368a7ab119c3d9814f22992c9623d8b249f7310147dc4dc98f8637229e6c72f0bd14a4601d9290a7371fac9ef41e5806e07928cdc0392335487e021921ea22708b4889510388b6440a851c06b214506263928188a6bf08ac9cd4325864a4d7a987c455261d4b3e16b92cea41b01b490652b188e24ac28e5c03b239544160969104968f1ac45a3402b8e3a00aa214c013085126ee01e89baa7970ba497251fd807647f27f8c4591fe142a601c90a8937f11744df47c787021f1a9c9c03d27254f261689400a5b30dc49f7456788f2159a965c37727a949fe22c927e94df0ddc53752c789264b62261c537098542c60b790b0a14304c48504ab188b2) (ReplayFast.packedGroup 6 0x231c42b84cd284e02440ae939f015d2bde029841115ed537687f9162a9b7014c2088b20a9b3104c112d1c10a45045608a800f0449535e297814d0abd535643180e8983f1e0c60f54d3888e159241fc481107d155e3c18556a9a3025ca67c13f017953363d984670ced4e063d99380a9970e0c35154c988364dba9c1c481081e4e0a95ac27d2569531e2e7946d149e4a62a62c54108992ac631285c70d562ac2a61c40f07ed39363c08e4c8ca7173c32954c18b36128aa5fc5c70c9952f623e883a804b131499d401d804a007403343f980a60fe28a4d14923d11ab631286ad0c9552ee0a694a2a973117c2b154a78c4a1aac325548d81fe053427094a6a1a7173ca4690f89c9b1ab472640fd8a6a4e640a6804300e214d4869809701f94ee63a1874510611f4e2458833105e1d543e9805b07ea4ee41fb41c78fc6071aa5bc43b086612b2082c10509ce148a446c4df111952d629a81490ac5511614b9444a39b117c8e654b3932a506a922c2ed248952c617793dca95f05442b054ad8c4a1aac87e54418286510297bc4cd0a4e4bdaa55c3af294b05040e35101812a4402a51c4e10ac1526e1be833f11bd525607f814d0ac2071c96180c0a927050c29a9428a91f025428146e181fe1384370548ba29e039a295c62f0a5620eaa42c20f0c0151fe39785eaa86b12dc2815421820651729edc10309c2148a99dc14f0ac14bbe1d793daa56b0b64165519ba21e515a4bfc6c112fd43b6294919a9627016424683f723fe083c589418587fa05de01f8a348007000c0bb83fd030a28d401f90ed1de54a76297895aa4fb0bbc96b4d8f809a01ea0bbc003030a31647a98f191b1e05dc7aa86250d625214a1a417782ee005c91d417782ee05ac7a88ec700d614b493e8f5508f64a0ca1a527d802e524a6c7c0031e323d4c6c781848537139c14d80c29b1f013490c8109146a3d442098f430d86524c7aa86251b1e521477951838c4a429a8add07325de46ea897c595222347a420e9072971f43e42e7823b171d41ce29484cd0262154273ed1830945338683285f320e530062969284972308e43c3864c971f1e1ca464b83849618c40e890ee9667131497548dd849618c485348918b9a08a4a104003880a000a428c8db126d0236036927c8007000c78f8185011a3c6c36092191e3a149c2378451077e126447392771dfd1efe2f9861c811b000c0c292191e3a11bc78f84510f7e3c84357818508a2000c78f92191e3a11bc3df8f210c4a04240ca8073011a214442e88dd1dd600fc44884131469237678f803b0b9e44ba448cf171e423c7c36f85c70be62e423dfd2191e3a37c46f983bf0926485c3df82151dfe3afc775806d0c5614b446e90f88dc3053405f449988de4ad2133c81904c104f65c191e880ef034415087330ac1000e133800300ee04f424c81850212099c90c8af9042e0afc03f85c707960ef436486df0dc22ccc1d7889095f3052c1d681cc827b01dc57c826726420914364818507960ef42e38c97027a1b7a57cc07704ce1b240c2921907960ef42e3813d0dbe1b8457c8b33075e0e9c4484b33a5ca338257cc185075a0ac4159826700ee171c1e583bd0d92061409e86df04ba338209ec04d09262b3c883815d02d6091c9048ea31e12509c75e4077830a042413386c92432114401f8a35082604f403b8af910e2383c6fb8e130b2a08e43c385c709462cc68c1864c95f30f2c37d87090e1a07f46fa947f1c1921c602694a28dff0dfc1da413d830a042410a821304ce1b2490c83cb027a052c14b931301820a0c27381c5039a27f41d786ff1c1e1b9473e85c70bc6369a09ec1850212099c1e58871027a1c3c37d870d03fa377470684eb0bc6171c2668af890e30f2c3a486f30e021d0c275851c827b013410a821313fa485c03d81cb074e0972001c267000604f424cc2452642099c36481852432013422883cb077a171c6458c75192e126420986df0926441c1238699291632747748f0b1e0a15c459990f8827b000c0c285430212099c364819507960c240a781cd075e0ef437285c716622e3c60080a301ce04f4438885a9b871d0c2904b31830a04240a781cd075a0ebc0e281750006099c364921907960ef437285c71b0a369c20994950b36388c4488e21242d22463f0846f0d9211446d38b311b86166c2b68efd25063daa370cef7291e3d8a001c1850212099c3649219007e28d420986e100ee000c0a6915b09c2063c04a80992222140c99d4003807e085451a841308a252544488001000600e46ef8ddd1d56444490b81431d6a3a74296929c9123526c11c803f0796529444886fb0e1a178ca54c2432861529655d862b1bdd22460268109042a084c36489fd00f6072c123839104ee2244461934aa92b48647098eb11e8e384401c9217292a3d8aa4dc03f042a28d42098f271bee37d48889217029a3cc4a4d8ea68dc301340c28109243201bc0a7945d038a07340ba817102d60ebc37286e10b8e52942cd8b1f1b4e07f40fd91110e020282a52ce231c4251ca370ce131c2251ca133c185294a3be437092191ec23d6c2ca846f08a2099c7598c5f1e9247f43678b8284cf48647b08f5b0a4e165422884cd23d2231c87d8551024e099c76692b382d6407a370d4a5030a042437082452566053489284e105c2529e2b093fd01814ace77c8f2f046a))))) (q (q (q (ReplayFast.packedGroup 6 0x111c92e51bd8ed611324bbc41512ed2a76026816b153a480a889c41314d1436e2b98f2c909317bc27687d1237a123c86d400d849211f40b2911324da21240068078aacb45e490881f1017931ae1d88c6aa2e3189423d9170a3bf11748ef512da0ea4e2c218912caac75514215554388ae22424dfc41720aa12044df86d7286d55061cc8f32a94f10fc3374045808a550a8fdc45d2a81236e02091fa8a8b171c3128459077e28fc46188db0a8a529aab0c039273d45e600d9178aabf09f416d89fca12b03ec0a581c2a0c3418484a86cd20b9418636186bf20c14c2e21a8431264e4c2c97f555d8d320e343ee555b86fe0e2c0e555599b9e446caaacdcf2aa9554eaac911b1b9e554aaacc7ef0fee1fa46b655578716098aaaac8031ba1373e40487f31b9d554e3f787e71ad1373e3ff8dceaaa30e2c9f1554f8fce1fc46ad554785c21bfaaa2c109083612bcaa382b505d2148c29084b726e64104254845d2a8a48640268b210a060fdc27586f725cd5516103954504b5077e43c81de992b552c64a554d846e3bbaaa5d54929fe3cf2aa4c5c70b9a3be264acc9518ea183c64c55478836081caa292e502ee096aaa2c37f0716465aaa1c41509ca109aa21c4572885550620a84a8a16b017485a54198a7e5062a9fc7a70ac554f6281851ca94744940a68b332586528aa9dd42f25b9042e038810aa86f014c84b83f6a3bf105c9b744e989d2535a00bc01700ba477c1ef53b78a5e46f43e884f7276e50daa9cc1810b1d54de83a9145081554d636a84acaa6725a43c55401809a5002a97c20d0b7617fa5c1c2291705311e4138fe8981f0b3c05582908bbf177c82a4bc3981e302c3f88bf8864b311c1928bc317760c345de4bc3863e0c4c5e1552daa5a54bc6ac87f71b6d54c611a8c60aa5f1fd44068d6eaa5b202440387ef1ab954ae021829703fd035606980d500f954a679480891e253b067958ea702623b02a91c6370b7d5476283851107e95426883838b00f9524e3b082f4a76300fc16d9473162e521a9a9c4670f4e4aea90ac4bf01b60282443c487095904564378887022941ce02682bb057207f412e8e118876441a6f0c059091a0fda599c14d01fe4852140d52b1baa01bca29828104fe09f4141804d243238445998ddd01f600f405e80350296053421d8df51c1a2b3c2ca81bd14ee2a6c1858abc9667514ca958dd524323844a49846f009a54246f095291bf202445998df5025e41cc1fe849f07fe37fc59493b102ba242c4338110a0e7514ca958dd5009a54246f08b331bea04bc8398e0d012254a46fc803924323844a49846f1be2385422883bf05760ae415782bd29ea548c177889b213a386c436886910d6124c442910f11d6441c9758247098a087c0e88de903fa539c221951c966741cc70695291bf200e4a958dd528a64864708846f1be2385422893530f663884368952d2982239c4618b33267554b6a9484051bf141cea948df90072514ca958dd524323844a49846f009a54246f084510b2a04c4266907325da23f41fe83ff12124ec46ff552b892e01cc9a854cf807a09f414180fb299d54a69cd849726a1549e01e90f4a9270aec15c82af057a09fc293852d1c1a524ca7b4fd7891e3f5aa92c2511c954eee037828105060f149dd54158286505295bc63508ce4adaa8cc22929e9542613f82832a114e6e03795189c9f1c84714d39b05193896714824b049e3892714ce290492393aa91c2bb05720abc15e94f5045637d2a8dc047047a546aa90c27f04fa09d453f830b154d547e2f181fe99ff0c8c1888cfe90ef21dc0ee551da5363882a8dc28104fa177c0ff4c2388ce308aa8cc04d2a15545e185898d12312f565ea8317178554163908270a82b14d4a0a5419812e0beca0c50b58b7217f2857d0af0b3242d2a56c1371e7151d622c950495632ac4a56800128ea24a27ddc06f09223eeaa8ac7830aa53eee2978aa90a5e119c27084c31faa1eb47dd520b9182482a984c4532612239c24c407785ba01daa59c4510b4652cc8f455138f4e119ca0ed41d255219ba958c453256149cea16929aa3ef06049ff46ad8efe1ab2499c45b00da24ca49cc62508ee1a1c49b893910fe23448fb9272aa23484ca66550f8082106451a550d88324142a85c3c30082281aa84c16b00fa10f40925507883229a2a82c4551e6d240e20d8902921f21bc4875501a14623f29d3c0410832540291ec631274e48f2a81c041082e240a3dfc4030f7d540607c8066a9ff172477754fd84623c0aa7dc231253115162a283cea13724dc49c88c311a20f4c000909aa25f1144897528989224a22a63c03b0462531aa7cceb51d9e509c7ae54f79bc6378416554f59bde37b416553cd879210cc2228675279a19caa79c5cd161553c62289422a9df3bcc1ff8ef0a9db168c2ca8ee0a9d7114422b8f4ea9d311c42378f62a67f515c2e6933e86d30da49ef8154a017106c80554e78d965302a52c16b294953962ac8676a9c7161c41853bd88ce4ef2925c467249553863d3882ea96b049408f814106014ef63d994b48f3f1e7c9de50bb8b4642ea855c5a52155450637e9140a9bf537c8908c46a9bf2e840918ba511be0c8c5da5115a22a323a26dc4db013202fa41fc14b0f66528a02dc40f0a7620fc4a5818300b503f60a680fca397012c8e542f982da0be4a20539fa3d2) (ReplayFast.packedGroup 6 0x36f208ecd8b070248ec8da8b9b01a20474218844f086a048409281c12546279c05a8023013e0ee43968737010627ac0ad929b08be2d5c41486a900ca14644bd888b0bde14fa4a0cf2f0d4b3e9c78f453f84860c64ac293330b8e14fc11c894119161a9464e453f8b8e3a9401c8925080a3c6218ccf291e26022c18c411d8a7e04724a0cc17183a0f34552453f83824a8c068853f1b791a960d285750b17409480080891f0514fe29a855c823b01dc6c58381058648ec8da8b9b01a20b7413e858b023a04849d682a12356008c04f843d0a7e4d8438987370106250403284a92b0a07c433b86e526661b7c3f2867b0b8e2f246028c03175a562c3528f1292832e6c6c583810242047416e858b05421cdc39680d1013e14fc161827d275a4d848d58077236a19bc4a083ab17863ccc121958b17523d041e680651789250641483b88c2f250430b4d9b8d62092c6204d999b3215242a58d9a9b3336642a68da880ef040c03b4d459ffe408c0448f8086333c4c79480891ef901de08483b91b160e0491d8b9b23560b74150873701a227ac39686f70df2049c03b93ad2b22047409092dd004601ec18c85030a32106c2fe9599266a04dc09d8ed68bfb561c7a74319886a10f4011812708260fdc48395850bfa07c498f93330b8e0c646a281af0a963b7a1f3cf711eee3e641f38fa901123f327cccf9901123ca27d4c3e7025e02247f64f779e263f140978fe49ee33eac7b880891e2604ec0998fa89ee30f9c7b881311eed3eae794813b02663eaaacccf1302763a92acbcf1302663afaacac431086a163aac9cf331e5a166c7944d8b85ba362a91dc2dd06fe362e1d98d8b2569360e12d923b04b902ce16e80b31b05564609380771b0d563e74c80871dc93b0621984430abd361e6c38ec0a9a7209c8aa4bc7886e534a5d4cba9178e0c6c5f748c5918a3ca25ffc57901dd179e1fc83f50916179a5fec7430e8a20a25f1cbe310ca3cba5f1c7830f0242425e1cbc317c620043f48bfe97c730444038bfc978b2f8c5e2831b174d56363ba87109a7f19742f14319991634fc5fa831919ad46d63a28383256935166a28c0319ca326c18cc219063137161e285fe9b1b040c150431986323c026c5c6f301fe0a824a0c9411b8a36343088d8a9b7b02d40ad4dbb9e7a3c941198f029b0f46d474e81331d5d360e15086f90141185e6c18d871b76185c6de4d878c1e18346df4d839b0e360c3058d849b8b184c30a8dc497672ecc3038baeab17300c5e4831b175956262a6854b15e92e6e16e837d17360eca5f9c6750bc52e7e6f38e0f027237da5cdc0ff2b112e665cc8b9b17e215e45ff4b9b8aea15cc5f94b9997362e642b88b9eab130b741be82a10dea0c02ac3cf1b01123a4aac2d3431e29560eac1905f0d5e416aac1c6c90d624232ac0c45b1e7155fe79e82391e49495e5d58bb50a8e2ea2445c50d07ee140a102c20904091a963af837725aa1a944b7822d24ad094e1b982690432094c17a88a511154c3e22a930eaafb2a842c4490f89da243a932d2651edd309602981091849077e0ef8836a80f0744a039298aacb0ba410b49cba2f2272cab246418a4e165422b84cd23d22304463910f136e43ec474854f0c821262933c45b24cd55ee2008b3eaaf31a6412e54d78c7a11329e0c5f31b5548e627094d6844314d491c401390fe49dc125801304410356249804d00fe019ca8480d5278122b646c910910761a5c460864b0a8e0f3a43bc1f127f90816102803486670744177833310ee22b2abbc6d7095d55d63b587daaa2f18ac9ce51e78db2479a806c4e5201953161df84571cb143de037849321ed502e09895609a3f347c1858d5a99e30b5ca0546538076194a619c6f50e0a17aa2deccf100ea30ca0ebc03303ae1c2c38285bd298948e61e29238873b0e747be52398902113250fc2d50e36545a2ddc20d0b76075a10fc1650492087a43dd4fb10f6439a3cdc3c3250e48e232bc79b0cae1eb450f557382e605e4a3955718c6a123c903556f88ca102aab6c16b159d55ae8aa8522aad32ccc270814d01e2136c28191550a3943261c083b495bb105c56e9054921f46ec48790c8aacf137c7ea4933809624ca56ec041084e135c08491fb11b64a3c56e48a1897612e4091421fa18a228410f425784ae21f29fec2db27f9554610395508f1f1e3c373879285530b7c154512984fa0b6c16550d586ea44a21d2c1f1279d0e861d282a70741322640d955c931b0b344c692c8990b22e445b885d1276039c86a80a306120a82610c32d063633d221fc43d087e1dd260ccc19190a306c2bc8c929833322460c8571184132262b985751911446e1868327063e34026e7d54f2236373c6b555539e5e4c8478944e9881a46fc284909707f1118e23184e8a2b7115c8ad554f8f82554aa9fc7f32a9d54d6233953eaa0b0c5ca8253bb890a54d2938d3bb24e11ab622d86ac9563100455853cd87864f32082c75302090a6e021829aa223115c888549589c2525224cc453093140c62d19030a41b0f049064a59a7762962876c45721d92d1e23f8b46929308a44a44c4785ca311a841c0972105303e3928c0ea9270ddca49550388be4dbaa12d39b2a054bee9cd92faa53b05e494e538f809e5092854c4572151390ea298e429ceb0a0473a524380e2490a877c06d21dd497623d938ea407)) (q (ReplayFast.packedGroup 6 0x39847138e531cae392c2008abe8e130abc15c8d8d1b321b641da86fb23821c2450687dd0576085c38193a5007e098c0308d9f1cc23c8c7138e571c962b4c2f982511b35367e15c82bb04c63894529ca531c3617cc6ff4a5394a6366e52a8a069b33363420d8a0d0dba363438182af05764e9410b82b904c636640fa8d9b1cc2389c72b8e4b0be6094461f4d9b83ea28343818e25187230fc3078c43104e20846cf4d99855e0aec10b803f295136369a88a0d05760abc839821699a309f4141952687e313ac1f84a0d9b1a38546cc84851b3637b46688de9007e47ec5064d9f84fe09f41b08c611be928366cf841100a628342544d9f9be237fc6fc8401241209246ea4cd19b321b5c6cd8d8d055e1bec7f4870d08564e6c34a85e31bd24e9421582472736013415c82af007e07f450694c92016106caa28a69077633447298e571c7a397c72d957b1c5d33466688df89b37076415782bb042d36666c68c179b32305c9a84d9998124d126c6c63f0daa362e1408e069ae72b045668cdd8c0e2b12668c5c719a22cbc66ac60f167133462e39209158239441cc8e3a9903000c9cd8e6492670f0423c8932982f000c9cd8e52982312148fd4c0980064e6c6fc4c058b0e0e3c06f87df0e0e140a3cdc5db0f352fde35087dc97eb08b46cd4bef9e2a08b47814bed810e3a225f5c0851e392fa61e383c30866158c2754bdd8eea27e2255c48309552f6e15f83ba978f0f0c21986750bd52ee65e3926084a71d841294bb786fe0eea5d4c12d1bcd0bd610c837305e92e7677a8f1b04523c2202fc10300bd275e1c187de80bf4f4c02f48a1870620741dd46559db252b475443758eea176205ccbdb1d923abc0948ede80c73b0c79c81311d51017e031851500bd01de950825e80bf042403b80630caa084c5ce834d01721ce402f83390a262edc95a8381114213ac828843517520dd2450c0b9114212ec5ed89d6976f1c045cc905509d52e7603b80630caa017c78d8e0f04264ad41d38c0317363b7a16ecf5b045a3c22031c10300c5065e7ad8f390b9e3bd2031c05f176e27ac16e8f390b8e018c03b834d0212017c16e8edf032e06940d78b9c832f2fd40cb8c2a80c72ee402f82dd1c1e018c13e83811e3651cc5ee4bb98212017c03b834d06960b7476f89eb176e2ee45eccbad035e322a5dcc5c71e710b7603b834d06960d3c16e8bd8954b3c8c77380851d350b765db8077069a0d3c16e864915490b76032810905ba01dc1a689eb069e2fa428c874917712fa678a8ed51d4a133409b8bee97b72f6c8b48e9e97b704dc0968e9c977309a45dc837f040e4ad25dccbeb17712f5e898823717b52ede02f806300ee0d2c1a6834f17ae2fdc5db8bd91eb52ede1d3834d069e385c7ad8f3d1d663c7c95a84cd04d2081c5f58bb697af019402f806300ee0d344f582dd1dc63d6c79e8eb3099a04dc5f48bed17ad300e1c0837f1b1d2fde032938a97db18545f642dd85ba1cb408182a30e8601dc13e9155075251ca5f5cbeb19ba152466a4beb8a9a152c6684be180064cca552cd9915492f6692b8be117b232425f0c54d0a9631ea5eecf5b046e3bd25edc22d1dd12f662a48c80978b11242218034832301341bf808282433bbca7e8f3c80bf01dc1a6834f0ac21954109810900ee0d341a785610caa02e426a81210892110c29a80a100bd048603b834d069e158405c84d509ba14248da865500c60ce413e8563086210e4219845f0b122f140918121005e0e040c893b100063954733808b1c7d2f160508375886610e402fc03f00be4872031c10305ba01dc031827d069e0ce41a6834b236a0dd45e2838100ca01dc1a7834b0ce2534c19c834d00c64ecc0908af313c62f6401f805f03d200d490a80a1097614625ecc2dd042d2f262308254978b0d3c1a58671256a0eec5e1c6d91733379c6f9808b1c150dd69d993fb037e0e9c07a80fb159e04841ba8e130e922e64a7b8df31bbe4d5c09894b91c1d2bce21c844b0ced278e21984450ced25ee5cd8f1a86eb4fecaca8af30b1d018e0318375042619521bac077069e0d2c33893fb057e081c1049107069a0b74105938112f6278c109806507c20fdc1ba83bb0da61b6479c8d45035e2e6c67090330b9a36925cdc0851d250dd6032821300ee0d3c1a5834d05ba0ce40df80fb05461be45cd843506ea2ea609080a097374fec3388677095218d49c649e380ca25ec15f820b04120f8403b834f06964fec1fb867129a60d349c08b9b0db256145d489e317c22f743038bda93c7127c4f14ba997f62fd430a8bd897370b747fc497b80ee0d2c1a6834f0ce2082c03294d307c22e6c4bd8aa4973708241058077069e0d2c9fd806507ee081c883867129a6084c15f82dd02120eec36c8d992b0a1734a778b9b1afe15346b94b9b8a9615246d086071b3d2a966018be90a8e2fd24bdc97b154a151c5fd860717ed2a965f6860717d525ee604860718210dd621c8433040901de16e8077057e04241d942f7821a29ba138c37505ed04762ba837b27d9034618e8270816745ec2d5407785ba25ec068811d016601dc4ebc2dd042e018c02f806503f207a44e189c50c2a27644eb8034938b274400c80349387270c4e2803493cf10ec9da497b8e5a363229fcf130b223cba08ec1c127f103466c583811736034408e8437088e04840e092a30aba) (q (ReplayFast.packedGroup 6 0x25cc4c685ad122a244442e896b0f920a9c155837101da2dba4c6cb71189e319c63d80ab131925ce6498c83195a328451c854719c10de620d8303095e1b643f280df0576335c08491791b86551436d8195092e148c25b937323f6410425490f909d610cc28180a3007a29a42b4816f0faa161c1028b1728e644a45088c6b105a052c6588245223e1d64998897306f232ac62b8c7318c628e450f43798f924b2c1bc8c3492e725c44b9885d122e039c2d68b70947331141358c728607037c20d84af057604248bc8dc32a8a1b6c56e91c10a4612dc9b98bc921f241042548c050a0613ac219816f02f200f45349473040a2c5c36e912905c228e405e87b502960c0c122935926623ccc6548f70a1f32cdc62f84ea844b335c15f82b905860b040e58f6f070640cc87c86f9096e089287cc50326e6163a819c51b152614827f8c37d070e465a6e1c7491b8537fe7828b470212106cab18ec51d1e3fc46ff8f350082477c06e81929fe33c5c124815d057e0ac40bc83811e8e073423e852d1fe221ac42580790092019c804c03f042d3fc60938111022602441778eab02963c9a6ffce031bfe3fc410a803f21853fc67478f1704923bc4a638f4908c24dbc4d38c3b83260b1410b4b478836335c08491792ac63a3caa28e031bfe3fc40b7816902da3d1ca398ef11e2e40245a38f4d2066048c7828143028209241148f45047e30ea819cf4d1e2e05bc7a3816d0232073417083b5067e0ceca5c8f051e8a09241148c3b8b2e30ea7f8c41b19ae12bc08491792ac63a3caa28e031bfe072c0e2910b024a05041be8f17162e0ed446d80670dae1b6479a803f1e963d241229549077a4c841278c3c99af10f49bc4b47883612bc08495451c0637fc36b86d91e962d1c10a803f0426019c0278b1702da3dba5a3cf351e9211642e3824f08fa01a477883bd25063fc466b856d1252249c5a3500982d63a3c0b681690212380c6ff8041083202247a1845d084e12a446d84d726e63df458b4ff98c6a119c249931713f2126c87b4fed8f520a5c11e939499cb081c6724fe5847a19c27d5c23d2a213ea66d78db10ffe355a7d3c4130bee4e8a7ccc693105936e62e689248f634cb43d884d50f3d36de3a4874707e535766db8db90ffe35727c1c0ad051d3df617382e90a41196632c866908993dde1b08c611e2532a66548c710fce31ba654c7f30fda32a27b8ccad18e61ffc6554bb98f662ee274ed2872ae1398622888909cbf17cc52a4e5b847a54aa72bc4011a9d39463ca87a113f1393e3ce87af13f1392e36a86748c97231c87d88c90d2e04ec3c38555085a192a71fc733054136861148da0972f024429484cd23d2230446390df10ae43ec97c42ff972e0bfc5d14e3d8b9a4a626a7c62b045a2aea05ac0b52759222e06b888a9a6f353c63a830d1a6d38ee202897e9c5f149c6c548ad877e114c4564e2988a6165429391089c4f08dc78947dd903a1f72138c75f04e10ede1a883b69c4b542412e4e1baa1206326f4c41f29ba21ca2fcc2492411017602e85f907ed36f620c80d49b53114c8c984a29b4b17cc6d0c24b247924e62f9824b1271367e3c390d29b37014c8894d9988ba41542da95369b1b4c1403e4d8b80d252f2677d18f27e92ffe1c68763257209843dc92b70f6d23ce38c8bff11e61d3a676c2e51fd133ae1c591b699cf15c496c88f909e933961c5915299c71c84191828c99bf303c8a792c099a701041024ccd836a127c9714ccb836e0dc43fc80e90f9225ac42c46ed8e4e0d7433590090bc51b9e37386ed09a513ce1ad915e8967216442f912711ae13cc20384b3079613aa662c57906f62ffc9f688f991f225ca661c72d27a132fe08c82fe997b1cb416f82a281c3038499c4cbb869e208c1da4cb3816a0d34396924c8343032c0d092c081d7033425a80ab09e645440754cb1869247623c6c71f051e226442188f112d2134c376878c988755d48d98674987308ac96b4ad3817e030c14b8156959755147ad89bf274a2bdca6d8c251e7a3de484b84f91d6600fc37b84cd2a9213ac6694abf88e611c474c4a5382960d8a506c06d0c6211dc4714653846607442e7862b08b243e432981e311920c5ca8b464187fe1902384c2bb20891c0e3e88aca857b553caac8d7085770aec15c82af057a1c0ca7a8e150e1208b46f847038e1237c46f6822b1bea0ae415d8a53141a1b5412e87030d52386c6f4951b1bf24e942158dff1baa11dc2f9804b24b6234ca1e4a538e120aec15c82af057a54646f84a0d8c7e362a391c04b12a51c265068d8d05721c2415d825d08551c266c68a0d0e060abc15d93a5042e00fc15c82630e12018455f8a528e131c2415d8a0d0572098c3918abf9c4a3984a928e268e470abc15d8217141a1c0c6c686fb157e1b743918ad31872332c66381f519892b4e5698cb10c1e310c0fa8ce2996330fc0fa8cde95a7182430a8cea8e470c240ec827f04fa209c410881b06c207d465d8ad30c1232cc65f8cef19da336416687231c512b4e65e8ce519ae339c5698cb0997732bc65d8ccf199a330c569c2cd1c9d2afe36c91c115a51c266c68a0d0e060abc15d93a5042e0ae413186fb1b321b642ef91c10e122afc7128ad395a6366c61c8ccb0cc233163038cc49b3718243078c430cc2338a569ccc7187e33ac330861519bd2afe15d82b904c6) (ReplayFast.packedGroup 6 0x253477c4225884e042420d8dc306ea442c25782bb09ee089458b88db00ce00fc0e28217041614fc79e83790962053c8988b9d1e923c3477c84012a8514fe084841b06ea442c25781cb1b860aec27b8225162e019c01f8217058a236c0e2846117921b649b79033076a140c1a883550df21c2c2f493fa8963042420d8375221612bc0e58dc3057613dc1128b1700ce00fc10b820b084e236c59081c52a8a558c1de8f3d04820de40a783af069a0d5481984b10a0e552429f44278212106c6e18375221612bc15d84f7044a2c5c46d8067007e18fc5eb842689ef0dd488593a5184a082c80444278c7e04241ba81c5083612bc0e5910b0576370caa29563044a2c5c5908067007e090421384850dae410481983b5042e0d341aa820b0b0e141c27b45878c7e0ef4120954b0a7f31f464d8c8b16e6314461e8c1d0a8e02ac03a8f7289ef18fc258c3bd1929109e20d84af02120dd41128fd3084e0de620d810922f212bc66b8375039607148858dc305762c5c590837900ce00fc258801d02b23fac1da912108be209441387750aba0ef429084b709be16fc38844278212072c1d786dc86f34c040a094b5076a1c1c37a882709d6148a1bac41b095e0aec66b81091b86558c153851b1efa1484819872b1042209c36c81cd09ee03741ba84270b0e085c15f819302822f5c1bc853e8b0f0a9c1ba8427083604247be84af0a4240cc06e8cd709ee209c0e6812715ee1b5c7e986d91042146c3958aa102ba0aec258801d1b86558ca398ff102da1dd42c385bf0e22135426c87d50db622f43528a1f0db522f61538af71bfd1b6eac08ec31e063cec78a800d1d191a9655884011f5e3f9c7ef80391a9d161e20d8109095e0aec1538f7d0a4240cc06e8dc328e63fc41ba8427104e1b6441081f903ea0d842598c610a7f0a9c1ba8427083612bc08490330dae2bdc6ff8f3115623c92259c53f047231521bac41b021212bc819852110422a847be851b057612c466b91791b861b6c1e1804120aa236c26b8205162e085c7f88374884f106c08482a71efa12bc290903301ba2bdc36b8fd30db2209c410851b0e560aec258801d1b8612cc797842706f216fc7f883bd03ea07e43528c6081bb0b1480480dc89ef120cabe44b3883612bc08482a720661b6457b8521104e0734093814f0282052c27b8f48884f106c2578109054e2bdc81986d71fa61b643f28521104e208428d872b15423df415d84b119ae370caa28195092e3cbc1bc8ff102f21dd438891d509aa13642f182a1084e161c45e830b059a34f46a38d39170225b41f480cd096522f66b08d530c1235922c3cd111a02348c65a8d1b16fe0b4c13d873f040609ac45e4427884e161c1888d0b1a0a1824686458799f233dc67a8cfb16f6340c67e83e9019a339a213c317064634d46968d2f196e34ac341857121790de60e69473226a091465f9358854f057420d84af057612c40848dc32a8a037c15386f90dee4dcc8208bc906f2241c12084270a0626740b785870d4e1b743a885230e721cc4273882d037a0ebc9988f2f1b0e0bfc5da83171741109e084841b01be12bc15d8dc3054e1be41bc86f712e64dcc5e48241120e410437a93a518be26347bc90cf272e4cc42138f2f0dae0b843dd8c60920f106c0848dc3095e0aec15386f906f2037c9b98bc90dee12c4aa28973120e2634281899d0b0e1a9c36e875125dd263606f841b095e0aec0849563274a49bc867897905c205040e64973857e277a483c2a70dea0424aa2841b01be1be49b98bc91b8612bc15d8379084e09045eb90410dee241c9d28c5f1ef21a4c86793970dae0ba417087bb1eee4d6451c8ca91e65241e06f82a70df24dcc5e4841b0212370c25782bb06f247ec1de9545096209045eb90410dee140c4ce816f0b0e1a9c36e87510a46139c6c3815917662eb2213cff106010de606f803f28e630940bc85028607010421342a78836335c18183790a0e12bc410898d15ba0a9c41387550db21b5c06f95452ac625cc483845d1e3e3a5c7b38f3d049e2b2c7e98f49080217cc663490795ba106c25783030db2037c36b83790eaa141c4108827054e335c4c689731e5e5514ab189071fa61a941218f491e3e3a5c7b38f0d049217cc61f498d88be15724b9c109039a049c0ae841b22f2558c5a3803d217e0114a6d80c3032637fc9e781f903e23fc44b9853f1b76171c2008d3692e70f044c689731e763c0c79c847516dd2d1e08481cd083612bc15d8dc30542056408c816d28e6433c58b824326624e9446d9359168e3c941de8972801b14b40064b6f8a52116c9c2926d1e2609247cb4add854e0424181841b095e0de441381cd024e141c3aa86d90dae037c0ae95630282052c0a78193057e085c01f8c25084e1f546ff84f7131a287c79d8f031e723a3478a95810a52003250fcab10b8e3d748768eb4931b3b0c5588ece92e710042e38c748fab04240e681271bfe1f5427bcf5b1e7a3b3427b8eb28fab2fbc3ea822d1d7a3a8c27b8f088fab3c6c75f8ea509ef1004ab042a782120c0c20d84af06f2209c0e6881b1042141c3aa86d90dae1f9406f82bb0962335c00e8dc32a8a558c0ca84970ad2477c241926f26de540c0b787d509ee3f4c2279473162e0ef459085bf0546056438883090eb21dd41a282a717ae37fc79e8ef91d2e472c7b342a7989a)))) (q (q (ReplayFast.packedGroup 6 0x1e3c4b38917094216ba068c0d3170e0b3c06840d781a62e1c0da8d8080ab0c2402a82871046365c06b8d19062e34ec1be8a5c81af0a1c4118d970612015417293cf07660df469d831b03e231e202ac0d300aa346401580dd19d9015602a80d725864f3c6cb834d17ca152c6c040d781a607dc13e874300ce084c0278a1122a901560158ced032a034c5c3802b0fca208c41383af1b2e36046c98973094216bc48a885d00aa2f941978d1901ae45ca02ac7e5032a36044138d93094216bc48a885d075e25cc4118d97095e034c5c38743037a30a40798cc31a320c5c0d08d3b1aea01542838d770b1a15cc83540f3832a035e05180e680ab09fc1d5826d199e081c5088d8300aa096a069c0d3037e30a40e08be51b02143c28a80f71aee35d402f819f1a3223d4477818881a736040d38d191966017c5f280d301ae30a42c68d770ae6066c28a80f31aea46ac2a485612059069e0d38287805633b20d3c02b188e0a1c4118d97054e25cc4118d97054e1c843f2802b188e364c6c0850f0a2a35dc6ba84b50a8e134c47889670f26541432381a71a750a1e28a802b050e0bae4118cec850f35d40568be50e4a365c17582870056311c4b98d971aea36042a382e506a20cf463c8d3b0ebe0cc46c486490f22257c451912b199e0dfc1dd88271b2612bc33884a104e641b2198cc791b2e35d46c085470056311c9478d93095e1284323827320da49cc83442eb9aea02b45f2802b05d636246238331051225cc068928e866300ac6238d931b0220046ba85470e4a0a9c146884312d2541469d833d12e50bae6ba8725005633b43f2882701a2364c6c086430a8e0bac153878f26360a32175c28912e50a9e1848317065e34ec5f2837d1151069e19d8c7880571cb468c872b1aea1c9c6cb87510056069c6aa82a706120c5c69d837d12fd069e3968d1900562e1c167872b1aea02ac3938d97064636042a388050f1900ae3a8872d1a321cac6ba87271b2e143c6c08d77068a30a40cf88fb22ba00ac6aa82cd06de0c8c17581a7073d00ae3958d750e5a34641a28c290e4e365c3a88d810a8e143c6bb8713131a48dc0568be5033e23d445291470ae616343948d8911760704667833100564efc63c4331850e3cb49df8330868b1d443a983451aaa0e040df83ba868b1cac6ba83b70a1e35dc25a87410e4e365c3a88d810a8e1cb468c82790e52362438982cd06460bac6718f7b1f063ccc63c8be5068a34ec3af85c514450ede2878d77096a1c9c6cb8d810a8e1d4c3968d190e261bec3a188931132210c45188f112d206242688be5076e339466743b7876e1d443968d190e4e365c1c083871aaa34ec1759504876f1d4c3a887291b121cb468c87271b2e0edc6aa832305d6171c3c743b783761f1c1db830906630cf41988c78854f1cb468c8d970e3e0b945c380ab059e0a3c44c8843108223c44b489cb18520e044ef8d810a8e1b9c3c68791100218fc6c986e5054e0eea4efc4c50a35272e3968d19034236024c6c0cb019e2e1c2878d769177455468c874306fe0b9467686fb0e5635d410383bb0596085c07a81950192076466f8b8685d70bac4308d81100a365a41ec0cd107921de238930e8683033466f432b82320e1c658431586b221da150c345197d05a6135836d074503766c087e5032a2e1c16780dd1b2a4fd44ab8959108245743b380ed01ce30a40538be5037a355486b8309143d0376150955b040e1d0c174832b039605a415d80dd059505a60e581cd1aaa2e1c16787e5032a364c417831504ea35dc6f880cd059603b40b48841196222ec48c8d3a86571d0c1d78823104e25cc6cb8317065e34ec5f2827f131a2c5c6c14315872209d40e58df127c50a863f28195170e333c4e583151aaa0734169826b06da0e8c45c8b6310ba0a8468c93f51b2a03b407380cd015635dc2838d7485431f946aa82d304d60db41d188b5114622e442e832b05b6365c416872d01ce028ca3e82a118f20c241a08331a25634ea195c35b10ee4afc7898c79061a34ea18ac2e1075606f41d78be5062a31e41348f131be237cc1958331162e34646cb8b212355272e66787e5032a2e1c61481c50396277c6c780cb00ea34644e592c5104e35d46ca81b105ae464250fc1bd1aaa0c2c1918d3b257e365a4efcccf0fca06545c382cf1852072c6c780cb00ea272c4138d9523224fd24e5cd811b2612bc13684a11f190c564e589df1a320c544e58be5170e277c8b28d1893bf07c49cb49cb807a272a4bfc2e107690c565f28309062a0c841978d3b12fe35524c6c309197d22a60e08fac81a31f941848827104636046c98d970e42034463c86471152277c6678be5067a34ec3af878b12ca299414681d927950346390830906a20cec5f28d3b0a9603444b28a6527e63e0c053898c91531c84184864713be2f9419e8d3b22561d7c454953293bf152c98e80a7015a26365c385151ae925fe9f78d9692e7364c6c084af23912536947867081071c6c3f8946f051d015e02b8082920f0b3c9f948bd815a02a44c340b381661d3a41ec71b1079223e16c834b07691f56522943a8df31a7410786a28db704dc09c8ea68d4b11941ee45bfaa5e17fc1e480348b0f42442e4903a8a7f00ec315823112fd13de78a82250963021476c44278856081c59643798492093c8254277911e09da1bacbd71e1a) (ReplayFast.packedGroup 6 0x2d2c3ee8b4d0fd62c623eec2911696210c1e1802708762a945628ced07061bd43ee8c89220e1b54ac24aa5992a291248ecb490c222cba421ca4510861b3448e4613888a0f2421d83c50c2524761e18f149087318c148c29118f2247452282911796210c63c85ef088a0f0c21d8ae70d9a1b2c3058e53196a416c5668b39163a1a8417083b5040e2a940fa821695cf29141488bcb108631e42f7863f07862cd45a88ac90c1e0b845738bf716e20a0420d8e6497ef29142228433078610ec33a8b5503ea1f9c9f3821716b20afc1038bf69797111421d931718f92dc63358a2b0e5e11141e1843b078a393c4fc8c572a8e1da43a98b5914ae31ec5534843852231e41488843123b181c3028b5090870e44522884307860f1c5a88bb316721b345e5866b1ca639545b84843948a20244058b1e86f31d143b189f8852332dc14889e31fba0de42e98427078609bc78a45d3959a181c5604379996e0a444f183790066007c0ff85ef069e33d46544291996e29143328ca106f207c411e8665078633541488b5d15060c8c792429199aa199465b8a45052216c659e880516290a468e0871319aa333c371837903e219940ec8cb70c7e0f0c013843b0c1216c42e9891d108633941484cf997b629b4671c2cd19c50a468e0872b0e2629141488bdb0fda2bba148ca450a2e30a41668ce305222c0405589a899ab17bc1bc823d199e1b8c67a81f103b232dc5668ac10c1216c466a4cf5aa8e3fac4f34cd58c7e111421d91c10e261cac2e9891d108633548e195470d4d33565358ab5156e303c28b898e999f0de411e8cb7148a1b5465a8ca3072a106c67c822507712f6e59e860915d90de665b8bdb199e1b541bc4ca18c0e2c543fe8b3c884f28bc3038a2086f332d41e18ca1084e27b41bc8a510c0e296a667ccb717b60aec52283c3004e10ec3718ccf0c0e33545669585220e1a649728b61056e1fb45ae86651c9e339c5174cd587863352667c6e3148a0f0c59c8ccf15823356170821700fe5612667c2bb07861ffc3f98b3d168219943a28a211c9e339a641c44508762ede14382e1176e1a9a56fcc8319aa2b7a641c60919052f6e65b8a4505d2085c66786d5044a106c65a8bdb19ea0e6467ccac10c122ad267ac3c3078a403c2f99018999f0ba49728cce996f32a436a928f0cba0f0c013843b196e1a645228cf519ef2d745b087eb164533d65228cf516ca1fc45934cf5948a1f9c3fe8b2a98ab315450a4ce79e4a3c5411a8eee99cb1a6465b4ccf8786009c21d8cb7a20e56121bcc24b06f132d61e183c520be17cc82c4cb3946628bc3fe8a1c99530f0c1e28f350be63cfa651c3c3078a41e42f9907c99430f0c1e290470be6412a64dc7fd163132564028b189907181c5754c7d878a0f242fd83c31cc639b42f986b3168931ee10c8683209531e61748c75888a10cc4308fe90e5219ba157c2af0df63fa2631c3c9078a26745a24c57888a10cc1e4802d087612943b19198989b31345a54c55945e183c5124c4d96921ffc5624c45900a2c8a61fc76317952ece5d98b5516a21ffc5644c3d987a2c8c59387fb163d30f661e8b55100e2d7261ec8010ffa2d4261ac76317962d643f98b50985329dc3fc8a8a983b28dc51587ef145d2f962d28abc97972f2c3fb880916c12f563f78a6297972b543f78acc97672ecc56887fb15992ece404880316b92e1e4048b2296e34f343b19390954b11142198e4f1c95291600f8a4516e2388c710890315492e061708bb696ff02147914b7b803e009c0334b73888610ec2c74b71948a3d5c5b7cf2301163b9a5a7c73905492d1e5968a13062629aa596c30d0616282a574c98f061a260a572c0891d05077600781dc95bb260c4d980a7141529165228f229597022474d433385de0744199826b03ba4f744394aa18ad2140a522c3c3148a3d0253ad34d093129161128f57004e10ec22884050112388c7108e9b00fa54240b894731dfa22447884a39825e115c01c8b9694471cbc2f14a1f892201bc29c94d68f3711943cd4a1b847208cc82149cb98b251d479e498d819a0b5c8d7874e92e70ad450d49699e9e3b7c0458f1a92cf3b1c75681311e9d257e6ab826b19b523c65ea830b06462f2a477c0710a6a308a45dd2e101cd155e01f8c24850716842ab409f8506027c9c848a98096496a1e8c4570a4e165c1e8479388de53023c7d4eb1ea23d3c75685270b2e13341e8478d88de539a0d3c6cb1e4503ce0d380f3027204d475747538df246a434e46e78a6e4e4236dc6db0dce324c3f78c8e86f3417c1bc8f9c8a331d0c28c46e78fea201c65546db9946329c3f88c8c8c270afc2ff8b1c8b8b3a7423283de8b1b345c3058d128ac300642b086130c222ba22b0cae50c2a2d3a287c3bf08a2238a269c477213113461738ce4876f1d8c39388150f6d0dbe2b8896b224e4fb41559328868b156c8e34331870206f41d942a78156241a143c2e114e907de1a7882505b21bfa0d3c0f31d3e04ec76f41a18ed21ef20cfcff5204e40442fc8f7e83371ca42f141919d4a04dc78d418994be1ffc52d40f78e2a4af43a782ab232103ce76b86db1e550376038804f290d035e29d84912a71034e1c0819081a306d407640558e2a1ff43a7402b805633b402a882712e6035c6c088271b26208c6cb87e500aa034468c834d06962f9463c854b0c8e)) (q (ReplayFast.packedGroup 6 0x326e1e18ea8987f0f0c0314bdb82a2049c760477993d202b44f94613960602b454543898e661da41a187b685eb049c22184330786007c0188d1316461d143b185b1057627e439887330abe031457e8a830a9206260568fca82a32f6c650815103b230fc3098ce506960a4452283c9078634042f186f50e5e2ecc79e8d0515062d7464d87810ef2338caae88930312228c0fa8a2f05ea2aac91a838902920c1a682c2910786291468083c90bc61cbc61f81510ffe07d46824d0197b60544019801f03fe33941488d011a1b0d741214d019942345a61ac89f14892f6e14883c3148a32846728c3f18fa3cf40a881f903e234143ff8b390c9228ba0cdc3c90786066a212cd0d101a1fdc59543578066007c61a41518c2633942128357279e054465e4357884a30fc6728291148a0f0c1ab87ff18fa2f6c6804c7d948a0d6c68c4357884a3394148835718f9346639991871a250d5e1e18357024228ba63eca45187e10943098ce507864e5c0a68c7c884b32842128d17948a227c61f4425994230fc5228425170f16c45c38b1e8b6320344058b50884b291461f8ca119ca184c68987450ab616c414883c9078e0aec3cf8d1710162a0c21281db048a28ba212cd1308660f0c81a839706163fbc55592ab0849345e59183c9078a26743038b189a27344c59587f31645344e40587f916c132867ee8ca09a1b2d643fc8b1e9a170abc3cf4cd5900a200c58f45b1987e184c1488a450b620f241e18cd528fe33f658a880b167133561e483c70e8633f458a880d0ff22cd466a8b408b6330fc52285b105220f0c1de4ce78fe22b5261fc291187e10cc21d82550dc930fe309834b052229145648ce715a20d2c61f4ce787920f0c1e38abd0fea201c56a8acd0e8a0edc6fc879e99472b041e483c5133a3372650c613088610cc549855c987f291456488011579184e672834b052229141e18033003e184c6508ad10f760d6c1ae8ca303fe1cbc8b3928f0f6a30fc5644ca38696328456882910f760d746738a1299433284522834b188a2b32650c3c305220f240cd829119420d2c5608bf70dca182420d8ab499430d2c6518ac8986b4a3c0ff46138c26291414883c31e7a1dfc79c461399ca0d2c1488a45078600cc00f861319421eec1ad835d1a1607fc3979167186a1ed2685c2910f760d7452283c3024228bc4058a1c9943184c6508a449a0b0a441e18ccf1465340e1c68699244d34060908a3297b70d5c12246138c262f6a67ec3c9078633f25edc29107920f0c0cd9155164e29141e483c5101a1fe45aa8b652382267437a872b1696322452f8d010a2e2f6a680cb01150e0f0c00f80311352030c055826b1f8133f639485ea8c2733941488a450f76184c3fb835b06ba00cc00f872719fa07fc6738e391455339e1e181208c27339414887bb06b60d74019801f0e4e33f40ff87b50ec60f0c51b8a8b19ce2d04322861299fb0f241e185e299cf1c9c14887b50ec638e45ac4ce586960a4452289c119ca339c4ec89cd100a1fe44ee89e10e4e1d8c3da4ce7869627046738a4499ef068c03a8e8299cb0d2c4e08a4519ca2764673c80b139933961a589c119660a4452283c9078e1d0c4e6880d0ff227544f08cd585761e7c1db4cb3888610cc2b14be988861cac5f44bef948a007c01880bd018a145461e4903888a10ec430c37f2995184e0ed903c8b0f190c510434b8522291422183c30062184c2c388611e7a240c3728cd517de0d2c19d83530246110ca5c83c3003e00c465990f500c532ce4ee89d90ffa27325f7c29107863cf45f78a450c26161c4308cb307920f144ce83c907862894213936922cd33561e1835106aa2fbc659490387860a444308f150dca0aec1e18ed91bf6007c04289031d19218614883c310c2328c5158ccf97de3cf2651c291148a0f0c35f8f3c90c3161c3098a4506a630f22c3c6130522291422184330786007c018915519da0b94430872b0b0e0d4419d8565024603140318ca3296e333c4ea4ca385220f241e286e50dba26741128c828b0f33b4394915505220f0c019801f03fe04848aa8ced0e5200cc00f81ff05ca21845198a2119da1cac172886105222914221843307863cf43bf855d0b0d184e1488ca30c2531ee1e483c518f5328e1e483c5133a33d436e4843945e182c512461385220f0c8308a450876184c6518b550f760cdcac295471085328e1e187811e79184e14883c320c20f241e282b30bfe2d14651861312fd333e35f86cb211532de59a864916a932a667b8ca916561f9c5934ca98fe21ff45b24aa5954a2d943fc8b26913f227c650cb5d10162c9a64dcb610fda2d72130c38f04c13256520827514ad31f663e90530732401a63ec395072e3fea631c2811cc931163fe8abc913f1ffc6224843804e38423eec38d244d0a4614887dd1086227a5e5c99d15c5227e1e483c5133a2d22421c8431796197433282bb0522111421983c90066007c016843b078a227c3a28763094a393c8af81ff18c631ee34985fa98c70f0c6738a24913f0aec5228c570fe61fc45fb8b1907920f143a385ff1c9e0ace159889e98af0f241e2899d16992fde1e483c5133a2b125e5c7dd052229145b88b4919362d2a597c3c9078a26745974b7187920f144ce47dd87920f144ce87dc95cf2b4456a87eb15792a9640287ed16551f767ee8291148a) (q (ReplayFast.packedGroup 6 0x26e44e289bd138e1c843af8547079a1e444e189650a2e2994153897c821f10cc21d83c50a963b241ab84a91d5e0a447a78f45037e0ffc3bc810f15210d5e28b82911d5d0c3e5f489cd061e5624757431d844a1b9210cc4430866053c2b1419780ee4a3c4f18219069a052c1ab8375143a288418e8a170a8e0f0c0cb431d87860f1c39584ea843306ac03b928f13c608648aa8366843300c418e835706ea28dc65082f4831301dc0c48a450e761114219867504320dd239dca1d100228aa0c4c07705ca0ed4221843306a2223c2b18bef17d20b940908a4519da31d4394873b100227540c48b352b12171c7e8473b963e27341878b152b12190c7e846ef888610ec0b9849c865f2d644008b2a843345541ab4077948a01dc3fe81b704322af2138c73b05ae03b442c91270dde227210cca4500ee1ff42218027087600c4138832f195230f44e681bd13ee01f4092918b1536293403a87e91eea3e1c10c82ef143a0d4478947e984d228741a88fea867319840fa83bc865f291465489cd067a48d2138ca4500ee1ff42218031024e09c418e8ca914ee0cbc41e811f05e90c761be82d906720ed2138ca4500ee1ff454d8031024e110c0918271148a32a418e8a4500ee1ff4013843b0706223c61e8a77107a01f43f4918b149920f61688195078a06fc6028997107a2c123f4c9f70e3b043c03a8e8084e3291403b87fd143a29146548c3d0caa291403b87fd1a06293203bc1ab036e11142198acd16c20e0c13882d9111e0ed45178339155601dc5a886750c8e09cc78f4077804e195452d869900ee4fc232ac26904323bfa138c1b7159a06ac5b08a45187a09c41848fea84e329140db8acd03562d845418c3d0e4209c432a89a5059e241c530828d0146029c57e81d913b23fac222843307860f1c1a8814f145e13ac1ba87350ced195659181b7159a06ac5b08443086600c40df81c113fe047c4ec85630a960bd4555810f1d910bd61c191a484e306dc56681ab16c20e0c22180311126228c17a89a5037e07044ff811f13b209c48d28aaa85eb06ac5b083c505ea032c06689ff180a2c3217ac89910822a0c16791a0835729143e081ab195109e6222844305860df45ee41ab948a06ac13c87e90fd62c7a13ccb550fea2c9a0d5c7c1148a110c219801f087600c40d582790a2e14444d4850b164e4554580855d161e162454380c30ae2033405582cf128e3f3c47d85a529a909e694781ab10ca2bb20d5d28f148a1fac58a875b148a1fac39e81210e3a06ac28b8511132e142c8aa8af5160a09e453b41ab948a1fac0d582f515ea1cac62342f5948a1fac09083cd15b509e625a82790b9a170c9958c0e83571f040d58a44836f29141c881b70f8206aa0dbcc35251e291417a8655164e19545b28c7b16961cfc8aa8a8704f20b344328aed0a222c048e0850b0a2e1bd458789a9191203340db8a5f25820db410190e290cb2cf409083cd15262c0232aca45186a195455282f52aba1bd48e04655986a219432a48bda51e227e5778b41079a2c0a432ca45100a04841e483c5154a2934602836d160a1d0494791552382267458a8a770e562c6413c82cd15ea080c1e68adb0a2e265c066937a8cab30d45228805149a27dc1b68a45100a04841e483c5251e45548e0899d162a29dc3958b1904f20b3457a873f04060f3456d8517132e4b4c06590e48acb0f241e28bca8a9b01f412f434b87860f1c39c84ea861f29dc0568af4852322f453880a71321062657d80ad14fd0486522834b031204840d5caa515cd05462128ad50fea2b22090c30f02421d0c1e483c71a16048439381ab02a2049c1488443078600c43db87690246108e7548f25025e3b0a187c1210e4e06ac0a881270522111421983c308761eec3da902100c506ae187812102a2049c00f8031031d0626090915502420544093801f006206240c7d40d018906261a5818f035629ac568812102a2049c1488a4507920f0c1e38cb317c60d8c89b872b156e15340c4418f824205440938291148a110c21983c3003e1c9c3b183790f6a09f415d8e69031e37c4719855f0d8e145432a41ab824205440938291088610cc1e1801f00620c3c0d585150aca03142118151024e007c1878031024206ac28a80c50866110c2b283c3150e2c040568fcb0a922c9a0d5c1ab02a2049c187801f006202f465982910786108e2118f3c8cab29fc05389a08847054419483c30caa21920d5c151024e0c3c00f8031017a0d2c21983c313522a1c0d580a706423f1c7d9836313ea2cec8a68c3e861f455409042f599aa2d544068b2682432914187889f061e054409082f5148904861878423194604845ed827d0e660de2651cc35061f0d2c5228acd061e0d2c56684230522291467283790e5e328a090c151024e007c01881211a01108e522834b0713344c211430f988a2b42090c291071205441a58a4504fa1ccc1bc8ce704fa1ccc1bc83c30fe62acc1878f2504fa1ccc1bc83c306b20a5c0908a369a0303142708d009a0b1d143b182bb13f134060a88127003e00c4062873106960a4452287b50ec6344c673cce7157933961e182bb1cd22b2464dc6c71be12f6e52283c907860f1c40587f310122f6c39884eb1a262c7c3a28763057622325edc15105220f0c5ed87bb1936184c32ac65502a2049c2218031187e048c650cb3b13e9) (ReplayFast.packedGroup 6 0xca4526820706fe098c33d86d325aa0dec30389f7162a554488b851c823b0f14032802b104e03dc3ad87e5079226741e3811d1692267c0da82d700aa253c4ab896b108203444b680c905562c2455087c8823b0194015882705c203dc3ad87e505760a8414e811d065227fc52d89e32aa219ec1b68b0c853b01940158827134a06d417080f70eb61f044b8885d01ce028c1c2829d0e261c841518a82870b25c442e80e70146111421981d9070a2a0c9e981f1167228bc33b864926650e164b8885d12de451c60782cf15fa25b42828b0c853b0f14032802b104e26944b8885d01ce028c4b7893b05c21f941e4899d088a10ec97286a70dbe18fc3c587890612151c14e8afd15061414167896d16190a861708385036a0a821c2c02b0fca0f241e1838512e22d8c9fa8607130e266c0fc87370bd10e163ad802b0fca04744c08329130a278caa8867b13260db62b887c486531a0c96d42a18eb600ac3f283c7078a0b5c02a894f12ae25ac42080d112da032415587c925aa15a433d86830a062924103917e81ef00ac3f283c7078a03dc413881f16c22cac62b82a1065201944d582d700aa255c420891701a225b40648b110a0a140c58185690a8e16aa194c60f15dd0a8662b81b5054226aa07bc02b07920f144ce80f71522206c38f806506522fdc566860f15690ca60dc8b191646183c56d42a18c1e067e0328aee81ef12d401583c9078a267415d832915aa315c07b820706da01940cf8ed5040e274c0e5419f87860f1415d8c57040e0db403283fd15aa09bc51b82a11d06022480d85f320521b4c0cf42a1888a110c1e483c7039a072c41682a10e861d44ac6436d803e009c5778067088a110c1e483c70c12183c5a08b610e521d0c38880f9070a1dd207bcc57088a007c013843b14c61a9c13580f715de019c65a8405113903de531802b0fca01944d582d301ee05a45b088b90a1621744b68b10865300ac3f2881b2316225c0328329159a263c55e871505ae1d3c4ab884112da1d9c55c89c513dd0ca601587e501ee2c8c52d89a504d60db416983a3117221744b68767161a27144ff40f780561f9416a87150e9e255c4ac884122ba05a44c280f701ce0c9c1948323014628244da947d1475225e8c5802b10360f241e2899d003e009c033802b0fca225c5308b49158a295458c82d502d2467402a4a6194c2183c5664a618c1e2c8c52d849f04d622760848ffc912f00ac3f28ab514862bac135836d05aa1c541d18897117112d615d80270876441c1038a61096a299444e843b004e01f4883801f078a315c577930700ce08542689551162228d41f48e4094cb2994548cad503722caa532c43b004e01f488382bb0e8a134438f44b594c210ec0139107040e227425a471f8e3e06cc0da8abc8e3f263c0dc8996896b2b5421d8027220e01944d582d30366315c39f82072a1200ac15d844308660f241e383c5105a2cac3a182e90a221d4428591dd0596157458187111622032438f8547096a1d640688e45203a21642f8894294c310ec013910700fa00ac3f282bb05c2209c40f95511656315c5b08b110e2a183c577806513560b5c0da80cd259928ce1039462941b26e40f8824493f3389412f49e3840e555a4ead19d074527160db83c7078a037ca2f85029343389488341b7836e00ac5684965805606ac5b248a1888a10cc1e483c311421ca40fa8bf2920f128458c4587920e28cc2c38a2a920f32dc3238645167923ee33f8b4c8c87190c85b48a18e520f241e185e886af04ec1ab489f80763ee244ec38d2af109e61c1827886df1fac1b74899845649f2449c14f27ad14fe202853e8e4b1c947c142df85be32ea447c3c11419164611c85908bcf014c2f348658832403241ec46123cd0aa639c82a88fef0c9c61043418fee0d023f4c2bb2a410cee297833a823b1fac08e47d389163e9a3dfc48129851e4617288a085d71c9c1754303882e0c0a02ec48b00b9099e1c1826680571ddc01547798612537a3afc131273d1cee9dc87d28e5b115c8a4472b88f65222327d0df253d174e0368b828a9700ec99f452b88ae4bb21abc45b25ed042e20c810a86a310dc90143418d52555219dc45f28e10cbe35a87be863b1014a5940fda82a03f2187c47b0a550a9e22c864e83cb0f04a4e410f81fe2be203bc23503c900ae5228077021e00ac65482871879065e1ba8a1c8313048c05c402b80ee043c1728a45035600ac450832e8057043c03b81ab148a110c219801f087600c40c48197050a0a1c595802b0a2e14444d5850b0aba2c0c06180ab0b12151c7da859f1f9d065e087807703560a1c8aa8a8a8313043c03b81ab03120ff494781210e560a1c44f4189988e043e0db8197157a063c4c7810f036a06220cbc1b7159a3114522410fa2aa06dc5228bb303562b54087873718f6174c626410f8e8a09f44fc8bb318f631342e983c303f24f9a03bc07722aa06dc03b810f031e06540c4418fa51e2b040908515156e0f3428b8ab4831329ac9478ac10242263c5498ab7079a2ad42858ab90b9a0d02087c0770356110c1e3843b078a043c16082b907060e041be8279074e2cac5598a050b1e1cb42818a8b16220c5c86d410f80ee0b941da8219003e00c40c4819706a2223c0c7835100ee2fa4018833b0886048c947821906120484019801f004e0c7431f830f021e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x298a194c11d12ca0154414432796a20aae3038b34854318143058b38853b2d545a581b38c0a2cf20d5c60b16b905a603a8f94823b015422283c908760f140d48055023a00ac0b4881d055606ac0d98a568357015410c81ab296e10ec0139107050e0a7415082f584a23bfa150c3c505410a76044829c8557086402a94b70876009c88382ab04020a1a155c05505550b5e0428edc8557295c52d860b14a90a862f98f8a853b092c21d8027220e3a1a100c2011f1a092c7c44201849e0802143cf551d320224790427b8876009c883826d04e22c6433f8f2084e309b4250906f04023e3210cc3c9078a17ea100c251208506a64ce86a082d301540d481688367128452641a9992a09ac1368ac882d3015421d8027220e0474a5b8169088a0f145b886a11e2e0154015883316e206ac2228433114219bc0d441ab920e2d120d4c5f3196a41dc360948082d3111421d83c520c63e345b886a120de410c1288e5e823b297c02a8b5504da52dc59380f789423c6202ac055023a0a8402a811d03522c3c0d5829d16ba0f241e2899d1696033410081b715a21f9407b8a5f0d32033407b87dd14bd03de0d982d70e7e080c13581690bda22e43758b6301ed08060d58feb050e06541c182e100aa04740d48b0f053a2d7406680e50e8a0f241e2899d16960aec013843b0a3a086413d856925fa1bbc95082f50596462c557820114be0dcc138427b903e0b5c066873f07860f1c4eb949713ea1bd434c8aaf09d6297c13d83730146080c8718cf0853b144428b881b164e2c044d481b722aa33b40da8feb150e1bd418480ab13ae15a496f41ab80aa06a4587811d05760f241e38b6503561f9414e8ad106e20aac5ae87430a22145c3a88b27160226a43888571019a1d644a388f90f910aae5b2898903550a7602a8b65035606a4587811d104e2c9c5ae829d054301944d4429d8ae206ac3f281b505ae25b4066885910c6449c4ac84f10dd203da0d4c11d00aa1434285850513522d745938b01036a0b5c0d48a8705b60a746548a45036220b44ab88410ece039c50080a913ba0d34198429d80aa047428689a90a162d7416b850516022c9c14e87e5103e06c44e2895727ca280214ec055023a142c28689a90a0a2c0459381b503522a1c1e281b7180a0a1c7f5834d038906a65ae871905ae2c9c05580e710b6218c8a38959051e4d949fb830919523fac568411d80aa2bb41e483c5133a2d2c15d8433087612a40d483e9161e1d2408e428d957a293467b89f684c70ea4121425585a24db49fa40df878e0f1406f850282332d842b88b2281ef0b5c3a7405580aa10cc21d825480ab00ac1e483c5133a0aec2228443078e10ec07b87c100aa098c032828d0542065441681cb039a0ba428887510a161c442c48775070e046417380c9058a085c0ec875b00561f9414e8993160a2ae457882d306e2337c5398c8503e20e8c1378a18853b0a7415592d912e2217447b894713220b4c4b642e7804e10ec8a08193040e441a155c02b0fca2af455b854706de24442d542a1851a0f0c1e2826300ca015407b87c100560f244ce82bb088a110c21983c7087620b438f85110ea2142c2ae87110b121dd4770829d16122c1457885471a8a404c80e80030be61b4c772429d8e3e1d6c01587e50ae22af458c899706e20b4c4b6885912d60ca496a8a4d0cf628ca146c05501ee1f04146802a84c7015407b87c10056098c146c743105909e66c6910684c70aec1e483c5133a03dc02a80270876098c2b282790cf61a0c5218b7b09a2153213cc01f004e019c07b805505760f241e2899d04c62ad41b8802b0fca4b544b791470f82111421d82e704f20a343538f20851b0b9c4ba915d12de451c01587e505764b9426881d913e2338c0d18a6d074207c41938a1484f31594137826b142a290c97281d903ea07c467c42638786007c013806703521004201811d20b604245629011034609ac4fd84d114a906a600f8027078a019ca1c83c3078a421482c808b0212403a08ec01f004e019c1e18401080617cc82d908d0212035480880851f35015602a801f004e019c15d843b023a222403e81bf1732134208ec055003e009c07b87c100ce00ac41383c9078a267415d844508761a9c36f81a921d604245cc811d01f2177413c41a981ee1f041e483c5133a10ec22286a70dbe009c88380550056209c22184330786084cac2811d0bd2198439a8c550aba50e45ce8adb0a8e2b5a08ecadf165e2b8c30a8b4880ab0f14032802b104e0b8407b83c9133a0aec013843b023a441c03e9509040e4b94aa881d90a3a06a41318b4900aa267a131c2e10056209c032802708760474a8482bb220e01f4aa892e503b214740d480f70fca098c4d28b0d0ae20334146896b224e48b42f984f4851b06d442c891101a2039c2d582cf0146150c1a58a8284c70b84015882700ca009c21d811d2a120aec883807d2aa24b940ec851d035203dc10387e500aa264c2b88263129e4fd4303898703f2266a131c02b0fca25ac965922d131619eca31405580561f9416b8055129e255c4b5884101a20aac96a867b04b906a601587e51646265c582871505ae1d3c4a88957228e21044b6819503520ecc4e68309258a0a3453b411d87860f14032802b104e0b8407b875b0fca0f244ce82bb023a2c6459189970e2a0b5c3a7894f12d6) (ReplayFast.packedGroup 6 0x2bd452287ef1646144425a4055835200ac0688055148a1fd43f882eb16a10156a5b87c100560f241e288230756267402a836c84072bec4f984a10aea3d42068c05f0056034413e92c50e660de458140d1805606f40e0819500be03443f2881910462a2c10c8cef16c10346015835500be0344538820315150346015805f06aa034457d8b5904071d8c1a240d1948a06f40e0819500560d5402f84a1100e080c43182190ec60d144c889f301960b3c0684219960628144d5873103ee032c16791568407065402f802b1236080c1758b6084070d543b1838325720d142b48afd0b521c9c2a187b8835300ac4128a4506aa017c0d487310e4e2bd457e87f11fd62c0a0d4c02b104a291415d805f06f206a40fb8af516061fc471c8afc83ef0f0c1e3855b09d506a615d802b06f2209421d8027037a01f41aa805f0066007c0a6919f0f7619740d481ff005620941d441a9888610ec2c780bb03ee2bd44f98b03142e291c2ba8269069505a61e483c71c5638b43cf405f869a1f9402f816912060b840158443004e00c41da83bb06aa0cfc09181a9040e22246c192a102e20b9c4eb8054835310ec22283c9078a06a20b4c7e50056099c10c816904060a7412987e502d21d2c10c802b04ce0dfc60e8353048619ac143437f84d23c8214ecbd514ad094e12988fb16b1094e3408683168905a60b4820386fe489a0b4c02b02d20d4c19f83090432099c14e8b5116922d8452d8aab145e19f41018252853b3f740154169843200ac13382e1004e10ec37f83b5220e0e047ee8b5116922d8452d89ff0cfa09b40b4405f805638e41e483c5133a0aec1a687e5098a009c14e837900be33d464189e7074e081c4448d832542037c0df851c80bf00ac1a6829d05c21f942628033003e0e8402f8387069e0d4c1638a028743197436e4387869a0a743f284c50742017e15d802b06f238e417087e5088600cc00f83c708760f141da842705820e041c381ff00be163ca9e44f1949a09a450e44b5804e2c821c3d18500550a7601587e50066007c379872f0e660e1c14e83a1084e46140ff44278fca0ea6170918087430aec0158e4f0db90a761e483c5133a0aec170843b19ea320c4f383a7040e0a721c3c02b0e661cbc3798e3907920f144ce82bb0066007c7f583531c9e07fc1ba842714490e1658a8b2314ee1c5c12a434d80562914412882310320d341d583c5079201542fd94b7148a0db6150802b07920f0c39785e30bd20db4728837386e60dee9ab8df286e7009c21d9227220d0db68399350869b0f141e4802b104a206402a85fb296e208c1e183c705420b8439785e30bd21e543d48b9927220ae41d9434b80ea3e42196c4ef12850aae0458ae484e32f8482e41b780063c520d9c6af1e4106ae52d8acd19ee27fa08ec37d06010156222801f005a009c21d8031078a1be42df869c8057111421d8055023a081c0d5802b06da09c41bf81b703ea06cc5b8881d0d3a09720d9c3c9078a0aac4ce81b285570f241e28b51133a0a1a0dbc11d06da0d2c0db81ab005601542c388a11052161c0ec83c9078a1a6c155834d14560cb453f42ab8c7e00ac3f283c90786445c155834d8c8e210a155ca7f16a22bec16893c922ee4d92138c36d03b20d2c0db81ab00561f9408e805507920f141388587114220ac34d82ab0c8e2b2453f8b5128de338a155ca251456182c517427186da04741038055088a10ec0fa8b7106de1a7408e81ab0056081c1b787cb00aa04740d581b7069a00ac138863f05560f241e38751182e1c421b7c027087627e21b6c055036e18fc1e18241077a161a1a5c1b7023a081c02a82db069607c410b434b888a0f242c381f90e6e2f1a0dbc055035600ac1a581b705d220ca0dbc11d040e06dc10b434b836e04741039220864f4d6c79741b7855604741038055088a10cc0db81f50cea0c9c170832987860d2c99943278866015422281b703ea19d415581ab0056047410382712666085419341b780aa06ac015832904e21114219866f05560474103843b036e0d345b882e9163a0c9c12d434d80560f241e2882b0d360a82138c7430e8a20aa0dbc3c9078a180c10383c304be000c1939093211609c417481b684e31af41384329888a0154219866f0556047410383c305c20ca48bf834b800639ac193432985c2111402a84330cde0aac08e820708764c5c44483279cea0f0c013843b00fa000c4fe905d202e422a155c055296d0a860d981b6850f06cc1558b44836f0c9c5a241b3854224720d5c055296e01545aa83c507920474143869b169606cc0db827515a206ac170843b088a4c5c40e879118f2291415792170d8e4cca143c11d00aa10ec22281b3040e0f241e28286836f06cc02a811d040e11141e4843b078a06dc143c5ff0d3906de1e283c9023a1a6c5a5838d1be2015421d844503664c5c5aa8207050e06dc5c082e1053b477412d42879be20f241e387cb0e221d440d5427b87923712138c0032b0641720d9c11d07920f143018b4b00aa2d540d988a1035506ce08e83c9078a180c5a5805503662d5208ec055088a10ec08e86a304320ca4450829d00aa10ec222811d0d46086419488a1088a10cc337843b0d46009c88394b704e209ec52b8a4d14aa294433e84a10c8509eea5b843b004e441c13d8b450d060a1a138c43b088a1a8c5ac8b2b04e2)) (q (ReplayFast.packedGroup 6 0x1545228389005610cc013843b159a2c8c2d892d1220e296c0d5826b071e3ffc95c85a129923ff2054c05f00561ccc00f80310e621e9481b815a80bf015401583c3003e00c402f871f039a02a43f280ad0e261cc43d2872f0e4e1ccc90d87a101e625f44e389d113b226e40558fb31f6e173c12a40ad818a015402f871f039a06bc015837901521f9422183c9078e00c405689c112fa278416980e91496394438881a10eb2048c4de8eb90432063c2b492cb12ea4574964830d061628344d9418f9d7201544e082d307860f1c013843b078a037c281807d135e03241ce8575031e332a10cc2d313c2110c1e1843b0b122724066857119963cb40c7d015199a28e481640e9888610ec3a48aa91c9215c44e440ad8152015402f871f039a06bc01583c9078602b415b82c7173e391c5d487a91d72178c12940ad87920f1c52580ac818b02a402a805f0e3e07340d7802b07920f1c4e68219173e02b607487108153015402f871f039a06bc0158a4501522af4056825d06f238e421240ad939a01540e6802b003e00c439887270e66486c143830901e502a6522805500be073438f802b003e00c405480c5017e02b4393873305220e22056c7f900aa098c0d7802b04ce0de40c780ac835f0aeca5b8e42815b278458186130159063e222843307920f1c21d827d19860de4388902101722782062c0a9148a017c01583c3003e0f1c018873109d6099c8aa80bc8153291402a805f039a1c7c01583c3003e0f1c01880c5015213ac05e827d06f245541c440a9931e270400f8031017e2adc2a480a91f69031602a89c10056007c01887310e66486c5b48ab7015b15247da405f80aa00ac00f803100be0c240c787310f4a1c9c3998a4507120314143829113822adc53581af0a9202b40848fb48523007c01880c50b62202c9688afd13b22a0c52d8549015a09ac7e2428780aa0e240158abd139a2bd45918a77035a0b544048725163e451c96888b7149a09ac8dc418f80be063c10c8a450242097428a851715ea2b6c1e6928f1629097602a8abd00560e24591837910120aec58f421980560f241e183c70f52080c52587470e862c6459186070bc62c520c7c05f00aa00ac22183c9078e10ec1e2825d031e1ea41018a4b06f21d243a393b9155208640d48ac50dae39c42f98e7a831f01540158a45031e0e245668379100e09fe15d8ac8831f01540c7425d805610cc21d81b904ba291409087f904ce145428b84a904f60de445e427b8212390a133c055005616c4682838884c71d0c3a2838884bb017c015843307920f1c21d87a90406292c10c80650951094e2218033003e00c40918343068e280a10cc1091731080e15d94b7182d017e02f80310056110c95741c180063cda0d4cab90ae22b520cec26f062a28642b88a3682d3015401583c9078e1ee43de871104321b4c9dc405f80ca017a092c1031f61017e02a84330066007c013843b006212a4084824d138227344e18b990372127c7218ffd04d60b5c4da8d8d1d050156092805f0702015480f405f80be01540188443024a0df409183830702009c21d950905620afc15c82c3058200ac1e383c5077220940d48e51296e163c18c83290a0612cc50789b3183228740d78fda80bf04941c0837d004e10eca8482b90586007c02a805f00560f241e183c700620d3c3cf819d0e6213ac08180bc824b05a409281bf85c20eea092c169024a00ac1e483c7104a1ea4a5b8b9914964d44a298c8082d304940848168833b00c42218123138e27cc54a871d1112291a0b4c3af024200ac1a9834f003e015402f83c907860f1c01880bd033a1cc427587b3037e0dd42f58add144205a42e78e371c6a1e7a0dfc02b00be015400f834f06a600cc0ce8731078600c405e83c709d61ecc1e4951e833b00c400f80bd138e285c1488ea31bbe3a946ee822d1c9e3aca092ca5d00aa017c015812515ea271c0ce8b0303820ed441294b715f6128412981bf16e6080a129c01f006202fc8d582911d5907061d882e5148a1fc457e419d80aa0494760805f138e00ac013881904ce4ae41da90b90f764a840b781c125ea0f9a092c19d0249086672882c704b9070600f803113b50676015801f00aa00c407d80bd25860b6416f829f04260ed413d8825054104960158731003e015422183c907860f1c01383c509d6042403382e10a2226741da88252a6a445c15040e9888600c43b4879702460932068c72706f10156068805500560d5402f83b90fca208c57a8b23258a1cc40fb80b714ee028c4cb93f512ae2104073819d13ee0b8419840d18056015406883550ab6110c074942f07022972074c02b00aa03441aa8731078e0f2413f876906fa1c4415b83b281a3015401583550772017c0688991036a01540158825296e2bec2508edc81a30154015835500be4a8c05b8a7103822c0c09287e5104a208ca5b8afb15fa12849fa80e9129e25ac06841259606110c21d80310f8e0b8c2c789f306fa06942ba812522c22a520e0c819179902de05b80ca83530b0c15c8e5104c503a63e08443087627cc2c781a50aea4092068c32b152a4b2c2b4857101be2bc2065c73103ed015601581bd038206541aa805f0352015458f8af5132e27dc96287310ab607dc0658a7701460b3c074886312b208643dc876301a22caa10cc7e510464fd459140d180be) (q (ReplayFast.packedGroup 6 0x32601580270f2e1e8c3d583c9078e09f438882b71c7e0324270933c8193110c21992a316a502b63b083770f8211043e4819713dd02a65418aab059a2d8418592c9116a25ac96584410ad2046406f89fe80eb26746b9405f80aa00ac08680d102a1009e02a802b0152291401394b72772017c55e8ac9094201d47038e5080eb02a45228055004e4ee402f8075296e2af4121819c80eb00ac1e483c70f5203a202fc0550152291401393b9296e017c015807506ba02b405dcf291e260f0c0448df51e4a3a2c7288002815b01540548a45004e4ee401580ad1ca21fa46f840ad8056017c686807580aa02a45228027277252dc03a805f00560f241e382191be2292c7288f13015a1ccc1bc81a11062330c09f80bb1456287450784a11fc60bbc82140bb9e2652dc1868a9b01ee2a9a056c02704320f1c02a80a9148a4ee401583c91be2292c7898e510066007c59680ad0e4e066c0d081ff0176283a056c219078e015452293b900560f246f88a4b1e263944019801f10620de439781ff015a02ec5158611144102ee18f832714fe191453d40ad95060c7c51740278152291403a805f00560f241e183c7078a0aec4108817015a06ac4ce80bb0192009c12e8169150628bc18f8f1302961ea452580cb199e397471884cd15f905a60ca82d5074622e45b181690e6207dc0a593f503b502de05b8169a7ea1d3c38c8a70804f01540158443078e009c21d832b0692072c2c78f13016e222c12a831f15062a2c53889e904a629ca064c19500aa00ac22183c7004e10ec064832b0396163c05b888b04de0952064c25d04de09ac5178a37141e28245968761040e0b541cf836f116a19ec9f040bb832a0154015873306b64a8c16d93fd0176072c71f81f90656028c12e81b1019209bc13582c30dfa05a450441b19e2606c45558a9f0c0e2a8a0d8c30d15d228bc50b82d313aa06c212ec37106d62aca064c19504de09ac5178a171306282496782072ab603241654255945e28dc50b89e51432094e16a88f283b7282c533826f165a3c4a0d5c02b0356017a05dc0bb03ed02b6015805f015a06ae1ae9184815b02a4522802b07920f0c0568d3f00aa284c0548a4500be00ac019801f03560d6c3d481ff06e906ae15d80a9148a00ac0d58e510da61b641618372835702a452280ad00aa284c03a805f005600cc00f81a10f7a2a3c37e837503fe19549518a410396556c103955f04b502b602a8a13005600cc00f872f0e661e943d08ac114d607fc193955303b64cda054c05f00aa00ac019801f0fca02b41c4876309e6054405492d11fee07fc0c78ac1142629ac52081db04d23baa0c7c02b00aa0e240a892d105760de40d5880b150628bc137818e835700ac50e84f114ee063e1ba831f0f5e3c4a0a8cb87157a2b344038ac8815b1f9402f80550056111421987271c724a3c08687630f6a21143dc40a986ba467a03ac055005601d405480ad05760de4092ce39071102b602a802b296e02b41bc810d82a2109455e40ad9be2514c7218e7307322f92054c0a900aa00ac1e483c7148a04343d480ad277203a61018a4a815b00ac15d8821015a03a2086ca45015200ac08682bb104202b40c79185145d037e06f8b0c821b01d40548a45021a015401594b7277251547288125033a06ac10cc26f04ea28aa0d5d455005606e40c78ffd094228aa0cec05507862b2450984a104e63ca450d8270824b015452293b900563944121410d80aa00ac1e483c7157a2c8c3a18821163e09d46f88f130e221da454d830b061a29dc18a8a1c815301d402a802b0e96031452280a9035e0de441880e9031e04348c28a1c821b017c03a80c5148a02a40d780550e9600ac1bc8831024a0f241e3818f03560434507876903422f0c388410d946e0dc40ad80a302ae043416a802b08860bb43b0942f033a22945378b2d254602ec4c18a17259e4d94066894f143225ac06f85690f9106ae03a80c5148a02a40d780550e9600ac1bc91851061067616a896f12a24d940ce8ab306e21f242b4857101be2a5a0cec8b712de00ac1b5839f07460c2c0d58219259615c40ce8a7284332a2c05d8b028357244c06f856903020aac2d641258056291402a8125031e461450941978ad2037c0d4418f9daa379c76b8e5104723b8a092c02b01d30f241e38de7149503163a5805500560e2412e8379100e202c13f40a98056017c02a871f016e4a8c3f280a903722adc53581a50e320b449fa89ef12a20cac8a38a8f018a056c0518255051e076411f8b46818b0154015830906ba1ea49e48a1303b20dd2054c02b00aa1c7c9518abd14ee068c9fa89f712a22564195914722ba2a6c48c830b04de09d49e48a1d163e07641ae8665048901d602f805500561c4c39787270e6601d405680a90fca1e943d0815b014603140dc8b1514ee0e140ec81db048a2872062cac114d609540ec81db048a284a056c055159a06e459140a980561c9c02a8a45071201d4399872f00be00cc00f80a9157a0e5c1cc8f1306ba1ebc0ff81968153015401580270876201c40585a515924b44883897a80eb00ac39380a9015a0154522838902421cc4013843b078a01d455e8af510122c7c9689107149a0a341358c051ffe1334092851c80eb2914015872f00aa009c21d880710162b2456092d1220e2904741807513de09843498cdc815b) (ReplayFast.packedGroup 6 0x7c0f741fd803e07f2147c01f241d0a3600f8a06850f007c3b2427f803e490a13ec01f245d09ee00f90f084cf007c90f4261803e1a3a0fdc01f03f5067e00f844c806b007c01a41978406067c0cb80411bce514c6de41ff8c5651b45af81fe833f09847728ed50d92067c769426384823232130c1970082379ca298ee304c236f41014261832e471477285f31daa1b3c2368ed11b423b4a0cbc197092e18fc062420da06240ba0cbc197041a3b8a12ed1e90b42443c3659294841b007c24b91ad1bce514c12e8ed1047a083431a826108ce53342ee85d7093643dc1014261803e125c8d6825d1da2083401f8ed51db211446f3846d28a63b7c101807f00de0134249910700fa54240ae86cf042a51cc675924910fa07a40a88ee11d72128c293942711ce3a7c47f941328ee4e4a106ced51db2114423683c11dca1af410684670f6617cc769806d049618c4a1e84d3214e24dc000852511862b1c975420d9daa3b9435e8ed908a211b41e08edf040601342f98ed300da092c3188e29214e3b84294820c84bb3b5476c845104ab22447694219a21e23a43c94197832e3b62106d4111d71065e10681971dc50846128863109a5065e00f81971d3e00fc76b83ff08a211b476a820300de013412a84932a1201f410c846704224adc87b886b1dc214d436788eb0f26063477391b103ce4d4a10cce9f00723b5c0798edf0432133451c84a11d7214aca0785271dc1095676a8ed707fe11b477286bd0be63b4c129c22b049618c48fc421988a23b7c8f48a39221e3ae4474940f02a2128a108c01f08ce43dc76985250a6a494475c4197803e00fc76b8de728a63b541088467040601bc02681971dca124c87b92b7094e542403e85310a66138408181ad031a4e4453e81e92361065e769846d0d7a065c44c8c39248a3ae2108ced51dae379ca29820300de0134769822b04223b94249807f2a1201f40d6946102ba3ae4126815705de0bfa108ced7045601b476f83ff08a211b41e086bd0c6238a4770940f1d7209340b4420d9da63b4476b822f1db21144945420395ca3b520ffc4550d8243620fbd2f3079d045608a850e83e74cb49978797111a157a0edc249054d02d615293cf016a137c29141bb87fe44420d8c4cd0aa106be2948429001e43ba0d6c01f009a07ca0d5c773060906a629385950aa50686214946a833f08b42018938833b00dc1448332833700eca79419790fe17cc0c7c937287905a6318852905de04544474151a9da3b7a092c7d10ea5015e924805682431e1c22a8651182a39f208cc79523e9043639c82db054503de10591a881d34e9484b905481bf04c45cb40d186b24d9a065c4ed15ed032616d81f927d1031676e8ed91daa02240018e828177007c1068211006902de00f8ac3237a1f7a059c72909c64e2a056c755162d02a622e8415262101d67cc883280cb3a9475f940b1e35017e2c18ac2802f120422e840907ea005c1f94055875e20ca019c23b1c4d00c63a48518805b377c59f8e1280570adc16183b4804f4f3c0a58cbc803f0154015801f00622914013882100662b32013c02b004e00c452287970f4600b402a83c9078e4ee410187108067015400f8031148a0324535871b05a200ac01387970f462af42a1844307920f1c21d83c50576205c3888ad50e921d1c5548ab903522b1473880cb0e9e0fa44a78957156a25ac48b8513015a16ac7608a8f034a0cac4f74031803e01543f2802b00620aec01983890792009c13183c70f3e1d8c54483c500e900ce0598031805a007c02a94b71592017c64d8e74805b007c01380550056111421983c9005a10ec3d387ad148a03141318acd055e129200fc02700aa00ac222844308660f241e3802d087600c4131806506120e546f884a5003e157c39883790e220e243b482a904860c9200fc02d0792111401380550062098c21d8433005601941ca8df1094a017c18487e50066007c05480b318fa0e243b18a89048607fa059ce39005502a601683c9088a009c02a803104c610ec219802b00ca0e546f884a506121f941e382450152063c5a38727076e1c446148769063e283a054d3cf18f90196018805504c6009c01583c9078e01941cc8df10f3e3c4a032c0650062015413180270056111421983c9078e00b421d80a90f3e017c252802b1c723cbc3f28121005601541c487631512171c67e40a9804e06bc0a78df480cb01540548065057606bca5b827b039901960158027088610cc2af873100aa00c41bc812500bd00c6013802b07920f1c52287ab0f461e5c064806506f21c44018855b015237dc221843b15521d0c3a48543016e02cc19080bb1c2502ce4ec89b913c2272416a871b0ae202ca05dca8b0ae229ca05bca7706422732054c1ad03722732032c02700561e9c1014031804e3b0452280bb019200ac221843b0e920b2416187430e8a2aa40188a7715ea2cac5828b23059a4fd4479894f13ee228c19581bb1536063418582f6806329143a28749017603240138543005606e401882d5016e255c48b85ab0b5e127c054806515b102a62b8819e8063110c21d8aa90e8a1d0c161874900622d8458680a90ae20cac65893011c9102ee05d80cb81964cf205dc02b004e1e5c3d187ab07920f1c21d8711057637c419b87e90175032e02a871f004e00ac3cb83c90ab607340d78de71119)))) (q (q (ReplayFast.packedGroup 6 0x123c2c681e3a4ea3c8a089c4511dd600ec16f910f11d2231c87d88c121be173478e878d1e46044c09f8c6b0aa5044e29384511d7e565c0b289550352044c007831b062e078a2c6c5a10d96128a0efc0a507fe11440ef833f2b0e16341ff8451078201a402580891dd63a942ff803b05be3afc465910f028223a417d8b3b1dfe023c0e8801485f70bec78e433f87fe11449ea833f0b1b3a1474488911d0d0cfe0a783ff08a202247758f1d00760b7c88788e905f71e3479181e182124bc20efc3ff08a20bec044952903be3bac78d8ea5051204ec2e6803b05be133446488c710f2215c058800f03c10bee7428e891cfe182c74541df88ce0ffc1e0806900960224a948eeb1d4a077c14e8ebf067e3bfa0efc4511dd600ec16f910f11d23c743c68f2303bb08fc9a940a58b52119489f8e91009601a42d4935106f60f040ee81df1de63ab401b8f191d2201a40208465021210641c383dd021a170478389ed049208a4a038b77014a32ba0efcef31d5a00dc78c804108ca0f041fe83dd07be135c2e08109151a49548bc810d040a085c3ce82e11e0e08a4a0380911d8e050417d836283bb16a40208ead1de6119478c81df0bfa3ca40ee88cf046a0a24748804b08f24d441bd861107de17bc020810908320e1c5469179272e0814ab28c4b0b1a198468a4611808211941f283fd07ba135c0848a8d11b645e410282170b8a013c2818f7c8b53077c1f295851e3217f477994392a863c1a1a3c205042d077e49581df0d520d1c9ea814f0212407c9de81cd134e0e9c61d4347ab0a3ca4a5183e51e323a4477994391d5a173401d807710e621e443a88cd1192248497f83d50c4213b4262874b021214720efc92b08ce18d41a392610f66089c337883f0b825614a0483c11d223bcc7838ead1d8e01a4025803b03a2077a1a3d4a31e520d1c763958507ca3c6477994390b523ab2307ce911de63b1c7a88ead0b9a04bc048807726822552305c2350512152a0cec229033918162338535053d180e7448e9106ef022c0cb41bb87fe17f473f8e8100721d7c0dd83af06ed0d162fe8e7f1d0228e4745433f806e0744177822f067e02441a245ff87fe502c0dd83af0b423c8a2f6c2d71e310d1e03583c11de63ab47838e91006e024417781d1045e0d1a2f5c4672471178e0998ec68b97307c45883348b7f03ec021833387ca0cca2d8c80717a516ae01d8493009a441c7838247045238f46f488908b53173401d846725564ef42628f2907aa161e87980768b0701dc7564333829a1b8419983cc8acb119c14f853306321b4c2eb85dd1ff1157ea5d8b3301fe13843d3956a8ab708f425a802f2a55154e04b813f24211546293852b0ae64bfa2a6c5971ead136e09b803908ae18fc5cb91111e52169411e84da83bf02440ef41d78a82075c26080348a9301c404b803483bb214c43a81dc8a6f01c429e819e8a33488c8dd45159e520b9ca4f8ffc8a2708540f582a88143075c01a84c10141143e7528ea91d46550c750450d853e0b1c373450584523c1a27acea104523a8a279c2bf23522c72278ce871d1208ac74544db9ea60dfc7ab44c98c72223208fc4bf0a05027e04f811e896b0a5c0a5931289674dd4297830509221354909819e894f139408180c0894301344d0444d960e1bf45838493053e4864380956d0a8111163cb855c88871ecc7f2444188ce3efa21fc23d299910ee31a86d30d3910ce1b991c5074510a639e87410ead109e11e837e884b172c26583ce8633119c369831887e7123c148852f253a2aa41f3cff328e50bce264812f213a0bcc1778632879b52ec59984e10f4e1eb414a8fe90a390f2674a8e13160d0f1e6f98b071d110f1674b8e17160d0f0e74d8e23160d0eee7438def160d0ede7078e0d160e3a4a1d4c29702964c4c060802f098a19e472d43a388a2114c79c43278c720c9a1d0c6371cf10e7e3189450873b4aac1cbc4c5264902ee05d85be87273a3490c8f3a87131ad43678f20870f1194a86438592563c521c1ce9312563a321c0c16b20fd0dfe369937686fb042446d4379812204bc05843778b423a6a1b9c45508a63d6a1b8c573247d0dbe9a981cd029e08fa1b6d22b08ce20fca01833086d705d46c7435baa1e3a521aad1331fad0d4e8588f22869f18d4a72829e869b17cc129434b8be608421a3c04b068d0d261908702868f0cfc1a2c837085a4e721a1c5a3032d077601b813b046a0a240ee8235051244f219fc12f012201ac0e882ef106a21a484e433389b6523a198d239292a269ca464125891e0492195c13329610ca621a84310fb205e42c94321891e0c82193c539033d05a60998168864314e431e819e83a7074ca31431f8f821a7a18cc63523e50c563d38bfd2a250b9e1738f23072e3c4a186c52f0922067a182c7ad2acd06ce36481b285ff13fc9c742f7809a09e2176c78715fd09fe04b908304fd0bae247931915510b9e1c9954085cb2e041dd838120f50b8e035929685bf10148f642d988321f444b095950a7214dc91842c9883201041644197832e3b6a16ac2fb087d084602582108593139408189eb22f207e406140dd8832040c8bc8a30803f007c06e42c7803e287a161c01f0cb10b0600f91b0855f007c66942a9803e33aa070c01f01c10a8600f8bfe840b007c102429f803e43da14ec01f24510a4600f92b683df) (ReplayFast.packedGroup 6 0x204204fc00b047a044c0ce84270da61ea41d7942d24d60c6c21d81410f96027a007c00b02263a4478c81bb0bfa0f940ce82ff26a256141bd8f2904ba3ab4783800f1eae08647639139021d003e00581131e324d441bd8e91033a56141f282ff0bfa09747568f07045603ec0dd82191d8e44e4099800f041e3d42007d0dd001e087a10cc0fb043109760dd8a39099a47a401c813b1d8e230442388cd264e15447a8930b053906ee1248f068227067400586350c7e0a04089807309264b1c03f9219159e2c1c10a93e30e8e1d1498b843b0d5206ec201863f050211b41e48dfb1c46166c22884a311ce230c08483cd267a0e5c6ef41bb892618fc1408b070e8a1d1c21d804d220e091c31a9317159e0574039840324320e04226844f0cbe18fc14083c707760f246fd8de31c460edc3c6942711ca377c07d855b1bee08ac19541138c7e0a040058635022606ec233843f0f66053c1bd821b8bae177424d85628377002c089863f050206741bd81bb012b052c07d84b5042a084c04a82cb074e07320ddd5852b0e0e8c201846d0436022499a81bb23d20504887810911d24bc42c683c2843711b475291e90bfe443c75f88e9028216341a982fa822718fc140800b02260fcc089800b043609742df933484cf053429a9399210651ca12ec21b001602243678e8b1ba6375c0ce81132b0a100c31f828108da0f0412e8e8104ce0fcc1e4426780d600e4228863f050219ec29682670786166c3c6910911ce219c461932507a6133c2e182f284cf04bc01c83190b820f4c1dd88c105de437c84e425d88a2119c31f82810c6a050c29a827b2a6a3a541e1878d11ce230c1ce421b8016044c01f821b1d4a03ec199929d041e25fc892421b8226002c12e8ebf1e263a240ce958508a20dec31f828108da04bc048803904363c74148929d07cd086e0258069078214b44aa90dd10d221ac41a842f04363bfa12ec113033a56142288467080618d40a1853504f654d478e8f230f1a239c461922b073a3a92089c19d0016100c31f828108da0e8cac3958504ba099c0448e811d160d143678529026603ec27883bb05060f24107811307850a0e7408e8b05de04cc2ca84990b96239474d94b10da6091c6a0915912bd099e005819d0c7e0a0412e95852b0e100c2368e891e263afcacb8a390a523a9407d8eff05de099c78e820f1e46044e2d08112841f123c31a86d31fae1f4421d820f2ab6096a133c52908da05942ca90c5022621a443588671e462344425890b0da6159c993857f0bde091c18f425dab0a0decac383a3080609740448e8b0d9e042413382192669099e09d84cd23d2231c88790fb11d20a0c24c8e9b21620f2212ed5852b0e0e8c201846d1e26099c78e89a321623a9412e8f2284cf04241bd8267024e04ec0808ea484cf149c2ca810906f6078c7528219827e040604b90c702022c5c13341e3899a00e4295419da38a002a087c22b02660cd4a5888aa80c7149c09d8da88017002c309806307ca078a031c00b00fe184c0ce810f09262b3c0ae8381258e18fc140840304323bac27a80631bd63aec8ee80f5284e0eb45428ef48433002c03f8613033a043c2498acf02e2057490c8381258e086427a803700c6114416f8891221e3af478594f511d2509c08383ad0f1a3c241b78f1080c7184c005819d00fe043c27a863f0502124c567815d07024b1c0398ec3072637ec04886cf23ba03d41d68a851d8614b40318f3914ea044210cc00b00fe067408782191dfd0a162969346821f043c10b4219801648641c0819d0c2618d478a845100763a9475f85ff29e2089c5ce926126a63c743548f2304320b7a0cec00b0c260f940ce81e39e323cdc77982ff0b550676005823f09262b3c0ae92c70702448490c861300fe01cc0ce9403042e0b6c17083fd2946078c1d18611069e3bb475d8ee91dee0bbc1158284869f0d3c79295431e010d3e1929531024e1ddc1a78f031e1647f420e81a8869f08d4aa18ec307260bbc142c59518b5078e78981df9dd63bfc78a83a303c5067611f8493009a441c12381df080613d40ce8eef1dda3aec7748451284e00e409782ef04563bd45d193dd08ce482c1a7419d880606747928e611e010676201823505120a140e8819d0846114493142859e0611442a5419d846a07440ce82851d8513d67548ea31d4213d4a7841df9e263bac77f8f150806077c7524613aa1e002a17fd4391e6d05ce0b982fe8c233cac7848ef503c63ce22d4cb17013a00d2024c04906f90cfe23282a50e72176c9b5431b9d8e3cdc7a7840128150a162e684512521078e117942283bf11442e68289045e4f1a089c4530f0646342c6400b80164d441bd811307ca0292089c04108322a342e240a580821194084841911b60f748bc8a8d040a013c26b95650a061482005c0a508da561422883ff03be03ec005814b067e561c0898e8523fa443c474858d25e23a6a089c3ff08a211b40448eeb00760b7c460910f119a23a42b382fb0b1a17bc24781e280170294ac281df01f600f41ff845108da044c7428e891d1647f42e686cf046a232446092630a9620e486f88cd0016003c142862107da53443a584ed1d02528c28e9587098a04cc29481f7062e474a089c0a52b0a077c07d803d07fe114423680892a523bac01d82df1182443c46688e90ace17bca5195870226)) (q (ReplayFast.packedGroup 6 0x73c01e827a8437173409b90a9099a231c87d91d124de3d42107c107032a044c0eb942b013e0134249806f0c6a381c7a78f3708ca102c83a840d041e481c113951d09ae495402e8ec71ea248cc14387730eda085c08682e1025a16640aa8363105a14545e74107813e086c76e81d70226027c70381068437027c779809f02263c6413c821a84f74a4c1fe8a5884f3124c76e8f4f0b5617341c08acf07fa3b1c0ae940321da3ab210dc113013e075c97d8f3683af027c0058f42813f027c0898eeb043609e431f8281287e041e0378c230a6650ac90b810703ad09e604f821b02263bac13c827b1dea3aeca1f849324322b3c77b815d0b2a456c62f8ea084f70e04a1f4279a5f63bba10dc00b013e3bc2067c03b08a2086a050ce1b00f9027e050926f019e044c13c8195009a124c03f807d2a12027a067c0a124de033a113c04104f5033e05082790226033c11382f306323b52179d42b0c7e0a042498acf242e01fc0b8810705e60c6601d84510b9a101436789250bde0bee2098de085e7114431f82811e3a3c6c2029457221e23a43c68f2314220dba113c543044e124c567815d05e61014228945711221b3c8878f0b11d21262179cebf0b9a43b462f8ea4819f18fc14080cf05e63b644958ede85e750ac03792fb242e3ce40838c230a66075e20987d3111a0ba429140cf83ae033c76c41d7809a124c0398acf25f60e4c0ae8ec308de16542098d9b2102243c75440a18016028408cd449032d0286005811304f202842288f171e0a50e444840a18232124c5678171009a441c03f92190c7e0a0403786351c063cd478b921708ca010490393072abe0b841fe86cf014224ac7a240a19d8a3c147a3806f0a8612640eb80a111ca0a1c3b9864f14a63c9a13cc113281e09e417981130c0a0bec01d845105be231c87d808b1e3610141e58f1d2886366c28742fb85f60bca13cc2f30226124c31a82fb04f2022c78a42fb80165122179c1130c0a0e042498635032e09e41c08ed9044f101476f8ed52a863b4a089c2271d22044c11385ec855b17b4748427980e2014c232950b04f2481a141c587215106c622b81b084f7122c2068db70b8909e683a840d1b6e14f2113c22702263a0c0458e88844f021c113425d807a1522117d4571ded089e0898202841f119429b907483bb169c2ce90a482333c5c1148f04822718d4089816703ba49bc20987d30232119c477836d044e1ecc10786fb057617a433742279e5256143078f188233059c0298413210213e428084ed09164e8c2f787d324de07741138e070232317c11741b1a15210740d8422fa9d63a447798f191e9e3d5c7a88ead0b9a1b342cb847d0a4e133485488c91182231c41c890921f6186c2bd87e70a9d089e0899584843f317c75641dd83ba059c31f828100a6044c93784130fa6420428084f9023208767428e8d1d2a3a6c0efc03b0b9a114420292470f1907760b381df08ce18fc14081dd041f053c24584130fa636dc3d841dd82ce077c47784670916044c0ee841306624e8c2f79585034e101422880891d4a3bac01c8db883870e3c0e141a78d9e069a0efc63f0502059c245805302260e8c20987d3274642042f7850109f20464ac2820f0076077c74484050435077e20281de8233122c6db805d0da6284408c873a843717343678924841f067474241df88e6515c044910f1e363c8c474858c8377022474a419d81123baa0c6c235045e3bfa0b3c00b001d044e005800f019f10348df805d21d5003e7a18e8f01123c5a005c0cf001e01fc249806f001618d401f81fd009a2e64883807d042a0aa40ea81e703d6044c23384a50ced044e067803f001e01340fe800b173201fc249950904f20f940b3910700fa01bc10a82a903d207ac924825728e60ff40ae818d1d8e3b744b48f511e6e136c09694eb02263ab20c6c19701163c5475f89691e3a10cc09694271d4a044e9c984c524f5033e0078493009a01f4a8480cf00fe01bc005816702260f9478c8ef31e0e25a479b82ff2a85059e005800f09260134a848b99273601fc9d340cf801e124c026950900fa002c03f806f019e044e3028291013f027c0c6410f9e3a503c75f40cf80160f940cb808b019e3c54775845123fa443c474840308da25a42c68b6f001e013477f81d11732124ca84807d220e18fc140807f013e493c16d82e103be4a4c78982270f520dfc1b093df27ce0c1a067c00b001e01fc249804d2a1218fc1408b99274d027e15a8216801f002c1f2800f00160f940cb80870c050256020841909ae1a92007c5ed0c05002e0058113001e07f47058b06801f002c007935106f6119c31a8095087e1ecc0a7821a812b044c00580951d5a3a440078f1903763ca404f8ec7227204bc04890dd1ea20a4494e9121147a084c12d409f8016003c9a8837b028614d49cc947302da407a04ac00b001e17ac2df401582820782007c00b26a20674ac2837b02263a442fe800f002a0254756401582263c640dd804b08f201a41f2819d05fe0f0426691e90072232446088cb121a211c86f88cd264e159c0ae85ef013e3d5c36680cf1d8e024439690a1002a087478340cf87ca002c089819d05fe4bfc2768141019e3d4414e8b3b0652026ca3940cf8ace17d42f892ff019e05747028e090b2e0f442bc816709de1dec3be81090de2070c15683910e9a) (q (ReplayFast.packedGroup 6 0x18fc005838b0142015c06d87a90da6023c31a849312c64c5c5838a5c81b7026c369863502ce124c98b808f0c7e002c1c580a112c62c1ca39804d00de015c3d4818707ce00fc3d38f2700fa0b340bd82c101b24ab4126815703d21de205dc5610a42185c06d80ba83db146c08fd393023e030a0eec1331d89061e31a838b01361b4c31f800b0142015c334866b011e175c3ca87a10f521e9c0b3806f0926258c14f804d089a4c5c46f920527223c9c0ab84c103de0c9204dc63f00160e2c05080570136061c3d9816709260134aa39106830f023c31f800b0716028402b809b02ce061c331844d05c20b920c3c4930c6a218498b8b07037d026e04d863f00160e2c050808f02ce4864026818725122e64a39411b82120da208bc48f2ae612744ad9472813718fc005838b0142015c7ee808f0c6a026c23387b302ce124c302829f1e9a156408d8665262e0e745838117118a09e40ee81968237002c1c5863f0142015c3d9808f08ce3c9c14f85590c0a448c2498325007e085402681e91c7e2f14a84807d224a440204dc63f00160e2c05080571fba026c3328f4d03da003a04dc63f00160e2c05080571fba059c7a6809b07ce18fc005838b0142023c0f68663089a083408b91148137059c026808f042a00fc31f800b0716028402b879d0f5e3d340378fdd03da198c14f844d022e0a4401a84c10a82026c08d907b1c06493a148c63f00160e2c05080570cc60a7c026808f09263f7431a81d52a5e1a9c03e8b990e2213441b641ed892618fc005838b0142023c31a9317160e083413c8117a5720e3c1c6907a81d7370c15481ca81430a0473740578716023c31a80a1091e015c07586d30fa221843a9931f084e096c4ae811681d7015c0508167009a48640c381be80af02840b3804d030e01bc1489219011e07b431a80eb0716002c02b829d0cee0b1c183823d03e2055c12683411e4d015e21a8e03042608540268187091e51cc02b924909fe1a642c94369aae6072a0f6c08f0c6a0284247931702ce01340c3928928e503ce6e08d5f0ffe36fa075c0a10716023c005816701e601340c3806f091e18d498b87530fae03aa079c65f1c061432050c0a10da618d40f6866f08624c5c079808f02ce258c166947283db023c01f80f301421b4c1c586350bae17740f6866d02ce01bc249804d0aca0a7c01a93170ea61db490284c10a8103ce05086d30716023c31a8671257649ac21c83cd262e13cc3e580eb81d64e42071c4fb01c503ae01f821503d616a4a3940a181d6023c07981670c0a0134249838b00160b340508e03160d0b36026807d00de00fc0f382c0835b042429040f9ab260e5418b8d6913ea1fac6b540f381d6119c1c5808f001618d433b85d70bba059c14f8e03093503ae04780f9047a059c0d683b900160e2c07c8f4d011e059c0d6820d009a124c88380eb01e506b62498635160e1134333931681e70d3c34c832881d70134249950900de023c11e803f00161d0c8aa80d5160e06b428585170a2203cc0ad8bbf17ce2dac5f88bcf059a03aa07cc42f011e00fc1c5800b0c6a19c4579821327f6059c02691072a1201f482786991c062c1c10683f301f208545db947305520ca421980d903d247041f3829b06d110ce6498c670fda32421f3c3e71e4d10be047803f02ce01bc249804d00fe441c03e842f0e8a144a217c167009a124c04785dd0bae0e2c00583cd089a0a7c947820d07e60ca45cc8973240a02821f9cb6f213d059e1c58166862f0e5418b43e79e2e08ac78243d1897e03821e6c6350862197c3a943c98a222662070c0e10a050f1e1958f56876f218412d43b3866209ea106c20d07660edc85590248787084c07a437f9b5e0dfc6d8420d841a42bc81543b78b3e165c81143b38b4e40c42cd902c873b0e741d98c0b10162f421d9c80d0b610e765fd8bf910122f3a1cbc3970b2e16848354397a0e2166c834438b8716155c047438b811e00fc93882ac870308541d9437f8fce36ca1b7cc2505590c5e6988d0f062e35a21b6c4bd097214721a9d21500690d3e7d4834f1b6a20246ad434f900620043fd8d58868b20343fa8d70868323c45dd8bc106222ef219ac1c521920732199c38f016d0cc62cd85a11eb10cae5658f228183139c06043299aba54fc6da87ed1ab109ce3a4941e84db0c8c794426984da09cc1378269198109b61368c4104d631b2136c27504da30da191cf1301123a2a18fc31f1a3e350a18fc31f06460c5c696431f99f60c4468442ad855a080e101831b81162fb212dc6f904b61a8a18cc31919fe349c1858d4a8633359c3038d6285e707a40f88035087219ca141c2831e510af61c7838b0d450a0e2f18f4e84f73d3c2a68f5084f354b488e8daf0fe6355a10dc21b18c21fdc68883131a65089eaa782bd1b9e0d043fd8d6e84370e4488d8c60841b42ec106420f8b9a0a0a0ebc5cd036106a609b81b082771dcc18041178c6a1b4c4b1917c822704ec0f1410788a606a2004c117001201e204fc4ed0af5023e04781d70226041c302806f0522065402684930826420428080a0811f083ca75810703ae027c089804d092601bc7798f4f1e3200ec10d8ead007a089c763812d24de104c7a893a31e0e16ec1148e3d006a21cc04791d6844f027c7798f190a0a044c026809f03ae041c10794eb1de63d3c10d8ead04ba) (ReplayFast.packedGroup 6 0xce0198d9e843b3c747a8808904ee3d4410e808906b50aae2848b8c84ef3cec0018e94843b3d4410e808b0b1508760018f51043a022c80a421d9ea24bec1bb41a3848a325a07cc7bd223e17841f140c980b224ac06487e504f6068c3e1800b0d6603e20d1c1f10193002c2cd80c901f21f0c02c80a50345086e232907509d255ba052c041238a02920f7c09524aa0e1a0d3c23f0ce1007e3f2800b044e1f840ef82bf0562007c10b41a3855a4bec0cb819d81163c8207cc7e501f1027e7ae81311d9d016602c8f5100b2027c0458f1c813f03cc770805980b2027c3f2800b03e21f0c2cf80c90345027e0798edd00b30164079800b01161b440cb82ab1db2114404f8ee480b3166c07987e5001603240ce8f1500b2069c790405988a2002c0cb900500b21e4c1fe8b12834f1f0c0d1cdb303de1f841c781a3185d06762cd87e52b1e1f0c07c40c98fca002c064409f80b210143c94059891a01643e1846f0b36239404f925d1212091c2f78fbd0b020fea07ccdb3292e46cc07c834e81e703cc7a881a7033a086c0a192b28437069c079819d0016087410d8f2d0da23d8c1ca8ecb1e1608ac125889921fe09da10ececb29d23cec7b18f1d1e1601ac1df84510d72092c1268f471e1618c40a787b308ce158c29290cc834f03cc7a8819d034e03cc0058f3b1eb23d8c10e9389153a3ac210ec16b07fe2ca47a341a781e6069c7a8421b81e63c720d3c0f3001600ac7ac8ecb29d23cec7b185a100d614a435c8f0b077e18c4202910881e71f9400580f30f8611ec10e82c30d760c140d38f29072a086c78341a7829e382c7038f070496069c779823d088649845dc85d70991086e125821b27e235ac15982e0860f092c0d3430585860874079802b1e9e3cdc29383bf1e0e0b3603682cc85c3092ca508cf2859b1aec23d863104960a52161c21d1e310a564288b24813f123402c86b90b3611ec3e188ed11ca497449e89090bde2c941fd842d013d09362098b12843b03cc35c859b0f8606743f2800b1b66077e3f093f106d503ce0f88201033a002c07981df1df61b442cd87e51e620e5410a8d5718060ed2079c00b01e6077e0ef8f3e81e718fc140800b043a119c3d9814f1df6387c079421d8016067410086d11e7e3bec7ae845102ee04241fe879311ce230c8f483a91d6903ce07985628403002c790419d833a08047a8421b99e6525c6604201833a086c3e1847b043a1aec12682950402069c7c44295833a086c10e824d0d7611ec3e1824f1e0e069e31881a7129109e62e98f06849b1f947798e07003d08760ce8f18843706740f8c00b1ea906760ce81bb1e3906763f2863f0502007c030819c83df36cca4b8d56833b06740ef8f14833b1f9431f8281003e3a143f2863f0502007c0ce41a7927e1a22052cc2501490186044821c803f0f1c00f81a701f601843d9814d224a0b8419a41a7803e01843d98fdd007e002c8d98c2501ea0324136949b23560acc300824d034e196c36d81ef03e20c4c69487f11a4907c66a487f11a9907be6a083131a39069e0058199184a12541bd81ee80c3018401f800b184a03247e9801f1fba0ecc8608dae80c3007c3348fdd007e002c1bd81990212309424a82c3050e4e4425e84c10972147c03081fa81eb54b413c80f510161fe46e640f584f254b46b587f11acd03260d3821a813b053459980ff052a0cd2015d4eb07463cda00fc09d08ce007c00580c90566155c300824d005603cc2ae80f503ea132433740f581920274233801f005603cc2ae82b30016155c300824d099219d2079c467088e14cc29893910cdd03261e3809d08ce002c06482272aea310c0fa866e819302742338743129a07d4a0e409d803e155c04e82b3001645fc300800f078e03cc005801f013a155c06483c7292e069c198837e81930acc005917f0c020e44235874b01ea003cac2826d29d60f1c06480f39e321b347aa82010be633a2064c4030662069c25188ed1072243430f88130be61e0c67080891f4902762ab801f01920274005849504da0f1c11389b10fc2478caba87db057e1db4300819f0cda07c40798f190d9a0c5a079c6cb063203ca04ec00b04da04248e086f5078e1f6c8aa809d039a072c65f831e84371acc366906e8193007c0058671059a478c13680c904350b364a682271e46002c12f8268827704ec8908071033d03e63f087db05621bd47f440f5879247ba071c431294d027616680f9072d007e1bd823d0ce217742eb942d001600fc0719497074e0f0c0f581f9042651cc00f809d06ce0c1c3b886750872023c0e2409d875a0e9c58b81bd067a0274909958c81c708f433885dd001647040fc821306c21dbc113922504d23c8a04ec09d01ea038a067c405019d0bb6229858c853f0a7c74842e58d6e51ea16fc45b05d9068622d81a085a3116ca3540df8072037a041c2d1010505ee116817a82cf08a40b340db80d6036a16bc01b07a10b364008344858f14cc22242c188ae1092154c45105bd07fe11881fe853f022416b429d83fa2c1a148c467060902ce20c80b2849b175c1d0420d89c252ba0f7c467094907763a088e08087010c56941938576195a0c3c45b0c9505ee358893882cf1adc6d241578d5e21da006c22d0019036e1df872c814336649d2409b8c7e2f5a047c2c10325015e0ee8f268017002c1c5800f0136))))) (q (q (q (ReplayFast.packedGroup 6 0xd7c3cc93ea81ff03ec0a592f0818f03ec20c84e51462225415f851a818b03fc0a581cc810310c421e889280f302ac791821d00f20e1406380c51e2a3b547898f1b010223f4293845508de080c97d8f170782023477f40c59e26416c83480cd1ffa149c04082ad11fa4bec83183c108ea0312063cf15008230946f98df1008210640848a8d11b60074028804f01c228447b78755039a2c5c10b816d0592056203cc003055a031c00180ab1e263c8c10e81e500f23afc744823b067a3a9211dc039025e02449a5916b12a901e600183cb1e261b042e38079001e155c775823b034501e620286c102863a242378459077e012c084922b203e0734752815d00724d2c460910f108e2334474807912a64bfc2b384a3048e3c842b585ef1b161a7c31188190d4210c48c441e581563c62063c003055a000c1df80ab1e26087478c846f018e17f4076cebf05a23bfa063cf190d823c640018f13080a0dec6f880ed0bfa08ec16f80c681db0dec6f885fd0f0e0b7c86980c79dd6086475240c5811a410a055c0ab063e3cf41a78341063e03b4055821d011656140628f41018e516c79a81851bf60a7479f862507821154364846f2afe0d44761806b0a5a496488488e303ca1ddc43788cf06ae52ec0488ea886af3b0c79a849f2976108c1b883ea86a3050c29a816b2ada50a46c78431240246221a7c3410d920c7c07680ab2a9a022c0628f41018e53fc0d1434181563cdc18fcbe1063e000c101831f01da0d04001832b068b053c0f0434186820c7c00180ed01560d1419580031d1608e4364834f1d1e0ffc1a88e7f0072353c7434351a4560cf21a7c4130b8e1014a418c76868b4c843648e850b9e068a1a0c089063d0cf60a694bb09c203fc89288230a3a07141d5897885732a044bc82b906a20af2068d4bb09c2034218fcbe1063e000c15643318b9e516493f431f9eae0c7c07680ab018e3ca436185c70472155c0d1c3bd03450cb610981430a6a4e64a398a1102da2a0218fc0031d2202ac076831f0006087400780c705fe3ca411c85c70d8600fc1968c8d03ea369a196c1090472171c3618e091c0a065422c85430b5e2454488885d06623ab401c8abb07a618a431388c911821a5c466864d25fe1e141964331832a028c0a686e1297613840738895057e14745c488150ae22e5218fc5c7077a0acc06382450d86325a076c0ab01da0c7c79e43258d9e10146be41d7826e075a18fc00301da4cca070c52301c2148216fc357083a47a2131c5d32091082e20090d282af0b7c5168b9081c312dc07040ed84161b2407680ab043a0c7c79c8dfb1e6a165429383c1011656140cb826316360a7420181571e7d098e77782370d92098a18fc20b0d92087423780ed015651d41df80030112003c2fe83ff0a4e126447392771d0d082e055821d0416000c7a785271d2211f41df94750d860c662e3944a841702ac79b40ed815603b4364808b018a0c642098c25007e082a18cc6c92b0a516c7778237077a172418bc241192d082e1de85c7080a3612076c0ab28ea03b479b8ef30076173c361887b1e0d03b601f80ed00060dba076c03f24e25612055c0ed041602ac07b8376838720c40e191e481db082c07640eb80a642043e984f901d50b8612481fe841702ac1058377041602ac157d2fb0405082e055950f04160a7e1e580890705082e10e80ab2a1e47ac20c85950d9207ac00741ed81123a3a0f5c4031af9079e0448e8682a316740a841d580a612ec25b85e70069031e0a783af00aa031c9aa40ab81563d4a0c7c431081503dea87933281db4bec99940eb94961cea009c47b0026063a05dd03f05123f32055c6c3015501563d580548157010414f8c25058610640759051086e10e405d829f0156135c271804101ee50c464b81d501da31da07bc41901d6414421b843901760a7c05584d709c6010407b870d03ab075473c80e1035a04246e191c11fa6082c10a8067086e10c4084804f162e0af47b740f781d602ec14f80ab048610648288439083204246e184d709c601040f380e1035a47041d78e07042a135c20c804123aa292c41787cf218503ae16180bb01ee24ac0668419043a02ac26b804101d631dc6468c9f1452289c2e081eb01c2321c2b5856f07d24a1482640eb83ea02ea066c45b1e9d02ee14f80ab09ae042420c8041056603341208c9718ee02ec30480eb193d03b6304899d193d03ae7be93c28177141c281804f0175033615980eb01560a7c066914481d7090451340cd8b6a16dc27284d7021210640208195079603840d68cbd0482321c63b8b7518a6327c06682cf07d203b420388d710bd02ae14f8041184a0a7c05582c9083201041ee84390212219428d81ed057e009c05f40ab93d6106402083dd08720a7c08482e1062e146c15f82af05860424291851b03b206540758cc303ea31fc62980ab2916303a075c10903ea08540f5928f01c20ebc38780eb04d10c5e08481f505862dd2170c9eb083201041ee8439053e042428d85230166179438585b701c1029e0538d14853f0b8497d829e85c30a7c20c804119020b5c6408419008208741708313a0a20c1621882f685c324ac7aa86250d8617049d08f4f08b60b0c17042f797320bda170d0e912523d0c2f98b43136d0b5e5cc80d4858708b478342bf805e0b5a159c2371de5061e266818723d1) (ReplayFast.packedGroup 6 0x44fc272886507c210dc17480b3024a3fa2060c05509860bac247810924323d5c3e880c1075e052c5408cd1017a05e48a1825a818301547ab8469134604242b4819505063ca412180cf0182286c4a040cf82124864067955b2219033e1aa8fd7037a112c1a440c197562d9c45d85ac817b0a6406040b58c62092c0d7935e8133101444840638b2a018a03bc2890be63482032c5950a4e0ffc0f140579992278c613405580f2029402a8f2300ae104c7a08f5700ca05dc6f08efd0bde033a032cacb1ead015602b8413021201e4005863f00aa0a0403b8f151e3a11441c484051afa165478d84670f4e02f42af8315231201947898ea50b82026475f8e89007213140b28091025e0a141eb40778c7e015414084130212370c00580b508ce1e9c05e855f062a019404c8735098a135490986752b0a11442e08405079e232443c8089266a09b403b81f51d0902d602a800b049a56140dd84132b0e165419240998f4e119c2098dc30aba148c21e84490a621d449d185b5051d015678c805300163d4479b8f5508f60efc35b8099075e1ea402a882f00563d3c3e085271e0e01b43188851073d0266703841300a60424794809908ce1e9c2af83152312019475685c11d8e3a44048812f12aa21b4546887922f201dc0fd8ef281333d3c7948d9b1d5a083c03dc5571de5019620991ff02ee37847ec81a680af015c79180790c7e0264140800b08d61b3c7a094391eca3dac7118f4d08a2066c2f98efd0656013410a821313fa01ea02bc09900f2002c02b80651e2a042405e83af1e6a3cfc79d8f390d9e17cc2ca8dab290a257a032c0790132015c3d483af10661d543a8800b105e478c08480bd016a020408080e302820192080c0ff00ad02d602b87a9075e20cc3aa8751001620bc8f18109017a00ac07f80e3028250e405a8eab1e8a3d1c8978ec4816b072c0ae87e30e0e1c1427585fb0d9e53e40cd85f31ac636746d58dc704de151c64f823d1de9015e02b8f1500ae002c2358f351e7e100c79285f30d9e094c78140578c7e0a04005845100ae1e9c18a94bb0b8202d40408f171e423a9401c83d3119220e419740b5801618fc14083150b82119c3d39189297611441df846b287202d40808f471d563c9c7628091025e1cac78241018d7a170422885f3161600e475382531d4502d675a8f311ec63b3c01c852d025e0f4c46090df213a0bbc78740578016015c78b8f211e363c741c4811280f701ec12394851b5630c42ba85730d16234c1f54057a872015c0808f471d563c9c05a8f448203002ca1c8057015611ac35e8109032a04fc0b58451077e16542938499171a2c6c884842911ce2394316862f118623348f48ddb01ce0b041f5886309de1bc2055ceb51e623d8c05a8f5c80af50e422883bf001611ac0848195014604047a38e031e8a3d2c7008dfd0b2a149c05586cf00ae2e3458d91091b52039c316862f0996131c8f04101a872002c2358109032a022408081070d7a04fc089816b9e5a17cc1298f0a827f1af479585f304a63c22089c5951fa64f02083c0a308a20efc7988f631eba38747678e190b2a149c367806b02663f4c5c69109094636a46d580e711ce132c26385b310b223fc4a1875d020d0406084813f015607140b58dd8816b16542938112813301e47ab81090016026405a80bd88ce224c1d7814f0a66071ca7040b58132119c3d3918929762ff4005846b0c7e3ca405e905b18c6423484284232a2617cc35b95852742301c05a83fd04a6412205acfc91e5205dc81c80b50512348205ecf191e52002c23594390201026604c80bd02ea0ebc79b94391e9e3b1ca058eac82eb00ac79b8f2902e350e47a78ec701be3ab205ec0990212002c05e83af02821ea40e1882f0ea21d548f180e386c60d9411e82a2817b026479b8109001602f40b5804d039601ec1d880e31e323ca4005846b02033d547a186b70be603c61298f0681c70ff40bb92e4817b50e47aa8f431d223d3c75691e9239e4eaa04cce0b1ea203fc080803d005604240058283017a03c40378a35009a3f4c14680e3039605d40b891e528e61d5428882170132081c9f387e3105e1bb41348f1881c70eac0de922700f5026601e806f009a0a3408481cb02ea05c48f29473004e1d443aa82170186400c10380992a46441c388879501c503c6ac280f11d22059476340f1801e50e478c8f551d224eac12788d501b3213c99340bd8212002c66881c5039a31ac1d58b1716423f4c1fe80bd28e6036482d908d210a1adc2f98c0681b33c647aa8f431de61adc0cd40bd807a0b1406c80f1042e486c05e84d903f2484c17941019c1602aea678097027e00f4084810125e231ac9084079815601e478f40eb918249fa040c403080a4162017c553242200bc0474079815608740f280791daa16746f98df10406000c78a92fb1e2e0104101804d0832236c17b80d501ca10c40d9905107ba425c6be82ab1b560fa46d14079843a079403c80ab1e4607ac8f58df11e2a000c744806900a637cc1d7841301d606cc7908625052601569aa805501025472149cf15077e3c6c202930883d702ac791807903d60d1478d41eb83ca08740558f2300f23c5c2ca829303d63c52149c0031d1201a432080ff1d4907ae20c86c103d508ee0a580dc80ff0ebc84a816b009a052c03f84930482085c8838293272a)) (q (ReplayFast.packedGroup 6 0x1e4c1768f211e3a039c78d41418d8a1dfc59882ec813b508404e40df8c563bfa068c0251e2a0094775807700c314fc77f4025804a3cf45f08025804a01dc02a80611bf61b443f280891d1a0e4c90c829d28b63cfc7e981df1e6a17cc6e4406180aa01dc012954d0da20ef4a7f8316804b000c03b8055004a49bc2ab87e500c1009600180d100ee0154a1c80df0112003c0128117845a3a1a012c5c708da000c1bd8089182e11545588e99004a239c176878d2b0e09dc073c52f022d009622a86d1147e230c32691a7079e1ddc012958681bf1b442e383bd01123a1411b831681bb1eec65240d181a255fc03b845500aa1b4479283950f020224ac2839308de166c06e892f0d2e24d4476881309460ff430a8177034503763c08dfb1c9a193479f829d29fd034600180d1047209b2068c0d1000601dc02a86d10fca05040448e8b0b8e1e04326892d013a443c9a78e7e81a301543f287bb000601dcac386d10efe10142e38d91234e104c34b842111da0bb203bcf1900ee02f60e08e9080ef01cc999807724de01a4039805528ea1b1c05e8e071c163cdc7a883bf08fa034406e8ec70a5a037c3bb933b09aa039c7aa824f0c4a0a52073c14f082649bc029848b21021f4c02e82b90a0205aa06fd26f1ea23b1c29680550d8e05c206ec14f1e6e382c70386c70a6a0be49cc8f0704920a9ca398ef281a33d4423e8f37077e1b1ca3a8f4f0efe149c0b840bd817a0154363807724de1f9479482390f023cdc7568f5101a20374763809102ca04bc91f886d0d2e52fa06ec10900aa1f940a18b5b066903463dd80de817b366c03bc073266602f402a86c700ee15a40848195014603740bc854328ba03441598b75191a45bc073417980ee268c02a86c728ea3b1c79b8f4f1e8614a41df877f08f205c6783808d125239da06ec9a300aa1b1c3f28f29072a08e43c080dd247252ec59984310e661edc3b18b5702f2468c07a83a518d9037602a8f29072a1f943dd82831ad230340de95470b7901de039933300ee02f67568f371e8600e472b8f0680ef01dc02a87e51e9e00f4084956880ef01cc999805500ee1dfc2a180731d5a561401c82ff0f1d01de02a80770d8e3d4a03bc0732666150c039810900aa1f9406e8171024e0a0c05e958504f601dc3da85c70e0a288c6d341718a8600ac7638f51001b003478340dd8efe150c3f290bf09ce037406fc27b1b6103763dd94190f6901de05183090212065403b81d9052e3d4c3bf8b931a4e039c167885b228e0a2a03bc3bd1ea61dfc6e085c71e6d015e82c90651fc23f0c06f940b075e3c4a02ac07700aa4864195807700ae18fc140805502e2015490c958501ba01dc02b800b24de05d600781739d123c841ff83890be6084477f40dd80aa01dc02b863f050203740b8c41908ca01041ef85d50d4a04246e191d50f9a1e54414882f0eaa0eac58b88da81bb015493780552432003c03b80892b0a030c02b800b157e037499a80e3264a47a426293752b0d038e74c88c9127a0b9474340dda432022474c86bd157e03fc19180cf9d3217cc1298e8681870ffc937800e80af015490c93330186015c02a921900ee3a941bd8f231be20424937800f01ba3c5420c88db0412013c5088f6f0236033c10b40dda4323a24025847300720ffc9a588c1119a254c1f783ed10923c82067c75529c63df202bc05524324ccc02a921906f601dc195808926a21b240678041021249bc20c88db1d1e2a348bc8205009e100c5088f6f1aa2046c0ae826b042e038c02b40b18a5202448dd90a10aaa02bc05890d5059e229c42e8766819f015490c933300aa49bc03b80c324320224ac29335001e00e472b8e868187033c013c0fb007a1064272886501ba0b248bc80270185033e0678f2301fe05c402a80cf1e4648641bd8df102e63c6c89294a3042628420b8c05524324ccc02a921900ee033cac283bf13463c4c937800f08da03b20b5c3ad074e0b2a09fc86522aa129a067c0cf00ee015490c80ff0655033e02a89a301f601dc90c813f08c60dcc99980892b0e0c8c8df86c91d023a3c210806b0a520f04a4c80cf1d3104fe02a921904da015490c9333027e015407d807724321b2411c93512b0e0decac2814d038a55cc0a0c5c7034504fe02a921904da015490c933300ee08e4364805513464864937842101123a040d08e86824b0fd49d48352818300ec19840779e3201547ab80c11c16381c03b87a9075e20bc3e681ef00aa0494060407780163d5409286b708ca3ca40058f5524de47141c3913f1e863bcc19f93a100ee3ab2092d21924de044e7488f4300163d5417f86b70be60844783410788fe11dc7cf4101875e05bc0a081c881833c6402a92191eae030412f81090ad206540808309075e3d4c7488f550d62093c66d8cc116f216b4169891b25c6457486b41018182015490c825f04863d4c7838bf51ea9030602a9219091e0bac0608f571c0e1f447a7929d04b6112c21b93b681830154175848f021248647ab87d101820ebca3c87511c0e040412d955b1fad04062238d072285030602a8f5721620304051854302b2030402a8f5705d6123c90c87d1020218f431d8107086e010420c83dd1c0e4752083d21921623ca4051854324de00ac0b895848203096c1db82bd1501038e3aa947881833ab42a180550182033e01e926f0832) (q (ReplayFast.packedGroup 6 0x3c74280551d3100be01e80fb029a44940e283ab076200ba025c24f00aa012c2f9841f09a501de00f814f03c20172012c07b1e72026c00f802523fe027c0058076813f1b7c34a82fa804b01ec04d80730056009400f809f07263cfc79a85950a4e100ca0d88e7241a3c0a04fc04d00e601bc01586a90016124c2348f3d220e1a440cf85251bf60e4c79a8f03053a11bc1e0954b250901ee04d8003001601dc00f805d0136000c005809f00560aec35481091c1e3d147ae805500f63bd204fc09b0006002c03b9439003e017404d92190006002c01294e900560aec3548109017a030c10a8fd30426027c05591e91192443c49e88e909323d1c1728f0a81571f9490c82bb0d52377c7558eb113fa17cc2ca85270932363c0e581c5185a23b44728247104a049c49e88cd0d1636b46d48cc507d5027e7a58e1f1ec602ac75a89fd00ca52ac04f40c3818603248f4910f11d2126477b80551e8d032675580551d4102f608492190576028c7e980bd10e2380c70980c91c3d02f635480c3019e3d1c05e8ef0819f1aa406480551ded03263f286a90b2a126447388ed11ca230c41c88cd0be60fac1608b8b131a187a061cf631df602f624c803b132a0aa204dd3430bfa026c01293350112007c354840523d2443c47484991d2a02f40058abf24de038c74740bd80ba1aa499986df0b8e42c40c38e8104da0ebca0540498576012204dc09b029603ec00f92f100b9026e04d80250016022455f826d007a309474783ff007a3094747800b003e1aa4067409b8bfa007c354803d184a10841df802b004a0aec999837b0112003c13687871bae374c1ff82391b3e3a1410c85c71d022e440358529026624a4496883b03ee026c86f88cd221e189c31484c7099616549a589450002001447a83ed01de0442059c591128102760338051042d009600f80250fca017204ac7c3060d0176372800b0dc50096015801f05760424012800b00ba423c7339087268601dc03d800b211a42141e092192112149c235826320710176012800b021200ac00f82bb0d52017403b8f571c163d547a180551de601ee10a821300e901de90c8109003e104ca2d91ff26e237846cd92e525ce13e428086e30eaa1bdc1f8407593fa49946c7405d804a00ac089807b1e9e49bc7a8852700163a447aa847f077e09e202ac4010335009600f86df1e6e009400f86e5216249bc01586a9077e3d4c05e8f431e9e3b1c23c85c70a52512a012c0250aae007c37282bb00923ca47a78f371de6083c10f404980a6104c84087490a02017450884f909160fdc3e98a4b00ea1d5410b40258056007c3548f53017a3d0c7a78f511e6e0f0423c85270631007e024801f004a002c10d4049803e009402a926f01e5007e04e801f1256025200fc00f00ee00940058055012a007c790840301663e3c95888e5119a01244a940b388061c8c78d88d111d24ac204ed50f012b009402a80f300ee486400f800b02ea561203bcf19003f01dca87802500ee4714012863f013a0a0400580550fca01dc0848419070e02542ed8a8d11b601448e09221042e0adc158826504d219ac113801f0f3616140d6409d804a01dc8e280b3004a015403b809d2a1e3e7c7c2810702ce3e22059c0770166471401240b380e600940f8847f001e029e77981671e0d02760058fa3243203248594077804a002c02a87e501e6486404e93d500ee1b44044826d014e3a641ca8e8104be3a1c12582ef1972456466040a7828605bca2081c921720bf408e409d804a01540799219001601dc044809d0056561400795871d32030c05385a125624cd447380fb134623fc4618e81075214a413681332a29029e1ff9388813b01dc04480550da200940799219001600acac2800f1d0a3a64061819a80ef009402a80f32432044a012c07701ee009203bc0251256027402a80770efe3c6a03bc0252a1e0104612805500ee0274053800f0212100c6f8837b11b6013c02884190d8a02cc0b5811b072e35f2059c6c50fca1eec2018d90814f3c6404ec09d00aa0094a8780a70efe0a7a053c0250082309404e80b32a1e01543638089022e029a059c0250082309420c950f013a015436387e50f763644201800e813b015401287e50212106404e8fdd058602ca04ec0dd00aa1b1c7a7877f013a36c206ec0550d8e1f943dd8f2904721e0449840b38fca148c27187b50ec61b6c9c380f4813b01dc012841900aa1b1c3f28e07013a037405991c081bb04246e185211b9613fc4058d69074e51ca04ec7e504f5026e22a8121182a10b48c684a280ef0094495802523d60274775809d1e2e026c06e809d00aa3c6c236840300ed037678c809d81ba0094a879349004a042411b91bf01390346239846f1d29027602a86c7004a24aca8780dd0fca0a7c3bf809d014f1064a87810900aa1f940689335001e100c5c28c771b220d741ac80a717bd0376012892b1e9e009408491bf00aa1b1c159877f004a042446d805100aa1f94495809d0832085c88582e91efa0eb460280f481a3052c09f409d848a037203bc5c9028100960128271004a3c5403b8003004a0344744847300d2015436284550fca10142e380e726960f3c01c84c51d4a42fc04e8ebf1e3614a406f88ac81cf0094068803f00ee015436280031d12309478b840508e637cc22a8df11182443c46688e92756) (ReplayFast.packedGroup 6 0x1340c091f704ba074ca0040078a7654ea000c0011256005400f805d000e000420c800923de009a004c01524de000400f805d000e040490c800d05761b7c00780091e363c5c7528f1f1d123bac75f89331dfd002600f82bb0002001c02e86df001e49bc20c921900120ebc1ba824103ce0074201808926663194742826b03fd00767478f4905c23bc200ac025000210340068007003e01741d7801d00161ea48f8956f070e04343309097002a0d8200ec01f00ba001c00e86de804b0094004800106e6007c354950f01a200bc78d8f171e3a3c7c744840307821654293806901be4422017c001003e543c00486a9053e079c0f6806d078202249998e950c56100c98440278f520ebc02082bb021210646e181ef0f9a20b43aa809c801b000411d80068013007c000800d1e860024003800d1e86007c02e801d8aae012200ad1e322960fe2006c001003e003436f91c5001a3d5423b80a71e3100360038e0b1e32007c02e800b1ea600340268493053a3c1c161910700fe3bcc31582471d5a172401b9163149e53ea006c00112560004748801f00ba0aec0068f51001e007c02e90b1003e1aa40058f531e3203341e084791e9e3b1c2948ef30b92512a006c001000e002c7a980cd1d223c6400f805d002a00747638967001900960528000803b15a41f2814b018d003e08484191b8655cc16c400984361b7a003c00123d6007c000805d057610640848dc3125601041be8a8d003a009c028804f14223dbc0e6815902de05b405680e08003001c0008f14800f00bc004802500ee04240038451001e002c90c8001003e0174040938d03c203fca52812700ae3c7475280651e350096012802f8012026c00740258002001c00f805d001248648338f1308a20efc007800b0576042478e8f211e2e009478d87a706a252ec75f8ea5025e14b4048889b1dfd009690c8f1d1be6165444f88711dd5003e0048001036d00260008f15003e017400080070012002c00780770f4e119c8c48ebf1e2600947528091025e1014744845102e63c5c9378c251e3a00fc4aa8eeb233621a2012c7a708ce37cc0a69535229a1124019802e801f0024003801f00ba000478d8405001e0ebc012800b1e4200f47f6804b1dd5003e0038001080a00240058abf1e363a24790801f0d523c4c0308ea5099a47a403188c11e3a2334937800e80c3007c3548001000e3a2478d800900162afc78980691be63c8422883bf057600f40258eeb04323bfc75f95970c62094429482ef214e04542f98c2507cd012e2028e8908a2515c46088cd184a003e9d5800e8013002403b8009000e007c02e8001075e3c6c20280ff004b3a94a0580151d7d002600f800700ba000478980091be63c7c01280331d4a00e477f862b046638ea019c03f057603ec0a68267224a4ebc0e283ab073655cca39808f03d2504a012cf1f00c23baa004c0011e26007c00383bf05761aa46f98e891e3e3c6c23984050b8e061c75280331dd6086407640079e32000600f802500960004003945b1bf63cd4781829d030a3cfc79b846d0d52017436f85f30132094c7924007a686000600380250002012c0c282130006007c02e87a7013e516c90c800b08d6119c10a82bb0d5252ec250843d0aba13140049325119224f403a8e1f1bde0b947014075821201d2004ceab1d4e3ad41a68ea2800f0094000800300163d54025945b1e864864235801f0d520174a1c809f0be603c479440018012012c012801f00ba000404f8557003e01741d7943903ce022499980c51a9e00e473f4001804a007c02e800908a20efc0258001000e2afc36f84670f4e46240448e871d323a2c740806d0c62101444c8881110a443c46c85252a6a15740a684c5264a39fa003c053003e0aec005848b04e602cc04483c507763a2c929862b125238ec87f800700724ba473f82ef01fa3a02000c009003e1aa4a1c8001157e079c044800f06460d3474c4001804a50e400f800908a2012c2a182bb0d52002c21080892666003c1918dd30b8e08e41dd92531cae24a44968007000200e487f88cd221e248c97483ed07de18841e782f10be21c640ee4009804a3a4478382490096007c15d86a900ba0024794809f1ea648242ab82fe813f002c04c40099d220924705809f01563d4c00584670f4e3d548c4847f1d8e44e444c8883110a21fc435884d126e0e7c3e080091ea214bc24495730b1d00262968165001102ae1158e0b24a618ac49490ff04460bbc1968ec6813f3a441248f4305fe48247a9834b03e1026623387a7057608f49ea938d11264d748f185330a624ecc41687432721012e025805301323c0c79b8eef268647fc24682472a1207fc79e800b244d0266025801f013e02ac9a484510132079a055c6a91e0e3bcc74881d10452076c7a9800b1eaa29e4868409f8006026e005824c80f729e44a4404b804a01dc012801f0d52012c7818f371dde3cd41e0846d02ce4d0c0448f3f06a20e4c0058ec313963cf4aa58c008097009400f805d0d5250e402592190006002c3d3846b0136114404f80ab00f6528c27a40ab9de23bec1a68ee880f71144305404b809601ec044800b1d0e3a5c29f8e84809750e47838e911de63d0c7948653009607c47a9409f9e4e3cc402a8eec81373cdc7798f551e860bfc79485cd0be6187449094bb10ea160a03dc4510112)))) (q (q (ReplayFast.packedGroup 6 0x3fa021d26f0836040c82286d700863b5476d80f71da5010e22c80d108f2040404291791e463bfc75f80430b4a18ac07d41019e363c2407bc4010bf103ae247852f09c20cdc05fd1cd1c72415a02dc12d020e48ac04680eb016637946f38ed51dbe016c05f8edb1dae1b0c2008b8f1da203dc82240eb820e48ac04680eb020255241de810500c6091482286d707720b9c6344105828a09041ba8bd882030234083922b01d6003408080f78576123c29d8aa9027e03dca394101811a041c915904501d7031c07540f58b4a1afc6be405b8a76130c247840f09fa016c88c8589020a17dc8ca40eb820e025c2618c59016a01fc234926f020609f4a1c80ab0536040404440dd877e115c865408d81e203fc09d808d027a3b8c7708edf023a3b4a05fc097020600f4a2281451da202fc26280c11da502360988beb011a03740a0808508b2041c081841b077e3afc77f859908fa01a4315928d01ea13b44ef408d82622fac08380eb08b20efc0a081430a4e11f4042808d288e3c4a075c097020600f4a228145017e13140a580eb1e3a3bdc0608f0a81d7050c293847d08b20efc042808d01d63baa0a5cf1b1dea0304784413b827603fa083c0f1020d04fe0be849c820f041c067c0cf010e089476c4107820e045c0a58ea5010a04fa0a6cd7922ce35fa0a5c225025a089401c814b027a3b6c72b8ed2829704ec0a090450dae04dc26685c72152231c87d926716fd051e3aa85228287021477f4141810a3c6a09fc2251d3d04f61128ed4827712148ba4133a87247a2098c0851e3d046e0b1928c820f045c083811b09ed04be2588f148237046c112812d9e3e04860428ee2823749bc112811b0242021476941218c5608b408e85c70d86440c758411d8c56115c1df8e2f1252494a08dc5431e3a3b5475281910b8e149c2cc81b0820f046c0838b371e71046e59b8f5a820f49bc0838b371e11041e0838b371d5d041e3158459077e4e941128107166e04660428ede820f3c7478d8ed508fa117c9c191db0d1a041c75f4117800203fa08ac00b090a118407686350ea613cc05b4113a92206ac0cf411180e214d40cf410f810a3c82013c02707721f5445f40f7890a060c07b402788be12140134109845a02aa083c071044104061189422808f0a1c023409b89021044029809a8197032c78b40ff80e60ab207ec12d015900262a18009016903ee26280f481f3116c87440f78a7651349ff40f5825a057ca808f92816304c405840138d62004a023c04701f10056200801481e711dc172402980520afa078d2f5001503be870800a81db1b5400540e788ee094a071c6630325015635b805481c328b435640df88ee059a06ec16302be3b2a068c0851e2d033e0428f14819b093c17a40098012033205dc009017503260048f28818f002470340c580123812061c0091ea902f60048e08816b00247a940b380123b72056c0091d8d02ae0048f06814f00247ab40a5801241a204fc0091ea102760048fcc81330024756408f801242b2045c0091e8502260048ef2810f002479b408180123c6203fc0091c1501de0048fa080c336048d98d7e80af1224297819e8093120c2c440158b8e116484d4009801200540458497000201840058ee4802b002424b820100c1002603b804d092e002400086bd00fe0124228847100c2002c2028057007e02049378413091a00549b88de12752128c27685ef11da239449e8909287a3b4c04c8f0b0a9215f475e4081892e020400440578092101403b804d092e002400086bd00fe114423880610016021c9378413091a00549b893a9094613b447388e511862424a2b822f1da2023c2be803d0a923aea004c07f009211441df8471092e0184005805700023c6c76a84050d6a0c742d18ea50946239c47288c328ae3bac77f8631298a0b8c004407f813a01fc03b808b007e125c00080610c7e0a040448196813b01fc0458049080a01fc24b800108a2027203fc49700ee0004030804908a218fc140840500fe239c46194571dd600fc04f8f170113104c044409f80ee0124202845100fe239c47288cd11da24f435a804d08e217cc1f58eff0c6248343438685048e15dca33910680ff1ad424b80011daa37cc037806108ce18fc140941b28ca169c78e84b31e45015e02b8e8880930124045807e813b09547684049892e00040248ed880133afc0048f1c81374ea412e40999d460c74784405780e601da00ac0570029023e77a8ea1080a1654228813c8113123417b4061892e01840018074810f125c040c00106ed018624b806080ff012478a4077892e01d600082ac80cb26ec1a3406180020182031d321262901860248ed90092125c101808b036d012624b8001055e012202bd26f29d9012624b8001032e022c02b84970002514c02480411d12106416b4057810e125c00082af032d0126495804880a30c9c0f740498092125c025c00112d1012602484970002065c0ce80490096014424b8001032e022c1e084710686114c201941b11ce239477f86311cb20b8c08740518092125c0008118809f07bc085879d05a9012e024831b032e125c0004049881a46fc024943709d2063a024c053081a44b2019c22b016900be29382cc804f14d40a3827e804b00ec934401fa98a23f4a21401d811a3c3a00ac1511eb1003e18087710275003608194448013) (ReplayFast.packedGroup 6 0xcc01280a500a608d40058003010e13945a780bb013a04d40ad82451741009601280750066139404380030016115c026808100aa030a012c033098a01d40268195004a0264a079281051200dc056815d01b10096083803303b20c24025809f0b32009404c815b051204345df40258066131403a804d2a0e366c04394390049041e09c804a805301d49158029020b0a2404c40ff846a0202014c1d90612063411f803309be0a9462781b5034a06e45b68c13189205fc7d6401f80ea021c07f80990052027c00f80aa8053503c01440ff81fe021a014c087005203fe03a80030016030a014c0ad010e03fc04c809f24de022ca1c802881ff16640b0915b0131006600c838281f7006473f40f780323a0a075c0191d25038e00c8e8081c3006474540dd80323a3a06dc0191d31034600c8e9a819f006474440cb80323762053c0191d0d025600c8e8c811f006474b407780323a52038c0191d09016600c8dd48067023c03a80330016000c043405594d2104c02a808a806702ac0408033011e01d400080c7010e02cc03f80c30006119c038808900b24a6c9ba82c7088e14d4298809f015a4e44095843f019101660198075011e021c00184670002031c053807700ba01649258fd51f764dfa03bc0c3014e1aec03a8001016601dc125808f010e000c019805d00ea000422083b908ce023c0378059198212447ea829103020a845ab407184520744047807080f7029c23d86bb012900ce047803303a202041148071810e01ec06140338102014c04780070192030c019808f0002021c0598089280a026400f809f24de022c099806d81962322019c0c3011e001c0648053005600040598089015a03f42948033013e49bc045920d00e100ce01f80010166023c043863100da11ec00f80dd013221bc14b8103254a4902003c0c300a600ac00380cf013e11ec01980ac819f08ac029802b24de022c0b480ac800f0c24029807500560004067809f0302001c91a80d6819f0004059822b010e11ec293824b0c6201d402683bf003e43bc0e7825d01310336a0780748163020408480b4811f01d49cd80410002106418283dc811b04dc04c4085816602b4094809880ef02041cc80a680e324dc0794053803a023a014c4770161007678d804b003a00a401ac4871791007600e8f5a805300640148b9b1f0100a600c822500ed007600c804b0d62189431f8e931c1e10ac16e9425048e007479c93a521fa17bc494892722e249bc7ac401d9e8a383c55894251e71006602180ff0086006407b8035003a106c49584af0d5200a478a8eff011a3c5a014c01d083612bc354892b006a02140144035966e007600e8f1b0086046200ac6250be6005434240299db60214769808d1db1008e36c803f044a106c2308481274a014c57b8db7275214040678023019a425c01440238576118403885350222038c01a863900461572067c4e10206536437b8f78819b4ea490a8153024a2f140cc85628053120401487b3277a08f4579812481471c2c37b85d71f5502362f9840104210086207802080e7038493340698a721dac0cf401d822e089400c80f7011a033c1df801d00e6116c08b8225083601a423f86250d56028c09e8edb049e120493793a31dc217bc29390a6814701cc312847f011a033c1df845b022e01a4051926f15ee13b4042811b1e39028e00e80d0811b007408b8225003203a40688eda803b045c112801d025e023423c807300d2028a04bc5a50efe0532046c1170032089407b401d88f20f04039845b022e089400c80450606131404b8ee51d6a04dc0468f630a4e474400e88fc812f045c8ef80970be601cc35584790782116c0348527019a460a039c0731e3e01cc08b8225024102368ef8116802f13f400b40738032045c039808d012f3c7404280da811b045c20d808d022d01ce021852701f6045c03985990b2e3b4c76a8ee70c6220f476d80df1da2177c0758ed880e703ec039825f012e033408b81051e2a415407493a11e2e17cc66c410581f6041404b8117010a3b4c76c8ed1129221fc49b80e901e63b6a082c097022e177c09740cb927a03ca04bc10508ae0efc293847f022e01a477f8ed50c62058c04b80cb2519041622b83bf0a4e045c0428ed3059a3b9c080c6d9208903ee02180f7821e3b92075c3c108fe01a422b92791151036e1128ee081b314641bc40b1a3d2231c87d88571182437c01c84cd08ae28e488880db0c6202c2051c40111521514467409784a2036444740298f660832010c94b004200a2046c46126dd01e622e84150955015e36f8078805344644a590b500ad008e01184d508be1d249b98029111a04442dc87be80cb02b4044808b015614a41e084770ba5006600c8c1100020192041c237289e499a032c019182203fa031c4850951009e04b8071007a009a02dc41b020600f427093db278a455408f4043844a0002013c145288a019200cc019044a000400cc12f011a123c00c800b01da11842564019825a023402d810700860ef407f9549003249bc07b86a90dae009c76a8edf1db63b9c768877f046e082a013c41b0282021478b8f230b4a10046bc40198032123c05180730a5e138419b845f239a0cec36b8113064209843db802700c6091462e87270e6631a46288c8b193a326418580828087023402d810701fe03ac02140f7a08a)) (q (ReplayFast.packedGroup 6 0x1400c880f002e477c02180b9000a00d41de954b06ea09045d64019808605549868004802f0014384804d1eda10aca64803f08362ab49824015a0160012009c06f0009004615a94351ef9003626680c080171244241807480130e3405b4005819e001406d800d011e1ac400980750836004406e800b01d6116c0048401012a22bc2e080a701e650cc8734013819e004406e800501b60034047817b014d004600280750022005404a8409002e26fc009401580ea49bc03b8015044a03da00ac011001603ac59f80fb0b32001406d847b077e0034047862508b601d457b809b09da0964071401380ee001406d800d011e002c07580d10efe1f0c2cb806080230ff403a8481001a023c00280db001603ac22d93a324de033c2f780770a4e004c053400580ea001404a845d00c601d400284170129001603a841b001a023c2e383cb002203dc00580eb000a100406e926f019e01dc36185270b3206a40ab80fb01c2040c01380a701c6062c11681611856306c19c8c2e800b004407b800d011e002c075800501ea1f9404b400d80ea118400693bb01b5003e385937c801b01d400485df012a106c00680dd0be6100405380cf0cf6092c12f8014801b01d400480cf001603ac2ef809508ae0efc937883d00ee034401780a68017002403a845f001a036c4bb80950016106c25786d9019e029c12f80d10496003c1f285f3080200567e98cc6801f037401080228017002403a800d01b625dc04a83bf011e189422c86ab0016037423b85f3080200543e0841b1fa62b846bd800f119a20ec1f585250ada13b40248076801f002403a800d01b625dc04a808f0016037420086ab0b8e1164460891f07a60f3c30c8039098a1d2c82b80fa801b002c06e8075090a150c00c841b066e03bc04780cf001a14bc0538e57007203ec27080be801b01d422f841b019e002c06e854300321004077808f2622016c07d80391a9e029a004c0cf001e036c00480dd001a01c2007c075001e025402280fb0032089407b8137082a117482885c106061314495800900e201640658485015203440678083011e042c07680e302aa01e403b8115031605844d64011844a01d2007c0cf00e2002406e803b001e023c72b80a6801f033c038800901ba03c406d800d81be029a005cb3700e9002603a84110012025405080ef01d100260388d9b01f601d4937822500ee03dc0038b3701d5001e293859903ad0016068957700e9000e00280cd000a003400580070192030c03f8081018e022404f847b0006021c004804f0f8202ac35b8306801300340448033032a027c001808709ca002c4958053011a106402080c700ea020406184c5016a002411b91d1120a1a5c07c85c10625000e00580c308f6003404480750102001400380c9077e000c007805329d6149c2e980aa801f14d40a4953500f602aa002c00d001600cc002805309c2003c0618081011202b404c809f139e02ac43688851291003e005800500a601d449580870006119c019806f092200a429783270c6e2aa4063888c800b003400580c300fe02040638005013e49bc03280750922150c037844f005601440044005815a0034044807501fa150c01984c5009a001401584e5013202444e7803710d2215405780e511b500162cc81610016030c23d806b001a022405e80c50066131400391d1220a23f448080050022024404990df12123964851910f061e0264a0b94690c5a1394a498087114e0f5c2e888b2801b01d40fe800b0066001c064807f001e011c11e800d00a6052426a84df0f66119c012400d808e471400380c9001e003400f4047832a01d401f81fd0006021c20c831300ea000c043892b006613940058053011a135c05a800f00fe030c0fe84c500de17041ed85d900e6015c248806901ad009605181f32426017433a400f80ea020403f800b018600fc0fe8033098a01bc00380c9001e021c001802529d6508426a84df1f56028c05580990b820a3c01c8055091a0f54036808a804b01d40ca800f010e000c056807f03fa002c01984c5000e032401280532842135426f8fab08ce026404292130b82024401c802907ae027c8eb88c0804b02b400580c30066131403a80fd0a520094209926f26e2027c276847b23a205842cc925e804b02b4294800f010e0efc03580810016030c045847701561adc2f988dc801f02b403a800b007e07f401984c5032a24ac20c84e5238a014c04c800901224414007809e801701d40ca800b0926000c60480870082106417b400f89220bda003c02500ea00cc003800f011200fc03a81fd0096011c1fe91ef010e015603f83fd08ce002c03a806f009a00cca1c848d03aa04949538110808f00cc03f807503fa02ac954800b0186119c04080750052027c09580ad0222123404586b70be6039a007c00309ba021a003c00f006613940408075010e000c00580070155003e012808900aa01d41848195020e056c00780870006002c00f8052801f01d4019830925f647141218b99001e1b7c7e9841917622ebc3068ba6801f00fc0fe806f009a0c2424980d52a120f641c08047001e2e945da831117450156040822b015500a6037830c804b0094014804b89c200ca014c029026a0262014c195004a0c24025802902a5012e18481d9047e03fc18481d900662d3c0828ba0804b0764184819500ea) (q (ReplayFast.packedGroup 5 0x34016401f803e0112014c247005d0046014801080030404000400f801e000200ac0150001001e00380008037006c020400380060122022c01b008a0002009c01322d900be017800080bb106c00040198026000c00c401d8006007202dd5770001016666b800080af006c2684005800a3c8a02ad36f0001014e230800080a31b5c000404f800a3da2026c0051dcd00ee00983bc8073000c7ae403780063d6a01ac00300263ce2018c003000a3d7a016c0051d6d00ae0028f10804b001477e401180220092013c0131e75008e00980051e8100860098dfa803f0014711401b8e120002009c0130001004600f8000801f000c20d84af005e004c97282e9001e148c9d28010802b000c384801308360114379870109d600c2003c003000a3d7c7118eb7003e00a4012802f0e12004c7b28b3f07fa010401f8006800b0004002801b008d00260048000800b00040028009883600ea002c01500021c2400f87e50086001400b80090072008c02287430041008e00080150482006e230802c80131c2400f8745001201142308240800b1f94000800508c2006c00a8709004500163f28001002a1c2400286650036008e0228240800b0014000401b80061bcc37e87b4802f000c00b8000802b000400f87e5008600e40018001003e010c01480250fca00d400a805f0e8a008c38480130836011401d8041002e006c00489f5004e4f643ef84610d3230cc015803702aa2e94991836516f900de0018041003600ec091803702b60b6c1b0402b8006049c0c440158006000400a80170e12007c016841b155a00aa01dc103007a00ea00ac043002a324c0018c73100a06e40268fff0b2e4002026ccad18e609d44058ca71c7232aa00ac0150002007c3f2804300710056000841b002a012e2578000802b1f9400a8c670fe21fac6378fdd18e100563f687f90fe6324471c8c8e8007010c00a8002807300e40df400fa5ce1b74007814680933c249048f1a808f02c40238e171c2a0122023c047045a37cc6f880b1009301141ba404781620dd46f68def008b007c014802f083600fc0208024805700a401e802500560106268803b8052019a005c00b1551009e9b193f1004d00b620d802c80030004001c0030165001644380048073034c002403784ae001201ad509000900ce5898004805f10ac002402da6060012015d107000900a60268004804f44ec002402580fa0012011ca990009007e24380048027105c00f40098026001419980092275008619480210ffa1fc44058d70804300843fc88051ba100866b687eb1add007e002845d26050066707802d1bf5001e7b28efd1ebe3d040038eb6802f) (ReplayFast.packedGroup 3 0x8003007a005a001c00100ba00bc008801b00b2002a000c0050052004401780011e3a009c7b08e131e16000c00d83fd2411000e00080051e163d840138f1d000600fc01e8ef7001a3ac2002c00500020044017800700420174004800e800f0024008802f000a0004003804300260174007c01500b6015c00740138032379a003c009002a0004120804707fa010c0018007006600ecaa480130b32322a003c00507fa016a001c005003a00e4028800307fa012a001c001005200d4001803680030004002c043009a008c02e8009000a014c02a8006800b002400f8023000a013c012802b0062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36701 : (runProg 6 (evenMask 217) (s36701,get4 s36701 0) p36701).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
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
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h52 h68 h70 h84 h85 h88 h108 h112
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36701 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3278,(R Z7429 u88 88),(R u1 Z3 1)⟩,⟨Z936,Z4248,Z936,Z936⟩,⟨(R u52 Z1821 52),Z5179,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2645 u116 116),(R (R Z6067 u6 6) u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z350 u72 72),Z3521,Z7702,(R Z350 u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4458,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z1985 101),Z5479,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2815,(R (R Z6885 u6 6) u70 70),Z2815,Z2815⟩⟩,⟨⟨(R u68 Z605 68),Z3745,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R Z1495 u85 85),Z4616,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2205 108),Z5596,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2937 121),(R (R (R Z6960 u6 6) u70 70) u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z765,Z4056,Z765,Z765⟩,⟨(R u91 Z1585 91),Z5000,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2407,(R Z5773 u112 112),Z2407,Z2407⟩,⟨Z3173,Z7076,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3301,Z7458,(R u65 Z24 65)⟩,⟨Z1065,Z4348,Z1065,Z1065⟩,⟨(R u37 Z1878 37),Z5221,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u52 (R Z2673 u20 20) 52),(R (R Z6098 u6 6) u70 70),(R u52 (R Z2673 u20 20) 52),(R u52 (R Z2673 u20 20) 52)⟩⟩,⟨⟨Z455,Z3579,Z7788,Z455⟩,⟨Z1356,Z4494,Z1356,Z1356⟩,⟨(R u8 Z2031 8),Z5502,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2855,(R (R Z6903 u6 6) u70 70),Z2855,Z2855⟩⟩,⟨⟨Z668,Z3794,Z668,Z668⟩,⟨Z1512,(R Z4662 u112 112),Z1512,Z1512⟩,⟨(R (R u108 Z2274 108) u112 112),Z5643,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨(R u57 Z2953 57),(R (R (R Z6980 u6 6) u70 70) u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z784,Z4108,Z784,Z784⟩,⟨Z1630,Z5089,Z1630,Z1630⟩,⟨Z2449,Z5814,Z2449,Z2449⟩,⟨Z3195,Z7146,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3337,(R (R Z7567 u85 85) u88 88),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z4380,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z1897 101),Z5427,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2755,Z6316,Z2755,Z2755⟩⟩,⟨⟨Z508,Z3632,Z508,Z508⟩,⟨(R u91 Z1388 91),Z4532,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 Z2109 121),Z5538,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u52 Z2871 52),(R (R Z6921 u6 6) u70 70),(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z700,Z3830,Z700,Z700⟩,⟨Z1532,Z4692,Z1532,Z1532⟩,⟨Z2325,(R Z5689 u112 112),Z2325,Z2325⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7000 u6 6) u70 70),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z815,Z4148,Z815,Z815⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5125,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2541,Z5858,Z2541,Z2541⟩,⟨Z3211,(R Z7228 u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3437,(R Z7651 u88 88),(R u84 (R u68 Z177 68) 84)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4418,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z1934 101),Z5452,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2792,(R Z6486 u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u91 Z558 91),Z3668,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z4569,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u108 Z2156 108),Z5573,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R Z2909 u88 88),(R (R Z6941 u6 6) u70 70),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z728,Z3874,Z728,Z728⟩,⟨Z1548,Z4728,Z1548,Z1548⟩,⟨(R Z2378 u112 112),Z5741,(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨(R u57 Z3118 57),(R (R Z7028 u6 6) u70 70),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z907 u20 20),Z4188,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1762,Z5154,Z1762,Z1762⟩,⟨Z2587,(R (R Z6038 u6 6) u70 70),Z2587,Z2587⟩,⟨Z3262,(R Z7334 u88 88),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3282,Z7435,(R u1 Z9 1)⟩,⟨(R u91 (R u84 Z970 84) 91),Z4316,(R u91 (R u84 Z970 84) 91),(R u91 (R u84 Z970 84) 91)⟩,⟨Z1845,Z5185,Z1845,Z1845⟩,⟨(R u52 Z2650 52),(R (R Z6071 u6 6) u70 70),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u8 Z363 8),Z3536,Z7743,(R u8 Z363 8)⟩,⟨Z1324,Z4466,Z1324,Z1324⟩,⟨(R u101 Z1995 101),Z5487,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2830,(R (R (R Z6889 u6 6) u70 70) u88 88),Z2830,Z2830⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z3750,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1500,Z4632,Z1500,Z1500⟩,⟨(R u108 Z2253 108),(R Z5601 u112 112),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2941 121),(R (R (R Z6965 u6 6) u70 70) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z771,Z4074,Z771,Z771⟩,⟨(R u91 Z1592 91),Z5032,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2429 u112 112),Z5778,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3179,(R Z7099 u85 85),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3311 u112 112),Z7466,(R u65 Z28 65)⟩,⟨Z1096,Z4355,Z1096,Z1096⟩,⟨(R u37 Z1882 37),Z5276,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u37 Z2708 37),Z6162,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z472,Z3596,Z7795,Z472⟩,⟨(R u27 Z1365 27),Z4502,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2059 u72 72) u112 112),Z5506,(R (R Z2059 u72 72) u112 112),(R (R Z2059 u72 72) u112 112)⟩,⟨Z2859,(R (R Z6907 u6 6) u70 70),Z2859,Z2859⟩⟩,⟨⟨Z672,Z3810,Z672,Z672⟩,⟨Z1516,(R Z4670 u112 112),Z1516,Z1516⟩,⟨(R u37 Z2285 37),Z5649,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2974 121),(R (R Z6984 u6 6) u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u8 Z788 8),Z4116,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1636,Z5093,Z1636,Z1636⟩,⟨(R Z2457 u44 44),(R Z5841 u112 112),(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3199,(R Z7176 u88 88),Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z88,Z3384,(R Z7589 u85 85),Z88⟩,⟨Z1151,Z4392,Z1151,Z1151⟩,⟨(R u101 Z1902 101),Z5432,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2771,Z6332,Z2771,Z2771⟩⟩,⟨⟨Z512,Z3639,Z512,Z512⟩,⟨(R u91 Z1392 91),Z4540,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2126,Z5547,Z2126,Z2126⟩,⟨Z2875,(R (R Z6926 u6 6) u70 70),Z2875,Z2875⟩⟩,⟨⟨Z707,Z3840,Z707,Z707⟩,⟨Z1536,Z4700,Z1536,Z1536⟩,⟨Z2342,Z5702,Z2342,Z2342⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7006 u6 6) u70 70),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z827 u72 72) u112 112),Z4160,(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5132,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2554 52),Z5865,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3234,Z7249,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3445,(R Z7661 u88 88),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u8 Z1204 8),Z4426,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z1957 u70 70),Z5458,(R Z1957 u70 70),(R Z1957 u70 70)⟩,⟨Z2796,Z6558,Z2796,Z2796⟩⟩,⟨⟨(R Z588 u44 44),Z3691,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z4578,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2161,Z5577,Z2161,Z2161⟩,⟨(R u57 Z2917 57),(R (R (R Z6946 u6 6) u70 70) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z751,Z3879,Z751,Z751⟩,⟨Z1552,Z4910,Z1552,Z1552⟩,⟨Z2382,Z5748,Z2382,Z2382⟩,⟨(R u121 Z3138 121),(R (R Z7035 u6 6) u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u84 Z911 84),Z4204,(R u84 Z911 84),(R u84 Z911 84)⟩,⟨Z1773,Z5159,Z1773,Z1773⟩,⟨(R Z2591 u116 116),(R (R Z6046 u6 6) u70 70),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3266,Z7348,Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3289,Z7445,(R u1 Z16 1)⟩,⟨(R u91 Z982 91),Z4326,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u68 Z1851 68),Z5190,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u52 Z2658 52),(R (R Z6082 u6 6) u70 70),(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R u1 Z411 1),Z3546,Z7756,(R u1 Z411 1)⟩,⟨Z1331,Z4476,Z1331,Z1331⟩,⟨(R u101 Z1999 101),(R Z5492 u112 112),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2836,(R (R Z6893 u6 6) u70 70),Z2836,Z2836⟩⟩,⟨⟨Z640,Z3758,Z640,Z640⟩,⟨Z1504,Z4648,Z1504,Z1504⟩,⟨(R u108 Z2263 108),Z5606,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2945 121),(R (R (R Z6970 u6 6) u70 70) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z775,Z4088,Z775,Z775⟩,⟨Z1606,Z5047,Z1606,Z1606⟩,⟨(R Z2433 u112 112),Z5784,(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3183,(R Z7113 u88 88),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3315 u112 112),Z7482,(R u65 Z32 65)⟩,⟨Z1102,Z4362,Z1102,Z1102⟩,⟨(R u101 Z1889 101),Z5303,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2716 37),(R Z6188 u88 88),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z484,Z3604,Z7809,Z484⟩,⟨(R u91 Z1379 91),Z4510,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2063 u72 72) u112 112),Z5515,(R (R Z2063 u72 72) u112 112),(R (R Z2063 u72 72) u112 112)⟩,⟨Z2863,(R (R Z6912 u6 6) u70 70),Z2863,Z2863⟩⟩,⟨⟨Z678,Z3816,Z678,Z678⟩,⟨Z1520,Z4677,Z1520,Z1520⟩,⟨(R u101 Z2307 101),Z5659,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2978 121),(R (R Z6990 u6 6) u70 70),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z793,Z4130,Z793,Z793⟩,⟨Z1651,Z5098,Z1651,Z1651⟩,⟨(R u57 Z2490 57),(R Z5848 u112 112),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3203,(R Z7190 u88 88),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3394,(R Z7609 u85 85),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1164,Z4400,Z1164,Z1164⟩,⟨(R u37 Z1906 37),Z5437,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2777,(R Z6446 u85 85),Z2777,Z2777⟩⟩,⟨⟨(R u91 Z541 91),Z3645,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1398 27),Z4548,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2138 u44 44),(R Z5552 u112 112),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2879,(R (R Z6932 u6 6) u70 70),Z2879,Z2879⟩⟩,⟨⟨Z716,Z3859,Z716,Z716⟩,⟨Z1540,Z4712,Z1540,Z1540⟩,⟨Z2351,Z5713,Z2351,Z2351⟩,⟨(R u108 Z3090 108),(R (R Z7011 u6 6) u70 70),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u1 Z836 1),Z4168,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1734,Z5144,Z1734,Z1734⟩,⟨Z2561,Z5872,Z2561,Z2561⟩,⟨Z3245,Z7280,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3452,(R Z7673 u88 88),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1216,Z4436,Z1216,Z1216⟩,⟨(R u37 Z1961 37),Z5462,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2801,Z6584,Z2801,Z2801⟩⟩,⟨⟨(R u68 Z593 68),Z3713,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1456,Z4592,Z1456,Z1456⟩,⟨(R Z2193 u44 44),Z5582,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2929 57),(R (R Z6950 u6 6) u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z755,Z3883,Z755,Z755⟩,⟨(R u27 Z1560 27),(R Z4959 u112 112),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2388,Z5752,Z2388,Z2388⟩,⟨(R u121 Z3149 121),Z7042,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u84 Z920 84),Z4216,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1799,(R Z5165 u112 112),Z1799,Z1799⟩,⟨(R u52 Z2597 52),(R (R (R Z6054 u6 6) u70 70) u88 88),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3270,(R (R Z7411 u85 85) u88 88),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3294,Z7451,(R u65 Z20 65)⟩,⟨Z1044,Z4340,Z1044,Z1044⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5214,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R u52 Z2668 52),(R (R Z6093 u6 6) u70 70),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u65 Z441 65),Z3569,Z7771,(R u65 Z441 65)⟩,⟨Z1352,(R Z4486 u112 112),Z1352,Z1352⟩,⟨(R u8 Z2020 8),Z5496,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2841,(R (R Z6899 u6 6) u70 70),Z2841,Z2841⟩⟩,⟨⟨Z647,Z3763,Z647,Z647⟩,⟨Z1508,(R Z4656 u112 112),Z1508,Z1508⟩,⟨(R (R u108 Z2270 108) u112 112),Z5616,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨(R u57 Z2949 57),(R (R (R Z6974 u6 6) u70 70) u88 88),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z780,Z4098,Z780,Z780⟩,⟨Z1626,Z5065,Z1626,Z1626⟩,⟨Z2439,(R Z5796 u112 112),Z2439,Z2439⟩,⟨Z3188,Z7122,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3326,Z7523,(R u1 Z44 1)⟩,⟨Z1110,Z4370,Z1110,Z1110⟩,⟨(R u101 Z1893 101),Z5421,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2734 101),Z6234,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z501,Z3616,Z7817,Z501⟩,⟨(R u91 Z1383 91),Z4524,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u121 Z2096 121),Z5528,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2867,(R (R Z6917 u6 6) u70 70),Z2867,Z2867⟩⟩,⟨⟨Z687,Z3821,Z687,Z687⟩,⟨Z1527,Z4684,Z1527,Z1527⟩,⟨(R u101 Z2316 101),Z5670,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2982 121),(R (R Z6995 u6 6) u70 70),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u8 Z797 8),Z4140,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R Z1656 u88 88),Z5113,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u121 Z2525 121),(R Z5852 u112 112),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3207,Z7207,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3432,(R Z7643 u88 88),(R u65 Z127 65)⟩,⟨Z1194,Z4410,Z1194,Z1194⟩,⟨(R u37 Z1911 37),Z5443,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2784,(R Z6464 u88 88),Z2784,Z2784⟩⟩,⟨⟨(R u91 Z550 91),Z3661,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1421 91),Z4560,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2147 108),(R Z5567 u112 112),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2899,(R (R Z6936 u6 6) u70 70),Z2899,Z2899⟩⟩,⟨⟨(R Z722 u70 70),Z3864,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1544,Z4720,Z1544,Z1544⟩,⟨Z2365,(R Z5735 u112 112),Z2365,Z2365⟩,⟨Z3105,(R (R Z7022 u6 6) u70 70),Z3105,Z3105⟩⟩,⟨⟨Z883,Z4180,Z883,Z883⟩,⟨Z1749,(R Z5150 u112 112),Z1749,Z1749⟩,⟨Z2577,(R (R Z6032 u6 6) u70 70),Z2577,Z2577⟩,⟨Z3257,Z7299,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z326,Z3495,Z7688,Z326⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4446,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1971 37),Z5472,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2805,Z6624,Z2805,Z2805⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3722,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1476,Z4600,Z1476,Z1476⟩,⟨(R u108 Z2198 108),Z5590,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2933 121),(R (R Z6956 u6 6) u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z760,Z3890,Z760,Z760⟩,⟨(R u27 Z1571 27),Z4975,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2401,(R Z5768 u112 112),Z2401,Z2401⟩,⟨Z3160,Z7062,Z3160,Z3160⟩⟩,⟨⟨(R u84 Z924 84),Z4230,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1815,(R Z5174 u112 112),Z1815,Z1815⟩,⟨Z2639,(R (R Z6062 u6 6) u70 70),Z2639,Z2639⟩,⟨Z3274,(R Z7423 u88 88),Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3279,(R Z7431 u88 88),(R u1 Z4 1)⟩,⟨(R u27 Z954 27),Z4250,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u52 Z1824 52),Z5181,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2646,(R (R Z6068 u6 6) u70 70),Z2646,Z2646⟩⟩,⟨⟨Z352,Z3522,Z7709,Z352⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4460,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z1986 101),Z5480,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2824,(R (R Z6886 u6 6) u70 70),Z2824,Z2824⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3746,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1496,Z4620,Z1496,Z1496⟩,⟨Z2222,Z5597,Z2222,Z2222⟩,⟨(R u121 Z2938 121),(R (R (R Z6961 u6 6) u70 70) u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z766,Z4064,Z766,Z766⟩,⟨(R u91 Z1586 91),Z5003,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2424,Z5774,Z2424,Z2424⟩,⟨Z3174,Z7077,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3303,Z7462,(R u65 Z25 65)⟩,⟨Z1066,Z4350,Z1066,Z1066⟩,⟨(R u37 Z1879 37),Z5264,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2700,(R (R Z6100 u6 6) u70 70),Z2700,Z2700⟩⟩,⟨⟨Z459,Z3589,Z7789,Z459⟩,⟨Z1357,Z4496,Z1357,Z1357⟩,⟨Z2032,Z5503,Z2032,Z2032⟩,⟨Z2856,(R (R (R Z6904 u6 6) u70 70) u85 85),Z2856,Z2856⟩⟩,⟨⟨Z669,Z3795,Z669,Z669⟩,⟨Z1513,(R Z4664 u112 112),Z1513,Z1513⟩,⟨(R (R u108 Z2275 108) u112 112),Z5645,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨(R u57 Z2955 57),(R (R (R Z6981 u6 6) u70 70) u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u8 Z785 8),Z4110,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1631,Z5090,Z1631,Z1631⟩,⟨Z2450,(R Z5819 u112 112),Z2450,Z2450⟩,⟨Z3196,Z7150,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3339,(R (R Z7570 u85 85) u88 88),(R u65 Z69 65)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z4384,(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z1898 101),Z5428,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2764,Z6318,Z2764,Z2764⟩⟩,⟨⟨Z509,Z3633,Z509,Z509⟩,⟨(R u91 Z1389 91),Z4534,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2112,(R Z5544 u112 112),Z2112,Z2112⟩,⟨(R u52 Z2872 52),(R (R Z6922 u6 6) u70 70),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z701,Z3833,Z701,Z701⟩,⟨Z1533,Z4693,Z1533,Z1533⟩,⟨Z2329,(R Z5691 u112 112),Z2329,Z2329⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7001 u6 6) u70 70),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4150,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5127,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2544 52),Z5859,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3219,(R Z7229 u88 88),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z3439,(R Z7652 u88 88),(R u84 (R u68 Z181 68) 84)⟩,⟨(R Z1199 u88 88),Z4420,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z1936 101),Z5453,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2793,Z6536,Z2793,Z2793⟩⟩,⟨⟨Z560,Z3670,Z560,Z560⟩,⟨(R u91 Z1426 91),Z4572,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2157 108),Z5574,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z6943 u6 6) u70 70),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z733,Z3875,Z733,Z733⟩,⟨Z1549,Z4730,Z1549,Z1549⟩,⟨(R Z2379 u112 112),Z5743,(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨(R u121 Z3132 121),(R (R Z7029 u6 6) u70 70),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z908,Z4194,Z908,Z908⟩,⟨Z1763,Z5155,Z1763,Z1763⟩,⟨(R Z2588 u116 116),(R (R Z6040 u6 6) u70 70),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3263,(R Z7335 u88 88),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3283,Z7439,(R u1 Z10 1)⟩,⟨(R u91 (R u84 Z971 84) 91),Z4320,(R u91 (R u84 Z971 84) 91),(R u91 (R u84 Z971 84) 91)⟩,⟨(R u108 Z1846 108),Z5187,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u52 Z2652 52),(R (R Z6072 u6 6) u70 70),(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨(R u8 Z373 8),Z3538,Z7745,(R u8 Z373 8)⟩,⟨Z1328,Z4468,Z1328,Z1328⟩,⟨(R u101 Z1996 101),(R Z5488 u112 112),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2831,(R (R Z6890 u6 6) u70 70),Z2831,Z2831⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3752,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1501,Z4638,Z1501,Z1501⟩,⟨(R u108 Z2257 108),Z5602,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2942 121),(R (R (R Z6966 u6 6) u70 70) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z772,Z4076,Z772,Z772⟩,⟨(R u91 Z1596 91),(R Z5037 u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2430 u112 112),Z5779,(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3180,(R Z7109 u88 88),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3312,Z7467,(R u65 Z29 65)⟩,⟨Z1097,Z4356,Z1097,Z1097⟩,⟨(R u37 Z1883 37),(R Z5292 u112 112),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u37 Z2710 37),Z6178,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z475,Z3598,Z7803,Z475⟩,⟨(R u27 Z1372 27),Z4504,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2060 u72 72),Z5507,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u52 Z2860 52),(R (R Z6908 u6 6) u70 70),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z674,Z3811,Z674,Z674⟩,⟨Z1517,(R Z4672 u112 112),Z1517,Z1517⟩,⟨(R u37 Z2290 37),Z5655,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2975 121),(R (R Z6986 u6 6) u70 70),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z789,Z4120,Z789,Z789⟩,⟨Z1642,(R Z5095 u112 112),Z1642,Z1642⟩,⟨(R Z2458 u44 44),(R Z5843 u112 112),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3200,Z7180,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3386,(R Z7595 u85 85),(R u1 Z101 1)⟩,⟨Z1152,(R Z4394 u112 112),Z1152,Z1152⟩,⟨(R u101 Z1903 101),Z5433,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2774,(R (R Z6402 u85 85) u88 88),Z2774,Z2774⟩⟩,⟨⟨(R u27 Z518 27),Z3641,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1393 91),Z4542,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2134,Z5548,Z2134,Z2134⟩,⟨(R u52 Z2876 52),(R (R Z6927 u6 6) u70 70),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z709,Z3841,Z709,Z709⟩,⟨Z1537,Z4704,Z1537,Z1537⟩,⟨Z2345,Z5703,Z2345,Z2345⟩,⟨Z3052,(R (R Z7007 u6 6) u70 70),Z3052,Z3052⟩⟩,⟨⟨(R (R Z828 u72 72) u112 112),(R Z4162 u112 112),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨Z1712,Z5136,Z1712,Z1712⟩,⟨(R u52 Z2555 52),Z5869,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3239,Z7251,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3446,(R Z7662 u88 88),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u8 Z1209 8),Z4428,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1958,Z5459,Z1958,Z1958⟩,⟨Z2797,Z6560,Z2797,Z2797⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3692,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1430 91),Z4580,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2168,Z5578,Z2168,Z2168⟩,⟨(R u57 Z2918 57),(R (R (R Z6947 u6 6) u70 70) u88 88),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z752,Z3880,Z752,Z752⟩,⟨(R u27 Z1554 27),(R Z4914 u112 112),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2383,Z5749,Z2383,Z2383⟩,⟨(R u121 Z3142 121),(R (R Z7036 u6 6) u70 70),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u84 Z913 84),Z4206,(R u84 Z913 84),(R u84 Z913 84)⟩,⟨Z1786,Z5160,Z1786,Z1786⟩,⟨Z2592,(R (R Z6048 u6 6) u70 70),Z2592,Z2592⟩,⟨Z3267,Z7362,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3290,Z7447,(R u1 Z17 1)⟩,⟨(R u84 (R u68 Z1018 68) 84),Z4328,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5209,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u52 Z2659 52),(R (R Z6084 u6 6) u70 70),(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨(R u1 Z424 1),Z3563,Z7766,(R u1 Z424 1)⟩,⟨Z1345,Z4478,Z1345,Z1345⟩,⟨(R u101 Z2000 101),(R Z5493 u112 112),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2837,(R (R Z6895 u6 6) u70 70),Z2837,Z2837⟩⟩,⟨⟨Z642,Z3759,Z642,Z642⟩,⟨Z1505,(R Z4650 u112 112),Z1505,Z1505⟩,⟨(R u108 Z2264 108),Z5612,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z2946,(R (R (R Z6971 u6 6) u70 70) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z776,Z4092,Z776,Z776⟩,⟨Z1620,Z5052,Z1620,Z1620⟩,⟨Z2434,Z5785,Z2434,Z2434⟩,⟨Z3184,(R Z7115 u88 88),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3316 u112 112),(R Z7506 u88 88),(R u65 Z33 65)⟩,⟨Z1104,Z4364,Z1104,Z1104⟩,⟨(R u101 Z1890 101),Z5308,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2722,Z6194,Z2722,Z2722⟩⟩,⟨⟨Z488,Z3613,Z7810,Z488⟩,⟨(R u91 Z1380 91),Z4512,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2064,Z5516,Z2064,Z2064⟩,⟨(R u52 Z2864 52),(R (R Z6914 u6 6) u70 70),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z681,Z3817,Z681,Z681⟩,⟨Z1521,Z4678,Z1521,Z1521⟩,⟨(R u101 Z2310 101),Z5661,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2979 121),(R (R Z6991 u6 6) u70 70),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u8 Z794 8),Z4132,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R Z1653 u88 88),Z5099,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u57 Z2499 57),(R Z5849 u112 112),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3204,Z7192,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3413,(R Z7633 u88 88),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1170,Z4402,Z1170,Z1170⟩,⟨(R u37 Z1907 37),Z5439,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2778,(R Z6454 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u91 Z544 91),Z3649,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1400 27),Z4550,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2140 u44 44),Z5553,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2887,(R (R (R Z6933 u6 6) u70 70) u85 85),Z2887,Z2887⟩⟩,⟨⟨(R Z718 u70 70),Z3860,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1541,Z4714,Z1541,Z1541⟩,⟨Z2353,Z5715,Z2353,Z2353⟩,⟨(R u108 Z3094 108),(R (R Z7013 u6 6) u70 70),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u65 Z859 65),Z4170,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1735,Z5145,Z1735,Z1735⟩,⟨Z2566,(R (R Z6029 u6 6) u70 70),Z2566,Z2566⟩,⟨Z3246,(R Z7294 u85 85),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z300,Z3488,(R Z7676 u88 88),Z300⟩,⟨(R u8 Z1217 8),Z4440,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u37 Z1962 37),Z5463,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2802,Z6606,Z2802,Z2802⟩⟩,⟨⟨(R u108 Z595 108),Z3716,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1457,(R Z4594 u112 112),Z1457,Z1457⟩,⟨(R Z2194 u44 44),Z5583,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2930 121),(R (R Z6951 u6 6) u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z757,Z3885,Z757,Z757⟩,⟨(R u27 Z1564 27),Z4960,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2389,(R Z5754 u112 112),Z2389,Z2389⟩,⟨(R u121 Z3150 121),Z7047,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u84 Z921 84),Z4220,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1812,Z5171,Z1812,Z1812⟩,⟨(R u52 Z2600 52),(R (R (R Z6056 u6 6) u70 70) u88 88),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3271,(R Z7414 u85 85),Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3295,Z7453,(R u65 Z21 65)⟩,⟨Z1055,(R Z4342 u112 112),Z1055,Z1055⟩,⟨(R u108 (R u68 Z1862 68) 108),(R Z5215 u112 112),(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨(R u52 (R Z2669 u20 20) 52),(R (R Z6094 u6 6) u70 70),(R u52 (R Z2669 u20 20) 52),(R u52 (R Z2669 u20 20) 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3570,Z7773,(R u65 Z443 65)⟩,⟨Z1353,(R Z4488 u112 112),Z1353,Z1353⟩,⟨(R u8 Z2021 8),Z5497,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2850,(R (R Z6900 u6 6) u70 70),Z2850,Z2850⟩⟩,⟨⟨Z657,Z3764,Z657,Z657⟩,⟨Z1509,(R Z4657 u112 112),Z1509,Z1509⟩,⟨(R (R u108 Z2271 108) u112 112),Z5630,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R u57 Z2950 57),(R (R (R Z6976 u6 6) u70 70) u88 88),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z781,Z4100,Z781,Z781⟩,⟨Z1627,(R Z5066 u112 112),Z1627,Z1627⟩,⟨Z2443,Z5805,Z2443,Z2443⟩,⟨Z3192,Z7129,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3327,Z7525,(R u1 Z45 1)⟩,⟨Z1113,Z4372,Z1113,Z1113⟩,⟨(R u101 Z1894 101),(R Z5424 u112 112),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2738 101),(R Z6298 u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z504,Z3618,Z7836,Z504⟩,⟨(R u91 Z1384 91),(R Z4526 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2100 121),Z5532,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2868,(R (R Z6918 u6 6) u70 70),Z2868,Z2868⟩⟩,⟨⟨Z690,Z3823,Z690,Z690⟩,⟨Z1528,Z4686,Z1528,Z1528⟩,⟨(R u101 Z2317 101),Z5671,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6996 u6 6) u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z804,Z4142,Z804,Z804⟩,⟨(R Z1657 u88 88),Z5115,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u121 Z2529 121),Z5853,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3208,Z7209,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3433,(R Z7644 u88 88),(R u65 Z129 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4412,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u37 Z1913 37),(R Z5447 u112 112),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2788,(R Z6470 u88 88),Z2788,Z2788⟩⟩,⟨⟨(R u91 Z554 91),Z3663,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z4564 u112 112),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2150,(R Z5568 u112 112),Z2150,Z2150⟩,⟨(R Z2906 u116 116),(R (R Z6937 u6 6) u70 70),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R Z723 u70 70),Z3866,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1545,Z4722,Z1545,Z1545⟩,⟨Z2374,(R Z5736 u112 112),Z2374,Z2374⟩,⟨(R u57 Z3106 57),(R (R Z7024 u6 6) u70 70),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z901,Z4182,Z901,Z901⟩,⟨Z1755,Z5151,Z1755,Z1755⟩,⟨Z2584,(R (R Z6033 u6 6) u70 70),Z2584,Z2584⟩,⟨Z3258,Z7302,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3496,Z7691,(R Z347 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4448,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z1972 37),(R Z5474 u112 112),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2806,Z6684,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z602 68),Z3724,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1483,Z4608,Z1483,Z1483⟩,⟨(R u108 Z2200 108),(R Z5591 u112 112),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2934 121),(R (R Z6957 u6 6) u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z761,Z3891,Z761,Z761⟩,⟨(R u27 Z1572 27),Z4979,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2403,(R Z5769 u112 112),Z2403,Z2403⟩,⟨Z3161,(R Z7069 u85 85),Z3161,Z3161⟩⟩,⟨⟨(R u84 Z925 84),Z4236,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1817,(R Z5175 u112 112),Z1817,Z1817⟩,⟨(R Z2641 u116 116),(R (R Z6064 u6 6) u70 70),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3275,(R Z7424 u88 88),Z3275,Z3275⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3280,(R Z7432 u88 88),(R u1 Z5 1)⟩,⟨(R u91 (R u84 Z964 84) 91),Z4252,(R u91 (R u84 Z964 84) 91),(R u91 (R u84 Z964 84) 91)⟩,⟨(R u52 Z1830 52),Z5182,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2648 52),(R (R Z6069 u6 6) u70 70),(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨(R u8 Z361 8),Z3524,Z7733,(R u8 Z361 8)⟩,⟨Z1307,Z4462,Z1307,Z1307⟩,⟨(R u101 Z1987 101),(R Z5481 u112 112),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2827,(R (R Z6887 u6 6) u70 70),Z2827,Z2827⟩⟩,⟨⟨(R u108 Z607 108),Z3747,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1498 u85 85),(R Z4624 u112 112),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2251 108),Z5598,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2939 121),(R (R (R Z6962 u6 6) u70 70) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z768,Z4068,Z768,Z768⟩,⟨(R u91 Z1590 91),Z5017,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2425,Z5775,Z2425,Z2425⟩,⟨Z3176,Z7087,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3305,Z7463,(R u65 Z26 65)⟩,⟨Z1067,Z4352,Z1067,Z1067⟩,⟨(R u37 Z1880 37),Z5266,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2703 37),(R Z6118 u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z462,Z3591,Z7790,Z462⟩,⟨Z1358,Z4498,Z1358,Z1358⟩,⟨Z2049,Z5504,Z2049,Z2049⟩,⟨Z2857,(R (R (R Z6905 u6 6) u70 70) u88 88),Z2857,Z2857⟩⟩,⟨⟨Z670,Z3799,Z670,Z670⟩,⟨Z1514,(R Z4666 u112 112),Z1514,Z1514⟩,⟨Z2276,Z5647,Z2276,Z2276⟩,⟨(R u57 Z2956 57),(R (R Z6982 u6 6) u70 70),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u8 Z786 8),Z4112,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1632,Z5091,Z1632,Z1632⟩,⟨Z2451,(R Z5838 u112 112),Z2451,Z2451⟩,⟨Z3197,Z7161,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3341,(R Z7579 u85 85),(R u65 Z70 65)⟩,⟨(R (R Z1147 u70 70) u88 88),Z4386,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u101 Z1899 101),Z5430,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2766,Z6325,Z2766,Z2766⟩⟩,⟨⟨Z510,Z3635,Z510,Z510⟩,⟨(R u91 Z1390 91),Z4536,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2117,Z5545,Z2117,Z2117⟩,⟨Z2873,(R (R Z6923 u6 6) u70 70),Z2873,Z2873⟩⟩,⟨⟨Z703,Z3835,Z703,Z703⟩,⟨Z1534,Z4696,Z1534,Z1534⟩,⟨Z2335,Z5696,Z2335,Z2335⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7003 u6 6) u70 70),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z825 u72 72) u112 112),Z4152,(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5128,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2545 52),Z5863,(R u52 Z2545 52),(R u52 Z2545 52)⟩,⟨Z3232,(R Z7232 u88 88),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z3441,(R Z7654 u88 88),(R u84 (R u68 Z187 68) 84)⟩,⟨(R Z1200 u85 85),Z4422,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1937 101),Z5454,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2794,Z6538,Z2794,Z2794⟩⟩,⟨⟨Z565,Z3689,Z565,Z565⟩,⟨(R u91 Z1427 91),Z4574,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2158 108),Z5575,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R (R Z2911 u88 88) u116 116),(R (R Z6944 u6 6) u70 70),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z739,Z3876,Z739,Z739⟩,⟨Z1550,Z4732,Z1550,Z1550⟩,⟨Z2380,Z5745,Z2380,Z2380⟩,⟨(R u121 Z3136 121),(R (R Z7030 u6 6) u70 70),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z909 u20 20),Z4196,(R Z909 u20 20),(R Z909 u20 20)⟩,⟨Z1765,Z5156,Z1765,Z1765⟩,⟨(R Z2589 u116 116),(R (R Z6042 u6 6) u70 70),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3264,(R Z7337 u88 88),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3284,Z7441,(R u1 Z11 1)⟩,⟨(R u91 Z977 91),Z4322,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u68 Z1848 68),Z5188,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u52 Z2653 52),(R (R Z6078 u6 6) u70 70),(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨(R u8 (R (R Z374 u4 4) u6 6) 8),Z3539,Z7746,(R u8 (R (R Z374 u4 4) u6 6) 8)⟩,⟨Z1329,Z4470,Z1329,Z1329⟩,⟨(R u101 Z1997 101),(R Z5490 u112 112),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2833,(R (R Z6891 u6 6) u70 70),Z2833,Z2833⟩⟩,⟨⟨Z618,Z3756,Z618,Z618⟩,⟨Z1502,Z4640,Z1502,Z1502⟩,⟨(R u108 Z2258 108),Z5603,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2943 121),(R (R (R Z6968 u6 6) u70 70) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z773,Z4078,Z773,Z773⟩,⟨(R u91 Z1597 91),(R Z5038 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2431 u112 112),Z5780,(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3181,(R Z7110 u88 88),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3313 u112 112),Z7474,(R u65 Z30 65)⟩,⟨Z1099,Z4358,Z1099,Z1099⟩,⟨(R u37 Z1885 37),(R Z5293 u112 112),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2712 37),Z6180,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z478,Z3601,Z7806,Z478⟩,⟨(R u27 Z1377 27),Z4506,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2061 u72 72) u112 112),Z5508,(R (R Z2061 u72 72) u112 112),(R (R Z2061 u72 72) u112 112)⟩,⟨Z2861,(R (R Z6909 u6 6) u70 70),Z2861,Z2861⟩⟩,⟨⟨Z675,Z3813,Z675,Z675⟩,⟨Z1518,Z4674,Z1518,Z1518⟩,⟨(R u37 Z2291 37),(R Z5656 u112 112),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2976 121),(R (R Z6987 u6 6) u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4122,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1644,Z5096,Z1644,Z1644⟩,⟨(R Z2460 u44 44),(R Z5845 u112 112),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3201,Z7183,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3388,(R Z7597 u85 85),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1155,(R Z4396 u112 112),Z1155,Z1155⟩,⟨(R u101 Z1904 101),Z5434,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2775,(R Z6420 u85 85),Z2775,Z2775⟩⟩,⟨⟨(R u27 Z522 27),Z3642,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1395 27),Z4544,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2135,Z5549,Z2135,Z2135⟩,⟨(R u52 Z2877 52),(R (R Z6929 u6 6) u70 70),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z710,Z3854,Z710,Z710⟩,⟨Z1538,Z4708,Z1538,Z1538⟩,⟨Z2348,Z5704,Z2348,Z2348⟩,⟨(R u52 Z3070 52),(R (R Z7008 u6 6) u70 70),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R (R Z829 u72 72) u112 112),(R Z4164 u112 112),(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨Z1726,Z5139,Z1726,Z1726⟩,⟨(R u52 Z2557 52),Z5870,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3240,Z7266,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3447,(R Z7664 u88 88),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u8 Z1211 8),Z4432,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u37 Z1959 37),Z5460,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2798,Z6564,Z2798,Z2798⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3694,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1447,Z4584,Z1447,Z1447⟩,⟨Z2170,Z5579,Z2170,Z2170⟩,⟨(R u57 Z2924 57),(R (R Z6948 u6 6) u70 70),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z753,Z3881,Z753,Z753⟩,⟨(R u27 Z1558 27),Z4953,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2385,Z5750,Z2385,Z2385⟩,⟨(R u121 Z3143 121),Z7037,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z916,Z4210,Z916,Z916⟩,⟨Z1787,Z5162,Z1787,Z1787⟩,⟨(R Z2593 u116 116),(R (R (R Z6050 u6 6) u70 70) u85 85),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3268,Z7371,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3291,Z7448,(R u1 Z18 1)⟩,⟨(R u84 (R u68 Z1029 68) 84),Z4332,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R u108 Z1855 108),Z5212,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u52 Z2661 52),(R (R Z6090 u6 6) u70 70),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3564,Z7767,(R u65 Z434 65)⟩,⟨Z1347,Z4480,Z1347,Z1347⟩,⟨Z2009,Z5494,Z2009,Z2009⟩,⟨Z2839,(R (R Z6896 u6 6) u70 70),Z2839,Z2839⟩⟩,⟨⟨Z643,Z3760,Z643,Z643⟩,⟨Z1506,(R Z4652 u112 112),Z1506,Z1506⟩,⟨(R u108 Z2265 108),Z5613,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z2947 57),(R (R (R Z6972 u6 6) u70 70) u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z777,(R Z4094 u112 112),Z777,Z777⟩,⟨Z1621,Z5053,Z1621,Z1621⟩,⟨Z2437,Z5787,Z2437,Z2437⟩,⟨Z3186,(R Z7116 u88 88),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3321,Z7512,(R u65 Z34 65)⟩,⟨Z1106,Z4366,Z1106,Z1106⟩,⟨(R u101 Z1891 101),Z5419,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2729 101),Z6222,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z497,Z3614,Z7811,Z497⟩,⟨(R u91 Z1381 91),Z4516,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u57 Z2067 57),Z5519,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u52 Z2865 52),(R (R Z6915 u6 6) u70 70),(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z683,Z3818,Z683,Z683⟩,⟨Z1524,Z4680,Z1524,Z1524⟩,⟨(R u101 Z2311 101),Z5662,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2980 121),(R (R Z6992 u6 6) u70 70),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u8 Z795 8),Z4136,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R Z1654 u88 88),Z5100,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u121 Z2516 121),(R Z5850 u112 112),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3205,Z7196,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3415,(R Z7635 u88 88),(R u65 Z125 65)⟩,⟨Z1173,Z4404,Z1173,Z1173⟩,⟨(R u37 Z1908 37),Z5441,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2779,(R Z6456 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u91 Z546 91),Z3651,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1401 27),Z4552,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2144 108),Z5557,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2888,(R (R (R Z6934 u6 6) u70 70) u88 88),Z2888,Z2888⟩⟩,⟨⟨(R Z719 u70 70),Z3861,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1542,Z4716,Z1542,Z1542⟩,⟨Z2354,Z5716,Z2354,Z2354⟩,⟨(R u108 Z3097 108),(R (R Z7014 u6 6) u70 70),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u65 Z866 65),Z4176,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1736,Z5146,Z1736,Z1736⟩,⟨Z2573,(R (R Z6030 u6 6) u70 70),Z2573,Z2573⟩,⟨Z3247,Z7296,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3489,(R Z7677 u88 88),(R u8 Z308 8)⟩,⟨(R u8 Z1221 8),(R Z4442 u112 112),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u37 Z1969 37),Z5467,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2803,Z6618,Z2803,Z2803⟩⟩,⟨⟨(R u68 Z596 68),Z3718,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1469,(R Z4596 u112 112),Z1469,Z1469⟩,⟨(R Z2195 u44 44),Z5587,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2931 121),(R (R Z6953 u6 6) u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z758,Z3886,Z758,Z758⟩,⟨(R u27 Z1565 27),Z4962,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2392,Z5760,Z2392,Z2392⟩,⟨Z3155,(R Z7056 u88 88),Z3155,Z3155⟩⟩,⟨⟨(R u84 Z922 84),(R Z4226 u112 112),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1813,(R Z5172 u112 112),Z1813,Z1813⟩,⟨(R u52 Z2604 52),(R (R Z6058 u6 6) u70 70),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3272,(R Z7415 u85 85),Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3297,Z7455,(R u65 Z22 65)⟩,⟨Z1060,(R Z4344 u112 112),Z1060,Z1060⟩,⟨(R u37 Z1873 37),Z5216,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u52 (R Z2670 u20 20) 52),(R (R Z6095 u6 6) u70 70),(R u52 (R Z2670 u20 20) 52),(R u52 (R Z2670 u20 20) 52)⟩⟩,⟨⟨(R u65 Z447 65),Z3572,Z7774,(R u65 Z447 65)⟩,⟨Z1354,Z4490,Z1354,Z1354⟩,⟨Z2028,Z5498,Z2028,Z2028⟩,⟨Z2853,(R (R Z6901 u6 6) u70 70),Z2853,Z2853⟩⟩,⟨⟨Z665,Z3783,Z665,Z665⟩,⟨Z1510,(R Z4658 u112 112),Z1510,Z1510⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z5634 u112 112),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨(R u57 Z2951 57),(R (R (R Z6977 u6 6) u70 70) u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u8 Z782 8),Z4102,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1628,Z5067,Z1628,Z1628⟩,⟨Z2444,Z5807,Z2444,Z2444⟩,⟨Z3193,Z7135,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3331,Z7528,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1139,Z4374,Z1139,Z1139⟩,⟨(R u101 Z1895 101),Z5425,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2740 101),(R Z6302 u88 88),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z506,Z3619,Z7846,Z506⟩,⟨(R u91 Z1385 91),(R Z4528 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 Z2102 121),Z5536,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2869,(R (R (R Z6919 u6 6) u70 70) u85 85),Z2869,Z2869⟩⟩,⟨⟨(R Z697 u6 6),Z3824,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1529,Z4688,Z1529,Z1529⟩,⟨(R u101 Z2320 101),Z5685,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6998 u6 6) u70 70),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z806,Z4144,Z806,Z806⟩,⟨(R Z1658 u88 88),Z5116,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R u121 Z2532 121),Z5854,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3209,(R (R Z7215 u85 85) u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3434,(R Z7649 u88 88),(R u65 Z130 65)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4414,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z1932 101),Z5448,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2790,(R Z6472 u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u91 Z555 91),Z3665,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1423 91),Z4566,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2154 108),(R Z5570 u112 112),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z6938 u6 6) u70 70),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z724,Z3868,Z724,Z724⟩,⟨Z1546,Z4724,Z1546,Z1546⟩,⟨(R Z2376 u112 112),(R Z5737 u112 112),(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨(R u57 Z3110 57),(R (R Z7025 u6 6) u70 70),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z904 u20 20),Z4184,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1760,Z5152,Z1760,Z1760⟩,⟨Z2585,(R (R Z6034 u6 6) u70 70),Z2585,Z2585⟩,⟨Z3259,(R Z7321 u85 85),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3517,Z7695,(R Z348 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4450,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z1973 37),Z5475,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2811,Z6688,Z2811,Z2811⟩⟩,⟨⟨Z603,Z3742,Z603,Z603⟩,⟨Z1489,Z4612,Z1489,Z1489⟩,⟨(R u108 Z2201 108),Z5593,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2935 121),(R (R Z6958 u6 6) u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z763,Z4052,Z763,Z763⟩,⟨(R u91 Z1580 91),Z4980,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2404,(R Z5770 u112 112),Z2404,Z2404⟩,⟨Z3170,Z7071,Z3170,Z3170⟩⟩,⟨⟨Z929,Z4242,Z929,Z929⟩,⟨Z1818,(R Z5176 u112 112),Z1818,Z1818⟩,⟨(R Z2642 u116 116),(R (R Z6065 u6 6) u70 70),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3276,(R Z7426 u88 88),Z3276,Z3276⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3281,Z7434,(R u1 Z6 1)⟩,⟨(R u91 (R u84 Z967 84) 91),Z4314,(R u91 (R u84 Z967 84) 91),(R u91 (R u84 Z967 84) 91)⟩,⟨(R (R Z1840 u4 4) u44 44),Z5183,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R u52 Z2649 52),(R (R Z6070 u6 6) u70 70),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u8 Z362 8),Z3525,Z7742,(R u8 Z362 8)⟩,⟨Z1319,Z4464,Z1319,Z1319⟩,⟨(R u101 Z1988 101),Z5484,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2829,(R (R (R Z6888 u6 6) u70 70) u85 85),Z2829,Z2829⟩⟩,⟨⟨(R u68 Z608 68),Z3749,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R Z1499 u85 85),Z4626,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2252 108),Z5599,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2940 121),(R (R (R Z6963 u6 6) u70 70) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z770,Z4072,Z770,Z770⟩,⟨(R u91 Z1591 91),Z5020,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2427,Z5776,Z2427,Z2427⟩,⟨Z3178,(R (R Z7095 u85 85) u88 88),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3308,Z7465,(R u65 Z27 65)⟩,⟨Z1095,Z4354,Z1095,Z1095⟩,⟨(R u37 Z1881 37),Z5273,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u37 Z2706 37),(R Z6122 u88 88),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z471,Z3593,Z7794,Z471⟩,⟨(R u27 Z1363 27),Z4500,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2058 u112 112),Z5505,(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨Z2858,(R (R Z6906 u6 6) u70 70),Z2858,Z2858⟩⟩,⟨⟨Z671,Z3805,Z671,Z671⟩,⟨Z1515,(R Z4668 u112 112),Z1515,Z1515⟩,⟨(R u37 Z2278 37),Z5648,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2973 121),(R (R Z6983 u6 6) u70 70),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z787,Z4114,Z787,Z787⟩,⟨Z1635,Z5092,Z1635,Z1635⟩,⟨Z2455,(R Z5839 u112 112),Z2455,Z2455⟩,⟨Z3198,Z7162,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3382,(R Z7588 u85 85),(R u65 Z71 65)⟩,⟨Z1148,Z4388,Z1148,Z1148⟩,⟨(R u101 Z1901 101),Z5431,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2768,Z6328,Z2768,Z2768⟩⟩,⟨⟨Z511,Z3637,Z511,Z511⟩,⟨(R u91 Z1391 91),Z4538,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2122,Z5546,Z2122,Z2122⟩,⟨Z2874,(R (R Z6924 u6 6) u70 70),Z2874,Z2874⟩⟩,⟨⟨Z704,Z3837,Z704,Z704⟩,⟨Z1535,Z4698,Z1535,Z1535⟩,⟨Z2341,Z5700,Z2341,Z2341⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7004 u6 6) u70 70),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z826 u112 112),Z4156,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5129,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2553 52),Z5864,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3233,Z7238,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3443,(R Z7655 u88 88),(R (R u68 Z189 68) u72 72)⟩,⟨Z1203,Z4424,Z1203,Z1203⟩,⟨(R u101 Z1939 101),(R Z5457 u112 112),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2795,Z6540,Z2795,Z2795⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3690,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u91 (R u84 Z1428 84) 91),Z4576,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨(R u108 Z2159 108),Z5576,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2915 57),(R (R Z6945 u6 6) u70 70),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z744,Z3878,Z744,Z744⟩,⟨Z1551,Z4906,Z1551,Z1551⟩,⟨(R Z2381 u112 112),Z5747,(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨(R u121 Z3137 121),(R (R Z7034 u6 6) u70 70),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u84 Z910 84),Z4202,(R u84 Z910 84),(R u84 Z910 84)⟩,⟨Z1771,(R Z5158 u112 112),Z1771,Z1771⟩,⟨(R Z2590 u116 116),(R (R Z6044 u6 6) u70 70),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3265,(R Z7341 u88 88),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3288,Z7444,(R u1 Z15 1)⟩,⟨(R u91 Z980 91),Z4324,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 Z1849 108),Z5189,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u52 Z2655 52),(R (R Z6080 u6 6) u70 70),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z406,Z3545,Z7747,Z406⟩,⟨Z1330,Z4472,Z1330,Z1330⟩,⟨(R u101 Z1998 101),(R Z5491 u112 112),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2834,(R (R Z6892 u6 6) u70 70),Z2834,Z2834⟩⟩,⟨⟨Z621,Z3757,Z621,Z621⟩,⟨Z1503,Z4644,Z1503,Z1503⟩,⟨(R u108 Z2259 108),Z5604,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2944 121),(R (R (R Z6969 u6 6) u70 70) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z774,Z4080,Z774,Z774⟩,⟨(R u91 Z1598 91),Z5043,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2432 u112 112),Z5783,(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3182,(R Z7112 u88 88),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3314 u112 112),Z7478,(R u65 Z31 65)⟩,⟨Z1100,Z4360,Z1100,Z1100⟩,⟨(R u37 Z1888 37),(R Z5294 u112 112),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u37 Z2714 37),(R Z6186 u88 88),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z481,Z3602,Z7807,Z481⟩,⟨(R u91 Z1378 91),Z4508,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2062 u72 72) u112 112),Z5511,(R (R Z2062 u72 72) u112 112),(R (R Z2062 u72 72) u112 112)⟩,⟨Z2862,(R (R Z6911 u6 6) u70 70),Z2862,Z2862⟩⟩,⟨⟨Z677,Z3814,Z677,Z677⟩,⟨Z1519,Z4676,Z1519,Z1519⟩,⟨(R u101 Z2304 101),Z5658,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2977 121),(R (R Z6989 u6 6) u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u8 Z792 8),Z4124,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1648,Z5097,Z1648,Z1648⟩,⟨(R Z2461 u44 44),(R Z5847 u112 112),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3202,Z7186,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3390,(R Z7602 u85 85),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1158,Z4398,Z1158,Z1158⟩,⟨Z1905,(R Z5436 u112 112),Z1905,Z1905⟩,⟨Z2776,(R Z6442 u85 85),Z2776,Z2776⟩⟩,⟨⟨(R u27 Z531 27),Z3644,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1397 27),Z4546,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2137,Z5550,Z2137,Z2137⟩,⟨(R u52 Z2878 52),(R (R Z6930 u6 6) u70 70),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z713,Z3858,Z713,Z713⟩,⟨Z1539,Z4710,Z1539,Z1539⟩,⟨Z2350,Z5711,Z2350,Z2350⟩,⟨(R Z3075 u44 44),(R (R Z7010 u6 6) u70 70),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z830,Z4166,Z830,Z830⟩,⟨Z1733,(R Z5141 u112 112),Z1733,Z1733⟩,⟨Z2560,Z5871,Z2560,Z2560⟩,⟨Z3241,Z7278,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3449,(R Z7665 u88 88),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u8 Z1215 8),Z4434,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z1960 37),Z5461,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2800,Z6570,Z2800,Z2800⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3708,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1455,Z4588,Z1455,Z1455⟩,⟨Z2181,Z5580,Z2181,Z2181⟩,⟨(R u57 Z2928 57),(R (R Z6949 u6 6) u70 70),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z754,Z3882,Z754,Z754⟩,⟨(R u27 Z1559 27),Z4955,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2387,Z5751,Z2387,Z2387⟩,⟨(R u121 Z3144 121),Z7038,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z918,Z4212,Z918,Z918⟩,⟨Z1788,Z5163,Z1788,Z1788⟩,⟨Z2594,(R (R (R Z6052 u6 6) u70 70) u85 85),Z2594,Z2594⟩,⟨Z3269,Z7401,Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3292,Z7450,(R u65 Z19 65)⟩,⟨(R (R (R u84 Z1037 84) u88 88) u116 116),Z4336,(R (R (R u84 Z1037 84) u88 88) u116 116),(R (R (R u84 Z1037 84) u88 88) u116 116)⟩,⟨(R u68 Z1857 68),Z5213,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u52 Z2664 52),(R (R Z6092 u6 6) u70 70),(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨(R u65 Z437 65),Z3566,Z7770,(R u65 Z437 65)⟩,⟨Z1350,Z4484,Z1350,Z1350⟩,⟨Z2011,Z5495,Z2011,Z2011⟩,⟨Z2840,(R (R Z6898 u6 6) u70 70),Z2840,Z2840⟩⟩,⟨⟨Z644,Z3762,Z644,Z644⟩,⟨Z1507,(R Z4654 u112 112),Z1507,Z1507⟩,⟨(R u108 Z2269 108),Z5614,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z2948 57),(R (R (R Z6973 u6 6) u70 70) u88 88),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u8 Z779 8),(R Z4096 u112 112),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1622,Z5058,Z1622,Z1622⟩,⟨Z2438,Z5788,Z2438,Z2438⟩,⟨Z3187,Z7118,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3325,Z7517,(R u1 Z43 1)⟩,⟨Z1108,Z4368,Z1108,Z1108⟩,⟨(R u101 Z1892 101),Z5420,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2732 101),Z6224,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z498,Z3615,Z7815,Z498⟩,⟨(R u91 Z1382 91),Z4520,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u121 Z2093 121),Z5521,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u52 Z2866 52),(R (R Z6916 u6 6) u70 70),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z684,Z3820,Z684,Z684⟩,⟨Z1526,Z4682,Z1526,Z1526⟩,⟨(R u101 Z2313 101),Z5666,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2981 121),(R (R Z6993 u6 6) u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z796,Z4138,Z796,Z796⟩,⟨Z1655,Z5106,Z1655,Z1655⟩,⟨(R u121 Z2523 121),(R Z5851 u112 112),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3206,Z7199,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3417,(R Z7640 u88 88),(R u65 Z126 65)⟩,⟨Z1193,Z4408,Z1193,Z1193⟩,⟨(R u37 Z1910 37),Z5442,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2781,(R Z6458 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u91 Z548 91),Z3656,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1404 27),Z4556,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2145 108),(R Z5566 u112 112),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2893,(R (R Z6935 u6 6) u70 70),Z2893,Z2893⟩⟩,⟨⟨(R Z721 u70 70),Z3863,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1543,Z4718,Z1543,Z1543⟩,⟨Z2355,(R Z5734 u112 112),Z2355,Z2355⟩,⟨(R Z3100 u116 116),(R (R Z7015 u6 6) u70 70),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z878 u85 85),Z4178,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1737,Z5148,Z1737,Z1737⟩,⟨Z2574,(R (R Z6031 u6 6) u70 70),Z2574,Z2574⟩,⟨Z3251,Z7298,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3491,(R Z7685 u88 88),(R u8 Z310 8)⟩,⟨(R Z1223 u20 20),(R Z4444 u112 112),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u37 Z1970 37),Z5469,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2804,Z6620,Z2804,Z2804⟩⟩,⟨⟨(R u108 Z598 108),Z3719,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1470,Z4598,Z1470,Z1470⟩,⟨(R u108 Z2197 108),Z5588,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2932 121),(R (R Z6954 u6 6) u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z759,Z3888,Z759,Z759⟩,⟨(R u27 Z1566 27),Z4969,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2394,Z5767,Z2394,Z2394⟩,⟨Z3158,Z7057,Z3158,Z3158⟩⟩,⟨⟨(R u84 Z923 84),(R Z4228 u112 112),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1814,(R Z5173 u112 112),Z1814,Z1814⟩,⟨Z2632,(R (R Z6060 u6 6) u70 70),Z2632,Z2632⟩,⟨Z3273,(R Z7418 u85 85),Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3299,Z7456,(R u65 Z23 65)⟩,⟨Z1063,Z4346,Z1063,Z1063⟩,⟨(R u37 Z1876 37),Z5217,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u52 (R Z2672 u20 20) 52),(R (R Z6096 u6 6) u70 70),(R u52 (R Z2672 u20 20) 52),(R u52 (R Z2672 u20 20) 52)⟩⟩,⟨⟨(R u65 Z450 65),Z3575,Z7775,(R u65 Z450 65)⟩,⟨Z1355,Z4492,Z1355,Z1355⟩,⟨(R u8 Z2029 8),Z5499,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2854,(R (R Z6902 u6 6) u70 70),Z2854,Z2854⟩⟩,⟨⟨Z666,Z3793,Z666,Z666⟩,⟨Z1511,(R Z4660 u112 112),Z1511,Z1511⟩,⟨(R u108 Z2273 108),(R Z5636 u112 112),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z2952 57),(R (R (R Z6979 u6 6) u70 70) u88 88),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z783,Z4104,Z783,Z783⟩,⟨Z1629,Z5072,Z1629,Z1629⟩,⟨Z2445,Z5809,Z2445,Z2445⟩,⟨Z3194,Z7137,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3333,Z7540,(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z4378,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z1896 101),Z5426,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2753,Z6312,Z2753,Z2753⟩⟩,⟨⟨Z507,Z3620,Z507,Z507⟩,⟨(R u91 Z1387 91),Z4530,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 Z2106 121),Z5537,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u52 Z2870 52),(R (R (R Z6920 u6 6) u70 70) u88 88),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z698,Z3825,Z698,Z698⟩,⟨Z1530,Z4690,Z1530,Z1530⟩,⟨(R u101 Z2322 101),(R Z5687 u112 112),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6999 u6 6) u70 70),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z809,Z4146,Z809,Z809⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5120 u112 112),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2537,Z5857,Z2537,Z2537⟩,⟨Z3210,(R Z7221 u85 85),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3436,(R Z7650 u88 88),(R u84 (R u68 Z175 68) 84)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4416,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z1933 101),Z5450,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2791,(R Z6474 u88 88),Z2791,Z2791⟩⟩,⟨⟨(R u91 Z557 91),Z3666,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1424 91),Z4568,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2155 108),Z5572,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R (R Z2908 u88 88) u116 116),(R (R Z6940 u6 6) u70 70),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨Z726,Z3873,Z726,Z726⟩,⟨Z1547,Z4726,Z1547,Z1547⟩,⟨(R Z2377 u112 112),Z5739,(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨(R u57 Z3112 57),(R (R Z7026 u6 6) u70 70),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z906 u20 20),Z4186,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1761,Z5153,Z1761,Z1761⟩,⟨Z2586,(R (R Z6036 u6 6) u70 70),Z2586,Z2586⟩,⟨Z3260,(R Z7330 u85 85),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3519,Z7696,(R Z349 u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4456,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z1974 37),Z5477,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2813,(R (R Z6884 u6 6) u70 70),Z2813,Z2813⟩⟩,⟨⟨(R u108 Z604 108),Z3743,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1494 u85 85),Z4614,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2203 108),Z5594,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2936 121),(R (R (R (R Z6959 u6 6) u70 70) u85 85) u88 88),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z764,Z4054,Z764,Z764⟩,⟨(R u91 Z1584 91),Z4989,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2406,(R Z5772 u112 112),Z2406,Z2406⟩,⟨Z3172,Z7074,Z3172,Z3172⟩⟩,⟨⟨Z934,Z4244,Z934,Z934⟩,⟨Z1819,(R Z5177 u112 112),Z1819,Z1819⟩,⟨(R Z2644 u116 116),(R (R Z6066 u6 6) u70 70),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3277,(R Z7428 u88 88),Z3277,Z3277⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36701 ok36701)
