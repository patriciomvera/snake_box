import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s24592 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026919680415924276) (lf 57349) (lf 57349)) (node (lf 1433773) (lf 129754385448968) (lf 1433773) (lf 1433773)) (node (lf 14295802005) (lf 1062971565098647564) (lf 14295802005) (lf 14295802005)) (node (lf 17114816747) (lf 9445795924111591833670) (lf 17114816747) (lf 17114816747))) (node (node (lf 1204243) (lf 1135030260728823904) (lf 1204243) (lf 1204243)) (node (lf 11584834534455804051482) (lf 14765416540) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 68725718556701) (lf 1153052355081388046) (lf 68725718556701) (lf 68725718556701)) (lf 70926620958785)) (node (node (lf 102815008776339) (lf 9298059818845317169180) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819226783) (lf 9932275720) (lf 12819226783) (lf 12819226783)) (node (lf 1099008066820260004) (lf 10335420442) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3506485)) (node (node (lf 15235063971) (lf 8265042163909842763828) (lf 15235063971) (lf 15235063971)) (node (lf 5436416009) (lf 108856348885004) (lf 5436416009) (lf 5436416009)) (node (lf 7449976913) (lf 130854501072956) (lf 7449976913) (lf 7449976913)) (lf 3416479))) (node (node (node (lf 1597575) (lf 900827140743299136) (lf 1597575) (lf 1597575)) (node (lf 1482805) (lf 135799618306062) (lf 1482805) (lf 1482805)) (node (lf 14430036119) (lf 882790193923571726) (lf 14430036119) (lf 14430036119)) (node (lf 141304224768189) (lf 9445795937305731367006) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 46732801155093) (lf 1144052856904466556) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064504365) (lf 1153057307447263300) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701855) (lf 9445471637450629873684) (lf 69825498701855) (lf 69825498701855)) (lf 3195139)) (node (node (lf 51131384569869) (lf 9298167906335885885470) (lf 51131384569869) (lf 51131384569869)) (node (lf 17248559293) (lf 1062934181702746120) (lf 17248559293) (lf 17248559293)) (node (lf 843849) (lf 990876586591518746) (lf 843849) (lf 843849)) (lf 3178821)) (node (node (lf 99517145063557) (lf 8412724209487914467392) (lf 99517145063557) (lf 99517145063557)) (node (lf 1925315) (lf 882790193923571724) (lf 1925315) (lf 1925315)) (node (lf 2056419) (lf 15838576720) (lf 2056419) (lf 2056419)) (lf 963853892469833752))) (node (node (node (lf 4630683653) (lf 963880284506996808) (lf 4630683653) (lf 4630683653)) (node (lf 466967) (lf 990890334245060628) (lf 466967) (lf 466967)) (node (lf 16711852233) (lf 13288128526) (lf 16711852233) (lf 16711852233)) (lf 70927023726687)) (node (node (lf 2080579607) (lf 8486258964412544385052) (lf 2080579607) (lf 2080579607)) (node (lf 95509714816837451367415836) (lf 140754065293392) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 70925010329693) (lf 8781532965983954173972) (lf 70925010329693) (lf 70925010329693)) (lf 3260685)) (node (node (lf 52231030431759) (lf 8486511172588747358248) (lf 52231030431759) (lf 52231030431759)) (node (lf 125908377247941) (lf 990895278289027080) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040960235) (lf 122056797306916) (lf 16040960235) (lf 16040960235)) (lf 3342673)) (node (node (lf 15503532199) (lf 8486529204579442917448) (lf 15503532199) (lf 15503532199)) (node (lf 6375989263) (lf 13288128524) (lf 6375989263) (lf 6375989263)) (node (lf 16712114405) (lf 8781641074365243818044) (lf 16712114405) (lf 16712114405)) (lf 810734803673841694))) (node (node (node (lf 9740205152083657170950) (lf 1026937272601968724) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 3825639465) (lf 90167940087844) (lf 3825639465) (lf 3825639465)) (node (lf 6376087579) (lf 999907975236206606) (lf 6376087579) (lf 6376087579)) (lf 70927023841401)) (node (node (lf 1261021641035644936) (lf 8264952078723155656732) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362592315) (lf 129749619933192) (lf 4362592315) (lf 4362592315)) (node (lf 15772475619) (lf 8707863083279293595668) (lf 15772475619) (lf 15772475619)) (lf 3195163)) (node (node (lf 1843359) (lf 9297996777246626889772) (lf 1843359) (lf 1843359)) (node (lf 127007083520135) (lf 129749620490248) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449960551) (lf 1071946878650286116) (lf 7449960551) (lf 7449960551)) (lf 3391851)) (node (node (lf 59926403915789) (lf 98416222961672) (lf 59926403915789) (lf 59926403915789)) (node (lf 8043744303020015894674) (lf 1153029265336860684) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023639) (lf 8707863109667572662340) (lf 2023639) (lf 2023639)) (lf 1134999474403246120)))) (node (node (node (node (lf 286727) (lf 1135014320561684532) (lf 286727) (lf 286727)) (node (lf 12953428137) (lf 2023436) (lf 12953428137) (lf 12953428137)) (node (lf 134705007206549) (lf 1153051255569743884) (lf 134705007206549) (lf 134705007206549)) (node (lf 9372081034554964132026) (lf 1153042459476590672) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10134659219) (lf 1035953271707844708) (lf 10134659219) (lf 10134659219)) (node (lf 138001394393243) (lf 15838666860) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492372788973043740) (lf 693635711844433940) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304359002305)) (node (node (lf 8043618171440365453450) (lf 9150593952646429409308) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 81369229328392) (lf 1581121) (lf 1581121)) (node (lf 6913024071) (lf 7231970438291049119770) (lf 6913024071) (lf 6913024071)) (lf 3473719)) (node (node (lf 55528894308389) (lf 9150593965840568942644) (lf 55528894308389) (lf 55528894308389)) (node (lf 876635) (lf 129749619949580) (lf 876635) (lf 876635)) (node (lf 893009) (lf 120959433146436) (lf 893009) (lf 893009)) (lf 3441023))) (node (node (node (lf 1335443) (lf 963877535526600768) (lf 1335443) (lf 1335443)) (node (lf 93091568025198314593337380) (lf 103366105989134) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 1062934181702746126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224719037)) (node (node (lf 99516071190675) (lf 7379508360984463310872) (lf 99516071190675) (lf 99516071190675)) (node (lf 68723570860077) (lf 1112511167039520838) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025195735) (lf 120956211920916) (lf 123710025195735) (lf 123710025195735)) (lf 3416479)) (node (node (lf 103914386186389) (lf 8486313014205142695976) (lf 103914386186389) (lf 103914386186389)) (node (lf 565315) (lf 891802890870751240) (lf 565315) (lf 565315)) (node (lf 991333) (lf 1153006175592775706) (lf 991333) (lf 991333)) (lf 3293509)) (node (node (lf 6641602578041397330052) (lf 9298276011418640646208) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8634058124478226382986) (lf 999883785980035084) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1859763) (lf 129757136912476) (lf 1859763) (lf 1859763)) (lf 1116976279800709144))) (node (node (node (lf 13221798021) (lf 1026930675532202056) (lf 13221798021) (lf 13221798021)) (node (lf 1515687) (lf 1062930883906732052) (lf 1515687) (lf 1515687)) (node (lf 15101141145) (lf 15972810766) (lf 15101141145) (lf 15101141145)) (lf 141304358985951)) (node (node (lf 10671562903) (lf 7084324429206577840156) (lf 10671562903) (lf 10671562903)) (node (lf 139100906021045) (lf 1071986461673111660) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101321437) (lf 8707754996888236507156) (lf 15101321437) (lf 15101321437)) (lf 3211535)) (node (node (lf 14966579355) (lf 8486529186987256873000) (lf 14966579355) (lf 14966579355)) (node (lf 8412670170696942895236) (lf 107757508788232) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16846282987) (lf 7305793448880598712356) (lf 16846282987) (lf 16846282987)) (lf 3359063)) (node (node (lf 8486285992611741450374) (lf 9298167936022699835476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040845519) (lf 15838576652) (lf 16040845519) (lf 16040845519)) (node (lf 16980549845) (lf 8117459212916736180292) (lf 16980549845) (lf 16980549845)) (lf 954849991749959710))) (node (node (node (lf 221195) (lf 1135023667417153620) (lf 221195) (lf 221195)) (node (lf 4362543129) (lf 1112519960850972708) (lf 4362543129) (lf 4362543129)) (node (lf 14832853147) (lf 120952453726222) (lf 14832853147) (lf 14832853147)) (lf 8658083961)) (node (node (lf 1261038683667202056) (lf 7822257242551085383708) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 4228341807) (lf 84664140283912) (lf 4228341807) (lf 4228341807)) (node (lf 6778806341) (lf 9445795896623801139220) (lf 6778806341) (lf 6778806341)) (lf 3359011)) (node (node (lf 1581213) (lf 7822320301741961707564) (lf 1581213) (lf 1581213)) (node (lf 8486430125394151096454) (lf 1062970465587003400) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735087) (lf 9445723847825856102436) (lf 8523735087) (lf 8523735087)) (lf 3359091)) (node (node (lf 15906218149) (lf 417800) (lf 15906218149) (lf 15906218149)) (node (lf 51132995510293) (lf 1062958370958917644) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114361) (lf 9445804930211334963268) (lf 16712114361) (lf 16712114361)) (lf 900827139401121836)))) (node (node (node (node (lf 1106053) (lf 900822189384204346) (lf 1106053) (lf 1106053)) (node (lf 434227) (lf 16576544780) (lf 434227) (lf 434227)) (node (lf 12618104422856248672278) (lf 846758097832804366) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926889361469) (lf 1071986461069115472) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 14161207443) (lf 1135032463510175844) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029082) (lf 882808885621522483) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265136760400524181660) (lf 9445426601454356086804) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304224751841)) (node (node (lf 33537051025429) (lf 9150620974244193681436) (lf 33537051025429) (lf 33537051025429)) (node (lf 1441222253865320508) (lf 1071938082556772360) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 131407143297191) (lf 8781496940485470027802) (lf 131407143297191) (lf 131407143297191)) (lf 3522875)) (node (node (lf 88255274378863047984037892) (lf 8486403096093294919738) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1794253) (lf 846758097832804364) (lf 1794253) (lf 1794253)) (node (lf 958547) (lf 13288210502) (lf 958547) (lf 958547)) (lf 711652313336627224))) (node (node (node (lf 1089541) (lf 1116998270033264704) (lf 1089541) (lf 1089541)) (node (lf 101716973625493) (lf 135805658841102) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150809) (lf 891802890870751246) (lf 14430150809) (lf 14430150809)) (lf 139104664527069)) (node (node (lf 117110136348821) (lf 9150593950447406153752) (lf 117110136348821) (lf 117110136348821)) (node (lf 68723839311925) (lf 120958292295760) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194702) (lf 7231970434992514236436) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3383707)) (node (node (lf 14832345237) (lf 7822320299542938452008) (lf 14832345237) (lf 14832345237)) (node (lf 1728707) (lf 13288128520) (lf 1728707) (lf 1728707)) (node (lf 991305) (lf 8781713113267584204826) (lf 991305) (lf 991305)) (lf 3227975)) (node (node (lf 8412526040113556504708) (lf 8486457146985404858440) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695823) (lf 11006148620) (lf 1695823) (lf 1695823)) (node (lf 8389599349) (lf 130856782774366) (lf 8389599349) (lf 8389599349)) (lf 878296495806578716))) (node (node (node (lf 4764852231) (lf 1117002668079775816) (lf 4764852231) (lf 4764852231)) (node (lf 1466535) (lf 10335182874) (lf 1466535) (lf 1466535)) (node (lf 1008923978503880856) (lf 990895278289027086) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 140204578824383)) (node (node (lf 14429642899) (lf 8264916049926136627228) (lf 14429642899) (lf 14429642899)) (node (lf 139100905971885) (lf 84664140267528) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843423) (lf 999880487445594132) (lf 1843423) (lf 1843423)) (lf 3391763)) (node (node (lf 122608365592731) (lf 9372062974519473537064) (lf 122608365592731) (lf 122608365592731)) (node (lf 98531217821735768226848834) (lf 1071964470836232200) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104127590605) (lf 8707745998485074772004) (lf 139104127590605) (lf 139104127590605)) (lf 3178845)) (node (node (lf 31338833158153) (lf 9298276029010826690656) (lf 31338833158153) (lf 31338833158153)) (node (lf 6107619411) (lf 891816085010481164) (lf 6107619411) (lf 6107619411)) (node (lf 16443416757) (lf 990899676335702084) (lf 16443416757) (lf 16443416757)) (lf 864783496760524840))) (node (node (node (lf 1206988891270258698) (lf 1035945571368353878) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12416622761) (lf 16577429564) (lf 12416622761) (lf 12416622761)) (node (lf 14698569883) (lf 1062970465587003406) (lf 14698569883) (lf 14698569883)) (lf 70927023611969)) (node (node (lf 1253525) (lf 7379562406379015110684) (lf 1253525) (lf 1253525)) (node (lf 8523341871) (lf 108856348885000) (lf 8523341871) (lf 8523341871)) (node (lf 130307497681093) (lf 738675006653104154) (lf 130307497681093) (lf 130307497681093)) (lf 3375405)) (node (node (lf 1843353) (lf 9298167914032467279916) (lf 1843353) (lf 1843353)) (node (lf 4899528773) (lf 1071978764487606280) (lf 4899528773) (lf 4899528773)) (node (lf 140203773255855) (lf 9445795905419894161444) (lf 140203773255855) (lf 140203773255855)) (lf 3195253)) (node (node (lf 1433647) (lf 135802302988296) (lf 1433647) (lf 1433647)) (node (lf 14295916741) (lf 122052099571724) (lf 14295916741) (lf 14295916741)) (node (lf 8523849851) (lf 1071965570347958342) (lf 8523849851) (lf 8523849851)) (lf 954858787842981934)))) (node (node (node (node (lf 1597573) (lf 1008908580441292858) (lf 1597573) (lf 1597573)) (node (lf 1482931) (lf 135805524606988) (lf 1482931) (lf 1482931)) (node (lf 14430134471) (lf 1071938082556772366) (lf 14430134471) (lf 14430134471)) (node (lf 114852675792889672121417788) (lf 9445732885811436437596) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 46730922074131) (lf 1135043454868357240) (lf 46730922074131) (lf 46730922074131)) (node (lf 35738222026805) (lf 1112497972765573188) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976408625308) (lf 8117306064141126238228) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 1157564759124213952)) (node (node (lf 51131384569883) (lf 7379508364282998194206) (lf 51131384569883) (lf 51131384569883)) (node (lf 17248559295) (lf 882790193923571720) (lf 17248559295) (lf 17248559295)) (node (lf 1108016365720617126) (lf 8191246166121964421146) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408193)) (node (node (lf 125905424130211) (lf 8265042170506912530496) (lf 125905424130211) (lf 125905424130211)) (node (lf 1794255) (lf 1062930883167813644) (lf 1794255) (lf 1794255)) (node (lf 2007267) (lf 130855172161606) (lf 2007267) (lf 2007267)) (lf 878307490654584856))) (node (node (node (lf 4630585349) (lf 1144019867797536832) (lf 4630585349) (lf 4630585349)) (node (lf 9002857885867424759972) (lf 1112492471986126868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430052505) (lf 1062939679260966926) (lf 14430052505) (lf 14430052505)) (lf 9445872513900345131196)) (node (node (lf 7822230218758660702340) (lf 9150296715071022415900) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33538661785629) (lf 130853897093200) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918370892693662) (lf 7305793440084505690132) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3326217)) (node (node (lf 1302559) (lf 9150485872852442087464) (lf 1302559) (lf 1302559)) (node (lf 11953868501719538221060) (lf 15838576648) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7449976939) (lf 107763145932836) (lf 7449976939) (lf 7449976939)) (lf 3178833)) (node (node (lf 3154436131) (lf 8486511190180933402696) (lf 3154436131) (lf 3154436131)) (node (lf 5436465167) (lf 1062939679260966924) (lf 5436465167) (lf 5436465167)) (node (lf 7852564533) (lf 140753461313646) (lf 7852564533) (lf 7852564533)) (lf 900805696709787676))) (node (node (node (lf 40134926082057) (lf 1144024265844047944) (lf 40134926082057) (lf 40134926082057)) (node (lf 2023615) (lf 84670381948954) (lf 2023615) (lf 2023615)) (node (lf 1117015867118911640) (lf 999906875724562446) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 9445881521099733975230)) (node (node (lf 7895918115861830975622) (lf 9150368772665060474908) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9298023808194401632412) (lf 108856348868616) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 17248821469) (lf 8191345242015231868948) (lf 17248821469) (lf 17248821469)) (lf 3424537)) (node (node (lf 15100797085) (lf 8264952087519248678956) (lf 15100797085) (lf 15100797085)) (node (lf 118211393167559) (lf 999907975236206600) (lf 118211393167559) (lf 118211393167559)) (node (lf 1067481769849749676) (lf 8781541981979301953572) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3162463)) (node (node (lf 12416524453) (lf 98416223772692) (lf 12416524453) (lf 12416524453)) (node (lf 14295916691) (lf 990899676335603724) (lf 14295916691) (lf 14295916691)) (node (lf 974935) (lf 1153029265336959044) (lf 974935) (lf 974935)) (lf 1026927928699289640))) (node (node (node (lf 9961593097067773902854) (lf 1144031962425442390) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12416524441) (lf 1466448) (lf 12416524441) (lf 12416524441)) (node (lf 53332555816989) (lf 1071978764487606286) (lf 53332555816989) (lf 53332555816989)) (lf 8658067521)) (node (node (lf 85232590831888008332066826) (lf 9150449837458353291292) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17114341567) (lf 130849265795080) (lf 17114341567) (lf 17114341567)) (node (lf 134706081079461) (lf 9445471640749164757018) (lf 134706081079461) (lf 134706081079461)) (lf 3457327)) (node (node (lf 2617548835) (lf 9297996781644673400884) (lf 2617548835) (lf 2617548835)) (node (lf 4899528713) (lf 1153052355081388040) (lf 4899528713) (lf 4899528713)) (node (lf 1144045712696787118) (lf 12617121852) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3449251)) (node (node (lf 16040452263) (lf 135802974158856) (lf 16040452263) (lf 16040452263)) (node (lf 14832804037) (lf 999920069864292364) (lf 14832804037) (lf 14832804037)) (node (lf 17114833147) (lf 8707863110767084290118) (lf 17114833147) (lf 17114833147)) (lf 900818890849321012))))) (node (node (node (node (node (lf 155653) (lf 1035926879670681652) (lf 155653) (lf 155653)) (node (lf 12953444521) (lf 135805524606984) (lf 12953444521) (lf 12953444521)) (node (lf 16443416725) (lf 1071978764487606284) (lf 16443416725) (lf 16443416725)) (node (lf 17114816731) (lf 999920069864292432) (lf 17114816731) (lf 17114816731))) (node (node (lf 1812111379) (lf 1135030264486920288) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751533025091634) (lf 14898937907) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12839492374438441861204) (lf 6051225691885624573972) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8657838145)) (node (node (lf 6862900449933387776138) (lf 9298113862040845713436) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114325167) (lf 846758097832804360) (lf 17114325167) (lf 17114325167)) (node (lf 1099004218327990436) (lf 120956614574106) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359031)) (node (node (lf 1351717) (lf 8486403092794760036404) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 5368823820) (lf 13490512069) (lf 13490512069)) (node (lf 1056879) (lf 140750105870396) (lf 1056879) (lf 1056879)) (lf 3441021))) (node (node (node (lf 1204363) (lf 954868683447631936) (lf 1204363) (lf 1204363)) (node (lf 64325255864341) (lf 98417296834574) (lf 64325255864341) (lf 64325255864341)) (node (lf 122609976631495) (lf 891797393312530446) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067180253) (lf 9445804944504986124382) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 46732801187861) (lf 6346382606463792283672) (lf 46732801187861) (lf 46732801187861)) (node (lf 33539064504349) (lf 108863664291910) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364418591) (lf 103364025614356) (lf 69825364418591) (lf 69825364418591)) (lf 3227907)) (node (node (lf 10537361557) (lf 7379472340983537303592) (lf 10537361557) (lf 10537361557)) (node (lf 1581241) (lf 1153006175592333320) (lf 1581241) (lf 1581241)) (node (lf 843817) (lf 999883785980477466) (lf 843817) (lf 843817)) (lf 3195205)) (node (node (lf 125906229469349) (lf 9150593972437638709312) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925339) (lf 891797393312530444) (lf 1925339) (lf 1925339)) (node (lf 2056403) (lf 15972810832) (lf 2056403) (lf 2056403)) (lf 1008889888743620632))) (node (node (node (lf 4630814725) (lf 1008916274136809483) (lf 4630814725) (lf 4630814725)) (node (lf 93696104730989123072213014) (lf 1112510064172433428) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295834777) (lf 655374) (lf 14295834777) (lf 14295834777)) (lf 115457138711704186634747966)) (node (node (lf 5838675991) (lf 9150341751067296202780) (lf 5838675991) (lf 5838675991)) (node (lf 95509714830349899516968988) (lf 1112519964609069148) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010329681) (lf 9445615752638705991700) (lf 70925010329681) (lf 70925010329681)) (lf 3293453)) (node (node (lf 10551960982613777399830) (lf 9150593959243499175976) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670172896167502018) (lf 1062952873400696840) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906726115) (lf 129753378816036) (lf 15906726115) (lf 15906726115)) (lf 3342675)) (node (node (lf 15503515811) (lf 9150611991234194735176) (lf 15503515811) (lf 15503515811)) (node (lf 7449731087) (lf 655372) (lf 7449731087) (lf 7449731087)) (node (lf 16712114389) (lf 8707863105269526151228) (lf 16712114389) (lf 16712114389)) (lf 864777999202385950))) (node (node (node (lf 9740205152083657170948) (lf 1035944471856726100) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3825639449) (lf 135800692539428) (lf 3825639449) (lf 3825639449)) (node (lf 14967087323) (lf 1062958370958917646) (lf 14967087323) (lf 14967087323)) (lf 8658083965)) (node (node (lf 1261038683667218452) (lf 9297969746852769595420) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362592303) (lf 130849265778696) (lf 4362592303) (lf 4362592303)) (node (lf 15504007331) (lf 8781650059574266019860) (lf 15504007331) (lf 15504007331)) (lf 3277083)) (node (node (lf 1286297) (lf 7379562415175108132908) (lf 1286297) (lf 1286297)) (node (lf 127008023044231) (lf 130849266335752) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449960495) (lf 1153011673150914596) (lf 7449960495) (lf 7449960495)) (lf 3309933)) (node (node (lf 59927477723149) (lf 81371846574088) (lf 59927477723149) (lf 59927477723149)) (node (lf 1744981) (lf 108857020432396) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 8781650085962545086532) (lf 2039929) (lf 2039929)) (lf 1135014319756378152)))) (node (node (node (node (lf 286739) (lf 1144013270727770164) (lf 286739) (lf 286739)) (node (lf 1581225) (lf 107764152565772) (lf 1581225) (lf 1581225)) (node (lf 9003002017000365523092) (lf 1153052355081388044) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2072701) (lf 1062971565098647632) (lf 2072701) (lf 2072701))) (node (node (lf 10403094675) (lf 1117018061242564708) (lf 10403094675) (lf 10403094675)) (node (lf 138001528610971) (lf 15972810803) (lf 138001528610971) (lf 138001528610971)) (node (lf 12839492374438441811996) (lf 8117261028144852451348) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304358969569)) (node (node (lf 8043618172539877081226) (lf 9298167905236374257692) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1441187619047702584) (lf 990873288056143880) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927751) (lf 7305757414586021543962) (lf 7449927751) (lf 7449927751)) (lf 3506487)) (node (node (lf 55528894341157) (lf 9298167918430513791028) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175328519692063621130) (lf 130849265795084) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8657936465) (lf 129755526299716) (lf 8657936465) (lf 8657936465)) (lf 3473791))) (node (node (node (lf 1597587) (lf 1008911878976176192) (lf 1597587) (lf 1597587)) (node (lf 93091568025198314593337364) (lf 135802302988302) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101255893) (lf 11006148622) (lf 15101255893) (lf 15101255893)) (lf 141304224653533)) (node (node (lf 99516339626131) (lf 7379562404179991855128) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723570860061) (lf 1112518863621029958) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025097375) (lf 129752305074196) (lf 123710025097375) (lf 123710025097375)) (lf 3449251)) (node (node (lf 121506572230805) (lf 7379562412976084877352) (lf 121506572230805) (lf 121506572230805)) (node (lf 581699) (lf 90165322481672) (lf 581699) (lf 581699)) (node (lf 827465) (lf 8191345245313766752282) (lf 827465) (lf 827465)) (lf 3342661)) (node (node (lf 8412526040113757855906) (lf 9372062987713613070400) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14832738501) (lf 1062934181702746124) (lf 14832738501) (lf 14832738501)) (node (lf 1728691) (lf 130856648556636) (lf 1728691) (lf 1728691)) (lf 1134990678310223896))) (node (node (node (lf 1105927) (lf 1026930679290298440) (lf 1105927) (lf 1105927)) (node (lf 1515671) (lf 1112518860265586708) (lf 1515671) (lf 1515671)) (node (lf 16711950489) (lf 17180917774) (lf 16711950489) (lf 16711950489)) (lf 141304358887647)) (node (node (lf 10268893319) (lf 7379472334386467536924) (lf 10268893319) (lf 10268893319)) (node (lf 106115557138589) (lf 1153057310265835630) (lf 106115557138589) (lf 106115557138589)) (node (lf 141302345490653) (lf 8781541973183208931348) (lf 141302345490653) (lf 141302345490653)) (lf 3244303)) (node (node (lf 14966579351) (lf 9150611973642008690728) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172895966150788) (lf 990899676335603720) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941613) (lf 882795692287361060) (lf 1941613) (lf 1941613)) (lf 3424599)) (node (node (lf 1384489) (lf 9372081013107238862932) (lf 1384489) (lf 1384489)) (node (lf 130856783569094) (lf 15972810764) (lf 130856783569094) (lf 130856783569094)) (node (lf 16980549813) (lf 8191246189211708604484) (lf 16980549813) (lf 16980549813)) (lf 1008893187278503966))) (node (node (node (lf 1269899) (lf 1144030862913814612) (lf 1269899) (lf 1269899)) (node (lf 3825541145) (lf 1153011673151234084) (lf 3825541145) (lf 3825541145)) (node (lf 14967070931) (lf 129749620490254) (lf 14967070931) (lf 14967070931)) (lf 70927023808609)) (node (node (lf 10268893333) (lf 8264979100320919928860) (lf 10268893333) (lf 10268893333)) (node (lf 4228341791) (lf 114696) (lf 4228341791) (lf 4228341791)) (node (lf 7315693637) (lf 9445804903823055896596) (lf 7315693637) (lf 7315693637)) (lf 3457315)) (node (node (lf 1843357) (lf 8265042159511796252716) (lf 1843357) (lf 1843357)) (node (lf 8486466157489704943750) (lf 1071977664975962120) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140203773485231) (lf 8707863092075386617892) (lf 140203773485231) (lf 140203773485231)) (lf 3391859)) (node (node (lf 15906349229) (lf 1466376) (lf 15906349229) (lf 15906349229)) (node (lf 64327672045589) (lf 1071965570347876364) (lf 64327672045589) (lf 64327672045589)) (node (lf 17249018041) (lf 990900775847329862) (lf 17249018041) (lf 17249018041)) (lf 1116987274916986924)))) (node (node (node (node (lf 1138821) (lf 900827140340645946) (lf 1138821) (lf 1138821)) (node (lf 483379) (lf 135804584968204) (lf 483379) (lf 483379)) (node (lf 12618104419007622332438) (lf 882786895388639246) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 68726792364093) (lf 1153051255569743952) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161240211) (lf 1117019160754192486) (lf 14161240211) (lf 14161240211)) (node (lf 1126003273486450842) (lf 882808889044140092) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298167940976811344028) (lf 6936714443421567451156) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224751809)) (node (node (lf 51129237069845) (lf 9298275991627431346204) (lf 51129237069845) (lf 51129237069845)) (node (lf 1441222253865320504) (lf 1153002877057400840) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1108016365720846534) (lf 882790194729222170) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3309885)) (node (node (lf 88255274414891845003001860) (lf 9298059835337991585850) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1925325) (lf 882786895388639244) (lf 1925325) (lf 1925325)) (node (lf 1007699) (lf 120959567364166) (lf 1007699) (lf 1007699)) (lf 774702708119928856))) (node (node (node (lf 872488965) (lf 1116999922857476160) (lf 872488965) (lf 872488965)) (node (lf 103915996881045) (lf 9932529684) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101255881) (lf 90165322481678) (lf 15101255881) (lf 15101255881)) (lf 139104664527037)) (node (node (lf 6641530511650192507012) (lf 9298167903037351002136) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35738221912093) (lf 120954265763920) (lf 35738221912093) (lf 35738221912093)) (node (lf 8265145767599913156766) (lf 7305757411287486660628) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3178761)) (node (node (lf 14832607389) (lf 8265042157312772997160) (lf 14832607389) (lf 14832607389)) (node (lf 1859779) (lf 655368) (lf 1859779) (lf 1859779)) (node (lf 991273) (lf 9445795899922336022554) (lf 991273) (lf 991273)) (lf 3162443)) (node (node (lf 8412526040113757855876) (lf 9150539933640156676168) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436465223) (lf 846766893925957644) (lf 5436465223) (lf 5436465223)) (node (lf 8121131061) (lf 140752387571806) (lf 8121131061) (lf 8121131061)) (lf 878304192388087836))) (node (node (node (lf 13355901063) (lf 1117002671837872200) (lf 13355901063) (lf 13355901063)) (node (lf 1466519) (lf 12013748250) (lf 1466519) (lf 1466519)) (node (lf 1117015867253227672) (lf 1062952873400696846) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 140203773386943)) (node (node (lf 10671546503) (lf 9150359765465805717532) (lf 10671546503) (lf 10671546503)) (node (lf 139100905971869) (lf 98312) (lf 139100905971869) (lf 139100905971869)) (node (lf 17248821471) (lf 1062930883168305172) (lf 17248821471) (lf 17248821471)) (lf 3227925)) (node (node (lf 999903581552459926) (lf 6862999537914772619308) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98530627489893313900199942) (lf 1153029265336860680) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104127590573) (lf 8781532974780047196196) (lf 139104127590573) (lf 139104127590573)) (lf 3195229)) (node (node (lf 2751766537) (lf 9372063005305799114848) (lf 2751766537) (lf 2751766537)) (node (lf 102157552558725185994768402) (lf 990895278289027084) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 991351) (lf 999906875724660804) (lf 991351) (lf 991351)) (lf 900812293779554344))) (node (node (node (lf 9887652997285959254020) (lf 1117010364661170262) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12416622745) (lf 13154803780) (lf 12416622745) (lf 12416622745)) (node (lf 16846119067) (lf 1071977664975962126) (lf 16846119067) (lf 16846119067)) (lf 8658067577)) (node (node (lf 1515673) (lf 7822284264148849655836) (lf 1515673) (lf 1515673)) (node (lf 8523341855) (lf 120952453185544) (lf 8523341855) (lf 8523341855)) (node (lf 130307497681061) (lf 8191093043734633545754) (lf 130307497681061) (lf 130307497681061)) (lf 3457325)) (node (node (lf 15101075609) (lf 9150593962542034059310) (lf 15101075609) (lf 15101075609)) (node (lf 40136939708425) (lf 1153043558988234760) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144045712696983758) (lf 9445804912619148918820) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3252619)) (node (node (lf 61026049777679) (lf 107764152565768) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916693) (lf 129749620490252) (lf 14295916693) (lf 14295916693)) (node (lf 8389615723) (lf 1153030364848586822) (lf 8389615723) (lf 8389615723)) (lf 963865987097739310)))) (node (node (node (node (lf 1138823) (lf 1116994971498381370) (lf 1138823) (lf 1138823)) (node (lf 1532083) (lf 135805658841100) (lf 1532083) (lf 1532083)) (node (lf 14430134423) (lf 738675003700232206) (lf 14430134423) (lf 14430134423)) (node (lf 114852675792886373586534460) (lf 8781713149551467921500) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 46731190509587) (lf 1135043458626453624) (lf 46731190509587) (lf 46731190509587)) (node (lf 35738222026797) (lf 107764152664132) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826911) (lf 8191093040436098662420) (lf 1826911) (lf 1826911)) (lf 1157564758855778496)) (node (node (lf 33537050976269) (lf 7379562407478526738462) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559225) (lf 891797393312530440) (lf 12953559225) (lf 12953559225)) (node (lf 843877) (lf 8707755000186771390490) (lf 843877) (lf 843877)) (lf 3440961)) (node (node (lf 125906229436579) (lf 8486403099391829803072) (lf 125906229436579) (lf 125906229436579)) (node (lf 1925327) (lf 1071938082556772364) (lf 1925327) (lf 1925327)) (node (lf 2007219) (lf 140750776959046) (lf 2007219) (lf 2007219)) (lf 900803497686532120))) (node (node (node (lf 1409392645) (lf 954873081494143048) (lf 1409392645) (lf 1409392645)) (node (lf 9002857885867424759956) (lf 81369229582356) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711868569) (lf 1153011673150554126) (lf 16711868569) (lf 16711868569)) (lf 9445872513900345000124)) (node (node (lf 7822230220957683957892) (lf 9297870667660967264284) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 68723570810925) (lf 135805658841168) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371950412022486253726) (lf 882786896194338836) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3178765)) (node (node (lf 34636696870927) (lf 9371846801737359360040) (lf 34636696870927) (lf 34636696870927)) (node (lf 11953940559313576148996) (lf 15972810760) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742819) (lf 108862657576996) (lf 7315742819) (lf 7315742819)) (lf 3211601)) (node (node (lf 6912532515) (lf 9150593976835685220424) (lf 6912532515) (lf 6912532515)) (node (lf 6375989319) (lf 1071946878649925644) (lf 6375989319) (lf 6375989319)) (node (lf 7852433461) (lf 7305793462074738245692) (lf 7852433461) (lf 7852433461)) (lf 900827138327379996))) (node (node (node (lf 9740061028098481635332) (lf 1144024269602144328) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 9076653869361316282518) (lf 1153057304628690970) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1794139) (lf 1062957271447273486) (lf 1794139) (lf 1794139)) (lf 9445881518900173848766)) (node (node (lf 1253401) (lf 6862999529118679597084) (lf 1253401) (lf 1253401)) (node (lf 9298010295745849426076) (lf 5368807432) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 2105569) (lf 8707854076080038838292) (lf 2105569) (lf 2105569)) (lf 3490073)) (node (node (lf 12953313433) (lf 9297969755648862617644) (lf 12953313433) (lf 12953313433)) (node (lf 127007486189767) (lf 1153030364848504840) (lf 127007486189767) (lf 127007486189767)) (node (lf 1135037413930401964) (lf 9445624768634053771300) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3318163)) (node (node (lf 101166412513444) (lf 98417297514532) (lf 101166412513444) (lf 101166412513444)) (node (lf 14698602707) (lf 999906875724562444) (lf 14698602707) (lf 14698602707)) (node (lf 2040055) (lf 8191345268403510935620) (lf 2040055) (lf 2040055)) (lf 1035935127954047016))) (node (node (node (lf 9961593105863866925062) (lf 1026943869671735392) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16711622825) (lf 974928) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057749) (lf 1153043558988234766) (lf 68725987057749) (lf 68725987057749)) (lf 70926889394241)) (node (node (lf 85232590957989897477251082) (lf 9371810766343270563868) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819325103) (lf 140746078404616) (lf 12819325103) (lf 12819325103)) (node (lf 130307497435301) (lf 103364428267546) (lf 130307497435301) (lf 130307497435301)) (lf 3506479)) (node (node (lf 6644080675) (lf 8265006135112823734324) (lf 6644080675) (lf 6644080675)) (node (lf 5436416069) (lf 114700) (lf 5436416069) (lf 5436416069)) (node (lf 1144045712428351662) (lf 120958896275516) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3187075)) (node (node (lf 16040583343) (lf 5369126920) (lf 16040583343) (lf 16040583343)) (node (lf 16443482325) (lf 1062970465587003404) (lf 16443482325) (lf 16443482325)) (node (lf 16980599019) (lf 8781650087062056714310) (lf 16980599019) (lf 16980599019)) (lf 900827139937992756))))) (node (node (node (node (node (lf 286725) (lf 1116991672963498036) (lf 286725) (lf 286725)) (node (lf 1433769) (lf 16576004108) (lf 1433769) (lf 1433769)) (node (lf 134705007206597) (lf 1153043558988234764) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114816699) (lf 1062970465587003472) (lf 17114816699) (lf 17114816699))) (node (node (lf 5570207763) (lf 1144037459983581280) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550665754) (lf 15838576691) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839366271999406669852) (lf 6936669407425293664276) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304359002361)) (node (node (lf 8043492070650799079562) (lf 9298122869240100470812) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114325151) (lf 882786895388639240) (lf 17114325151) (lf 17114325151)) (node (lf 1099008066820014244) (lf 129752707727386) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3408183)) (node (node (lf 55528088969251) (lf 9298059832039456702516) (lf 55528088969251) (lf 55528088969251)) (node (lf 13490503876) (lf 120952453185548) (lf 13490503876) (lf 13490503876)) (node (lf 909393) (lf 108864805060676) (lf 909393) (lf 909393)) (lf 3359103))) (node (node (node (lf 1335435) (lf 954870336271843392) (lf 1335435) (lf 1335435)) (node (lf 33538661720085) (lf 417806) (lf 33538661720085) (lf 33538661720085)) (node (lf 118211661586583) (lf 84667764260878) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067180221) (lf 9445804952201567518828) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 83417800140907063963435012) (lf 9150287705672744402968) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570860085) (lf 135802974240838) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424664186958) (lf 107762072190996) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3252619)) (node (node (lf 12684861595) (lf 8486276985408123666472) (lf 12684861595) (lf 12684861595)) (node (lf 17248559289) (lf 11006148616) (lf 17248559289) (lf 17248559289)) (node (lf 8121016361) (lf 1062934181703188506) (lf 8121016361) (lf 8121016361)) (lf 3227973)) (node (node (lf 125905424130181) (lf 9298167925027583557696) (lf 125905424130181) (lf 125905424130181)) (node (lf 1794187) (lf 84667764260876) (lf 1794187) (lf 1794187)) (node (lf 2056371) (lf 17180917840) (lf 2056371) (lf 2056371)) (lf 1026904287253135384))) (node (node (node (lf 11074183301) (lf 1008916277022687304) (lf 11074183301) (lf 11074183301)) (node (lf 1515699) (lf 1112511163684077588) (lf 1515699) (lf 1515699)) (node (lf 16711852185) (lf 14764703758) (lf 16711852185) (lf 16711852185)) (lf 115457138711704186634616894)) (node (node (lf 5838725143) (lf 6641602571436743295004) (lf 5838725143) (lf 5838725143)) (node (lf 106115557187765) (lf 1153042462899437660) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010313297) (lf 8117459186528457113620) (lf 70925010313297) (lf 70925010313297)) (lf 3326221)) (node (node (lf 10671579287) (lf 9298167911833444024360) (lf 10671579287) (lf 10671579287)) (node (lf 7822338331541218279556) (lf 1071960072789655560) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16846266603) (lf 7231970443788607258660) (lf 16846266603) (lf 16846266603)) (lf 3391829)) (node (node (lf 15503581351) (lf 9150620998433449492552) (lf 15503581351) (lf 15503581351)) (node (lf 14966972615) (lf 14764703756) (lf 14966972615) (lf 14966972615)) (node (lf 16712114357) (lf 9445795918614033694780) (lf 16712114357) (lf 16712114357)) (lf 900806796221415454))) (node (node (node (lf 106507) (lf 1117009265149542484) (lf 106507) (lf 106507)) (node (lf 8120639541) (lf 1112510065246175268) (lf 8120639541) (lf 8120639541)) (node (lf 14832853203) (lf 1071965570347876366) (lf 14832853203) (lf 14832853203)) (lf 70927023841377)) (node (node (lf 10330428896601853558792) (lf 7084387479601361141788) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592287) (lf 140746078388232) (lf 4362592287) (lf 4362592287)) (node (lf 8634112179769926238370) (lf 9445732846229017837588) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440927)) (node (node (lf 12953297049) (lf 8265006130714777223212) (lf 12953297049) (lf 12953297049)) (node (lf 8486466157489772093634) (lf 140746078945288) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8523735143) (lf 8707854084876131860516) (lf 8523735143) (lf 8523735143)) (lf 3285391)) (node (node (lf 1351139265865949220) (lf 135799618306056) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 51132995625029) (lf 990900775847247884) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259515448) (lf 9445732872617296904260) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1144006673658003496)))) (node (node (node (node (lf 548899) (lf 1144021519816441908) (lf 548899) (lf 548899)) (node (lf 105564794618024) (lf 135802839924748) (lf 105564794618024) (lf 105564794618024)) (node (lf 1761367) (lf 693635708220506126) (lf 1761367) (lf 1761367)) (node (lf 70926889607261) (lf 1071978764487606352) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 14161191059) (lf 1117018065000661092) (lf 14161191059) (lf 14161191059)) (node (lf 855787295844221082) (lf 15973376110) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139103053717661) (lf 8707556838504631844884) (lf 139103053717661) (lf 139103053717661)) (lf 141304358969537)) (node (node (lf 1286173) (lf 9371954881531346681884) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601592) (lf 999880487445102600) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6912794663) (lf 8117414153830718210074) (lf 6912794663) (lf 6912794663)) (lf 3359035)) (node (node (lf 88253503491431971867082756) (lf 9371954894725486215220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1695949) (lf 140746078404620) (lf 1695949) (lf 1695949)) (node (lf 1056849) (lf 130855037943876) (lf 1056849) (lf 1056849)) (lf 3506559))) (node (node (node (lf 1597603) (lf 1008913531800387648) (lf 1597603) (lf 1597603)) (node (lf 93091568007182266614972436) (lf 135802974158862) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430150857) (lf 846766893925957646) (lf 14430150857) (lf 14430150857)) (lf 141304224653501)) (node (node (lf 117110136283283) (lf 9298023787849274884120) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738221977645) (lf 1112519963132674118) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862815) (lf 130851816718356) (lf 140202833862815) (lf 140202833862815)) (lf 3514795)) (node (node (lf 121508719730843) (lf 8265006128515753967656) (lf 121508719730843) (lf 121508719730843)) (node (lf 1614019) (lf 12616957960) (lf 1614019) (lf 1614019)) (node (lf 827433) (lf 9445723842328297963546) (lf 827433) (lf 827433)) (lf 3162439)) (node (node (lf 8412490009117514285188) (lf 9372081002112122585152) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15906480325) (lf 1071941381091704844) (lf 15906480325) (lf 15906480325)) (node (lf 9224480056518695862450) (lf 140752253354076) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1135014318682636312))) (node (node (node (lf 1006706695) (lf 1035937874786959432) (lf 1006706695) (lf 1006706695)) (node (lf 2023609) (lf 1153019920830693396) (lf 2023609) (lf 2023609)) (node (lf 16711753881) (lf 882808885621522446) (lf 16711753881) (lf 16711753881)) (lf 141304358887615)) (node (node (lf 14429659287) (lf 7822194192156302082076) (lf 14429659287) (lf 14429659287)) (node (lf 139101174472885) (lf 939622408) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101321437) (lf 9445624759837960749076) (lf 15101321437) (lf 15101321437)) (lf 3260687)) (node (node (lf 14966841503) (lf 9150620980841263448104) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 999906875724562440) (lf 1630279) (lf 1630279)) (node (lf 13429788191944845590572) (lf 8117450188125295378468) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3490135)) (node (node (lf 22542605918217) (lf 9298167937122211463254) (lf 22542605918217) (lf 22542605918217)) (node (lf 1513262256791076936) (lf 17180917772) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16443547861) (lf 8781541999571487998020) (lf 16443547861) (lf 16443547861)) (lf 1035914785042776094))) (node (node (node (lf 1206980094170578948) (lf 1008923973604081750) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8120639513) (lf 12616958003) (lf 8120639513) (lf 8120639513)) (node (lf 16846151899) (lf 140746078945294) (lf 16846151899) (lf 16846151899)) (lf 8658083937)) (node (node (lf 1253527) (lf 9150422815860589019164) (lf 1253527) (lf 1253527)) (node (lf 8523341883) (lf 103358119657480) (lf 8523341883) (lf 8523341883)) (node (lf 7315693605) (lf 6936714446720102334490) (lf 7315693605) (lf 7315693605)) (lf 3227941)) (node (node (lf 15101075613) (lf 8486403088396713525292) (lf 15101075613) (lf 15101075613)) (node (lf 1646665) (lf 1153042459476590600) (lf 1646665) (lf 1646665)) (node (lf 140203773452495) (lf 8781650068370359042084) (lf 140203773452495) (lf 140203773452495)) (lf 3473779)) (node (node (lf 130304812884133) (lf 2023432) (lf 130304812884133) (lf 130304812884133)) (node (lf 12544308438262509879316) (lf 1153030364848504844) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153058410315284664) (lf 999907975236288582) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1144021519279570988)))) (node (node (node (node (lf 1204357) (lf 954865384912748602) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 129749620252684) (lf 417827) (lf 417827)) (node (lf 12618104422856248573974) (lf 81369229328398) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672658419772) (lf 1153052355081388112) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7748434236364146507923) (lf 1117019164512288870) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998078618) (lf 1112510066856788028) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298167940976811278492) (lf 7231862348601457147924) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 1157564759124410592)) (node (node (lf 33537051025421) (lf 9372062967922403770396) (lf 33537051025421) (lf 33537051025421)) (node (lf 1441222253865304120) (lf 10334978056) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 1108016365720846502) (lf 9445615755937240875034) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3350935)) (node (node (lf 88255274414894044227608580) (lf 7822320312737077985344) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1679499) (lf 81369229328396) (lf 1679499) (lf 1679499)) (node (lf 111830139851395718072385586) (lf 122059079008326) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 810731505138958360))) (node (node (node (lf 1409359877) (lf 1135012668542779456) (lf 1409359877) (lf 1409359877)) (node (lf 134702859460757) (lf 12013699092) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711950551) (lf 990882084149297166) (lf 16711950551) (lf 16711950551)) (lf 139104127525053)) (node (node (lf 7822122132367603810436) (lf 6346391615862070296604) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 68723839311917) (lf 129754385449040) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161194654) (lf 8117414150532183326740) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3211529)) (node (node (lf 121508719730837) (lf 8412616109902717845544) (lf 121508719730837) (lf 121508719730837)) (node (lf 1613893) (lf 14764703752) (lf 1613893) (lf 1613893)) (node (lf 598057) (lf 9445804907121590779930) (lf 598057) (lf 598057)) (lf 3195211)) (node (node (lf 3154452519) (lf 9371900862525073948744) (lf 3154452519) (lf 3154452519)) (node (lf 6376005711) (lf 891802890870751244) (lf 6376005711) (lf 6376005711)) (node (lf 8389566549) (lf 130857722298476) (lf 8389566549) (lf 8389566549)) (lf 864776894858919964))) (node (node (node (lf 13356032135) (lf 1135017066589290568) (lf 13356032135) (lf 13356032135)) (node (lf 1564839) (lf 84667764465690) (lf 1564839) (lf 1564839)) (node (lf 1117010369560772760) (lf 107757508788238) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 9445881521099734106334)) (node (node (lf 14429708439) (lf 9297933718055750565916) (lf 14429708439) (lf 14429708439)) (node (lf 7084401006900703232156) (lf 103358119641096) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 17248821469) (lf 1071938082557263892) (lf 17248821469) (lf 17248821469)) (lf 3375385)) (node (node (lf 1302685) (lf 7084360466799689891884) (lf 1302685) (lf 1302685)) (node (lf 98531217785703672605851654) (lf 108857020432392) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135037413930598604) (lf 9445615761434799013924) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3277149)) (node (node (lf 3825541129) (lf 9150621013826612281444) (lf 3825541129) (lf 3825541129)) (node (lf 14430150867) (lf 891820483057057804) (lf 14430150867) (lf 14430150867)) (node (lf 1040503) (lf 1062957271447371844) (lf 1040503) (lf 1040503)) (lf 900827139132686376))) (node (node (node (lf 25840603750407) (lf 1135024763170685014) (lf 25840603750407) (lf 25840603750407)) (node (lf 16711622837) (lf 13288128563) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 1153042459476590606) (lf 1810525) (lf 1810525)) (lf 70926889590881)) (node (node (lf 32437673631771) (lf 7896071240443822080028) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953575611) (lf 122052099031048) (lf 12953575611) (lf 12953575611)) (node (lf 125909316706469) (lf 8707601877799440515098) (lf 125909316706469) (lf 125909316706469)) (lf 3408175)) (node (node (lf 1843393) (lf 7084387492795500675124) (lf 1843393) (lf 1843393)) (node (lf 5436416071) (lf 1071986461069115400) (lf 5436416071) (lf 5436416071)) (node (lf 1144045712696983726) (lf 107764756545596) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3375481)) (node (node (lf 61027123585039) (lf 135802839924744) (lf 61027123585039) (lf 61027123585039)) (node (lf 121510330785989) (lf 130849266335756) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389615675) (lf 8191345269503022563398) (lf 8389615675) (lf 8389615675)) (lf 878304193998700596)))) (node (node (node (node (lf 1204359) (lf 1144016569262653498) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 140754065293324) (lf 1466531) (lf 1466531)) (node (lf 14967038151) (lf 10334978062) (lf 14967038151) (lf 14967038151)) (node (lf 141304224768237) (lf 9445804943405474496604) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 29139004497941) (lf 1144050654123114616) (lf 29139004497941) (lf 29139004497941)) (node (lf 35738222026781) (lf 135802840023108) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825498701911) (lf 8707601874500905631764) (lf 69825498701911) (lf 69825498701911)) (lf 1157563659344150720)) (node (node (lf 51129237020685) (lf 9298023791147809767454) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581245) (lf 84667764260872) (lf 1581245) (lf 1581245)) (node (lf 6913040425) (lf 8781541976481743814682) (lf 6913040425) (lf 6913040425)) (lf 3522881)) (node (node (lf 99517413531813) (lf 9298113881832055013440) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695883) (lf 1153002877057400844) (lf 1695883) (lf 1695883)) (node (lf 2056439) (lf 14764703824) (lf 2056439) (lf 2056439)) (lf 900827138058944536))) (node (node (node (lf 2483134469) (lf 954873085252239432) (lf 2483134469) (lf 2483134469)) (node (lf 9002839869819446395028) (lf 81371847065620) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101239497) (lf 12616957966) (lf 15101239497) (lf 15101239497)) (lf 9335178535360133824700)) (node (node (lf 7822230220957885309060) (lf 7379454319987958022172) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 68723570810909) (lf 140746078945331) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 8117450179329202356244) (lf 1843297) (lf 1843297)) (lf 3195149)) (node (node (lf 52228882915343) (lf 8486466136592473571368) (lf 52228882915343) (lf 52228882915343)) (node (lf 11953940565910645915652) (lf 17180917768) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255283307) (lf 11006509092) (lf 8255283307) (lf 8255283307)) (lf 3244369)) (node (node (lf 3154436103) (lf 9298167929425630068808) (lf 3154436103) (lf 3154436103)) (node (lf 7449731143) (lf 1153011673150554124) (lf 7449731143) (lf 7449731143)) (node (lf 112434676557187076642734132) (lf 8117450201319434911804) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 1116978478823964700))) (node (node (node (lf 9740205143286557491204) (lf 963886877818667092) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1515577) (lf 12013830180) (lf 1515577) (lf 1515577)) (node (lf 6376104027) (lf 1153029265336860686) (lf 6376104027) (lf 6376104027)) (lf 9408965512754617893054)) (node (node (lf 13745439023113) (lf 7084360458003596869660) (lf 13745439023113) (lf 13745439023113)) (node (lf 9298023808193998979228) (lf 120952453169160) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6913024035) (lf 8781641052375011262484) (lf 6913024035) (lf 6913024035)) (lf 3522841)) (node (node (lf 15100797081) (lf 7084387488397454164012) (lf 15100797081) (lf 15100797081)) (node (lf 127008023060679) (lf 120952453726216) (lf 127008023060679) (lf 127008023060679)) (node (lf 1135037413527748780) (lf 990882084149657636) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3375457)) (node (node (lf 1417261) (lf 16575987720) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 1062957271447273484) (lf 14430134419) (lf 14430134419)) (node (lf 2089207) (lf 8781641078763290329156) (lf 2089207) (lf 2089207)) (lf 1116985075893731368))) (node (node (node (lf 9961593105864873598986) (lf 1117015862219309152) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16711622809) (lf 2023504) (lf 16711622809) (lf 16711622809)) (node (lf 53332555767837) (lf 1071986461069115406) (lf 53332555767837) (lf 53332555767837)) (lf 8658034785)) (node (node (lf 85232590957988797898440714) (lf 8486403079600620503068) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12819325087) (lf 693635708220506120) (lf 12819325087) (lf 12819325087)) (node (lf 134705543946405) (lf 107762474844186) (lf 134705543946405) (lf 134705543946405)) (lf 3375413)) (node (node (lf 10699552943005363372067) (lf 9298023803242437673012) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 44535120437257) (lf 103358119657484) (lf 44535120437257) (lf 44535120437257)) (node (lf 9372022478413690945710) (lf 122058407919676) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3219847)) (node (node (lf 130854635823270) (lf 7986610184) (lf 130854635823270) (lf 130854635823270)) (node (lf 14832803989) (lf 1071977664975962124) (lf 14832803989) (lf 14832803989)) (node (lf 16980599003) (lf 9445732873716808532038) (lf 16980599003) (lf 16980599003)) (lf 963869285632622644))))) (node (node (node (node (node (lf 155655) (lf 1135006071473012788) (lf 155655) (lf 155655)) (node (lf 1581231) (lf 1466380) (lf 1581231) (lf 1581231)) (node (lf 121510330671253) (lf 1071986461069115404) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846250171) (lf 1071977664975962192) (lf 16846250171) (lf 16846250171))) (node (node (lf 82814444134824463330082835) (lf 1144037463741677664) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105016045559963) (lf 15839158380) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839492374438441861148) (lf 7231817312605183361044) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304359002337)) (node (node (lf 8043618172539944263818) (lf 8412724189696705167388) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9371810785588751483038) (lf 891794094777597960) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1892455) (lf 140747824168986) (lf 1892455) (lf 1892455)) (lf 3424567)) (node (node (lf 29140078370853) (lf 9371846808334429126708) (lf 29140078370853) (lf 29140078370853)) (node (lf 745551) (lf 122052099031052) (lf 745551) (lf 745551)) (node (lf 1056877) (lf 13153992772) (lf 1056877) (lf 1056877)) (lf 3383707))) (node (node (node (lf 1597579) (lf 963875882702389312) (lf 1597579) (lf 1597579)) (node (lf 93089501971846011145191444) (lf 1466382) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122609976533143) (lf 999883785980035086) (lf 122609976533143) (lf 122609976533143)) (lf 141304224719085)) (node (node (lf 83418980840616371454885892) (lf 9297861658262689251352) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33539064438813) (lf 1112510067527876678) (lf 33539064438813) (lf 33539064438813)) (node (lf 105785658228184424664121374) (lf 9932767252) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326211)) (node (node (lf 14832345243) (lf 7379508369780556333096) (lf 14832345243) (lf 14832345243)) (node (lf 2105537) (lf 882795691481792520) (lf 2105537) (lf 2105537)) (node (lf 6912811049) (lf 1071941381092147226) (lf 6912811049) (lf 6912811049)) (lf 3260741)) (node (node (lf 125906229436549) (lf 9371954901322555981888) (lf 125906229436549) (lf 125906229436549)) (node (lf 1925259) (lf 990876586591076364) (lf 1925259) (lf 1925259)) (node (lf 1859795) (lf 122060555403356) (lf 1859795) (lf 1859795)) (lf 1035911486507892760))) (node (node (node (lf 13221666949) (lf 1008916280780783688) (lf 13221666949) (lf 13221666949)) (node (lf 1564857) (lf 1062930883168067604) (lf 1564857) (lf 1564857)) (node (lf 16711950537) (lf 15838576654) (lf 16711950537) (lf 16711950537)) (lf 141304358985967)) (node (node (lf 10268893331) (lf 6862963500321660567580) (lf 10268893331) (lf 10268893331)) (node (lf 139101174472891) (lf 1153057309057876060) (lf 139101174472891) (lf 139101174472891)) (node (lf 1585337444088922204) (lf 8191246162823429537812) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3162383)) (node (node (lf 12819095707) (lf 9371954888128416448552) (lf 12819095707) (lf 12819095707)) (node (lf 8412634141899923931268) (lf 891820483057057800) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943843) (lf 8117414159328276348964) (lf 16040943843) (lf 16040943843)) (lf 3539285)) (node (node (lf 15503515783) (lf 9371981927318366765128) (lf 15503515783) (lf 15503515783)) (node (lf 16040714439) (lf 14898937868) (lf 16040714439) (lf 16040714439)) (node (lf 16980549861) (lf 891820483728162884) (lf 16980549861) (lf 16980549861)) (lf 900827138461597726))) (node (node (node (lf 122891) (lf 1135023663659057236) (lf 122891) (lf 122891)) (node (lf 4362543145) (lf 999889285216452644) (lf 4362543145) (lf 4362543145)) (node (lf 16846135515) (lf 1153030364848504846) (lf 16846135515) (lf 16846135515)) (lf 70927023841345)) (node (node (lf 1261038683667218440) (lf 7379535384781250838556) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8523358271) (lf 81365202747400) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 8781713109969049321492) (lf 1876069) (lf 1876069)) (lf 3490079)) (node (node (lf 15100780697) (lf 9298023798844391161900) (lf 15100780697) (lf 15100780697)) (node (lf 7896134315035445444742) (lf 999920069864292360) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927727) (lf 8781641061171104284708) (lf 7449927727) (lf 7449927727)) (lf 3482023)) (node (node (lf 12684992677) (lf 98417296834568) (lf 12684992677) (lf 12684992677)) (node (lf 51132995624981) (lf 999907975236206604) (lf 51132995624981) (lf 51132995624981)) (node (lf 17249018101) (lf 8781713136357328388164) (lf 17249018101) (lf 17249018101)) (lf 878304193461829676)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864793392365174842) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466419) (lf 135802974158860) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 738671705165299726) (lf 52232641470535) (lf 52232641470535)) (node (lf 70926889492573) (lf 1153043558988234832) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10403111059) (lf 1135032459752079460) (lf 10403111059) (lf 10403111059)) (node (lf 1126004373065261234) (lf 17181892736) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9298167940976811344076) (lf 8781343814799604269076) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304358772929)) (node (node (lf 15944730714125) (lf 9150611967044938924060) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806492703664705601592) (lf 1062930883167813640) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 131407143526599) (lf 8707709964190497603610) (lf 131407143526599) (lf 131407143526599)) (lf 3473723)) (node (node (lf 88255274414894044227608610) (lf 9298023806540972556346) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1679555) (lf 693635708220506124) (lf 1679555) (lf 1679555)) (node (lf 1007733) (lf 140750642741316) (lf 1007733) (lf 1007733)) (lf 702645114081869848))) (node (node (node (lf 7158066364012550996100) (lf 1026926277485690944) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103916265447589) (lf 135805524606990) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711868629) (lf 882795691481792526) (lf 16711868629) (lf 16711868629)) (lf 141304224522429)) (node (node (lf 99516339658901) (lf 8265042148516679974936) (lf 99516339658901) (lf 99516339658901)) (node (lf 35738221977629) (lf 120952453726259) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699579551) (lf 140747421515796) (lf 140202699579551) (lf 140202699579551)) (lf 3547567)) (node (node (lf 12684861589) (lf 8486367057400671240232) (lf 12684861589) (lf 12684861589)) (node (lf 1630403) (lf 13153894408) (lf 1630403) (lf 1630403)) (node (lf 6778593321) (lf 8707863086577828479002) (lf 6778593321) (lf 6778593321)) (lf 3211591)) (node (node (lf 8412526037914533249156) (lf 8265096218100487585864) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15906611405) (lf 1153006175592333324) (lf 15906611405) (lf 15906611405)) (node (lf 2007157) (lf 129757271130206) (lf 2007157) (lf 2007157)) (lf 756690508633669660))) (node (node (node (lf 4764803079) (lf 1035937878545055816) (lf 4764803079) (lf 4764803079)) (node (lf 1564851) (lf 1153057304226037780) (lf 1564851) (lf 1564851)) (node (lf 1117015867253227720) (lf 891816085010481166) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 140204578824415)) (node (node (lf 10671546515) (lf 7895981168451274506268) (lf 10671546515) (lf 10671546515)) (node (lf 139101174472877) (lf 81365202731016) (lf 139101174472877) (lf 139101174472877)) (node (lf 17248821471) (lf 990873288056635412) (lf 17248821471) (lf 17248821471)) (lf 3326223)) (node (node (lf 122606218076311) (lf 9371981909726180720680) (lf 122606218076311) (lf 122606218076311)) (node (lf 56630687899719) (lf 1062957271447273480) (lf 56630687899719) (lf 56630687899719)) (node (lf 139104127639781) (lf 8191237164420267802660) (lf 139104127639781) (lf 139104127639781)) (lf 3539287)) (node (node (lf 2751782921) (lf 9150612004428334268512) (lf 2751782921) (lf 2751782921)) (node (lf 5839167571) (lf 882808885621522444) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 9445624786226239815748) (lf 16443547829) (lf 16443547829)) (lf 1116979578335592478))) (node (node (node (lf 1206988890263601156) (lf 1026938372113596502) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12953526453) (lf 12617932860) (lf 12953526453) (lf 12953526453)) (node (lf 14967070875) (lf 999920069864292366) (lf 14967070875) (lf 14967070875)) (lf 8658083905)) (node (node (lf 12416393365) (lf 9297996768450533867548) (lf 12416393365) (lf 12416393365)) (node (lf 4228243487) (lf 107756703039496) (lf 4228243487) (lf 4228243487)) (node (lf 6778560549) (lf 7231862351899992031258) (lf 6778560549) (lf 6778560549)) (lf 3309861)) (node (node (lf 1581209) (lf 9150593961442522431532) (lf 1581209) (lf 1581209)) (node (lf 44535120453701) (lf 1062971565098647560) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773452463) (lf 8781713118765142343716) (lf 140203773452463) (lf 140203773452463)) (lf 3539315)) (node (node (lf 129754989961380) (lf 103366105989128) (lf 129754989961380) (lf 129754989961380)) (node (lf 14832804051) (lf 120952453726220) (lf 14832804051) (lf 14832804051)) (node (lf 2056315) (lf 1062958370958999622) (lf 2056315) (lf 2056315)) (lf 900827139535339566)))) (node (node (node (node (lf 1335429) (lf 963872584167505978) (lf 1335429) (lf 1335429)) (node (lf 417811) (lf 129750358917132) (lf 417811) (lf 417811)) (node (lf 14967038163) (lf 1062930883167813646) (lf 14967038163) (lf 14967038163)) (node (lf 114852675792889672658288700) (lf 8781650099156684619868) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1220629) (lf 1135033563021803622) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 891820490371940420) (lf 1548349) (lf 1548349)) (node (lf 9298154428528259072156) (lf 738671708118220820) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 1157564759124410560)) (node (node (lf 51129237069837) (lf 9372080982320913285148) (lf 51129237069837) (lf 51129237069837)) (node (lf 1581247) (lf 846761396367736840) (lf 1581247) (lf 1581247)) (node (lf 1108012517094375590) (lf 891797393983979546) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375425)) (node (node (lf 99517145063587) (lf 7896107289032050409536) (lf 99517145063587) (lf 99517145063587)) (node (lf 1695939) (lf 990873288056143884) (lf 1695939) (lf 1695939)) (node (lf 2056437) (lf 129755660517446) (lf 2056437) (lf 2056437)) (lf 864774700667502616))) (node (node (node (lf 2483101701) (lf 1135014321366990912) (lf 2483101701) (lf 2483101701)) (node (lf 134702322458773) (lf 16577101844) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711868617) (lf 999889283538255886) (lf 16711868617) (lf 16711868617)) (lf 9445872513900345131228)) (node (node (lf 7822230220957885309074) (lf 7084261378811794538524) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 68723839311901) (lf 135805524607056) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918371161129118) (lf 8781496937186935144468) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3227913)) (node (node (lf 990895282651873428) (lf 8486403086197690269736) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 55531042054213) (lf 14898937864) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925227) (lf 103365099356196) (lf 1925227) (lf 1925227)) (lf 3342667)) (node (node (lf 6912548903) (lf 8412724213885960978504) (lf 6912548903) (lf 6912548903)) (node (lf 7449747535) (lf 90165322481676) (lf 7449747535) (lf 7449747535)) (node (lf 8389566517) (lf 140753327095916) (lf 8389566517) (lf 8389566517)) (lf 878307490923020316))) (node (node (node (lf 108862792450183) (lf 1135017070347386952) (lf 108862792450183) (lf 108862792450183)) (node (lf 1564823) (lf 98416626106394) (lf 1564823) (lf 1564823)) (node (lf 1117015867253129368) (lf 990899676335603726) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 9445881521099734106302)) (node (node (lf 14429642887) (lf 9371720694350722990108) (lf 14429642887) (lf 14429642887)) (node (lf 9298023808194401697964) (lf 107756703023112) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1843421) (lf 1153002877057892372) (lf 1843421) (lf 1843421)) (lf 3408153)) (node (node (lf 12953313437) (lf 7379508371979579588652) (lf 12953313437) (lf 12953313437)) (node (lf 98531217821735768159698950) (lf 990900775847247880) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135037413930598572) (lf 8707755005684329529380) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3342685)) (node (node (lf 11342766245) (lf 9372081032898448162936) (lf 11342766245) (lf 11342766245)) (node (lf 14698586323) (lf 107757508788236) (lf 14698586323) (lf 14698586323)) (node (lf 974951) (lf 1071964470836330564) (lf 974951) (lf 974951)) (lf 1008898684836642856))) (node (node (node (lf 9961448981879698046982) (lf 1135024766928781398) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16711688377) (lf 655411) (lf 16711688377) (lf 16711688377)) (node (lf 53332555817045) (lf 1062971565098647566) (lf 53332555817045) (lf 53332555817045)) (lf 8658067553)) (node (node (lf 85231410240267290920763402) (lf 8265006121918684200988) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575599) (lf 129749619949576) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079493) (lf 8781388854094412939290) (lf 134706081079493) (lf 134706081079493)) (lf 3440943)) (node (node (lf 1008911880251736216) (lf 7379535397975390371892) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 44535120453641) (lf 1153051255569743880) (lf 44535120453641) (lf 44535120453641)) (node (lf 1076488969238724782) (lf 108864268189756) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3424633)) (node (node (lf 1360147564766552102) (lf 108856349188104) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 121510330785941) (lf 140746078945292) (lf 121510330785941) (lf 121510330785941)) (node (lf 8523833403) (lf 9445723866517553774662) (lf 8523833403) (lf 8523833403)) (lf 864790093830291508)))) (node (node (node (node (lf 1335431) (lf 900825487919087680) (lf 1335431) (lf 1335431)) (node (lf 1466515) (lf 98416222961678) (lf 1466515) (lf 1466515)) (node (lf 14967038103) (lf 846761396367736846) (lf 14967038103) (lf 14967038103)) (node (lf 141304224768221) (lf 8781713150650979549278) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 46731190542357) (lf 1144050657881211000) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723839311931) (lf 1112519962998456388) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690001951) (lf 8781388850795878055956) (lf 53332690001951) (lf 53332690001951)) (lf 3162371)) (node (node (lf 51131384569877) (lf 9150593953745941037086) (lf 51131384569877) (lf 51131384569877)) (node (lf 17248559293) (lf 990876586591076360) (lf 17248559293) (lf 17248559293)) (node (lf 991335) (lf 9445624763136495632410) (lf 991335) (lf 991335)) (lf 3547567)) (node (node (lf 125905692598437) (lf 9371900858127027437632) (lf 125905692598437) (lf 125905692598437)) (node (lf 1794243) (lf 846761396367736844) (lf 1794243) (lf 1794243)) (node (lf 2023603) (lf 14898937936) (lf 2023603) (lf 2023603)) (lf 954846693215076376))) (node (node (node (lf 4630618117) (lf 963880280748900424) (lf 4630618117) (lf 4630618117)) (node (lf 516153) (lf 135799618797588) (lf 516153) (lf 516153)) (node (lf 16711950549) (lf 13153894414) (lf 16711950549) (lf 16711950549)) (lf 2089087)) (node (node (lf 1237015) (lf 8412471988117571960860) (lf 1237015) (lf 1237015)) (node (lf 68723570745373) (lf 140746079264848) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690051153) (lf 8191237155624174780436) (lf 53332690051153) (lf 53332690051153)) (lf 3244301)) (node (node (lf 52228882882575) (lf 9150548923247225389096) (lf 52228882882575) (lf 52228882882575)) (node (lf 125908377215173) (lf 882808885621522440) (lf 125908377215173) (lf 125908377215173)) (node (lf 13355992209000642732130) (lf 120957285662756) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3260753)) (node (node (lf 6912598055) (lf 9371954905720602493000) (lf 6912598055) (lf 6912598055)) (node (lf 5302181903) (lf 12616957964) (lf 5302181903) (lf 5302181903)) (node (lf 16980582645) (lf 8117459208518689669180) (lf 16980582645) (lf 16980582645)) (lf 1144000076588236828))) (node (node (node (lf 9740205152082650513412) (lf 1008922874092453972) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4362543157) (lf 1112497970618089508) (lf 4362543157) (lf 4362543157)) (node (lf 6241869851) (lf 990900775847247886) (lf 6241869851) (lf 6241869851)) (lf 2105473)) (node (node (lf 31337759285257) (lf 7379508363183486566428) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 122052099014664) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 9445723839029763080212) (lf 15504023779) (lf 15504023779)) (lf 3162395)) (node (node (lf 1581215) (lf 7379535393577343860780) (lf 1581215) (lf 1581215)) (node (lf 118210990497927) (lf 122052099571720) (lf 118210990497927) (lf 118210990497927)) (node (lf 1957999) (lf 999889283538616356) (lf 1957999) (lf 1957999)) (lf 3514795)) (node (node (lf 33538124849165) (lf 16576004104) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698569875) (lf 1071964470836232204) (lf 14698569875) (lf 14698569875)) (node (lf 2023655) (lf 9445723865418042146884) (lf 2023655) (lf 2023655)) (lf 1116999921246863400))) (node (node (node (lf 81605370723245044522893318) (lf 1117015865977405536) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 9150449853405299277976) (lf 14764703795) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725987057693) (lf 1153051255569743886) (lf 68725987057693) (lf 68725987057693)) (lf 8658034753)) (node (node (lf 102814874558611) (lf 9150485866255372320796) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325179) (lf 738671705165299720) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820260036) (lf 108861986488346) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3391797)) (node (node (lf 11208532131) (lf 7822320306140008218676) (lf 11208532131) (lf 11208532131)) (node (lf 4899512329) (lf 107756703039500) (lf 4899512329) (lf 4899512329)) (node (lf 909421) (lf 129754989428796) (lf 909421) (lf 909421)) (lf 3391869)) (node (node (lf 12953444525) (lf 120952453488648) (lf 12953444525) (lf 12953444525)) (node (lf 16443416773) (lf 1153042459476590604) (lf 16443416773) (lf 16443416773)) (node (lf 16980598971) (lf 8781713137456840015942) (lf 16980598971) (lf 16980598971)) (lf 1008905281906409524))))))
set_option maxRecDepth 524288 in
private def p24592 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8ac1f682970532130414688188f1f1764411882b0f2e0f3c2dd80a10186039436a86d70d621aa43a487451c5613041f64701895a1104223827d0bd209dc12487dd04c20884108843b0bb61e3c38088230f2e20bc2dd80a101860624072822d0f231f0436b478f804a004c28284df0706140c27f81a90aa639c2380c52d0d0621ea256c2770fba12b421f85350e01141626f8516895b10ec206801304fa09dc3ee82610442176c01180b908a212b43cb879f0a0a1e4417285bb042205ac3c782af01460c2c11587c38e321f063c086fe8a0b092c123806b09a2054a256c013072a009c1a2840d073a006c1b38249048e098410885d90186141441d882300b206dc07386d50d621c0c12182e705c20b9443588150f9212b43d0c6050cb106de0db81b510c61fc428c856f0cde21aa282c0c3081a0e7400d802706ce092c12382610bb201ac2dd80a11d06207c28284d102a61f14172879b84c208440e981cf1c7208b23cac6b10e06090a282c0c30496091c2ec806b01ca2b9c57e86d50d621d24715849b027a054c3e2443b8bb61f741ce8395004e008c00d8013087617b413e82750a0a10fc21a844701720d1442e87fd0f420d9c41f86ad81423a0a282c5db087617b413b8505086e1ab2282c5db087617b428282770fba1e5421786ac8f2b176c2f6827504fa092c123839500d6009c0118013017211441a287950ffe217c3d188450142030402c8b050f361f2a3cac5db0bda09f4228827504ee092c123806b0f861fdc3ca86710182202c25787c08f87004c1ca8027068a008c2ed85ed04ea09f405c82770496091c035868310461e5c40f80a1018201643e687c28f371e6c0a947cd82a62c143cdc41d1d011e4e433867b104510ee3ee85c10b8a10ec3fe8801086e14bc3fc443b804a171400985c1035e170c2df87dd074a0e540118793086e10d421d848f01722c9c3cd87a790c214bc41d479b8f3606243d2888f1092028423d805916151e6e3d387a50a5e1e6a3d3c0a119322bfc23d805910a91e4e2df87dd10ea1e4c33b886c8f27170443781890b86217401285c5002606bc011844b088e02e43d0883f0142016457f450584ee1414217843f0d5b209c341886c8a0b1ab413b850510ba208c21a868310bd1ab613a82770fee1ff421a86830ffd1416011801304ea09f405c82770fba16ec282881701421ab421b843513c60164380c81f0d062112356c21104ba209c35687cc8db71bfc35486d701c5141613b8249048e1f7438086db104e1f3428281b50fe607f42b7866f10f11b6e3ee8277086e1b6c29a881e8db7004c00d827d086e10d43ee8701102e028401182750172092c12482470bb60e7403580270db6168428b8e5302a61a0c4228e750f951c063c98023002609d413e80b90496091c0358e7f02a61e9a36dc247048a01ac14a8435102e02842dd825d10e21b6c33788848db70844338881d0d5b038c14c86db04561ab43804871848e0914009827d086e10d413a85e90bb61f740128659082e16b426f81af0d062c9a40bc27d04ee1e5c3d084350fc31a0c3d14793836e1e4c28287e10f9b091c122806b102e0a5430285ff10f2199c43a47a78f4e21c43e680a1086e213473ac0591ce939fe011801304ea09f405c8395004e39fc3d38871014210dc20e8345109a3a0e02c8b051d030dc45834e7f836e1e4c28287e1048e09141d2839d00d6205c14a86051023134425847e1848e09140358437086a149c42288110ce20a5430288588f2709dc41384370a4e207a282c5bb042209f42f4827704ba0e54013801305c20a6412187030d621bf411582290142060c0c381890f421e4c3d28437086a0d1473385530a091f763f087dc9c6f038c1218e370da91f9636c87790e351f862ed8e7f0fae134474087d104ee17b42cb85bf0d1e1f8433187e49d03176c33c866f0fc21f942df85f90bda091c32c4e7f8bb61a0c33b87d10fc209dc73ec5bf0bd939de73b86589cf7169412d4e798bf216b273bc3a5073a056c2594e7580d62b9c586813d15f939ce2ee83030cb2196c2d281f904b52c9e1ca8013004e0d1c3d1885f10f61ffc422833703122c9a738ce710d0619dc41a4e71905619e44404e6f8bf218dc0f5863a9cdb20c4341887c9cd7226472e881a895f12bc0a94e698436177430285ac8473086411c423d843208f2733c7a30f5619ec3cb428384260a0a732c7870e91398e2fc8656964f01645934e6182fe072272fc4690209397610d85ff0525396e2d08500851b086c14643138b9218f2171c2e30626090c71b87169cb3177c0e184e30a29395e0988407092139562e684fe8d1f1a3c17c86589ca710741b347258ee61c9220ac5d9082939463bc870686d30cbc1b44e4f913a21f433888308f171e2c37cc7670df139360e085189c97071426f85149c770de471d46a580de1afc3528725067539262438e478d8239163b287549c8700dc0e9805e8ddf1d6c3774e4188d616b271fc5410ab138f623783a88ddb00f4376806f80ca01ba71dc04f00bd01ee033807a8e5b1dec3964e3984861bf471bc7870e0538d6028807a9c671aec718c77b0d8d38be3bd86de9c5b1b843be86c88ddb064435f87730dd938ae1e784108503084c14d828085230bfc30282909c5306640d2802e9c4f070428a40cd8852033422c418b84be08440c582ad0451) (q (ReplayFast.packedGroup 6 0x9543a285990b96145c402834d053214bc20947458bba17e41d383950cb21b5c12785ad09be135c2fc874f0c6d14162ee86d90bf20e9c1ca87450382135c2688659049e1d2431b85050e9f39bc2ac4505873a009c00d84df0a0a16b420c83668e9321442e3852b11151d16428852111251b5e2fc85dd074e0e7436b471d8cde19fc07186e511391c0e2ed8e7c8e03107425946ff87de16b237ec13109211abe07186af0dcb176c36cc27b1cf91b5e32c81890dab0c0c2bb46af81c6082c0c3c1871cd9089e11386ae8bdb176c13d85ec8d63176c2f646af90fa19b444e46ab81e202ca113c67d044d1aa60a182431ca21b92347c11f174d149e17f8526831317742fc865481c706240ba80e2895f0864166826f0b9608ea071c0e30cfe12bc0718669107116be2ef8504895f038c0c484af09a217e42ee868f0a6619fc3e844af895e038c339867f1069149e035821b0c0a0a52257c175031110b63bc8776859f01ac6a38ced022e2eca115c5c70c75089e33488848313038c33e8188836f17e431c41898a661f5a0c3c67d0cfe20aa0adc21904de08ea071c7dd036e056c40282cf030e058c26b887d0f52038c0508865091a0622071c4d710fa038c0c4c8990cf605a441840e38f5204cc26b8261042201ac2468e5d10ca114c40d85bb044e1f3c06080e30dae1aa437f822b045a0a840c181890fd6222c2a981ee830f0b3c3ee81b702b6201413083a5072a1ef425784d70922125429387a9013a16bc0c386ff0d521b5c07180e90186016421688728b5f201404e806b1cba206c1518ca28a4f0b3c1ca83a509ae12440db87dd0886149a257c02300260ff405d42cf859e06dc3ee815b0b5e05bc73642cf836e1f740ad85af059e1ef40b48e6c885b10b4428422782ae089a167c7a9100a0984086809d0d56061c37f86a90dae038c06180c110e61f3c0af82279c9e0c142574187852e098410882270456061c2db87eb11320b3c73645af900a0984108816b0f7a05c43d4809d0d560a5c35786d70d521bfc113822b0306061c0c485af0b6e1fac44588990aa6396c31b46af81d2038c02c80c310a210cc43946ab8f7a201403586ab057a0a8c73546ab8f7a2014035802300261ea4059809d172210ee64281171969056e0db806b02b61ef4355843b026e0b4c1658899106219ec0b5887c88771aac0db815b0f7a10ec10c83a5072a135c099848f0b9608ec1378e6c8d5706dc0ad87bd026206dc0ad87bd025e05ac0b486aa8d5b172c31d46ab90fa20c4727867b113218362e585f90c7514be3a7830b0d5e1c720adc43b0046004c086815b087303c405a415b821a10ec1d2839502b6135c248415b836e14bc428843b10ca1f740ad847d10fa112421987a910e609ac04f80c301c61b5436c86b10d561d2438d860c82b706dc29788510876219435687a9089210e437e815b1cd91bf6439887d074a0e7403587cf0966127c66c8d2b0db7043c5fc46ad813e32a2306c26b08fa120443e8899086605d40b085cb10e620c43e785d901860b9471584a3113a17e431d8297061514be29a87dc81cf1f94073443b88761f740db843d0a4f14d442844af80d60354257443b836e21f42e882190cee19b47368899113a09bc16685f904760ff431d41b7836e10ec3ee852705da1ffc2ed852f0bda09dc34187f68a5f16fc33b88068a4f0bb4206839d004e006c22383670ff2149c40184ad0a5e2002256c5db0b82141412485ec85db176c2e282750bd906de21d840d0bb61f741ce8395004e008c00d8013044206dc2f685c10b860d2c176844b088e02e41b387a70a5a1e94356884885db009411080130bb606dc2f685c1035e170c2df85af0fba10ec25682ed0cee219a176c7dd0876176c0db85ed0b5e17042df85c3004a088400981af095a0bb42cb860d0cee223a306c395074a123c20685db0a5e183422688550cca216417c8e768c1b062413082210046004c05c860d0cee1eaa306c2110bb2030c050822d19321bf426086b10e0112b61ca83a5091e009c009834b04c2088410885d90046217c43d8881079e06242978845089a02e43d180a1045a326464a86fd0c1a13a438142ed84c2084417684ad10be21ec4408189056208a437f86a90dae14bc422844d1cce030c2f4c0a101c512b617682610cf61e4c4478189095a399c226852f10a912b610880c301421b6c11642ed872a0e94247802700260d2c1108023104620ac4178835031211ec6a68337103e113405c8e67014232620dbc7dd04c2088421d85d90bb6008c0098245048e09dc2f4827d095a111c22080b9036e1d14411882b0f2e16ec05080c30ed2203c17688390f1e17e432c849b1c561d2435886d501c51e3e411882b074a0e54247883508f632a2176c5d905da1e6a3b4c06b052a17fc30288350cca20e23a2c40d004e008c1d283e1048e09142ec87e101861a0c42f85bb01421da42d08745103217fc73488810cce22123a2c5bb0bb21d123b4c06b052a20643a2c2e10f351c0e35887690b291c063a48e2a8ce3399436a41b78876103401384ad0882111c13e82770fba09842ed839d00361c041b5878f0fc20924123824504c208442ec806b01861d1442f81b70f2619c4073886b0daa17e435882950e06205417082428e8b030c10885d900d60f3c2dd80a101ca1b5436b86b10d521d2437f87451c56) (ReplayFast.packedGroup 6 0x1cb439049e38842036244ec4ef06fe0cea44cc72f0d7a01b2449c5c90c751b7e36f888a911f192c258488b8106044c07c40d384b6033e06780d3005d1b8e71880788d9b1b8c3668078910b020c07c454d8c161532440c5cd08151b7e36f83d290fb0f2471e487b8142122243cc1f100f521d620e836490e7218c19d48718a5614b402f486582461dfa401c4d1096515f62be84b506af141c20683568fff05fc01740fb88be03ea3fcc11d007601ca3f0c1230edd1f0e27a84fd0b59103e237875887a70fa419e408587ce103c04283d28f0f170426f85008f030114432471188be020c07e45958a160d52141c5950e220a0a3bfc08b02091df6019806c8ef70eac023840706951de60a5825a8eef11843a740ef809a01e2075c0eb01de096a3b9c3c706cd1dc6026807a8edf022c05a476d88ca119c27a85ac82fb05f4375476b8c0a0bfc1474767827a1d0c00380788ec300a4059475f809a1aec718807a836f0f240db474580ca1d12066c5e101991d3e01d874e8d4b0ca4352475b87921ffa3acc3c90f851d361e488028e8701a43bb4645878a394a19cc32906710cf6194833c86770ca419d44118bb210422f2c5d91c55174e2e985e48827176420945d58baa1912321c5d50c850d5e195835681ef01a407b40fd80d203f207dc06901f50d46195835086ab0cac1aa40f980d203e203ec06700f908a61088228845b0844116407780ce01da03fc06700fd01e6033807886a70cac1a9428185d20a02036c06500d901c6032807080e70194039471f84361fe238ac3c90fc11c4638f87108dbb1c7c36e46e98ef21ba2353c7150d4d1b3e38a86ce8b7b1df42de438b8efa0e2a007c77d001d1cd63af874c82fb1d9c0be46f38ece1bca399c7810ed514fe3c0853e810f1e0404347318f021dfa350c7870d411c4e3ad87128d471dcc351470b8ee61cc2382c77b0e091a7e3bd869e8e131dec3ac45bd8ee216f22cac76f0b291c1e3b685948a7f1d8429f43d38e860f4a1c5c73507151c16399838a84871c2c12146eb8e12090a374c70704851b46382824282fb1bac0be46a18dd205f2043c6d1010d003e350800e8d4f1a9c00746a38d46003a34fc69f001d21be1df80671c6914be2ef852e90db1774731486b8bbe392a32ec5df1c99041e0358106820701ac081410980d60422085c06b02150dae197836a86cb0cbc1b246558bba195214ac21b05290a4e10d82928cb7177432e46578bba195a082c06b02090f8619883e0868b0cb41a245b98bba196a04ac21f012908ee10c823a8a2f177c28b45138bbe144a0c5c5b90315217e2ef8e268a2b177c28a45198bbe14621b3c32f06cd139619984e486870cb41a1434b865a0d2a1a4c32d06910d1e19683468853178421447cf865a217a2cfc59f0f9d1d8e196876281c7197c071486787c612423a7c065021e020c3a78072839314440e4486584b603bc11880b290c71c8c35a486188d2217242fc0490756101427e834a90bb135c3f24859878e0ea2413c467104d215619783830ec51f961d587e490931334380c3c50e0121161c68399092120fe1d5832d07f20d2a41dc045035920e61e48463099a12ca35cc7150d7120d60f08d3690630cb41d583f900920d12417c613090d20ae02787ca8367133c34d41ab8366005c0d5482788ca16b2370c77d0dc1208e01480b8903f1ad435ec77d0d79207619883a88ecb0cb402483468523086c14847558eaa1d94393481b90362fe408c8ba8903704540908d2a9033180c32c47cd80661f3240bc3d50b591dae3b58594902b007c0d646e78ebe1b9a352c03f09d61a92031c3e3092d0186031800100c1203e05386d38ee61b4a36fc6df0ef61c823a5c7790e950a3e10d828e8f4b118c3d2480b89aa1252403c5ad051a1822402c5490a8e16b20dbc4630fc206dc25b47c389a61f0a401c653096d20062cc85a10c791ffe32585788ffb0eac72b47f98bfe0a3a3fbc3330b591fce26084868fe3101c05a47eb87c61222362c7150d891f961fc84908ea71df43a947e188c6192c26584b68fbb01ac0458e5e8faf00cc03747d18bc2177425d47cf84a216a428a47cd80da1aec35e877b0efa1b7c35a80f9000e017a3e5c03300bd1f260b184588dc71d9437147c5883a12c23e1c64b096d1efe31086290b591eae2f58456864b03c420080b486330c64192825a8f5317ac34e4745807e1d123b1c0470756101c1a244b98eb61d8a25ac4b9073212d23d0c5dd05fe1e8232cc5dd0cb102be10c80af04e608ea363c05d0d8e1dec35947a780d6092e125824702a51e9626684948e6f1cdc1c547a38e461cea3cfc03f0f3701bc3cbc3cd0d8a1c543a046b789ae1252224c7730d6d0a1632f844881eb084c07a82848f271c5c3c2c7870f091e3e3e1830c8eef118409e80f88ed31c7403747238efa1c8a3a7c0f90e9338bc35d474580da0ce438ec6c50e2a1caa386c7310ee61b2a36cc7870e191b5e0d182d48d5f045c643452f8382145a293c719061510e60118013087111263578175089114163de86690f7d112622486af01c61b944188669107214142e38529105d141637288310a0a14c440f450589a210f40138023074a10cc1f0874488931abc07183a5004e008c33f871d0bba17e429386d910360b84282843d089210cc43287a910e60f8413480c30bb20f3c26886590dae))) (q (ReplayFast.packedGroup 6 0xf323cbc79700d9216619788589f0b082c4a54f8387060d0a7c0c37d07993dfe1d5834a9d8304247608104913b010c44e4f7d805206ba7bdc3bf06a53de61dc83cc9eef00240c64f75827a03ba7b9c11b00d93dc60ef80729edf04d405b4c5b98b630bc2758c3898b713bc2768c5a9eaf1f0c024834a92a70acc15c82a712e90a8e4a9829d118a0a64464429d92a60a74151895492c3078c4b049399eae24e428f89369b8b07a4791495d809a371402f4953918e254c157895c9edb2d0c08a8b209ed704cc16c496183be350a065c0cb12ce256c14c89608197032c4ae82a512a9032e14f82b112a503260648152818f032c063802e9ed30cec3d183cc9ecf0df401c805c9ecb00fc0374f63877201ea7b0c3b90d8f0134363807a93e70dec1c089f29eb33d247ac8b489ebf04cc31784928ecf38bc71883c10ecd3abe01f8eae9ebb03440174f5b809a01da3aec7850eb90b8e0da82e280fb0ee403e407f80a20efc03f4f5986fe0de46e34f4986f60dd41c08b46936f26dc296893293270af415189929297252c7a44f578a66148c4e2494d8a4214c429a894c8ed300fc3b483389eab0e8c1cc8f538bbe17742b94f51809a017a7a7c11500e13d3602280b29e970ca408d87449d4f3a9c3a1ce2d0e853bf602280b7016a086477e494b8a6214d4295894a9e933d24296853313853d2649c852912693d1e214835d08b11b8e02686e30d753d1609c84b29e8704747998e4709093d0621783669e7f1afc35e87250e760ce41e683e3097a124a24cc05106a9124e2498391093109e613c81da86a701441a94f3d88de0524259488b88be222a79dc75509113ce63aa84849e6f1ce41e64f35859202da799c03b023a01b2798c04f06a53cbe3d183388abb00fc03645578aae0e4c2ae4f2d838a1452795c46f020d3ca62fd85fd07513b2602383831d910bc617886429e4f004400f81b09e4b0dbc1e642e585ca0c3a791c5410ab53c862fc86588fe711743f94f1f88c63c761e483a89e37209c311848e9e3300f40f0806e9e2f0c1432d4f0d89aa3c3278ac5370c16156a777ceef0efd3c4e1d185589e23049c23484909e1f07c44374f098996223a782c3ef07f63a7a079cca3079903b607980ed04b5223e1e4888e9b8b1b8c3594d81824605243bf4d7b83c235fa67dc6a30d7d10162a28543080a0fd42d647418dc61ce2367c6cf0e81328e35c8740810f003c04386d098a7192c25a4a7199460d52430c38506da35e45388047177e21846bb4c4f87663c12538c3851e1233ec1b68bbf1af22cb46278d770066013c75081dd0b0a16346bd86bf0d961cf403683cd021a12f46298401069629c45378d811b0603c42a080b50ab6023430e8eea98a73714078832702ee04e403c8c529e1b18ac2474d7b876635ea785c71f02153c1e27d81e9069634ac2ac4c4f8772313a750c3b300663a847834f099e122efa385c70b0e793c266bb838506da21846bc4d7b809e11243858d7a9e0f013c35a872f1af521861d98b2d10c200cc782c04f00da3c0e35d86bf0e5a11246bdc3550a4620aa627c3b3189d33ee2c48d789947147471d4861821a2efc651810f023a33ec4308d7a9e0338c477a4eff8a8215e277ec08904b5064619d87290e561bbc35c81910012017a77dc6b900bd3be626f85ac9def11b42358eea9deb01441df80789de710841b34ee788023b9a75dc1091d760412353c6a70e560cea778c60505fe195a777c2fd021139360208e4c9ddb11cc2388eeb89e213dc2d645958d661cb42ca4ee987f23b9e1c183449dcb13242474ee382721dfa770c5c70a013b7e1f085ac84e709cc11d4edd9d4601ca76dc4631db313242484ed78256022c0844ed58d6a1af43be4ed3833600ba768c4d5091d3b3e210825a9d6f0eb475b4ecd80920e4423984710f860d2a765c0471d930eb420083449d8f0f8c3a24ec58df207da756c32f1d591dbe095876e9d87015412d4ec185fa0a3a75fc41707c138ce03c8e3300d910261d786310812125a75ec54110fb01ac43e4ebb85fa1c7a75cce870b593ade27d8e6c9d6b074c71d4eb3809a0172758c03f09d63abe751806c9d5b150442c4eab8e3a0f4a754c13d0e9d3a9e1e0813d00f93a960378ea38e3a0cea750c6bd00dd3a7e2a285430b593a76041810f0e853a6e0d481ad09f208ea74cc35503e2141c2bb4e97904e16b42a283a89d2b139c19d4e93865a0eb41d44e918b5e15da747c41907c13a361e087709d170dfc73f4765875a1d92733c3c11ccd3a2620c8e87811a0f82742c02903591d9627d8764907720ec11d40bd86aa1c3443740b7817a005405b4e838fae207c3e54e8180121bb273fc03303a6227443187ca9cdf0ebc27c84f31cdd39f631185ac9cef11c42d64e75875e155440ec6310c46209c40e85ac9ce301140d68029016939be41384950922188c37f4885821e2212736c54103d21562735c11d07d21d12192c0470649399e09e80789cc7012427d883e9cbf0d1c1a283a909e213dc1eb846d0b59395e1b88e4e9ca7189c2d64e518c561552727c4ef067539361f483389c97012427d834a9c7b0bfc302865a9c4f389c19d4e3989be14522cac3bd0b2938d61c6839b0ab138ae200834a9c4f139c2ac4d2b8a8a150c654c3f107fe16b2643c45f01f92ece21380d897531cac593c6c500d92c2e35d806c95ff) (q (ReplayFast.packedGroup 6 0x13c53850378b122f22538c03914e140d6317869c8a7335ec05b43bd8a720ef4382503385f216e2815c3f320553dbe1fe8f6ea06307c42ba4607882e16b2149c607052540be2178694a05b14441b5502b811a27a2814c6b50e462272813c417111d40963278608a04702ec810c0290361026604c869e8367192c0d940438086393a80fc1290211407601481a89edf08cc7b7501b86f60dc45525019811e042a80bc08b02523d3280ac469020d404e1b8837f16a93b5e2348ed69da7069c7694e85802a3a12808c1d9046206aa807c1df1a79403622f8117090d402e119812f20130c7416e500787220e8c2ad4f3987d23ce47264afd822a046c57e4e17876e0ed470b5005897e13145b94a3383d628ca38ec71d1c99400e2ef836a9d2f0ebc74b5001875e15541d1848e81ef0e3407b4fa1809e3e827ffc233104606ac06d81cb00c13ff61bf8b5e9d5307647544ffb88be11746914ff9890e122c1c3833707993fd610f821b0211218e1be8045035606c40e580291e9a02ec06d83e300c2218c7cf4ff189860f327dbc4db02ed3b8e0948ee29ebf022c0948045046602ea73bc4731ced3d3e1b68f969dcf39143f94ebf803200b40d44ea9845e06aa11cc5cf04713a8616b8e6b824a0a5272bc5970b42140a67dc5e101aa096a3d2c3af0c6a04cc3d24c4f8b8e140a512c33b0f471e8c7f2406380c628924a9c23303550b8e13382e28dbf010436f479383121e4a3dec1170f790a0614d8280853b254c14e4bb388c23aa2541c033189d021619580848423078c1084a7f80823dca4a6c1e31e9d24e64a68938906b078c41a4a7586f23a82536c0431cad29460298bb293ff0ca473546a1842a1a821e9c04107a512661df849893ef13647af49e988d63afa388c0471dcd103e0a4840e8d4f044c388426f859a09ba07bc39b0ab5018e01f832900ce085c10a806303ba01bc4f486bb009a1a7a031c0f71fe200fc0338a5109ce27fc353863513ee0e8c7fa80628d4f0ca40338217042a1a9a4ffc32900ce085c10a83af0d4f2abc4ff837b009a1a9a528cff114fe03dc519c6350aad27de07b88498c6a0ebc0f5855a80c700fc1948217042a1a7c67d8721021a018c19e483b875e3eda07ec83b035503de07e8ff9075e03dc5288a7500d611a47568a8b0b0a29da07ec0fd1ff11f763d1833a81fb29b407b803f0652019c10b821500a20efc3518cfb0d96043408d8079146604e43ee8a5081ef03dc08a8a6c81ef085c109855d0d7638bc3b380f701fa04e422d89f715063fc44248a7e93ef019c1948cfb009a01444fb4ff99fe229fa7fbc469024e12527fac04d13d13fc64f48ff114ed321e08b8c869fe703ac0594ff1877200fc1948067042e0854026869f19f61c8439c8f9f08fa3e02643c2170426321a67dc217042a00fc67d855c8dab1b542b94fa7808a3e9a755c03f1d563cca407c80f0d7d219e7a288670ab91d161948744858304ac3ee421184260844090861305813fbe1d983771f393b962318ee49fdb0524237812502091d5e3ab86c51e653fae27783711d5d1c7638e87f89fd30f141d44fe783e21dc27f2c3b5097e0f323fbc3310fed10ae215836487770cac22e83bb0e093f8e27383429c57011c7154d8188de36027f0c469024e21727efc45d09111cfe24283b51c8a1cfa725c3ad1c953ba61d58ee89fbb02740304fdb883a11427ecc3c100f13bee77d872a8af70f141e485128aeb15ec1cd85748207022c08147ff865e01543ff45018a060eb42804fd7883e12ca1a0c34109fe0ebc20547938b721e8417c82d88ad715ac2b883a88c2f17d430b42e58f261752073c0c104d2039c1724fd5852a0bec106426f84de35ee2e582389a6f34dc6bd8bbe8b67078469e42658b6609927dcc06b1f713f4e18185b89fa317c42ea4fcf8cf20c527e6c2fb0af11b8e371877c9e271e1432147bd88be3c4c3a480708f5f1ebc29987bc9f9718bc24a47f18026008c3f84ed58066013476a805e9f9309c42e781a304793f1e2738eae9f7b3ef407c4fc584ea08ea7e1c2750b8a08e274cc3bf1d313f061d3839503d2156a7dfc6590ae53ef61c380789f7718b42ad4fb985f60a327dbc6350ab53ed62e085ec9f671084288825a9eeb0f047ba4875878a21d27c7c41d1f1d3e363b881b5009a01e4019805d01820bbc7c64fb181b605da7d7c27d0e05205600888149d6b00dc75a4fad89be144a2cac04f06f2165471d4fab8d7a3cca7d4c08f028a04127d3c23303513e96097832105b93c4e08b80f89c8f391c038470f89f213cc2d646f387223c4a140c28103ca1bcc3874fa38a1e0da27d0c0390e761ce439e87230e5a1124538833a86a70efc1a94e9980a238c43968e9900f53e7e01c837d06713d1601f833886a71cb4718805106a601e42068f449cff0dfc0268e7e9f3b013c1aa4867821a219a7cdc3390eaa120a593c487164e1d5a7ccc09307c1191619783830c893e5e19786449f2b0c6c1064f0d8c5a155a2f4c4630bcb0ebc786424184c617a2074c0c50bc90386074824101c1099613285d29f2700cc7c44ec380a63b0a7c8c7670d753e3e23183c509613d9e1be804d07721aec35f8e31089201ec03c805f1ece030417781b51f1b09ac71b4f8b822a1d9a7c4c04d077203ce079805c819b03342274f878052005c05c4823808a208c0d8473f8e7e) (ReplayFast.packedGroup 6 0x114a21dc43b022a04846454a49807e1c8c8544a478b0a35ba501cf3f00dd28062c2858d1ae525862c68db892a7042c0828125051d2326296833a825b18d409648638b3a39ea41ac835051a0a8a41ac8c50212232438f82b111a91bc641a86f08f5304bc11982d487ef0fdc04680b48d4308cc35046fd875e1bf23b7cafd162e043c581471d8d921b2c391844910e20cea350c0451a1d026e0978635208d003e840809b001e1a94350876f007e01bc35f872506761c7408d803f00de1afc392833b0d4a14b476a8b388e3b01bc35f844909d22d0a350c0970d4a2ce46d08a8515124232340cd251d09026e00790ab0e3a079c352803f00de218c35f84490e4a0cec04d84e92141026e352876903ce00fc03786bf0e4a0cec2738ea907c60c7409989f709ae4104381809b0d42232446888d30d022dda04dc1330d4a079c431876f0ed200fc087809f103e026a3b7d0a3161d1c7635290ab03ce003c57b803f18d601bc3b486bf07c61124392833b09ce3ffc60b871d18e227dc2c68c7e8de325846bf400f8ede30e4840800f12a51a8601f806d1d5e1afc22484e9809a21c2007c1dd0d4a04340078b0f2142046c0878b4301372c845b086a51402280c62d84691f52349418e84d70b0a16345ba820d0f522dda007c09b001e427c08d8d78801f060c3528cab021a1a9401f80650236003c842832703cb16346c1400f86520cec19c84e9001d026e5b4831d052e04340c186a5007e0ca403283b9210a0cec19c84e9001e291c5248dc319b6421c23e8f791f261cf471b84491ea1003e026809b013e3d8475986b5001e06e40f286a10de1370e01f831d210a0ce41f189f70d4a16346744d4388c61c02692c1d903ae096a3d4c77f0c5e1ea262dc147050e405261cc76f0d4a350c01f8335182e2bdc61c8c5b03a6010c7458eaf0e521cac00486ef0d723f740c94d0f86760ce427383e320451dbe84090ab0ede2da63528da08edf077443180450d4a00fc4a9810d0ede2da408b81211a1e03c40458d81016a370c1f18f2f1fc92da63528da892a71a9401f8eaf00da1afc224852d1ea22ce23b7c1dd10c60114352803f01e20ff43b78f6d07fa04c407880b7208e172c26b83b9066a254c8328e7109fe42142d083270c71254e0e5895d0272082c0bb48638d4a0cd40978e550396218c4a98b611c0a3b5408b80f1202e34924a9c12f0d4a00fc83b872b0d72254c5b04863825e08cc18e86a5007e0ca47b7886316d203c480b80b71d8e2c82431d0851d2a218a7b7c0f11edd42ae8408d438d4a2ce43528e7f1a8542a619d84e70aad403e8078d789e4b0ecc79250a78c56136480050a5965a077c592509b841a092484d4fe79c623f9a7e3c3af0aae401c7e38494a147291c6698a492119428658789ff16d1427e3528caaa10b0134390872b0e4a38c435c873d2109427604f8338a137091c0fe4e3784d601343b88079036a38da84cc17504194016045812302112db68028b6709862db275cc029002e3e1c0b180ba88130ebc20484970c463ae276cc46302623b6284bc6110fe53f6e2688fda94e30ecc5385095875e3b5c16082fd14660a3c38f85450aa9424e0f58f0ca1230e8c24b508f876e31e2846c7d7007e3d9a71bc0c105de38da845c67913313f1e0868fc6a113022c09180b2a10f1b2471887230e720ce423e8f789d8f045c7634953807e254c0e58f50a10b3acc1dc8f7900f2036c25e904ca1070f047f3820ca1031a94623507f83e2072c106474d928e19bc496415182a21d32818c507206141ee17c85789ce30cec19c84e707c639c23bfc1f920f51d7610f875c825304a43bf507d852a0b5a83dc1fb04b541e66ae89ff192d41de19d833909ce0f8c83b456790de159c24c5077808a079c11981352045254e01f895304663e9c273802906763d3439580db0d723aca72ac0450466254c7d380290302395405d5075a0ea37cc1b98b64a0eb0dbc1be8b5aa0e7048408a8d209d53079c754507182921c02293c7c10a4d3b9e77386c0a0df0f04382506d86fe2d920d7c2ed035d41ae0f3820c8b9f173c13946a58d4a16242c38da4a0d311742415067984a043c60a504189ae4102832c1311ce1418e08d812119bd14e6078813107fa14e482350619e4215e257fcaff0931207e3eb881f1d65254e0f389529d4b139c752505d9c5e222a7d9c5db0bba1a6a352c5890d4a0dfc5994eb1878e1a7434c85eb0c9a3b0c1b38fb306d11a962c4905d09d600fc19d872b0d721c8471883270d4a077475884d3166600fc026805f039608340f8807b0782367a758cb3309d600fc19d872b0d721c84718804d00ba3ac402f80db021a072c0bb8f5b0419417e7618f96a0bb1624621500b83ce402a82dc5eb04b5416602287e0a0af39dc08550558e3e1dac34c5053849207f2828c1171da9413e0fd864d0ae93d6e09c81f11eb5413609c817690cf1af439188668dff0fec37f412d88d204b424a50178466405a825c10f00d9412626d8698a02b049c80a504789ae0ff424942c785ea0b1c38f426f81e2135c098849302ee09bc05b503d81e20ff481e504586e620aa3bbcd210eee380a04cc09900b9314e1998181005d1d7610c80b88bab133c62944c78baa1d7426350438e5a3fba820c13309251b7e22f86dea07f08c405b503d826202d281dc0f1207304bc11980b694e3)))) (q (q (ReplayFast.packedGroup 6 0x24de3ef852d1119207e019881e926b24dc49a85230a6a270249ac937126a14844a449378a3614b42958936a08f156c27f50359da608e2814c03907823b544ff806d1f1b1afc22486bb1c623e32811c11d1505407e28083448fe7183c3f95013806e074c7165001827a1d227ffc62b1b053fe62918e3a9d4700e475187d6817b01441df80bc9fd30ee439087251c621cb439e8f919dea3dec24f83cc8cab38c42248e370f9518660ce86188c03180432a45e9875e118c31585e9092a0f8c086874494470f1432283831446015472a88749db30a243044e9d8b1235fa0cac00f075e219a0c7c03700b500160ca8005031d396e2cb8e5a9c5b04f44ae4d7b9dea1b3c792497987fa3b6244cc033113212624b3c54107923a4a4adc2ed08b1255674e8e2d1ee923be237870091c704743cb48db89a211bc83840f3809e03ca30dc35307f70e8c74c42bd972201b215cc3fb1dc90ade37081171f210ace8148f50855f0abc15982bf057225f2159c2af12ce0af44aa42af85660adc157895a8c3309c46bd43158c32163c30d43118d0a062211fc315047e0c42153c2a705420aec15c88ee854f0a9c46d82bf12f10a9e15482a711c525d615d82a912e93f6614d82b5055a25e24f9c3ab13e5202e1d7880a9e5f01247974617854a185a581c32d160509be1fe826e9f970dec809408588ba0212543c4f3150d3bbe0458eee845b16ec1164ab58262411a3e6c043156915f61e4857c80d301a43e64f07875a3c1a7d0d08b13793dde1bf89fe9d4f020c0898ea69ee30e047f24f6d870603c42008fda95070ddc541415d88d2011c20382c10ffa05743f04f41808e03c477cc4010fc13b9e09c81048e830ee402687411f0139ee028864b079202f62bc857303e2141c05e4e5f86da0d9a1dec32b077939263298317060d30366c08d0897530c9c8244b9f83ba3cfa5c8c6bb0d7e1cb439284990a360cea562c37b1af11d5619d8755090d2a362918fee950f0604272c50f09c92a06315900710151aa6177826b036a03743544a7387061d92079c3b306ee03ca245c3e9091529be2b986d5103129761b98e9894a70ecc4e5c3731f41267e529899f0cf2272a529c6630cde26723fcc11d1c921fe2526c70d1ef528d608e87f90c1e3b9a4ebc67f13ad26a6334866f0cc626a24ebc67913ad0cf601f8ba9067928a6026888580be38dc759412b88d204ac2484749807622143a4904a901718ac4054099806a0262513c3f91a7213dc27888270bc9288e19680110036397a50fc46f00d60cbc7f44a098d921cbc2b349f3880e3b624f7c64500223ba24f3c46b08da0e8c1e4864b1e4615642b986271df123963168f2291bb045c3be44e38386138c28b422d84c6028411642a3822a046c606429d85460a7447288db05362372472c2ad054223922a1c54311c1274e4f389ef134619bc4e949ef8cda1a0c4d549e78cfe19f433489a693c3011411981b091d72f4c5c88113173d150e15082b911d513962a184e493b711047a049d9875e18ac79146e1822e01b2068c3dd01a202522d4c4d51f95094e0268fd8841f162402141db826203c410740f98dc203e2021c04303b629ca10ec1d31ea1086e1dc8770841f0ff405b4043950e083c129803f0b52086c1bd89ef13fe27cc03786bf0e4a010c10e8a2313b642344f3421d841e087410c81e9036201144f089d91ece287a4f9c21d0432077453781b1008a28d24f7ca870b52086c12989ef1412297454083af1cda161454649ef95020dec12983af007e01bc35f87250086161452e8e6d1519086e129837b1ee2043409781eb0436086418e82d70c1639ec7b689ef0b1a2b124f7c03f00da1afc392833b0d7a1cec3608e4513fe3fe42628a4c8b53076c12984e70b5204344f98eae8b53076c54385a90b3627bc0f4850293df2a1c7b881db13de0c9c273825313e63abc0f281150242294c5138a8093df2a1c7b884e703b6094c01f821b043227cc19d8eaf053a27bc8428a289ee3086c10c831d03d60b5273dc1eb1ee11f763ee8f80944f049c73d49eb8a820ebc78f41db950e3ddc5138fff030627ac02683b907023f740e986b31c6201ec0f882531d06076c5044fff94ba3cbe0f48f2e9edb086c10c81eb1ed93dde5138f77150e01247ff81f103b7094412281db03d60c741064fff877201244f58a5d009a01ec36584491fb93dde129804914ba27ac0238031141201bc36186bf0dde11247ff8a1f145208940e98f771fb93ffe0188a0900de1afc22489eb1feb01347eec3811c853dc610d82190c6a04cc16d4f3f807e3abc037810d1e7d3dbe1b7800e9edb18b416b4f019e021aea797c21d043213ec0d84f0580de1afc392837b00853b1e1d78eac94df2974504c1df14dd094e128824f048a094c5044e958c96133c34c47898f121d2c209479780761e5a30bc5b70c2d39ee2348ff48a9b139c2a6848e9ce3024c3e14e5589c214526e1c36d1d9535d627d83ad1c5520ae0198233008a013c415805d0396036c3b0c7611f4d20fe024883e9a73135431583af20023c142aa4d0f863e40d2096c3af025931fe273900098d7022c80f4c4f806e313a62dc03703a61652627c1e1187301bc35f84491d692da608a8b43807a3dc258bcd7503be34e2504ca09140e096a581c333071e0e842ad8c4f0ab12bf62c68c0a9513043c6864a858bc2) (q (ReplayFast.packedGroup 6 0x123437f886d1442065412c88c113ca013403c813912a6162c51b49e593e2046c4f241958d9206545508583153d28865108b8f14552efe248816308a501fe6028b8d00fe04f47888bae971f046c460486d9422161450d48199cba0a722cfc62309e6171c2ed84410e1e209c21b83e08adb135c4e9431194f20c441b685f90bba069c02281a50032004c27984fb0a9e15442a985c709ce1c3c2b6859f0cb611c443688190ce20c0c0d28553041921b6316862b0d1204dc148829d1afa1a8c6588d09179e2cfc4aa8c4c8d4710ec7578bbe8cb721641c2459f8bf2177402280150b3e062478b865b1c7a18b431590570d4604dc21d88c08adb17743018b8f07510c4627d854b10da15442b685f90bba0694279854f0b8e0c44387456d8bf213cc27d854f0aa2171c2a5856d0ca6192c78e886d8086281c54d456d8a9e15440d284f30b8e15b449c859f8d0a1c0c123886c8adb177400c80130b3e15ec30183a8862317e42b683110312196c35189388adb011400c8013208242c4316862b0d0a24e42b683a908e204dc859c43b118542c62fc8f1d04aa091c28b8703127141060098011078e0d9c1ed8eac9e3b3c8400c80130bba195c3018f1c8bd317842fe85e88f0b42b41d683468a3341ac3c2863c89c3145c28c84e10ca60f242bc49b7936e16bc4dc46a384aa193428a41bd83f61d6a0dcc1bd03721a8a246c48d1125185e33b86169fab17fc31e4c8b8b8213fa5d3c2cb02b51e0e34982768c2f11ec18a426584ca185a30cc0c304590b4616886188e6b0fe424945f59d860daa20ac5c304ed090e2ec82430e6a10522cbcc8b021e2e9a216c5f50b2e09da132c783085a09927d2c573038a15e27b5c3ad09f615624dcc9330a4626e2730c03d03be01ba1a2c3ad068934e62718517066600ba2f2c25b1a4a39840e181a887df18ac1d781e91a72156c80384f91d3e0fbc2f24d33854a2312355c70f011a1aaa697c62d046607b47d24d118ef61ff43e7876c88cf119c79484969a0b119c24b478987f24102087c58b021e025c3b78a03021a341431a8b1d20820fe43c48b189a0b2c742c48b209a070c8474a478986f61e222c5c58b021e340267ec1e91c6933e61b9800e86cb17842ef836494b70474087858b1a41280e08e810f1a05162e087858b023a340a2c5c10f0076046c086858b14b634241be86a51afe16345018d83076a132c6be4a038b1216142c68d7f1a22360c4ec862b03ba280a52dc4d707f2124c2c4858d1ffe35fa2c5c10f0076043467e838110ba0fe4231846508ce27dc820820f0c6a0fe42c585891a5e34cc1da84c30f35162e1d58d050b16078452d8f5719f1341631a8d048f1318d41d784d7092a0e8c3c44cfd821e025c0868f6b0702003c67e4f6b863a07ac31a90091ed607ac4248a330a8a3f247ea50af8a9e15441d44e7d8eba209c1d783f71cfa125a856cef712cd42ae238870ea15307b44f04ea58c3a189c3fb419180720642732c5cb04751d562ad85590c16139c3aa4789807e18d441d855503ba3a923c2c1e90419190e4b58981055a26622c8c7850eea174c2c785910f12190a3c2c7851cca190c209c59308253a265438e890b593c563a9838b1e2a121a546c039009e2a3402f473f897e117439f43fb87921c841fd90a09fc70f8c7f144a7894e07c431f8578a14f11a40458ebaa147360c848c62b1f8e07743b490911e7d29c61be872d14e117d6346865681eb17d407a44618e863dd207ccf75027a118404180f90d9142861b787210e4a0d4c39e84bd1e4939563ff8e54a13f0df475745e987b61c3a265c4cb0bd121ce01c88731ea141be02a851106d13f462a08848987300f461c4fc583c21f5a7aeca8d20891a0604786808f23019c83742eb88f61994175478d8d0a3c8213bc2770d6119c617c8818848308f40228fc281a70c04069422d845a1e4412044a388da12c2074c4a305e603a47e887350f1908f62e28fc481cb171413a823c81af035c7ae40a181860f3c05084130ce20392300c6010312156a1dbc3b9076e2e2a838c3271d29281e5039070a1230f8c27390a6940f1a94503508d88ba12fc59347eb8c161faa3e2c4cf0f89422e28f884ca10f047476a50819352275c4d6475f8ebe1f5a83bc54b20e129e61078a78a0e3010c53c506583e23d8a3cac2ef01821e527c6c04d077201bc7c68e8291874194461853511fd419629985311179412e198832d071e1254205468fa0961a3c484504b8cfa19dc489501fa03e140a824c2f90cb1180e3018e40a05b2e845ec811317253f2e6ed8cbf023a2f6a7acc2ed12952e5e7e58f58971f0f141c245f1874a0e7c017409581a202541ec844e898f131c08b81131739131e5ff810f19bd0bae2f884a105e6131a07ac2eb01e91ee63dc87bb005d22fe45f852911852706296890e929327044a44b1f963e2b7408a8b4095130e341c884b69037206c6be49c59b0635f42618d7891d701541e3902c8d1f19cc4e2443b8d1e23ac21d811d151123ae34788ea92070e4c84848e9919a23a4154890281d3128c07449d5938a19dc331890c938b244c33e890a93870cb427f49118a4624ca460c9110a66147c46049119186148c48849c18a3614ac29489c4926f139c29489368d1f27043478b8f02322e5a347c1110d1d270608d843a92932524290853113a925264e1851f1381) (ReplayFast.packedGroup 6 0x15ca241c5170146160c2414517834a0d6c04e8045002a32dc2de8c8e8907011466b40a3813a011401884fb0c16139c28b80a30906163c2908eab0b0a16ac2c68cea8b1f136c04e45218b1a122e6f285211985120e25e860b0b1e0dec19d87270e4a391439e8fe5161a047424540a38a2e027425e8045006213ec30580a315be2b3c56b845d07d20dec7cd40a38a2e027425e81a7008a13ec30583810bc62f6c5c9845d1fca1cec3a98483090e028c04f81711151178e1c085170062139c19d87250e7a16147b885ab1805145e04e84bd00fe00c427d84e70a2e2fe45ec8add076a0dec3ee4517813a12f403f803109f6139c28b8b6716960ed41bd8f688a2f152c02181a506b6027425e807f008a005427d83810a2e32f46ed83b50f2e043452d811b1b7a16f6312870f08e2058408245178702152c021809d097a01fc01884e706761c8439587250e5a1ae439e8a8d1f020ed470b85191be90d6622e811d164d098608e83e908ba0f4a0cac3e908ba12fc7cd409d832a13ec2a580430a2e14647a4822304c20114018860b09ce02742c7833b0e4a1cf47f28b0d1d562b7a04ec54b032a010c28b85190446098403f81a7008a069401884fb0aa2154c1c085ab06b22f6c5c98bd508ba12fc1da8fe5065603cc42189810e76027478a435987020d6425f83b51fca26e447187390a0e410c65c43599f960d621adc5df06b51466009854f0aa221647aa85188b570e042a580430446011401884e706761c8439587250e5a1ae439e8fe50b3e16ac7558cc7148a14622d5c223142614645f3459f87022a32111c3110a9e24941114517832a09840228031002213ec30584e70a2e0e042c2859f06761c8439587250e5a1ae439e8fe50b56300c7cb8a8d17d516ae1c08fe51d563d746718f971995167e5ef8cc1204604746e6908d1f2e378a2c7cad7160a2d34290c11d2119145e0ca8261008a13ec273858515c62d447558b1084c3065403f804509f6139c1308517070216342c28cdd1bba2ff470e8eaf0c5a046c6e045178b0a2daa130c54b032a010c03f8311034e01140d28031002a13cc27d81830a9e154c2e384e704c2141c2ef89250a323d2428b8fa50732362419d87210e5638c439686c50b1e3fbc5f28cc51bea317c3be8253021a3b9c52d42618c1624e42b985750bc61e0c1d883c9078e07c47a489b904c214845ec8b4b197a372462b8f6115061dc404e809f0b7a1b22290c33b0e421cac718872d0d7214842c7caf316ae3fa45b34521951a1dc462f45198026153c2a8904110b217f43874195832a113e03f8d9c832b06541e5c045194d0b9651e8a3b076228a460a4223879215ca0cac07f0622011400c8013002213ec2a785510b8e065420583d707aa0ea411182e50796374c5eb8b49078a0f2408e8dc718aa375c28588988797139c1e583c9089d0f2e27383cb1f2e113e7558bf08797139c1e584b502721b7c4ff814917490b96111854f0aa2171c27d81950622069c0d280310aa6139c22e83e30c160b94260844f0c5a35e408f83d317ae1d5c24443d39e760f4a227cdd917ee0f4c08e8f3a85cb24cc4c089bf0a6626ec2228783115e2664321809d0cde35e43aa862d1bb1088e2a880450b8e13ec03f8195081616ac2d183d50622069c0d284f30306154c1118925172e4104796825f089e14d429882e51285113e29a8531089e0b944a8444f893a24fc172c7830a31097e7fe8dd2844724e42cf844f0f06097c2c785350a4217a4494892f129e24f4111868305ce1274172830c889f14d4290894084bf14d429085e9125224bc4a7825f0d06113a130c78f0a4625b44c189c713360984349478f9246249c495893b04be1a4e34182ad089f0b9c3c78228832b0c440d381a5002213ec2a9860b09ce113c1f483d30e4e391440c9077126226bc4da81950a4619b44d889b7095a18b434989691af126de2ed84e713ca1c3c30e8eab17ed20661f48b9706fe3e5c56d8b5f023a3f7a227c1a50062004427d85c715362a745eb811d1032113c5cb8f971ba62794387861d136d2796008801508320f841cc8366936f11745eb860b1bb226ce2608b2690331e0c22c81651185113e27d8b4917ae2a7454d80190026153c2a888191af218b4312870f136611447d7844e903313ec5a48a9d153601fc0d380450032004c00a84f30a9e15442a985c7052e190c40c870f0c3a17fc6ec829d098204dc6e9814920ad206614b8bd713660f842388137103126ce20683db08320ea46e383b11e623eac397496992d225fc1568994924b177c00c801309e6153c2a8857b07523ca4235870e832b24c429989b280ff065426b81a500fe24e42ef862309e641dc37f87c91cdd21b6387865b8dfe27a203fc4d7032a188c3158311034a00640188013002a13cc27d854f0aa2171c27385db0e060914124827d1cde209c38786ff08a20ea44f484190a2e18ac381824900fd17a6290892f055a24a22cfc5350a42249203fc10d172e0f2c4db857503e201fc6c38eaf178501fe03f859f09860d645ed459f97c22d4c5418dce80ff0cec3908e311d5e163403f8bec8b17176c227435b8bb624e21accdd3169a2a0c6e54195802a171c2a8854f09f6004c00c804514f2167c0d2801109e606541cc85e9104e177c1b58384832b135c1b686230c5618d41d4865b07620e141ad8359177e))) (q (ReplayFast.packedGroup 6 0x5ce05083a1071e0e5c197817303fe15dc256855501420cbc1d0839702e607fc2bb84ad005a082418e8019035e07ba0b9c26302e50afe33b888684c70284176858e82e70e841c7855b063a028402c839f00563f0c15f876b02e605940ab810b082a0e7c1c7801900560cda0b9c31d00b20e841c7855b01423f0c15f876b073e12540b98262866f02e42478136857f1fb440682bb1a6d098e1cf802b0212098c69b843b0f61098e13187b105561f9a131c2bf05521eca050c5430b7a12aa02cc525095618fc02c85e9014219840ba8832814312ac02c863f0bd214940ba883680b318fc25586930d4610fc36f834f014220242b3832f086a111c225887710ae1eb419b826311223ed425687e300b2225a1a7c43f04321712050c6630955016602c834f01411b7e33188688d47198c33688828b8b176c1d0839f003200ac22585c50fee1824162816d016a08f2349c5250956198c41b45258a4a1a4c19786a31f6a12b43f18523112d1a8e349856709562244351844710ae0cdc21f88688d8f0cb41978b968d5f1b9c37d45258a4a12aa122c5bf048a16aa351c6790d06220a2a1c5430955163e01680190b1e06c2349c6790955153e19989c282e712ac00c802b016602ec0b984450a9d19d617b907a8cd70304116466589ae190a269c93709a5190e051902c8bd317a432188870cc2220a321c66b0cea22822f4c89b113e199443f45e3912a14a444444eb89d622522dec1750a9d16ae2ee85f90fed1696196832f070916562e085028b1f3ed40d44245848a166c358457b8a661f522b3c4ab0b1a0cb46c3454f8a9e21fc33988828a9f19dc33e889a8a87149441b86731065149633f867911351486718872d0acd147601986c68a33147c29187de89d714cc3ed44d38fb214cc44644ab8a3212ac1c7832f17ee41d45728b8d09a600e419d84e7007213ac2c282b31812302c7368bbc8a330cbc6cd851d065a0cbc62584ab20ea0e14007803f07420e5c2c285210a322de474c87211191146653a81dd0a322c0a290c32d065e312c2559075070a0e8419983970faa14bc102884f0aee146c4398b788a3b0cb41978c4b095641d41c2800f007e0e841cb8df316ca39fc6b181e90a323d442ca86b314ba385228cc03f005a00640e58ebf035a0bb427388530676149457f44ff9daa226428e8eae831b002c0c642bd86de00fc15e44d3865e2fb41cf83971fd2428460244ab865a363a254c3531615122e2e384fe8567074c1bf82b289072e945ca811317dd113e08d8b42889b0eac1fc8f82886f01ac2348ec6862304940a48f2a85cb0654760425f808a08cc0f6812f0ec1088e07883fd026239f210fc6511dfd065610f80930e1d02760a2901880ff065426d8195064e0b9404e84fb09ce154c03f836d04be120c0ca861d0c5a0c440d38045002a1a6c7d98441086e1c3c1f08223087604dc72e844d053a1a8a226cbd717b62f645e784bf0a86234212fc44f04be065430e862d013a01fc18881a7008a00c400a84fb0aa60c9c53c84db1f661a6c3878441089a10dc1f08223014604dc72e806d02ee0a7435d813919624174684444f84be02741b689ff09ce02741b68eaf00fe281c12f81950c5a011400a810d024210ec51c82231d75097e0ca861d0c5a02741b6807f008a005427d84e7089e290c5208cbd0e1e097c757444f80fe13ec6c4809d06da139c757807f140e065430e862d008a005408d8a9504be1c3a1acc45d09823e6a0cac07f008a00c427d860b05ca06541ac8dd91bbe122c5f0435985ca13ec03f80450062182c2c68dd317ae37442608358844717f4855419585ca02741b6807f008a00c43058223032a16345f88bef172a117426083e91f3509861da8ff0832b30145fb8b9d032a2ffa111c09d06da139c018807f06761cac36287211c620b942a984fb070a01140d2854f0aa2088c22784a904c23aba254cf3308e3335c2608cd0889f0db419d87250e7a113c755858d1fca3392227c72b0d8a0db41e58a7f16da163439586c50efa04346c1831d210a31d21e5ccdf09863362172c4fb013a41dc1c28011078a1074492836a844702741b684e720ee011475782e5023a329c04e836d09ce00c419d87250e7a01142c2858d1fca32b41118ce485cb02741b684e71d5e00c403f833b0e4a1cf43908e310aa613ec83b8385008a06942a7855104c216141e6858d076a38741118e1884c3333c5ae811b021e35e450f831d1c06420c63442518b1a2f82051ca030d5e32f204ec1a50032004c00884f30a9e154404e80a309a6098412282510e0624e42bd85af075212a41b3426184c218940d2809d01460d6c00a870f124a24e421f89e884c30694022807f013a028c269835b0032004c00a84f309f615442e3863b0b4a3ca42ff8925078a12ac82b8b97087604dc47e85231179028e04e84db0145097e086843b08e23aea051c3cb05ca028c04e84bd00fe011401884fb0c16139c12f844f06b20dfc1308b5c889f2b6c1bf8bd685cb028c04e84bd00fe00c427d860b05ca113c5eb8bef17e20fa422e8f9a8907281c505444f808a2e521e5c0a307950b96051809d097a01fc022803109f6182c17283599ba232ec1ac8dd285cb0b94051844e85cb139c757811702423aac018833b0e561ae43908e31021a153c50380a306220114241851916120b9428bcfa50b5e) (q (ReplayFast.packedGroup 6 0x6485744678032119a067c019019d034e00c80d281af006406b40c78032031a286c019206913ae00c8ebc89a700644f544ad80323b4a255c0191d2d128600c856a893b0064794448b80323c7a243c01910f911fe00c8e28875300641d4402f803200ba23dc635088b0ecc22281dd0ed21e7c79f83e3097a31fa222ca490e763c9425e8fc6885f024438743a18e5e1c8c20a439f8de63aea1cbce99098a1ce4792438f8e86399a199c7670e710cc62a08262865f04f40b940fb8d9a03ea196c45d097e121a04cc64b05cd017e01b873b0e721cf4391844906760ce402f818501310c861bb833b10e61c840e582e71d3215c4824820c862b127c798430f806e0aca186c62f0e690bc639c873d0e5a11247fc8fee85d312fc47142e7809e38c43968f6320623fba170c7210e561cb435c859e85a3192c28b429f88fa0ce214dc4631e110a4626a909084f7328c7f24271824220ba136d0a903823e9a133c61d1ca5099622c823908ad06060d681ab030217442d64217842a085c34f41c1838216ba11fc13d0782045c71942398b9a205a109c0191de227ac3d0420f84e2068c11c41c38032070c0e3802e833f24e4435894a8317252c2d7893881eb00ec0878072813f0dd4016c5230931009e05d8443016500662d28018804317842c540198d8e00642b3802709b60082013c18b0032159c016819f1d4a16ac04f80268043211c016819f03161fdc010883d0032159c1cf838f065a215c768847b047d009e013884a805b00642b385e701e9009e28d82d0804300642b386c70042179c2e688530a52212a010c6c7004210fc07a4021841e1b1c0c587f700320cb4423802709d6216c109802d1ba612742508020805b0064016856684271b1c107818b0fee009c00c85671d4a211c10984bf04ca00b6016842f01eb214c29980f484cb006419682458b123782013c6c7108e083c0c587f7042600641968027048a099425f85851bc5099610786c703161fdc1968331042611d4205884710ae11fc3dd80b10032159c0b48123025e208434c82910a4a35e2122c0190ace00b4324902e842700642b384db00320cb4109823f9ba2006419680270b0a3772109c6c7108e08fc00c85670cbe0ccc198832f07fa187c42b8027048a111421785130f3a2104016884f0bb2030c132885b0d1a39a4410881304d2084c170829f061e1c6c28686e884cb0064196849d0aca378a122c6c710ae0e7c82580190ace197c199833110a61a7434a8ba71cd21fec1328812847f083c00c832d065e2a5c3fb8dc7004e16146e640278032159c3238026841f0cb40cf832f00322a644fa83771539067e00c83a1065a0e5c2ef85dd1ea6213c42d8565153d062e00c832d041e2a6a0b9c4bf1af503561d98f250e160d5204fc333065a122a02cd079176d00662d28018805b0e7c1cb86490961006636380188057149c0c540218f8e03544204019848a211c02c88210d0612ac00c86990d3616fc42d82e71f660ccc1988a071d4a1efc2d685ef0bfe204c010884b047e09ec14d40218b7e153a00cc059048a211c410868309563ecc1d0838f066600b400c8331004200ac13688570d3a281c04f854b0aaa067c2e087d51cd216b413388130bde0a7c18687190e62185430b83150b6e20f423a847f0ff605cc05887b8813f0164122884710421a0c255826d0d3a0ccc1968c8b1096027c14dc52d0fa9027e04f851b109d09b6503805910420914423868309561a1425685aa81eb166c3ea405980b2091442382070416281c3f787d5036a0b1c40982e901ea216c33685690bee0bc43c581f681eb1a242d584ab0b7e19f4429405990ae016414d868d10a616c432f832102de1e7413687750db20e7c0168019004200ac0af81690f8e1ee408280f50522204a190c8570642016214dc29b09a61f52168c595109d0a6e42b8059048a1a5404f819f0af6213a13dc29905361fec16887e8848b091413d88530b370ccc197851f0a5e213a13dc24504f6166c42b86910e05166e122809f109e182c0cf857b8a36212a122c7d50af6214c122885700b21a2c269c5950a46213a122c57b10a61a44255824510b619bc1e78820895b0ccc197859b0b8e12b426945a98bb62a1211fcd79047e35fc38b85811e2513ae2e485aa89a70ccc19884eb09a6177c2ca85c71cf11656199832f004e144a2c7c03f1db914663968f9c89d714642754027874200640138021072e00ac1978fa51a7215ca256c52f0959150e2ed85dd0d2d12b62f1851b0a3e223206ac331065e0354214426d84da174a0cfc3a1071e0ccc19684ad0b82067c823452585620a7c3fa430d85c20a7c18644ad86660cb42ca41ef9e5e07ba24bc1330b5112060f58fba889717743014447856a25d2216c66f13ad105601f833a81eb0aac07a43ed8992350a1e7c5bf0f050dce1e3906e80b3182c02c434f852e20d21a0c3810e390cde7d98eb0857f00e47b34263877e39ea104c371172107fe1c889e683df012478340e1875e2a02050c5cd0681027e199832f0a5d016629280590956027c33b882c813f05ac02c8525014210fc41285b5086a20a42b3839f071e1edc24b848102e21edc41283cf003200ac1978799016a027c66283ed0e8e111c36e882106e6038202cc17500b105ce19683310b86102a02cc4ab00b20afc18b80a102e610b20d7c14b1fad) (ReplayFast.packedGroup 6 0x13740a18bc884c71344131414387a202641d98eb70a8207a45ec814317b60bc41e484c51d323cda0a1ca0d0a820144033809907660cac0a184bf08ba3f9439c8e3105ce3a6477a8e67071a0e6407b8e3502722e8478a85f9032a043408244dd87a20264243cae11d6e2b5a0dec3d101322f240f481bd13b216345c641bd81320f445e4848703d22814566836f0a8229e45c28a531fca3c945c384bd098a0f245c683270eb6192c0ff81bd03f212dc258869b0bd633ea243ceb716fd11e61d78568887312fc834440d880240e21e8c58517950dd62688f3c866304941448106861b00547be41c3838634e204cc30d01322ec2186c099061a0f441ba83311d6a1acc224873d07660f3425e840d0bee2f1a206c099061a316c5e543d1861a3ad4359833107660dd4224873d062a0f32198c09916f50c3604c8ad285e32f6c1988be085371c5414d8139081a293477a414387661b24397873b1f2104ae6be8c111b02307a072c1f70d5e050a062c1dd03be0f4204cc3750b0a0264062803314ea2a0c0ee810d14f203940959023022e0c3423c854b075a15047918e3f0b8e13c41788fe5090e100402380f108721f842b28cf2890f17346414479818a04ac5418117204600cc04c83750b120bc42f7858a8813100402387e0861b327c7a08cf6825703940628a8314f2043453a81dd0132161418683ad08123c8c71f812b14ca11e464c858d1ad21874775808d064911e604c80c501ca0c342c28409025615041d68a830236351c240858d1ad104ae53a81dd075a2a0c1a684dd071604ac08a8fe10a72320a204c3ad150629e40868a691ace0fe41c58c9f0ec61dec27b84f1104e1244219840887171764541430d81ca0314541810d14ea02642c4858d1aca35c426a830d0de104ae1d588610ec6324a072c0c5150600cc04c837507660394811811705e20f347f2847d025606fe2db8f44825732546778d811a9d03960628a7503ba00cc04c858506ea0ecc0df858d05e20f3425e838b0a8203944248d4d1ad23c3427385b70829039607283b306ea02640df858d018a00cc17883cd097a2a0c086804f01e204ac6a68d69186a0d04193904d1de904ae1d783fd025614e2072c3b306ea161404c81bf0b1a031401982f1079a12f41c58a83021a29d40ee848702360f4423c831d1ad218b416e80e50d39121e64a8c992122328223cc3d11a8d0e2e6a98d67212235ca0dfc0990b123dbc6a840c5964a02662c283750766031453a8a831d6a07740ef86b50d66112435e873d0b1a0f342e081bf01320eb42a083d1071612046d688dd1fca341c2438db2871715041d6837507660d344308ecb0876121c6be84bf062a314204cc585018a17040df83750b120ecc53a81df1506043475a84490e7a16341e684bd0d6635fc1c58da91fca36bc62380991b6d0e2e1868db6837f0dd42c483b314ea077c541810d1d6a112439e83cd097a36d40df8615075a0dd41d98eb508921cf41e6858d0d6a1af45418065065636ac46e90231fca11e41c58537090233ac7118d811a6918561d6834d1b8221848118ecb196d06fe39a8635037d17061ba83b3018a3ad4224873d079a1acc2c68a7503be013c74585890b0a36346c58c3f0a8212f474c83150bee0e342f38de487a315044ec88491b05031657580c5007a0dd43038b3507a2150430a858d0b8118560288375076612fc7f2823f0f361cec39c8b15214a1af47188e991e663bd41cc8ee31601181e2c28b3a8bcf12046be45479ede2d3a062c589018a151c59c45938c6a1e222a3c589008616344f68a27167910464ef8a2715f50f462c48b38837f16347ff40c5818a077c0ee83750b1216141d983d114da1c9439e858d079a12f40df8f6e87a32d3c1d78b3f09ba2d420dfc47b2145031601e83750b12161403283b3065601bc3cd86bb0d7e38c4396872514da2bbc4378ef51ef612640df849f05de031428481f70dee1bd43a584110b260f4429f870484c70c9c32582630d360e8c2a485470bce181c44746039dd638aa2fbc3c90c3514861bb85210d650c56718872d062a3bd2088c08302210e5e19883c9072e2b922f7ccf51b0232722f4c1cb1c623c3c106456186ee01941d9832b14121af403684790716158c2b0886f0e1a3e722f1c1df187911ee1b7847a87f70dbc7f483fb1801177e6bf89f7181117667f0810e86af0f240288e310e5a01ec77a81f1027215dc1ab88388baf04e443245d38242425a2e8c5410eb5144e0288e310e5a01ec2898ef489bb18d4791417d89ba05f22e6cc9f193a13ac64d45c599b633a47f2840f19c10e3e2c28c18822304441c745c38df21c1a2e0cb3706622cf2199c3331fc916f62a083fb1c4d16de390872b0e5a1ae4546438f80a20e3a2d8c327063a360a29cc97904de092c29c45ab8e4239322d2cfdd1acd166e2c48d8a8b2b1acc438458b9fca35aa2bed03f1df90b461e482d08ae30f242b841298bba022c82b876b1cd23d7c1eb81288af70c1477f457188da15241d4456b8396205220fc41f0efd15a62a08e5081e70dbc19a84d507663c94079873b0e72036c391872d1f3e3cc41f1840d070a114215cc6310571159e13183a3111e159c3ac43518bae17641a84567881a04e4798870d1de915961e4849d0a9f0f247a98e410751149e1bd8e4e8a4b07ac3128f228a2704e40f8857c8033))))) (q (q (q (ReplayFast.packedGroup 6 0xd40f48b951c9a0fa40da811f0e4e0f2407b8e4517e2182c7ef43a1992e0c3c584435983d6150401a8bd7172a01041f481b5071a0f2407b848117e2182c1ac8bf6872f3ad4599438b806a31547f58c3286ef00d4621426d89c609b21b8c82b0d721cac350436f86e227fa178c0351b390b862fc86870c750a6e035808b005d09163438f20836b3a642d540e180d63bb41d440d5806a2f0a04fc0391df60cea04cc2550b5e1b52027cbf31e1a2fda01ac589048a026404f8043006a0af46ba8da8806b027c170829b006a03841bb83b301aa013c0da83cd097a1df408680990f9e010c02483f907161f947bf8a4b0ed90b861228da90537027c04c8e63013e02640708035009e1f5c0ee8f6b0a82392c02182451a56161456140d58086027c04c829b01aa0af609880f100920eac20383f70fe2135c2d4884508ce3d5a06ac2e101aa0a6e178809f006a0dbc15e82e107560a6c08d810f1afe11a424b838f8b0a1634712436f848a027c04c8e630643161463942f181c2027c01a80991d6e32ac541810f1fc20b866388245806a03840198377013e02641d9824505c2013c1e881b51e661b8409083cd1fca1584262858905e235d470f8d811a610bc66738cb719d613ec84942e18b120b8401a829b023a09141c742bd8b0a339a122c58901c200d404f809907a204841228eb70579091601a80e106ee0ecc122804f036a0f3426280330dc23ccc23a809f01323adc2e28c8c848b0914170c035013e02646ba829b02420af60df8d7e85370f44070424581c200d423a809f01323adc19083d081c3181c2c480e0837f03c420640e18132027c75b8b3881ab027c6ba80988147045c58a409f8b120354051804f013e362a027c035009e0ddc1d98f02813f027c01a80a30efa1f5c08681dd01c203542c68d8e836b00d4019804f06ee01941d9832b0e721cf4718872d042e11244378ef506a21f2c02e81b501820bbc13586eb0b0a3b1206ac0a3037e00d47b780a306ee00d4391841509ce1af47b281dd009e027c1d786f310ce12f428d80d4837f1ad4397859e81472cbc01a8f6f006a028c15e810d06de027c23d8445075e18ac2c281bf168a046c08a8b11214e2c520dfc03506de02640f4803f1cda16f4273858d05362dca051c0a3006a1a9459c40a3813e0dbc01a84450c56163457d409f872e0fec0518d8906ee00d41d9809f208a21cc359851b0a31027e01a809f0a5a0e82051c3fb06ee0e5c01a8099037e0f4408682e10146079c12282f1105614842c48de6848b026417081e7014600d41cb83fb07a204340df837707660bc441586b308921cf41e68fe5097a17dc12242f1806a0fec1e8811d037e3292170c035072e0fec1e8811d024206fc1bb83b300a20b845498a91097e3f947c987390caa1cf2051c03507f60f4408b810d037e128c051858505e1028e01a839707f60f440df80a3013207a408e810d06ee0ecc20f8739079a3f9425e84c5197e159c66143fb966a0e5c1fd8b2e883f1cb424c85071c623bd409c886f03e2150474c8575073238d407b85dd0bf2065408243fb806a0dbc15e812113fe2c041fd8b2c872f0e5c6c48035083e0e5c04c83d10242045c08e8c4d184211f4609441f965e0e5e622841f037f121c01a839706de06fa20fc41f006a04841b789ff15ce0fec576441f806a1a9453c8547006a019419583b30aba1aec1b787450d7a1cec79284770e0a14dc26284bd1fca3abc27389ff013207a4379858515ce277c57d8af915ea40443ad841f111d128e1bb803501320ecc0f68d2f1056112439e83cd098a11f468a43fb806a00fc1b7810d01320ecc08b83fb03ba1a8439586b910562c5423ec0f1202d06fe23e81be890f0ecc4e58f2487f71da423e879e87a32a0c01a439786de00d42ae86bb0d7e11245388eae865f08cc0978f4c8643305c08e8c7085e3377408e8cc085cf314408b812a85c3048408e81171afa3034658429b9fd21052131c65b0b59094631a813503da08cc16d82dd05ea0a520dec46f12cd05ce0f68f0c822316145fe40f38eca10f472540e39952193c25140358b120f440de803506de038c088817301e6300414d814281e700d41b780e3007206f41e8811102e60fec19d814306de00e402883b3069a03cc18a859482e700e41b780990a8207a41d789d91cda37142de84e70c460c82088c0e3006a0dbc0b98bfb14a63f947928c01098a044460442238c9e1ab20b9c09903d20f442a080e3006a00e41b781bd00a20b8419d84e71c6a29742ca41438b1a3022071cae101c60f4404c8143075e37140f489d915ca2b7c14284d282870f4404c80e3075e39b4273803506de06f47f4833b00820ebc6e28e6d00fe13cc27c89dd04462b3a071c0e315c1044650c803506de06f453c826307a1038e01a836f037a0f442a08add01c60e5c56f40e3837a00d41b78fe907a2150456e8173065e3f94726813915a21ce45678e990732219201ac1bd07a20264173814309ba09445ee87cf0756044460083c908c613344f9829b06a62e6460486b3006a3d440e583f910ba038c77281330ae218e2088c1bd01320f44173814304a22f74028811118123f845d582610d9e399a088c1bd01320f44173814304a228645ee8a790cbe13646888b9907f23f842ef8111175509461e880991d6e07a44ec825085cf0ddc2434143837a) (q (ReplayFast.packedGroup 6 0x16343598e3100f607c41d081d118090e862e88bc6843b2b4c1c08ad31fca1cf4224803703a608067a88b7a83a319141c1801100361e1203ec3b91c621c24253807c837b04643b341b5875a0f1c2a08f5303d6149471f8eeb09e213dc1f889e5203d06160f58f9482bb01042a0818502ba2d5c62f8e7f07a505760208185037a074402081b506f613bc7578121022e16346858d1902ba347a0dac1bd03a206d40e983810082152c021821d145a3184611811708be01a409c858d0402319a10ec1d307020e8476a41b58082152c0218b5916362d1c4fc845f036a2c1c3a48139040216345ad42018eb2174410081fe83a301040e880410a820f94020845d043a3d246e18381160e2c6c8008af0843b00f47f2873b0e7a1af422486e1162a087461141bd837a0fec020858d080e39fc630840f18cd101e5ac840f16b50fee02081d183a22d5c73f8c5e83a300f41fb41bd83a201040de83fb075a36121fdc54109d62d6463081d307023b542c681210bce37f20e8c04103a215041f2cb5718be0f4e6e483ad009a074c1c08e830b1a077c6fb84811b7d0ca6026827a83a301040e88381166107460208fe50e7a11245988ff5188106165c08be507a62b62043c13d097e1d0202fc37d065200dc0268067097e3f943a0873b0e7a017c09f81410e4611247cf833b1ea20f940e881cd030a021a1e9c04d07723f7413d86b307a62f9c71888790ba109ee7ee838104f50c661bd803f077213bc18c89d90c562e7a003c0071c650fde1bd87a30a4d06f60358df5037a37221e9c58d17d90dde69d837717810f466ce83e9194d0ece1f483d286330c6478243b1829629421d4c8eb04b50c660ef81e484cf0f1c1b2837309b60c641338336814f089408d80a68743045c67f438b8b5e15d21bbc1df1aed0d5e0208bc086ab0ed41dc8c6082e70c740f490930c5a068c07b81ed0a8205cc316851705ba0b5c3238e6a869b130422e8f38862b11e44ec84e703ba163a160c73b0ea610e2151cea12011084e1e481fb09c21b520c6c10f054630420aec62d1a0503e624e86ac817b155c3798f0a814f063405340518eee333a020c035017a2e0c01a8051017a28440f4834d0a8201041d789d91b8a2fdc142848b17e20ebc73684f314f2371431186ff09ae0bc478880f91cdd02f61bb815d00a215041e48f531d6e29e41a68041172e0ebc24580bd1cda371401185f909e621b20aec15d00a1016602c810a82bb07a475b8a79006a0d3402083af09ae39b45cb82f102ba049c788841f1cde0f8c3908f4515390576273815d1d5e344c5a48dd312aa32ea0aec10d021e28fc73740518a820144424804080a3010401a8bc3062a11a401a8d79024e403c02882130236305484a8ed702ba3bbc72b828e84273f841c5405180a2046c10986bb06ad084e01a8e311dea04e41608ca680a300d402886bb00e60ecc0ae839680a301442348127101601ac2a083af07520ec4718872d1dea21bc09c81f1202a084c2ba850706aa3f841a68b9686af3f847b280351cc2352a18ac041006a35e41d08ba519e2077c01e8541062a30941ab86bb1eca01cc689810f13e632221d0c3a100810eee2fc889287430c541b883a087673d94039803d1a950e862a08315006a2f0c01a8d79022a403c1cb80730d760d5c6214397807a00ec64b4357877e0d5a18ac3af0a7200d46218035178600d4807831486e30ebc4bc436f82322e921acc67d11f103e60868adb174a03e45ca43159b3e34045d98ca685e3135c1d783fd156a076c07886fd0b52188c315821908ca0bb422c86030709085e0f6832f005227820eac121212e34a206ac5710a9d02162608bf680830bc401a834d06ee01440208a79010a03546ba81d5036a085c01e8051006a370c18a823f1a010c565af8d2303a6414210bcb2b19e2357c104c033047d07566ba83ad1c5629e40918541006a370c1ac86bb0d660e5c0458047075a2cac53180330fae3acc776806d03ba036c08481211e4602cc1648d7881ab02140208a7906ee0d346ba80d5036a0efc01a8dc3174a2b6c5db901317e106d61d68e2b0a820f247a985170c9e40ac77540d59aea150401a8adb176e0de475a83590d65021606a803506ee010475b81b503aa3ccc35d820907920212104c541006a3a641bc8b3283ab325c5848c8903a60de482841b580820ddc06a8eb7075a13ac0da80859e661afc224803504120e5c79986c5010a1aec03383bb00760efc028811d1c6604fc22e8e3110de0bbc35f84490656085c01a8b2b14c20de471d8899062a07540e78509164e3d0c36885b50be61cca104c03516be3ad46af41b5806a329a020c377069a010406a8b97006a361c2a08035036a35e4090855d09fe3abc35d84e709de3a6467e8b2a836b00fc01a81eb025e06d41048117163a0acc1b88cf0841304bc01f80510a8200d410483590d661c84536841510e22caa1acce311d323bd41cc85d6841307ac350841f0e4106d601f82090ab903ee09e80fa80830d345cb804106ee00d40da8d7902420d645a488990a463b521acc03506de13fc58441b5869a2e5c01a81eb063a06d465d8b49023a3ccc76a85e90d7506d60288035007e0dbc58483a109fe043408b8c89083e1acc3908871082901663b58efe80830ddc1a68b97006a0d646bc8bd7006a06d41d0804115b60acc02c41b58a82) (ReplayFast.packedGroup 6 0xf841ae86d51f7d01f61e385411ea6152c02187d70d761af4718873b00fa01ec051821b03e215dc28780c500263ba2051c3810a96010c61b8261144e30ea03ec0370a96010c21b8c2f19de086c7ba81f10146353a01bcfd1070210dc1e383af0a820cd401b81dd1e4638fc31884e70a06105475784df0e4215dc71881f10436306c08a8c2c806f152c0218fd1070210dc3eb804b0d7e1af460d8c2d0e4a1cec08a8415062a139c61d807d04c230da006c00d008200dc59840c5878e0ebc2a08ead1cea13dc413407b9fa21504269846300fa028c01184f709e23ee40624037801a2b4c01b8009086e00347e8807b06f642941b6803d00de1aec0a0876315d61dbc3b38b1480f73f442a5804306f6040c59b4037807a002421b83c7001a152c0218fd1006e040c852807b076a0f1c2a08f531fa210dc2a5804300de1e6c35d84c30282057420887671d921dba0aeca27164505065778b191f162cfa081c3c70a823d4c269846300fa028c0118fb9165e13dc27880c584c6188c812407b8a823d4c2a58043169a16345138b72806f3f4401e83190a4e2ba4576872b0d8a2da2006c00d06ae0e04062807b001200341e385411ea60ed421b80370a96010c0e98103144e04ac130873d08920802095cb8d1c5a2eba081cb7f1c5a2e82062c00d018901ee1c0800d0012152c02181d316f60ee402680371ea21acc718807b03e2028c5e340c583a613bc4398b7a801b0e040068037001201047e883770fae1afc22481d31ea23102006c009070210dc0068fd103a6040c02680c51d05040e0e985e3020616342738479089a3172062c58d0189040e7408e828147134c01183c70a823d4c1d78eff0aee193c28782b904c501f6269802500460f1c2a08f53075e1554318862309ca098a034c04d00f204e41f6400d9fa20ebc1be831909de3abc29c818c801300240068b2480c7139c3798864801b002469f80091762003400480411a75003600683c7006600242a580430a82018c24d83b5097e0e047f2879b0e761ce439e81dd0d7a38c4224877d11ba0484034821b1ea207c40e58eff041a0c9c18e86711a8a0b3c74940698a823d4c6178c1b075a038471f4063801200340348063078e15047a9854b008607442c68d5480c717440f8864b078e15047a9854b008601f410d86c90d7a1f5c0ee806280fb0744617406980123502031c1ff0f8900361be89ff00660024031800d076a12fc7f2879b0e761cf40ee86bd0e4611243be88dd1f3e0cec086812107c6139c379855709d2303c60d8c2d01e23cd4635406380120df41e385411ea627fc03180330a96010c61583b9009a0d0410d807903e204e42e88eff0aee194c28880690efa23740868121083a13440768f3d02ee0c746764069857e1634535404b809a0df4751852d1d0500361be89ff00c60f1c0198c9b14ce30dc1dc804d06820afc10d807901e21df446e81f1027204346798eff01ca1e84081400980122cd4004821d007a05741e3854100960ed41c081d3001a01347a88ed512ba3a0c2c686b30892043409c81dd1c621cf410d8f7903e212f42bb851100d20c9c6d6404b843a002401e815d078e150400683b9009a0e040e98e7f1fba3b544ae8e830b1a1acc224810d027207740ef8e310e7a086c7bc81f1097a15dc288804b0ba2360c18e80688097376c70c8d7d075a1202006cc450013012c10e803d02ba0f1c2a58043008215047a98191032612fc22e83f702562cbc1d6800903ba156479180e10c16028c8464009877200f42a0854b0abe01bc35d852b0a6a38c4384807d0dda04fc0a08009001a05e40bd8f630f2207c40fb8eff0dee1bd431f874b0a7e104c252412b897e0ee42a08f53007a152c0218fe50f361cec0ee86bd0dc22c5459783ad0255064e0c983c70a823d4c2a58043166e0744597419389de0dec4ff8eaf022e2c542c68b371b02103c589419180962baa095c0e10ab103961938fb680970e0410e803d02ba0f1c2a580430a823d4c02583b5097e09ec1fb8fe50f36013439d81dd0d7a1b8461f83ad1c7e038460e404b83a60e0410e803d02ba0f1c2a0855f00960ee40268ed512ba3d44741858d021a048409c86b301ca077471884bd043607c42bb85110b6201a60bb82790419012e0e9821d007a05742a580430322064c034804b1e663984370812b070606d2025c3c70a823d4c2a580430d7e11247ee804b03a213141e3854b008631ec1c1877306d2143c159419383a601a41d683c70a823d4c01e854b0086064c370806f03ba38fc07081cc83270eb41e385411ea6074c1c0854b00861afc36086bd0892391439d8fdd079a00241c3819303ba3c8c71f860b01c240340e6c1d1184d064e01e85410dda139c71f855503d6182c8068b270ff20484095406998b20e041e384d1083a3cf46108069027217542c68c5c8323074c1c0821d007a22742778e8b13fe1ca4757819100121bbc086812103ba064c2c6822105ce40243168c4a81cb00f41dc804d1f123de439d87390e7a1af471884490dc201e403d8f5101820bbc0e680e485671064210826680d3045c22f8068843b2f14569821d065200dc1598b7a86532dfc1948bdb009a0e04721858d0d662f8471890650ba10876569815d078e15047a9854b008608741c083a103a22e1a1d0c1d3006e0f1c2a08f530a96010c1dc804d1ea2))) (q (ReplayFast.packedGroup 6 0x15047a98a7901123b0c081802f0ffe032406281970afa110408441ad921219a44864109917e14cc4e040bb808a408405d4089808a007401480891a4a06a4118825b0efe0722081c0450ffe03fe12d8ec3084203ac06c40bb808a3d3479380bb0862009c1b34053878e15047a98a79001207a4543805309d611bc6c0840f029202f427c8551018600740c681951e9e08f40ad864f02f215cc30484bb1b0603fc1ae81b50197418c5ce811f17fd030e0a4846f078e3d4c08290570ed605ac54440bd8a823d4c0f485570322050405e818f1d09022e08180cb088e25f4150898e80b301ac04580450ffe028c7f9405380d60f1c2a08f5314f200240f48eb7150e014c02c823d0282042400a801d0052023c69281ad1d36139c27c8195064639dc1068019018604340b580ff0d3a18242b7836906da08062c680e981d23abc6f28ddf1986064e1da82e8820304a40c98f78818700241e3805300b2050453c85411ea604240478d2503d200540148e9b064608340358a87035a13e473b8019032a173c273801d047a3adc061869d02ee04040f286090ade0da41b6858d039b073446040c3801207a453c805300b20f1c0a08109002a00a42a08f53011e34940d6806b150e13e473b80191d360c8c12e80931d6e22042e784e7047a01042af8161020e1dac2b9869702f2360c06181d587020dec5a940c38186073683180e9980a2f845ff8ae500722892061c1b506ba03a445d8917120a244c45382f301861642074c1cd056a23cc47a88fb01d222da0e6c8cf11ae233407488b4836b240446582b511e105e64d49081085a19cc4d5414183d2091c0708e650217068c2ab4109847a01ac1e385411ea63adc54380bd09f2173c2568e77021205540b5810b12a61dac2d1814082130f1c2a08f531d6e0b9408481050b461dac0b08141910215cc1b08458817b07a40a08155017901661e385411ea629e40048a87031a064427c8e7700b200241e38a790322063403585411ea605e40bdc1d91d8611fa0bcc54100122a1c53c83c71ea6064427c8e7709ce06340bc805303d23adc0da8009078e29e40c8806b150e15047a984f91cee0064273818d02f2043402981e91d6e060c0aa816302d605a4085895320aa1dac2d18573110205ec0de838116d906f60e681d513160ab44d2417b837a05ec26184bf1bbe3abc5ff417b82f62fe47578dda837b06f41ae81cd03aa273445989c90c32262a0eac2bb056a25ea0e6c95912e20ac44b241bd930225ac15d89bc836b35f41da810d02aa05ac0b4812902164154106876b1b0607c4261874d032614d41e641938e761ce435e8e311ec60004026806d15a906460c685411ea607a42ab86f30356063c02cc1fb028e01620c7cd250e3e02720c6c5411ea607a400a8029011e024c0d481b10e1e0764692877f043d05e6004805300d60f1c2a08f5314f207a475b8a870282139c27c8e7700320b947d48109020a1dac1458fa510c60c8c0b0905503ca0abc1a7817916da063426184bf1bbe427c5ff418d9b4e05ee2628ce5180a3aac6f2417992160aec470412998a231346088eab16f9014e1e385411ea629e400481e9150e022c0918053028207ec0a384f902523bfa0aec1e90aae050473281d91d0905061cf855681c307ec070410386123f6406540538116011453c81e9014602ec059802708620d9c00f80531a4a06a2070ceff05f20832062c3c70a823d4c06281fb0af5031667d8ec30ee5028e045806b046e08c473b8eef1d763b0c2568556813f0dfc726407d924624ac156892680f70b047f2405f810e017a031c76b1f9a0a3a028c14d0ca612d201ec07d1259004e1dc8c7a801701344ae809f0272018a004c00b001234f2005c0090082002c6c8400d9cee3ab2005c00d00163f44004800b086e0f1c0098d010a823d4c53c807b1af2077c01e811500e61aec0288c4280fb2514333894680a31d9c6cf40138012004c6c3400b8012002c5e1400d80122f0a005c00916660024009803d078e15047a98a79001607740ef8d79001a361c1d68e3f0a4a42b477b8eeb0046006c2118773067e0f82006c5411ea629e46c383ad1c7e03846808d9d1886367c026823e8017002400983c70a823d4c53c800b03a2074c01e8a79078e31546e8804d0fae1afc36084491c8a3d440c7836d01b610740068dd906ea344c08b845f1fb60f8c24486770909002e009800903a600f453c854100de1aec35f86c11c6211247228d8701460db403e800b027201440628e031eea31a2062ca79007a01bc35d81b51af2310c0de8d9e80a329e403e8009184a3484691804d1d9206d40c781371af2036c07281d4801700f403786bb1c6203140058ec900a1002e1d6803d00de1b047228ffb022e1ef400586ed09ce15543f58342818b30941298d22814700f403786bf0892074c7a88c4280fb0eb41e385411ea601ac0708e930aaa0d1c1a180110b920da42878e76802700245e1801300122cca009c0091cfe310a006cf9700a621d4287841d099e223c2358266801301040068013001201f46a48a5f0a96010c2c68a271ab501f6020800d00262ca40048bb51fa20ddc0258c30802700340098bb0806f00e41a04013801a2c940068009078e0ebc2a580430a823f447a9803700fa07744ec8f231c7e18c43118b1700f613c477580c5104e0fd40118013203e) (q (ReplayFast.packedGroup 6 0x11473683950ffe060412d40a394f20f1c2a08f53001202cc1188ec301e207a4044804500a635e454380a3016a276c06180af095a04047e0861d0bf214146d240af94f20f1c2a08f53001208c476181e9011201147368395015e00ba061d07306de2fba059c0531af20f1c2a08f5314f200240f48a87016607ec18b8eff060a19343b58651053a058c0618137031a064427c9056818701140a08557091a208a059c00903d2014c1e385411ea629e475b8a87018a036427384f9016604dc035818d1cee3ab400c80c3026e04346bc816902aa05ac82b81bd20aa055a0acceab08e102ce00484e71af229e40f48eb7078e05640bd871f016607fa0bdc1e9200e06d40bd843a83ff07a438f82b3064e0a720dac1e9200e0ab4146817b831a04120accd7902be058414e871f051a41540de82af0292055e0428d8707a20cf206cc0c5001207a40298d79078e15047a98a790aae1bcc05e81ab0e3e04dc692829d064e080c77f82791e41031600481e9078e15047a9802714f202240b4815502c603140ec8d251d86278a042cbef010a2fc2064ce77020902ce105829c815f065c0844053878e15047a98a79001207a402980c909f202cc09b804501b202ac058819b034602bc11880e11d8614342f88fc11d1218742fc82ed1f4a096c4f1842102b2114a06cc00900a602cc09b804501920f1c2a08f5314f203640fd8eff02c619440a0c70f011a0fcc05c40d98012014c0598137008a0f1c2a08f5314f207a404480d90646055c0b28ec313c61dfc2f240d9801207a453c83c70a823d4c02980b3026e022402280c9150e03140ec81d71a4a05ec76180eb1f8202e4147820501b104061f9870e81b315047a98eff1e42191c0aa823901b103160228a79078e08340d4815502c6007c75c89db04fe02fe4f1877e816700241e380b3017e07ec18b81411dfe1dac06240bf80a602cc21d8009019213e453c81e9150e150405f8101034608f40ad820d078e23043d788c30ade03541ae8391102104060298009051a02fc059843b019213e41e385411ea629e454380c5064e0ac46928203084e052c77f844b1005031605f8053016610ec00480c903d23adc14e822d018a06d413340c580123adc27383c70a823d4c53c81e9041a07c408084bd0b1a360c83881ff111e1874211870e817f014c059843b00123adc06484f9017e068c11e815b04e608ec125817709b603141b688c2818b139c10040b381920f1c2a08f5314f200240f480450166066c0d1823101c23b0c044802f1f82031410e8eff0ba2088a10eca7903f21dfc0a580fe818b002402280c90166066c0f48a79078e15047a981a301c202241188ec3005e3f0406283271e423e940af80fe818b002402280c90166066c0f48a79078e15047a981a301c202241188ec3005e3f043058eb7056a014c10681f90efe03ac07f84210afa03140b0836b07c611042b7869b0f5e087440d40bf8192139c004805303d23adc1e380b3087602fc0fd83171dfe1dac14e8d7d0252098c0d8822d87020dec59f41b186661cfc68483e9190902fe02980c9016610ec00483c70a823d4c53c81e91d6e060c14681b104ce0ac40cc81a51a4a080c05f8eff1e4241247e085a3018e22040f282a711d2231411688a2856307a415982b0856b3b0c1b683731d9e1dca159c55100fe08ac24e802503510ac60f282ad854e235469988c68363014c004828d019202cc1e385411ea629e40f48eb7150e0c9c14e8d7d055a01fc30e870f056207640cc8d251d8602442f881b0856301fc27381e90352007c012801907b6397c15842ad864e0324273800900a60f1c2a08f5314f207a475b8fc1055a0ac40cc81a51a4a033c06380e4856310ec10681f10252040425f8262855b0db4145c4db066d098e5a08cb517a6255468640b380120f1c2a08f5314f207a4022802703f63bfc32886aa804f011453c80890166009c1b980ea8193014c1e385411ea629e400481e91cda155c1ca8e5d0192098c09b804520220ab404487ff0516096a156c1fb029a3922147c1d71a4a0a2e07583b084c70324029800903d2155c7368395078e15047a9828b03920a3c21d8262851f29e4022901101121ffc081814b0f010a2e0648053001207a42ab8e5d0de60f1c2a08f5314f206ac0da8267062e349413cc4270296200a133c29d03c906d610285d08193014c00481e90aae39741e380c9026e099c0da81fb062e3bfc14e864d03c9099e21d813704c708f4732823783b2042210fc8f10cfe23fa0dac053019200240f485571cba1bcc1e385411ea629e45438f27035634940d8c43b026e0f1c2a08f53040a082c77f829d0bf23c846be86270b5a0244212836707c20db41f1873f168232d45e98d0d12aa3142064c00903d2155c1e38045019206d40fd81c91dfe058c0d88f870c9a0eea0dac0c9001207a480880451cda0e541e385411ea629e40448ec30ffe096c075818182aa278a064c00903d2404402280530aae182c7368395078e15047a98a791d6e02ec0e480891d8606d408187ff005e206c06480c5032e15f41b683e3088210f41f981810bf2187410e411982322eba10ec3b50272057c03d8b1f043a087c1e684c31a5a04545ff421f8e761ce43918e311f3e094c62b421d93a6360a0e4c1fb1dfe193430641b580120f1c0f480bb202201140298e6d072a) (ReplayFast.packedGroup 6 0x149438781ed11ca3adc17687031f6a09f40c2824b035210640bb81f104be007c0128367021a3ab41b681c908b616340308223004e3abc01989b31ba1009e5d28bef172a3a9c5c14013801200640f683c70a8200f431285510c5a004c16690490356080c2bc4013801200640f6803d0c6615443168145004e0eb41c88297078e060c2a0854b02123c843d080b30606004c0b58171020e00ac08c804f014203a429488d911da234c45c88f9114a0a040738bcd1b66312c4aa8cae8057006401e8633078e1504004862d02123c840f68391075a15440a287a101660c0c009816b020e0b5425e906b0daa182c013802b0cca16342418229021e419c0268b08805706840e5819d043e0d8405f80810b1a01840158ba517e211845c1406196922d7c5ae834d161100ae76a803318d23fec5934013803200f431983c70a823d4c3128009150e18b40848f21049e16b418180b30f4207b42a88145004e0eb41c8854b20d6072c0158419002605dc08380db031a01d408c804f16da018435a86bd011d01d6341835880270434092816308a6115c1f1836d00ea013c5b68085076a004a042c0850e8a00e40958c04810b2f846ef8cc305d2379203ac075010a1d146e884c11ba501d626284c316da31bc76a8bf880570f1c004801903da00f431681091e42150405982df0f4218cc2a88145004e0eb41c880750056041c05089090a52241a015c119052e04341698163039214a40154075878e002400c81ed007a18b40848f21060618cc2a080b305be1e842a88145004e0eb41c8820705a6041c10c86430b1a06d42418229123e25cc03a90668453120c0879067007e3344644823f199d0866484867f11ed081e14b82d502c606d4015c02b12dd06d633f8529134100ae45889cf13462624134802a828b0bb42f681aa8213150401e83c70af23e947a980190c5a15443128633004e0e440048a871d5207ec53c87031d86096c2d6842501220d9c1f0843d0886278c0a28155040a04244e980a0831b0634241810f08e2333a0c6c0a1098a130c2cb86db079502862638baf021e3242047c77d17fe12fc602404f809e34a466b8b651c1e2554636403d804e0e441ca8009003207b454383c70a823d4c2ab84f9007a0864117819b034e023c16282cb0cea05bc761802f036a063482482770b4602840ba845301a2057c08341b58a823d4c7d28609085e096a0c6c6470c9a1c3c761802f01220f741d4408f801200640f68557007a069c0cd81a3045e086427383c70a823d4c01383ad072a03848358ec3056a1dfc01780d7011e17d42b78ba905da05e40aec1c90c86131c2cb8baf1d56324201ec009007a00640f683c70a82055c102857882af0c7416b82ff0c0a042a0a0c3c703f61dfc76180d706cd00f6004801903da155c1e38027075a038401e88810b46042a08fd049040e15e2085c31d054500f61d6803d06da002400c81ed002a0f1c0708a790aae139c2a08f53004e0a5c0c1831d2012055416b906b021a04940b5816303f20a5430285730d320d840e489e3133e050412d825d031a16ec11487c10e3205747e78156807b0dcc1e38009003207b40708a790aae139c2a08f53004e0eb40c1822d06360b7416b8155021a04940b58163052a0cdc302810b0aae139c0da8183031a14d401e410b8216072408f8fa10cf605ea116cec31de6096a013c019025e009a05dc3f307c1009e0138019001208cc0f683c70aa202ea013c3c70a823d4c00c800903da08cc16e82db05ea009a111ccd11c060ecc6e9421d809a00dc7ba420192c6255c14c895e83ff0ab43478d8283ab13e454383c70a8203541d2870f084612ca0e4c0e9016906f60558014836b075405a4015802a4072006c06b001902be0578d788197032c6c1419d8a6214ac4874197845a35e20c8c3db07ae114a080c101132625dc1558984831b1a0c33b88ad123a2674335897c830306044e8867f1349060633c86770ce6268a0bdc6830cda26b20aec8b30cd624820abc6630cee269a0a0c14113161a0c4be41418cc619dc4c6411f9156246c33589948217042c4c2411983aa41b46ec410b930e24644c082eb12fd040648088e7054a237a07fc17502c20c1c07f40f986d610cc1b440d9880602da062c5e12005030e1e3856f00a60f541b540bf832e067401783950ab102f60618d7881670c1418085788113360c044811917fd022609081151a59014e2e48e7880330f1c00481e90166006404480e10392042a00cc0b30012014c6bc83c70a823d4c53c81e91d6e2a1c11e80af017e04dc03580bd09ce13e40d1815b1cee05540b5820d00321a7405a89d30ade24e41b688ef1b0e3abc5f78bf1069a2e5205ec1e90de602f205fc0531af202bc059823d001207a475b83c70146139c27c81a30b9e056c10680bf11821ebc2b780e5016a05e42a880f8817f00240598eb700a607a405181a309f2056c106823b09ce35e4057823d078e15047a98a79150e058405f8551018a1ab43d7849c818b06cc34d824b0f4e39dc25040bf8d3a1a3c05acbf71c12335c7558dd8815f02bc5f7811f172902be090811b199d028e11e81e90aae0574732843b046d02260598009078e15047a98a7903d2022407882311d86028c057800903d2068c0aa83c70a823d4c53c8169017e0832057ca79078e15047a9800904623b0c07881e90112)))) (q (q (ReplayFast.packedGroup 6 0x34013801901223c8401181c1040615d2011c00d0a82152c02080270032007c0488f210a2e0e74004807f070a07a41e7818b12720c74191817f038e07e40e18e9b0352426405480ad08b1007e0048eb7001a002400f81e9070a0104012854b004e008c1e485411ea6075c1098d250de613441e481ae804b3d640d5402380123adc00f8009004600340128009070a007c736839503d238d42a58041004e006437285411292138c29785a70b32168431d826d081603340b8808508aa06840504085840a05ac2bc87a105a9009600f80091d6e07a40d582ed00ad007e2a58041001a009c00c80090a8213cc27d84f90aa2007c06a80250dca0704068838521162142012c0090a9601040068027003201fc2a985410aa213cc27c801f01aa00940d482ed09f6015e006820d03f20e140c5403d9532406c061401f807a003400f81c10012152c0208027003213e402b84d705c201f202bc03d0a96010400680270032007c372800909f60e142a884f909e6034c2ee85f90456209c37f87c9092100f6004801f0346152c020800d004e00642a98057010a1e8401e4085801a021400f40578012007c0eb81a30a960104006802700321b9427d83850aa6150406987a11e420b543d482570132049404a8057073a11fa069c00d010b070403ec2050ae9007e020800d001213ec06883850a96009c00c855309ce1504106835b03f607e479085af0316145c07682ed07320e7400f871f0086271405d84d71371010e100807d0a4626441508982803f00242a58041001a009c00c807f0aa60bb40d4801f002a13ec068838506b613e42738fd10c4a0cbc02189b9087e10d406940438202039c0218dc702b237aa021c4c5098637d2013c0431545006600680090a82009c1e480190c96145c04740198012371400680090032009c1e480850a8207a410181d71d22155a042c009011e009c1e485411ea600341d68385075e002400c84f90a2e09dc327870f2056105c18e84d1010a3cf48594019804e3a5400c40ab815604da00cc00d0012006475b83848033002404780270792150400c800d0382047e10285768033002400c808f83d2155a00cc009004e0f2400685411ea6145c327870f03d20f2400685410a2e193c04c80090eca03440208f23075e047c17680192056023a08fc00d041a07e40c540198012005400c408f811e04265e88dbf1b7627fc659401980123fb400c40e981ae115a069cc531dbd024612a82f905ee0e2a013c00903d2009a047c76b0115009e004800d004e155c79180e901221dac02085411ed60344193838501ee3d4c323870f072a139c80389d900ea02ec0d1819b034e023c1068275047a1dfc1f980d71d0d0246020800d0a8200240138f6b1e46034419380f71ea6155c07486470e1e02641ca84e7200e2764697817302ae41ac0cd81a7045e07e43bf80c701a602444a980e5021a04245f18eaf1b8d04261aa810917ce2b645c08ba3043a2f52084ceaf1b92372c1748cb8820337dc5f68dcf1d563332074c541071a145a073cbe709862f8a070c4411c9503461b68765172d030e5078a99154a2a9c0308aa8817f05ac22b407585ae022c03a40bb9af22f446df8d7d1b7600fc5628a24804f002475b800d03d203dc2a085570a2e026427c8dc5075e3f0402086590b46009a042c16d02ca115a013cb97070a1e84273802700ea0214047816902de05d408084570336069c050c0d70851023e04581a3127208340e2818a810b0bb413b808a80eb35e45e88dbf1afa36ec030c03f1449009e18e87a905b2055c440816b02c6256a00dc16902ea1252006c00900360034011c3af1cd9006e00d83c70a823d4a00dc00d001213e41d78a87078e15046e28a790c462074413870f0dfe008c747401983da41f2006c00d09a2006400683c70a823d4c53c8009150e009c2928e6d1b8a1c3c27c81d5084611ac06a80b30962008c00d83e101860c740a58d2520d5009e0048019001a29e41c883c70a823d4c0f68a87004e155c75486330c4a16b421188eb096601443bc4027878e15047a981ed150e13e42a8802706223fb41448194804f402c18e8391078e3d4c013831d078e194c32782950b5a0b6421181550965009e1c88395078e2a24258857302aa03441b1802680270f1c1b98365045900360068009003207b400988e5078e1504292811e8057374c65d8bd71a26255462a4027895a0b72006c009003207b400988e5150e0f1c2a08eb70a4a39b46e28a791ea61c3c27384f9001a009c20c802b00460e9414280bb009f04640ae402b950e0f1c2a08f531cda13e400685250e1e37140f688e51d5a29bc1ef83d700560d8423f84ad01c20a5401ec16b05a900ae1e385411ea61c3c20c807f03da1dcc00f802b007a15e40fd8141052a08bc16a402b85a6059c0d486e508a9009e0048a87078e15047a98a79002639b427c800d1b8a006429281ed11ca009c015810d007a15e40fd8295009e0b5411980a0809f0f1c00481ed11ca39b46e2810d13a600f60f68f210f421b5c070402b80120f1c2a08f5314f2004c73684e70032149438781ed11ca3adc015811903920234078832e8057009c0158075043100ae0048a79078e15047a980131cda0064292870f004e061c75681630321009e0048a87078e15047a98a79002639b427c800d1b8a01fc30584e70032) (q (ReplayFast.packedGroup 6 0x15c0798f6b0bf6224c18e89d31b4a0024006818900161d94725805701e607a47b585fb11260c744e983e306da182c2c28e2300f63872005c01b03d204640048da50b0a302c7118c811c3a37a45bc802b007e0ed40c980870a5a33ac0058d348057302c7118e1d00c237a200dc009001a062400d802b02ea07a41e7831706460c7400482270416057c0d58e850b961ab425780fd0b3a040c72c80428057003400d83cf063a0b1c0048189045617f42c6817502be05a408380bd035a19f43368914803707a4004800d007a006c1c28045041a19744a4802b005d006e004800d031207a401e801b005e16344e981e91c6a002402c816b1af207a471a80090b3a16842ff829d014608c4027820d102a3cb407c40598d5a18ec0d58f270b32217c07c404f83ae081442f80ff003a03e2017c009031207a401e822b0bfe17f42c689d31af207a4004816b02c20a74083820f017a083443588c080370024006818903d200f400d802b801a18943198009031207a401e807f13a605ac0b0817100b2163401784f3153a2d24027802a80b308cc3d48f4d016e422414a83d904b21c3a027c195019100f6372909b0e05006e2c6800913a605c410b801b005f160c5fa8e0716c63ddc66a401b8b06375a00accdd022e323a006c015001a0ebc0f490070035005600683af009e00240f48557200e18042ad84fb09e613e42a2801501a20e1401e84d7005d005600683af03d2156c2a2855709f213cc0048601200e03dc7e0804f002a05e401ec03d1b050116102819e807b135c55a8ff7091e0a4c37f808b049a08ea00ac5db05da17b425580150dfe3a3a006c009007a00340f4855709f613e47d682770087082c1c28938807b07a4006804f0aae13ec1c28b97008600247d684e71272072c10781a5007a38f403a808b006a35e201ec55709ce05e46c1803d008a022c07890890519010e2ab84f900123ed484d86b0805f010c7d0400d83d2013c017805901ee401c00680c5003a09642ce80092066057c0ba816912a62a3c4ea858d017900362ab84f301ee00bc004800d1f820c5c031400d805e0c8c18b8ec31f82155c27c84f3200e0024819804f00fa069c0cd815b02de0a6c0068e9f100d01f6017804f00b2005418b83231f82155c27c84f302be05d40b480c9020610ec14681fe80b309dc27c808e805f002401785db0bba05e45608585159500be0f4802e80af03843b2404581960722017c55709f213cc27d84e7200e03dc02780091f8200bc0e5885f0bda083c031803d02f238f4182808b1af235f44e28197030205ac07c8171020e00747a68129087606c4131403d8aae139c8038d830232022c15782fd039221946d280451d5e2b9401e8b8c808b31746f28ddf06663452017cfc10aae13e42799007009e00241068fd31e5a011412382fb0d6205e46c1808b034e066c11d9005011224e446080f102d602ac058845306be00ba022c0090aae13cc1068f2d1fa63f0427c84fb09ce013c03e81791b060464022805709e6016404488c080af04640e680b4808b04340e48045037a1ffc0fe404f83da401c02b808503da155c0048fad09f213ec273900b063a2e5c1c2804f0b7202342f681a302f20b74092815c811b24e418e906b00fb414c358405783da401c02b807d010b0ebc09986b680fb07b42ab84fb01ee0d941b685dd0bb6402c18e8179143a293c55089ff158d015e0f6855709f2015c41d813312063a7c1ec81ed200e0ebc099849510760e9c481855701ee0024804843d034e3954215405780ae15140f6855709f23a7c1d384f309f603dc004900b063a013c031810b20d6069c1178f2d03fa3b0c1b583dd0ffd015e0f6855709f213ec805831d00ae013e18e855709ce091c358807d041a3f240ab82d702f20a1c027407d848e095c18e82fb1ce60b640bc8125009d015e0f6855b072a155c27c84f309f6139c80380f70012018c02b906a80c706640ec885f1a4a069406b85f480af16e40fe8f2d049201541b486b10bea0db40bc841902ba3b642d64053899e409a021c67702f501062ee8052807b0df4439402780663e32011c1d11445007e1bc84fe8033033c0a9400d811a0fcc25680b88013007c193801f001207a40118e6d072a3adc2a58041001a009c00c862d008617441c282050079010e00f8541001207a40118e351ea6152c020800d004e0064316861d00c639b41ca86f31d6e18ac0688385007a010c4a484e3040a15e432682451a4a063c02b80c701d1015e0d08045026e0a7408440438a96010400680270032007c34282051dfd00f60d58e85102a252c12081c31269008e00f800d0a820b44011402582422c9a011c0090a9601040068027003201fc27381e91d6e007c316862b070a008c0cc81a30382413c38f802500860e7401e80bb1a4a0a7406380d7017d010e00680230382150408f4025803e003401181c10a96010401380190d0a01f2011c041001a002475b80d1070a139c0f4854b004e006400f861d0c5a18ac2a0820d06b607ec0fc80bb00ae1c3c3c6871f0b5e145c021839904ea08f412d841b07e63a1a00fc0091d6e008c2a58041001a009c00c801f079e002406883851f0a150427984f90aa2035442885330a3e1f4c0e0884c804700240f4801f0a9601040068027003215041c280231c6a009433a820320c1008e00f854b0082) (ReplayFast.packedGroup 6 0x3b52022c5850b1200045fe8b8b180e0c3c5dd81e9076e00e45c5804d006a2fac1be80370b1a03bc7b18c0b027207c419384db0022083439181cb06763d4427384490de61cf43808fe5180500f61878bb88057285450b8bb900be3002008c04d0d6a1b247a8907f1ec5001e0998eda8003001c59780070056001c000803d078e002459a83831dd20fe422689ef09ae20c400889e50ee60da4210850f0f0e3d1c770804e807b29e40038001166a00f403f8b38807b001c2bf8b3a800f001c01e8589010d00f6003800114f2011401e8035001216246cb403d89ae00241e38383089a00f47744045801216246d4403d802201241b283691cb6143c3c38ee104ca058c39a403189923e3a003c0070b0a3632012c3091f61005601a8be8800f001c01a85851b31001e00a8001004a001c02280350062310401a803d0b0237ea01ec03514f23f842c08d1d1eea25543648ccb0d7a0af478c8d58806300d46208045000e00f401a85851fc237fc68e895505e2332a012c00114f2162401280310756014c1fc8ee9070611344188011071e18bc26a8ed100c2343a029c84914660e6c27b80531dd20e0c4f283651d3d00c601885851c35014604283cc806300c42c2858d1c3900c61c183ad2126120418f862d09e215142a18ca91dd627941a2402580a20fe442a8ee907061134018804913ca00946bf807901421afc22480991fea291a03cc585180d00960328079097a13540f2808f1402077c01240a18efa398408d8c9c8133161463e40858e7a112439c8e310066086c0428f50812b16142c68c80812716145c5405380a61012047c58515f901466d483830eca2f141908051009a023c3eb86bf089216142d2408f8222077c2c28d66811338f43c9862d05b101fe1fc8ee9070611344f284d700f313c427b83f9075a008478d8eea80c31e1c1cc836880a70cfc1b240518b0a370200aca79004d000600a8001005500660598018800301fc00a8000807f18dc14482d4800329e42c2800100a6014403c803f0b1216345bb8061004e2dba030c3b9063a022458784db00c1022625f811d00761e5c846836d0c160a2a03cc0530b122dd2000c0531d3a009c0298001007f162457b4001807e01442c4800102422dbc2c68b77064e0e0c26d83370c16423401d8f41161d01462c48ae0804f0144013400182420ee45b78001164100fe5718b7516e2078c01f405380122cea000cf8b027a1aec3a8800300da0cb400082a901f500562c28014804f0e0c1e28645083a134443a83650022015471c8515068e16841c887010962053432b905f01da1eaa011c3ad0706024a00ac07f0112014c5458589006a29e400a8beb180e29cc0268bbb075a00d45f58a1b004609ec6014015802a00d4013876507062ab40f74027809200d46ff8383070216347128327004e077403c8e1f1eda191443a8ce700aa047471c856b1da901e6019804d097e08fc0c98f931a62339c06d8ef8804f2b242c68381006a37fc019804d07721f5c3cd881f1d06009c35d84bf01be03740e7811d1c62387c7198771083a0bbc1718243132d005653c8079070600541d68ec9011e024e1e283650045023e1c0808f1ada064c64f408f8702013413d81d3210e338a00ac381009a11d46b7858d04f6074c7128e1f1daa136c1e28f6d083a3cf400a4079806a3662029c09300f2162453c8009006a0134029808f013202546ab827b1bf102661c08033009a0ee43cd8e83097e074c6b5409589b600241c086f100c2025413d8dae812b35ac0c98c9c811f013404a827b0b1a35c203cc09314f216240198009006a01341c0805300f237e425f823f03263e4c68d8cc901b6102203cc053070200246d78033001201341dc823f1fca064c39d87390d7a38c43be8079024204e46bf81bf011e323204ac58d1c41014e004803507720144555858d1c020c9c838840f0366346c2df88dd00a61aec7f3875a80a30f24028838306c9024e2c480091791024604686210c5213d43e18e77195210647cc408f878e0e0c1b28125011a13d427e8e7701920cc4738408d87060124754834700260e44006408b8662024c3e181e708de00343408fec811301fc53c80350b1202240458b8b18fa00d40448381075a28c476480231832064c63c408b80122e241c08009145e014463b8fe503261cec60b86bd008e03c420088dd0fc230a2028c38306e60f1c268841d10ea014428780ed01c63f6a044cc650012318a043c0091b1501fe2c2807f0b350216193907e80ff00246c6407d89da0012032c3b500c9001e01a8d928007045c3de8003000d01ee1d5854d1efd01d61df851280a70e8c029880480e308d406c40658772423a031cf0100e101861c1812f0e22011c07881bf08020c941c6834908b200743c3836880b30de4798403f88ba12fc01f40579f161aec4a6404f82c6124a022c0351781010e0978324807f04847238270801b051c143800c807b00d46ca402f8c7a0c4c27e834a802b00bc00a8b9a805f043c5fe8113175900ae01a8b30804b0e043cd401b89821844012401780ca38c438285630ee1003609281068017002c0048da50b0a36e2005c00d001618c431a81e9003600ac105832303563a1407e84af002e40f2015c01b0016163426b816914fa39ba00dc00d001607a4004803d031215b2005c1e9001200340c4800b1c96))) (q (q (ReplayFast.packedGroup 6 0x60c03380cb010e020c00c4029800e023a00ec6bf08921aec019804d00ce03740638027021e020c027801986560de434f805d1131004e0a280030936001c005800d0152044c08880b301460284013803b1e66026435d86bf1c6211240a0400380fe002c001810300ae0072001c019001605140df811b0006036401c80131872014a001c01d027a0f040a28019037e001c00580130006006e00d804a8033001c005800d0162006406480c50256031a00cc00b012a255403f4007828a00644f9800b07560fe4003810303c6003401f86c309723b9426b8029019602c404186bb1c5e38c43778edb021a02540268fbd02721c542c3802e8053040c0f18463001201243e7807b036e0e2409c80b10e9e032a00cc14507f2135c006802d008e03c43fe8131207a1d743f885a907320e8c0148d11003209ba016c00b001a00b201fc0f50fae0312016c09500fe02c44aa80ca803b0034058401388020e0c023834901e21c441e3812f037e010c038801d1f461402006c00b028a3f847a08009001a0f2426888db08de004c07180e101e603bc01d811d06f212a2009c145001a11bc1e484d10286051c0a48f3d082e12dc32788db00163f847a080950066023c016801301960db479986bb06a6021a016c11b006d004e04783c908de05243e88a790092022c69287c30692254c06580af07c602041868f330442203a006c145001a0e0c1b6800b1fc23d0404a808f0066021c0658fab0059003600480ed0016003408d81450026136c1938f4114f23f840a783370c160254026808f023e01bc3608e450d7e112436186ef005601fc06584ed03a6117408e800510f6016a01bc087187200aa017c0c3006e089403e401b809e313c00a4013828a3d04005800d029a046c03f80cb146a01e2006c14514f2002c7f08f4100d60024024800d01d2041c07180e101e60f0401d811d0dc601b409c86bb0d821af47188e451d1a07c400980e709b60c9c02c80ef078e024419b860b005e3f7c1c983e30af20d2432384fd0c79004e08e803b00da1b04722845d009213042e98f4302060f8c09280bd1d9a0d247388104801b05140248a791fc201ac004814f078e0dcc1b2800d09b60c9c0488337005e0e441c98013069213f47ea863d013a191c2bc869b0bd61dfa009cfe110020c9c26d8a7907e20ffc0208fd50af21a6c04e81fb20b500360a7800b028a3f847a08009001a040c047807f019601e422e803b003500361e3836514f23f84092803f011a004c27e84f50019053e00581451fc23d04043808f00fe032c04a803b023a01b436086bd1c8a1fcc03c84db00b105061bc814081230c9c26d838301220cda01fc1e7063a3aa411784fd007e402203ec1d300f900b635a872f005a3d4202cc6c904a61cbc35a83bf06f238ec02c84990396127c488414d828a052e7f0808e828f11bc0a840c19c6e207a02ec1bb077e1cb41a88e31042a21bc77a805d1ea20bbc060826b02f905160048133810a04cc0764143829e3f5a0a0cef510de3acc3548f5082671a94005408b829229e40454073a0e20c9c0d985bf081e00cc08180010c7a01cc2a4846d0d761d6c3ac8e311eb504ae0268208805f1274017412982361f5a017c049005d029e0ef803b014d02f62398330811711bc0458fec801b39dc006407383c601ca000c001017902be00080ae823f00041cb411b800216ca089c00114b104460008a54821700044fd410980023842083c001156d040e0008d788203000455940ff80022aba07ec001157103ee0008abc81f3000455f40f780022aea079c00116c103be0008dee81db00046d040e98002382a073c0011c25038e0008cd281c3000470240dd80022ac206cc00116bd035e0008dd481ab00046e840d38002374a068c0011bb1033e0008cba819b000451e40cb8002329a064c00119a1031e0008cce818b000458440c38002335a05fc001147502ee0008dd68173000470640b78002381a05ac0011a2502ce0008c888163000468040ad8002349a055c00119e102a60008a568147000469040a180022c7204cc0011a2d02560008b328127000453b408f80023672043c0011b2102160008d8680ff00046cf407980023692034c001188501960008da280c3000453d405f800237c2029c0011bd901460008b54809f00046f5404b80022d72022c00116c900f600089fc807300046af40378002358a01ac001165500ae0008d3c802b00046ae401180023582005cbc30003002c0008ad306f6003c0048606801700440008a79005600541be800f00120194148809506fa003c004806505220ebc1878035043a135c2c2800b1ae633dc130846910ce1cea01ac37d001e00242c28db0802b00542c48034802b00440008a79206e152c0048585002a286c1f7808e80570044000802b06fa003c26580090b0a2582015c589005600d65c48009012500ae0088001006a2f0402683b9006e01a200ac03d00120c3c5dd401180020df40088009001e0044004800100720df400a80450b122e24600802b043a12fc7f28bab1f121cec06d8723067239341f190591731005600880090002012c2c48014809700242c48b890772013420e803701de04e42ea8142808b0044004858917f500460008585008a36ac624858d1b720ee41be804d006e086c0f8804b03ba00e41938051041a00440e58723053e) (ReplayFast.packedGroup 5 0x406540058002032c04a847d1e8200ac73f80848003000c0038a7903e607d41e1800900020254026803b01260184006857f005603b462d81d3075a021c011807f12aa02c47f0808f023a3ccc37186bf000a04e4224810300b607ac18e812501b6037c3ca808901ca1c5c03c830b0c8223ea006c009012a00443b284fb06da0e0c41f8087001a023a008c57f01d9001635f86d308921b0c37781d303be089472180a7000a0db47f14009810a04cc001809506fe27fc04783af09ae0024788812d07c63d2c0814009812a0dfc4ff808f0786043c058801f0dc62554043813907da01fa003c09500120f0c00880070109004604a800907861dc436486bd1e6600ec036814b021d00260048001012a042435280170022255474680ad0d923f8435e8f33016d00463528017000203dc04a803b017200641df886f0ebe1b240f181e10d7a040c008806d0116043a00cc05f017203f40134017828a02ea004c095009a002453c8019002e1aec35f8e310e4a01dc4378e8d0272017c05c83ed004e02dc04f80ba802f002479980b7002e040c53f844f0176398c0084019812a0f0c3b886c90d7a3ccc047809507861dc436486bd0076005c7b98102802f1e9404a84d7025a164c087855d016a2554069401385c61ed400b400786fe001a006c50b023a2262003c03b0ee2147436486bd0e4642742ae400380ca000600480ed028a000c0008f6d012e002c00c810303c6001c04a87d70d861c4c00982110fae1afc22486bb1c6200cc030800d010d004e3eb86bf08921aec7188033020203fc027800d877e0de40608e3a8003002c00c810303c600340038001028a000c2688137007e1b0c35d86bf0e2638bc3698013023e006c53c802f0c26009c01b80248027002c04a80330026051400680070006006408181e3007e060c00e86c30d761c4c10886c11c8a38c436286bf0012157c53c802700e600b200ec01d0095009601a80c5044a020c44582c3014a04e40124019828a000c26880070016003400c802901e204bc02180810236006c01787bd063a4132014c0190016046c00181450016006453c8027000e006c268800d007e00bc01b845f0d761b1414b806700a200a419583bf0c961cdc29b807480370374013801a805f02a405580a1004e30e404c402d88be045c0338079010e032c030860f06560efc031886f010612240dc873702760fac1f381f70a7614f42e140298d82391435d8e2f0d8a019c025810b007a03140288045022e117c353888b06560efc3078737091204ec29d853d07d60f9c1414019828a000c00581bf002602540198a79004e00a408b86e10d761afc2248033009a)) (q (ReplayFast.packedGroup 4 0x1af4006806100120db4765837f0109003e6c080b0801b004400680050002038c079800f13e6035a007c7cd19f2003c077836d09920ff40108463083a3e5c380803108a2015418280ea802315fc001400d811e0254076800714f21a9400280030066019c6c08085004e003435d80b108be0ef4043400d8dc202c2004c033009a000435a86c911090016004802b00fe02540028f750d921af4008800916d2040c00985930019004e0268001001a3a2c04d80ce800b00140584011800a02c404a800500fe004400480331eea0adc36486cb002a1af42248fc501c2004c7648eb5009d004e03f809500660adc0048015009a3a2c06a40118066000405982b7018d002600080cb00fe001404a8009006602c415b808e8013001405883fd00fe001404a8f750d921af400480112076040a008c94d01d900261fe8d750012040c08a855d010900261d7813504a218d4682400580fe0024002400d825203b2004c0010196049c2348ed703b62ad477782c90e3d001604780050206000404a8121006601b43608e450ba6002406180fb01f23d04068811920510026000809500060f0c09086e3006601b435d8e310d8239142e98e8d027e1174004812301950026193803300da1afc22486bb07861b8c09c804d0002039406d80f100b6033405f8012800f) (ReplayFast.packedGroup 1 0xd2002c0028007001a0dc4047800101960254001800f0009000e01986e10d7638bc64380030786))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24592 : (runProg 6 (evenMask 217) (s24592,get4 s24592 0) p24592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h52 h56 h72 h80 h85 h88 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24592 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4446,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R Z6018 u68 68),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u108 Z2158 108),(R Z7028 u70 70),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z3142 121),Z7795,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z406,Z4666,Z406,Z406⟩,⟨(R Z1468 u21 21),(R (R Z6426 u21 21) u85 85),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2348,(R Z7172 u71 71),Z2348,Z2348⟩,Z3283⟩,⟨⟨Z656,Z5155,Z656,Z656⟩,⟨(R u91 Z1596 91),(R (R (R Z6751 u21 21) u68 68) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2589 u116 116),(R (R (R Z7324 u21 21) u85 85) u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3569⟩,⟨⟨(R u65 Z866 65),Z5610,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u52 Z1837 52),(R (R Z6892 u70 70) u71 71),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u56 Z2862 56),(R (R Z7586 u21 21) u85 85),(R u56 Z2862 56),(R u56 Z2862 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4516,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1307,(R Z6104 u71 71),Z1307,Z1307⟩,⟨(R u108 Z2205 108),(R Z7058 u71 71),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3188,Z7847,Z3188,Z3188⟩⟩,⟨⟨Z475,Z4732,Z475,Z475⟩,⟨Z1505,Z6568,Z1505,Z1505⟩,⟨Z2392,Z7214,Z2392,Z2392⟩,Z3319⟩,⟨⟨Z691,Z5296,Z691,Z691⟩,⟨(R u80 Z1648 80),(R Z6776 u68 68),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u56 (R u52 Z2653 52) 56),(R Z7371 u104 104),(R u56 (R u52 Z2653 52) 56),(R u56 (R u52 Z2653 52) 56)⟩,Z3632⟩,⟨⟨Z923,Z5732,Z923,Z923⟩,⟨(R u101 Z1899 101),(R Z6922 u70 70),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2939 121),(R (R (R Z7609 u21 21) u85 85) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4090⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4560,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z1365 27),Z6210,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2263 108),(R (R (R Z7098 u21 21) u71 71) u85 85),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3219⟩,⟨⟨(R u27 Z518 27),Z5083,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1525,(R Z6628 u104 104),Z1525,Z1525⟩,⟨Z2438,Z7255,Z2438,Z2438⟩,Z3376⟩,⟨⟨Z744,Z5398,Z744,Z744⟩,⟨Z1755,(R Z6833 u68 68),Z1755,Z1755⟩,⟨(R u101 Z2729 101),(R (R Z7496 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3696⟩,⟨⟨(R u91 Z971 91),Z5774,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1973 37),(R (R (R Z6962 u21 21) u70 70) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2974 121),Z7721,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4202⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4598,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u27 Z1396 27),(R Z6371 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2291 37),(R Z7140 u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3265⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5120,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u27 Z1554 27),(R (R Z6728 u68 68) u70 70),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2525 121),Z7284,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3443⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5452,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1801,(R (R Z6860 u68 68) u104 104),Z1801,Z1801⟩,⟨(R u56 Z2807 56),(R Z7544 u104 104),(R u56 Z2807 56),(R u56 Z2807 56)⟩,Z3803⟩,⟨⟨Z1114,(R Z5962 u68 68),Z1114,Z1114⟩,⟨Z2112,(R Z7000 u70 70),Z2112,Z2112⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7760,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4464,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 Z1238 88),(R (R (R Z6052 u21 21) u70 70) u85 85),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2162,(R Z7035 u70 70),Z2162,Z2162⟩,⟨Z3155,(R Z7807 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R u65 Z434 65),Z4676,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1483,(R (R Z6439 u21 21) u85 85),Z1483,Z1483⟩,⟨(R Z2354 u38 38),(R Z7180 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3294⟩,⟨⟨Z669,Z5175,Z669,Z669⟩,⟨Z1606,(R (R Z6756 u68 68) u104 104),Z1606,Z1606⟩,⟨(R u52 Z2597 52),Z7343,(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3577⟩,⟨⟨Z898,Z5635,Z898,Z898⟩,⟨(R u37 Z1885 37),(R (R Z6898 u70 70) u71 71),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 (R u52 Z2871 52) 56),(R (R Z7591 u21 21) u85 85),(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4524,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1329,(R Z6126 u71 71),Z1329,Z1329⟩,⟨Z2222,(R Z7065 u71 71),Z2222,Z2222⟩,Z3197⟩,⟨⟨Z488,Z4981,Z488,Z488⟩,⟨Z1509,Z6584,Z1509,Z1509⟩,⟨Z2409,(R (R Z7221 u21 21) u85 85),Z2409,Z2409⟩,Z3331⟩,⟨⟨Z703,Z5347,Z703,Z703⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6797 u68 68),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u56 (R u52 Z2658 52) 56),(R Z7376 u104 104),(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩,Z3639⟩,⟨⟨Z930,Z5750,Z930,Z930⟩,⟨(R u101 Z1904 101),(R Z6927 u70 70),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2943 121),(R (R Z7620 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4110⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4566,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1380 91),Z6223,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2267 108),(R (R (R Z7105 u21 21) u71 71) u85 85),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3240⟩,⟨⟨(R u91 Z544 91),Z5091,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1533,Z6703,Z1533,Z1533⟩,⟨(R u108 Z2462 108),Z7262,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3384⟩,⟨⟨(R u80 Z754 80),Z5403,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1762,(R (R Z6840 u68 68) u104 104),Z1762,Z1762⟩,⟨(R u101 Z2740 101),Z7522,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3716⟩,⟨⟨Z985,Z5800,Z985,Z985⟩,⟨(R u101 Z1998 101),(R (R (R Z6968 u21 21) u70 70) u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2978 121),Z7735,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4218⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4616,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1400 27),Z6396,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2311 101),(R (R Z7146 u71 71) u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u56 Z3269 56)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5129,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u27 Z1564 27),(R (R Z6732 u68 68) u71 71),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2544 52),Z7291,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3477⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5464,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1814,(R Z6871 u68 68),Z1814,Z1814⟩,⟨(R u56 Z2815 56),Z7556,(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3833⟩,⟨⟨(R u88 Z1134 88),(R (R (R Z5977 u21 21) u68 68) u85 85),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2135,(R Z7006 u70 70),Z2135,Z2135⟩,⟨(R u108 Z3094 108),Z7768,(R u108 Z3094 108),(R u108 Z3094 108)⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4474,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6072 u70 70) u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2193 u44 44),(R Z7042 u71 71),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3174,(R Z7815 u104 104),Z3174,Z3174⟩⟩,⟨⟨(R u65 Z447 65),Z4688,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1496,Z6493,Z1496,Z1496⟩,⟨Z2377,Z7187,Z2377,Z2377⟩,Z3302⟩,⟨⟨Z677,Z5184,Z677,Z677⟩,⟨(R (R Z1630 u16 16) u24 24),(R Z6762 u68 68),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨Z2639,Z7351,Z2639,Z2639⟩,Z3596⟩,⟨⟨Z906,Z5667,Z906,Z906⟩,⟨(R u101 Z1891 101),(R Z6906 u70 70),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2917 57),(R (R (R Z7597 u21 21) u85 85) u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4054⟩⟩,⟨⟨⟨Z35,Z4542,Z35,Z35⟩,⟨Z1347,(R Z6164 u71 71),Z1347,Z1347⟩,⟨(R u108 Z2253 108),(R Z7086 u71 71),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3201⟩,⟨⟨Z504,Z5039,Z504,Z504⟩,⟨Z1513,(R Z6606 u104 104),Z1513,Z1513⟩,⟨Z2429,Z7238,Z2429,Z2429⟩,Z3341⟩,⟨⟨(R u80 Z710 80),Z5373,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z6809 u21 21) u68 68) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u56 (R u52 Z2664 52) 56),Z7395,(R u56 (R u52 Z2664 52) 56),(R u56 (R u52 Z2664 52) 56)⟩,Z3645⟩,⟨⟨Z934,Z5756,Z934,Z934⟩,⟨Z1958,(R (R (R Z6946 u21 21) u70 70) u85 85),Z1958,Z1958⟩,⟨(R u57 Z2947 57),(R (R Z7625 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4578,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1384 91),(R (R Z6241 u21 21) u85 85),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2271 108),(R Z7122 u71 71),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3252⟩,⟨⟨(R u91 Z554 91),Z5095,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1544,(R (R Z6715 u68 68) u70 70),Z1544,Z1544⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z7267 u104 104),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3403⟩,⟨⟨Z766,Z5416,Z766,Z766⟩,⟨Z1786,(R Z6846 u68 68),Z1786,Z1786⟩,⟨Z2796,Z7528,Z2796,Z2796⟩,Z3742⟩,⟨⟨Z1003,Z5850,Z1003,Z1003⟩,⟨(R u57 Z2076 57),(R Z6983 u70 70),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2982 121),(R Z7742 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4270⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4630,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1422 91),(R (R Z6408 u21 21) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2320 101),(R Z7160 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3274⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z5138,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u27 Z1571 27),(R (R Z6739 u68 68) u71 71),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2573,(R Z7312 u104 104),Z2573,Z2573⟩,Z3527⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z5492,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u52 Z1821 52),(R Z6876 u68 68),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2852,Z7565,Z2852,Z2852⟩,Z3843⟩,⟨⟨Z1148,(R Z5988 u68 68),Z1148,Z1148⟩,⟨(R u108 Z2145 108),(R (R Z7011 u70 70) u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z3106 57),(R Z7774 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4486,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6092 u70 70),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2198 108),(R Z7051 u71 71),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3182,Z7836,Z3182,Z3182⟩⟩,⟨⟨Z463,Z4722,Z463,Z463⟩,⟨Z1501,Z6536,Z1501,Z1501⟩,⟨Z2381,Z7209,Z2381,Z2381⟩,(R Z3314 u120 120)⟩,⟨⟨Z681,Z5237,Z681,Z681⟩,⟨(R u80 Z1642 80),(R Z6769 u68 68),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2645 u116 116),Z7365,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3615⟩,⟨⟨Z913,Z5710,Z913,Z913⟩,⟨(R u101 Z1895 101),(R Z6914 u70 70),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2932 121),(R (R Z7603 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4080⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4550,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1355,Z6192,Z1355,Z1355⟩,⟨(R u108 Z2258 108),(R Z7092 u71 71),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3206⟩,⟨⟨Z509,Z5070,Z509,Z509⟩,⟨Z1517,(R Z6622 u104 104),Z1517,Z1517⟩,⟨Z2433,Z7248,Z2433,Z2433⟩,Z3359⟩,⟨⟨Z724,Z5379,Z724,Z724⟩,⟨(R Z1734 u38 38),(R (R (R Z6815 u21 21) u68 68) u85 85),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u37 Z2703 37),(R (R Z7491 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3689⟩,⟨⟨(R u27 Z947 27),Z5769,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 Z1962 37),(R Z6956 u70 70),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2955 57),(R (R Z7632 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4150⟩⟩,⟨⟨⟨Z161,Z4586,Z161,Z161⟩,⟨(R u91 Z1389 91),(R Z6263 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2275 108),(R Z7132 u71 71),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3260⟩,⟨⟨Z560,Z5112,Z560,Z560⟩,⟨Z1550,(R (R Z6722 u68 68) u70 70),Z1550,Z1550⟩,⟨(R u80 Z2477 80),Z7278,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3434⟩,⟨⟨(R u80 Z807 80),Z5436,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1796,(R Z6851 u68 68),Z1796,Z1796⟩,⟨(R Z2802 u120 120),Z7537,(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3750⟩,⟨⟨(R u88 Z1026 88),Z5887,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u121 Z2100 121),(R Z6995 u70 70),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7747 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z4292⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4646,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1428 91),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2333,(R Z7165 u71 71),Z2333,Z2333⟩,(R u56 Z3279 56)⟩,⟨⟨Z640,Z5145,Z640,Z640⟩,⟨(R u91 Z1586 91),(R (R Z6746 u68 68) u71 71),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2585,Z7319,Z2585,Z2585⟩,Z3540⟩,⟨⟨(R u1 Z833 1),Z5596,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u52 Z1828 52),(R Z6883 u68 68),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2856 u120 120),(R (R (R Z7580 u21 21) u85 85) u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3861⟩,⟨⟨(R u88 Z1181 88),(R Z5996 u68 68),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u108 Z2154 108),(R Z7022 u70 70),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z3132 121),Z7788,(R u121 Z3132 121),(R u121 Z3132 121)⟩,Z4430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4450,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1232 88),(R Z6020 u68 68),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u108 Z2159 108),(R Z7029 u70 70),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z3143 121),(R Z7803 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4668,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1469 u21 21),(R (R Z6429 u21 21) u85 85),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2350 u38 38),Z7174,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u56 Z3284 56)⟩,⟨⟨Z665,Z5163,Z665,Z665⟩,⟨(R u91 Z1597 91),(R Z6753 u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2591 u116 116),(R (R Z7326 u21 21) u85 85),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3572⟩,⟨⟨Z883,Z5612,Z883,Z883⟩,⟨(R u108 Z1846 108),(R (R (R Z6893 u70 70) u71 71) u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 (R u52 Z2864 52) 56),(R (R Z7587 u21 21) u85 85),(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4518,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1323,(R Z6114 u71 71),Z1323,Z1323⟩,⟨Z2207,(R Z7059 u71 71),Z2207,Z2207⟩,⟨Z3192,Z7848,Z3192,Z3192⟩⟩,⟨⟨Z478,Z4906,Z478,Z478⟩,⟨Z1506,(R Z6570 u104 104),Z1506,Z1506⟩,⟨Z2401,(R (R Z7216 u21 21) u85 85),Z2401,Z2401⟩,Z3321⟩,⟨⟨(R u80 Z698 80),Z5317,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z6778 u68 68),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u56 (R u52 Z2654 52) 56),(R Z7372 u104 104),(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩,Z3633⟩,⟨⟨Z924,Z5735,Z924,Z924⟩,⟨(R u101 Z1901 101),(R Z6923 u70 70),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2940 121),(R (R (R Z7610 u21 21) u85 85) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4094⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4561,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z1377 27),Z6212,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2264 108),(R (R (R (R Z7099 u21 21) u71 71) u85 85) u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3233⟩,⟨⟨(R u27 Z522 27),Z5085,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1526,Z6668,Z1526,Z1526⟩,⟨Z2443,Z7256,Z2443,Z2443⟩,Z3378⟩,⟨⟨(R Z747 u16 16),Z5400,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1759,(R Z6836 u68 68),Z1759,Z1759⟩,⟨(R u101 Z2732 101),(R (R Z7498 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3706⟩,⟨⟨(R u91 Z977 91),Z5776,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1974 37),(R (R (R (R Z6963 u21 21) u70 70) u85 85) u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2975 121),Z7724,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4210⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4602,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u27 Z1397 27),(R Z6372 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2304 101),(R Z7142 u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u56 Z3266 56)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5125,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1558 27),(R (R Z6729 u68 68) u70 70),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2529 121),Z7285,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3446⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z5454,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1811,(R (R Z6861 u68 68) u104 104),Z1811,Z1811⟩,⟨(R u56 Z2810 56),(R Z7545 u104 104),(R u56 Z2810 56),(R u56 Z2810 56)⟩,Z3816⟩,⟨⟨Z1115,(R Z5963 u68 68),Z1115,Z1115⟩,⟨Z2117,(R (R Z7001 u70 70) u104 104),Z2117,Z2117⟩,⟨Z3052,Z7761,Z3052,Z3052⟩,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4466,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R Z6062 u70 70),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2168,(R Z7036 u70 70),Z2168,Z2168⟩,⟨Z3158,(R Z7809 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z437 65),Z4682,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1489,(R (R Z6441 u21 21) u85 85),Z1489,Z1489⟩,⟨(R Z2355 u38 38),Z7182,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3296⟩,⟨⟨Z670,Z5176,Z670,Z670⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6758 u68 68),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u52 Z2600 52),Z7344,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3578⟩,⟨⟨Z901,Z5636,Z901,Z901⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6899 u70 70) u71 71),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u56 Z2873 56),(R (R Z7594 u21 21) u85 85),(R u56 Z2873 56),(R u56 Z2873 56)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4526,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1330,(R Z6128 u71 71),Z1330,Z1330⟩,⟨(R u108 Z2250 108),(R (R (R Z7082 u21 21) u71 71) u85 85),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3198⟩,⟨⟨Z491,Z5002,Z491,Z491⟩,⟨Z1510,Z6592,Z1510,Z1510⟩,⟨Z2417,(R (R Z7224 u21 21) u85 85),Z2417,Z2417⟩,Z3333⟩,⟨⟨Z704,Z5363,Z704,Z704⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6798 u68 68) u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 (R u52 Z2659 52) 56),Z7383,(R u56 (R u52 Z2659 52) 56),(R u56 (R u52 Z2659 52) 56)⟩,Z3641⟩,⟨⟨Z931,Z5751,Z931,Z931⟩,⟨(R u101 Z1936 101),(R Z6929 u70 70),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2944 121),(R (R Z7621 u21 21) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4114⟩⟩,⟨⟨⟨Z88,Z4568,Z88,Z88⟩,⟨(R u91 Z1381 91),Z6224,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2268 108),(R (R (R Z7106 u21 21) u71 71) u85 85),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3245⟩,⟨⟨(R u91 Z546 91),Z5092,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1538,Z6712,Z1538,Z1538⟩,⟨Z2464,Z7263,Z2464,Z2464⟩,Z3385⟩,⟨⟨(R u80 Z757 80),Z5405,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1763,(R Z6842 u68 68),Z1763,Z1763⟩,⟨Z2753,(R Z7523 u104 104),Z2753,Z2753⟩,Z3719⟩,⟨⟨Z989,Z5816,Z989,Z989⟩,⟨(R (R Z2009 u71 71) u104 104),(R (R (R Z6969 u21 21) u70 70) u85 85),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R u121 Z2979 121),Z7736,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4226⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4618,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1402 27),Z6399,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2313 101),(R (R Z7149 u71 71) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3270⟩,⟨⟨(R u80 Z592 80),Z5131,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u27 Z1565 27),(R (R (R (R Z6735 u21 21) u68 68) u71 71) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2553 52),Z7292,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3483⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5466,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1817,(R Z6872 u68 68),Z1817,Z1817⟩,⟨Z2847,Z7558,Z2847,Z2847⟩,Z3835⟩,⟨⟨(R u88 Z1136 88),(R (R (R Z5978 u21 21) u68 68) u85 85),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2136,(R Z7007 u70 70),Z2136,Z2136⟩,⟨(R u108 Z3097 108),(R Z7770 u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4476,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6084 u70 70),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2194 u44 44),(R Z7043 u71 71),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3178,(R Z7816 u104 104),Z3178,Z3178⟩⟩,⟨⟨(R u65 Z450 65),Z4698,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1498 u85 85),Z6495,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2378,Z7204,Z2378,Z2378⟩,Z3303⟩,⟨⟨Z678,Z5190,Z678,Z678⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z6763 u68 68),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R Z2641 u116 116),(R Z7354 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3603⟩,⟨⟨Z907,Z5670,Z907,Z907⟩,⟨(R u101 Z1892 101),(R Z6907 u70 70),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2924 57),(R (R Z7599 u21 21) u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z4062⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4544,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1350,(R (R Z6181 u21 21) u85 85),Z1350,Z1350⟩,⟨(R u108 Z2254 108),(R (R Z7087 u71 71) u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3202⟩,⟨⟨Z506,Z5040,Z506,Z506⟩,⟨Z1514,(R Z6607 u104 104),Z1514,Z1514⟩,⟨Z2430,Z7239,Z2430,Z2430⟩,Z3351⟩,⟨⟨(R u80 Z713 80),Z5375,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R (R Z6810 u21 21) u68 68) u85 85) u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 (R u52 Z2665 52) 56),Z7396,(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩,Z3661⟩,⟨⟨Z935,Z5758,Z935,Z935⟩,⟨(R u37 Z1959 37),(R Z6948 u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2950 57),(R (R Z7626 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4144⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4580,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1385 91),(R (R Z6242 u21 21) u85 85),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2272 108),(R Z7125 u71 71),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3257⟩,⟨⟨(R u91 Z555 91),Z5099,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1545,(R (R (R (R Z6718 u21 21) u68 68) u70 70) u85 85),Z1545,Z1545⟩,⟨(R u80 Z2471 80),(R Z7269 u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3415⟩,⟨⟨(R Z776 u71 71),Z5431,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1787,(R Z6847 u68 68),Z1787,Z1787⟩,⟨Z2797,Z7529,Z2797,Z2797⟩,Z3743⟩,⟨⟨(R u52 Z1005 52),Z5851,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z2086,(R Z6986 u70 70),Z2086,Z2086⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7743 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4274⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4638,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z1423 91),(R (R Z6410 u21 21) u85 85),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2322 101),(R Z7161 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u56 Z3275 56)⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z5139,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u27 Z1572 27),(R (R Z6742 u68 68) u71 71),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2574,Z7315,Z2574,Z2574⟩,Z3531⟩,⟨⟨(R u80 Z822 80),Z5569,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1822,(R Z6877 u68 68),Z1822,Z1822⟩,⟨(R Z2853 u120 120),Z7566,(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3854⟩,⟨⟨Z1167,(R Z5990 u68 68),Z1167,Z1167⟩,⟨(R u108 Z2147 108),(R (R Z7013 u70 70) u104 104),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z3110 57),(R Z7775 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩,Z4390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4502,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6096 u70 70),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2200 108),(R Z7054 u71 71),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z3184,Z7840,Z3184,Z3184⟩⟩,⟨⟨Z466,Z4724,Z466,Z466⟩,⟨Z1502,(R Z6538 u104 104),Z1502,Z1502⟩,⟨Z2382,Z7210,Z2382,Z2382⟩,(R Z3315 u120 120)⟩,⟨⟨Z688,Z5258,Z688,Z688⟩,⟨(R u88 Z1643 88),(R Z6770 u68 68),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u56 (R u52 Z2648 52) 56),Z7367,(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩,Z3616⟩,⟨⟨Z918,Z5712,Z918,Z918⟩,⟨(R u101 Z1896 101),(R Z6915 u70 70),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2934 121),(R (R Z7604 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4082⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4554,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1356,(R Z6201 u104 104),Z1356,Z1356⟩,⟨(R u108 Z2259 108),(R Z7094 u71 71),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3207⟩,⟨⟨Z510,Z5071,Z510,Z510⟩,⟨Z1518,(R Z6624 u104 104),Z1518,Z1518⟩,⟨Z2434,(R Z7249 u104 104),Z2434,Z2434⟩,Z3372⟩,⟨⟨Z738,Z5381,Z738,Z738⟩,⟨(R Z1735 u38 38),(R (R (R Z6816 u21 21) u68 68) u85 85),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u37 Z2706 37),(R (R Z7492 u21 21) u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3690⟩,⟨⟨(R u27 Z951 27),Z5771,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u37 Z1969 37),(R Z6957 u70 70),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2956 57),Z7688,(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4152⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4588,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1393 91),Z6292,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2276,(R Z7134 u71 71),Z2276,Z2276⟩,Z3262⟩,⟨⟨Z565,Z5115,Z565,Z565⟩,⟨Z1551,(R (R (R Z6723 u68 68) u70 70) u104 104),Z1551,Z1551⟩,⟨(R u108 (R u80 Z2480 80) 108),Z7280,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,Z3437⟩,⟨⟨(R u80 Z809 80),Z5441,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1797,(R Z6855 u68 68),Z1797,Z1797⟩,⟨(R Z2803 u120 120),Z7538,(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3756⟩,⟨⟨(R (R Z1039 u68 68) u116 116),Z5899,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R u121 Z2102 121),(R Z6996 u70 70),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7754,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z4296⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4650,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1429 91),(R (R (R Z6419 u21 21) u85 85) u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2341,(R Z7166 u71 71),Z2341,Z2341⟩,Z3280⟩,⟨⟨Z642,Z5147,Z642,Z642⟩,⟨(R u91 Z1590 91),(R (R Z6747 u68 68) u71 71),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2586,(R (R Z7321 u21 21) u85 85),Z2586,Z2586⟩,Z3542⟩,⟨⟨(R u1 Z840 1),Z5601,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u52 Z1830 52),(R (R (R (R Z6888 u21 21) u70 70) u71 71) u85 85),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2857 u120 120),(R (R Z7582 u21 21) u85 85),(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3866⟩,⟨⟨(R u88 Z1183 88),(R (R Z5997 u68 68) u104 104),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u108 Z2155 108),(R Z7024 u70 70),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z3136 121),Z7789,(R u121 Z3136 121),(R u121 Z3136 121)⟩,Z4432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4458,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 (R u72 Z1233 72) 88),(R (R Z6032 u70 70) u71 71),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2160,(R Z7030 u70 70),Z2160,Z2160⟩,⟨(R u121 Z3144 121),(R Z7805 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u1 Z415 1),Z4670,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1470,(R (R Z6437 u21 21) u85 85),Z1470,Z1470⟩,⟨(R Z2351 u38 38),Z7177,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3291⟩,⟨⟨Z666,Z5170,Z666,Z666⟩,⟨(R u91 Z1598 91),(R Z6754 u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2593 u116 116),(R (R Z7329 u21 21) u85 85),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3574⟩,⟨⟨Z887,Z5615,Z887,Z887⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R Z6895 u70 70) u71 71),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u56 (R u52 Z2865 52) 56),(R (R Z7588 u21 21) u85 85),(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4520,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1324,(R (R (R Z6117 u21 21) u71 71) u85 85),Z1324,Z1324⟩,⟨Z2211,(R (R Z7060 u71 71) u104 104),Z2211,Z2211⟩,⟨Z3193,Z7852,Z3193,Z3193⟩⟩,⟨⟨Z480,Z4918,Z480,Z480⟩,⟨Z1507,(R Z6572 u104 104),Z1507,Z1507⟩,⟨Z2403,(R (R Z7217 u21 21) u85 85),Z2403,Z2403⟩,Z3322⟩,⟨⟨(R u80 Z700 80),Z5322,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u80 Z1651 80),(R (R (R Z6793 u21 21) u68 68) u85 85),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u52 Z2656 52),(R Z7374 u104 104),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3635⟩,⟨⟨Z925,Z5736,Z925,Z925⟩,⟨(R u101 Z1902 101),(R (R Z6924 u70 70) u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2941 121),(R (R (R Z7611 u21 21) u85 85) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4562,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1378 91),Z6216,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2265 108),(R (R (R Z7101 u21 21) u71 71) u85 85),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3234⟩,⟨⟨(R u27 Z531 27),Z5089,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1527,Z6670,Z1527,Z1527⟩,⟨Z2449,Z7259,Z2449,Z2449⟩,Z3380⟩,⟨⟨(R u80 Z751 80),Z5401,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1760,(R Z6837 u68 68),Z1760,Z1760⟩,⟨(R u101 Z2734 101),Z7512,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3708⟩,⟨⟨(R u91 Z980 91),Z5780,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1995 101),(R (R (R Z6965 u21 21) u70 70) u85 85),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2976 121),Z7731,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4214⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4610,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z1398 27),Z6380,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2307 101),(R Z7143 u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3267⟩,⟨⟨(R Z589 u44 44),Z5127,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1559 27),(R (R Z6730 u68 68) u70 70),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2537,Z7286,Z2537,Z2537⟩,Z3463⟩,⟨⟨(R u80 Z815 80),Z5457,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1812,(R (R Z6862 u68 68) u104 104),Z1812,Z1812⟩,⟨(R u56 Z2811 56),Z7554,(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3823⟩,⟨⟨(R (R Z1117 u21 21) u24 24),(R Z5964 u68 68),(R (R Z1117 u21 21) u24 24),(R (R Z1117 u21 21) u24 24)⟩,⟨Z2122,(R Z7003 u70 70),Z2122,Z2122⟩,⟨(R Z3075 u44 44),Z7762,(R Z3075 u44 44),(R Z3075 u44 44)⟩,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4468,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u88 Z1249 88) u120 120),(R Z6064 u70 70),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z2170,(R Z7037 u71 71),Z2170,Z2170⟩,⟨Z3161,(R Z7810 u104 104),Z3161,Z3161⟩⟩,⟨⟨(R u65 Z441 65),Z4684,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1494 u85 85),(R (R Z6442 u21 21) u85 85),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2374,Z7185,Z2374,Z2374⟩,Z3297⟩,⟨⟨Z671,Z5177,Z671,Z671⟩,⟨(R Z1628 u24 24),(R Z6759 u68 68),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u52 Z2604 52),Z7347,(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3589⟩,⟨⟨Z904,Z5637,Z904,Z904⟩,⟨(R u101 Z1889 101),(R (R Z6900 u70 70) u71 71),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 (R u52 Z2876 52) 56),(R (R Z7595 u21 21) u85 85),(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4528,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1331,(R Z6136 u71 71),Z1331,Z1331⟩,⟨(R u108 Z2251 108),(R Z7084 u71 71),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3199⟩,⟨⟨Z495,Z5010,Z495,Z495⟩,⟨Z1511,Z6596,Z1511,Z1511⟩,⟨Z2418,(R (R Z7225 u21 21) u85 85),Z2418,Z2418⟩,Z3337⟩,⟨⟨Z707,Z5366,Z707,Z707⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R Z6807 u21 21) u68 68) u85 85),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u56 (R u52 Z2660 52) 56),Z7387,(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩,Z3642⟩,⟨⟨Z932,Z5752,Z932,Z932⟩,⟨(R u101 Z1937 101),(R Z6930 u70 70),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2945 121),(R (R Z7622 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4570,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1382 91),Z6230,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2269 108),(R Z7118 u71 71),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3246⟩,⟨⟨(R u91 Z548 91),Z5093,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1539,(R (R (R Z6713 u68 68) u70 70) u71 71),Z1539,Z1539⟩,⟨(R u80 Z2465 80),Z7264,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3386⟩,⟨⟨(R u80 Z760 80),Z5409,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1765,(R Z6843 u68 68),Z1765,Z1765⟩,⟨(R Z2778 u38 38),Z7525,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3722⟩,⟨⟨Z992,Z5821,Z992,Z992⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R (R Z6970 u21 21) u70 70) u85 85),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2980 121),Z7739,(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4234⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4622,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u27 Z1404 27),(R (R Z6405 u21 21) u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2316 101),(R (R Z7151 u71 71) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u56 Z3272 56)⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z5135,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u27 Z1566 27),(R (R Z6737 u68 68) u71 71),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2554 52),Z7309,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3491⟩,⟨⟨(R u80 Z819 80),Z5468,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1818,(R Z6873 u68 68),Z1818,Z1818⟩,⟨Z2849,Z7559,Z2849,Z2849⟩,Z3839⟩,⟨⟨Z1139,(R (R (R Z5980 u21 21) u68 68) u85 85),Z1139,Z1139⟩,⟨(R Z2140 u44 44),(R Z7008 u70 70),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R Z3100 u116 116),(R Z7771 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩,Z4368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4478,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6089 u70 70),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2195 u44 44),(R (R Z7045 u71 71) u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3180,(R Z7817 u104 104),Z3180,Z3180⟩⟩,⟨⟨Z455,Z4700,Z455,Z455⟩,⟨(R Z1499 u85 85),Z6512,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2379,Z7205,Z2379,Z2379⟩,(R Z3311 u120 120)⟩,⟨⟨Z679,Z5191,Z679,Z679⟩,⟨(R (R Z1632 u16 16) u24 24),(R (R (R Z6766 u21 21) u68 68) u85 85),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R Z2642 u116 116),Z7361,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3613⟩,⟨⟨Z909,Z5708,Z909,Z909⟩,⟨(R u101 Z1893 101),(R (R Z6909 u70 70) u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 Z2929 57),(R (R Z7600 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4070⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4546,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1352,(R (R Z6182 u21 21) u85 85),Z1352,Z1352⟩,⟨(R u108 Z2255 108),(R Z7089 u71 71),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3204⟩,⟨⟨Z507,Z5058,Z507,Z507⟩,⟨Z1515,(R Z6618 u104 104),Z1515,Z1515⟩,⟨Z2431,Z7242,Z2431,Z2431⟩,Z3352⟩,⟨⟨Z716,Z5376,Z716,Z716⟩,⟨Z1712,(R (R (R Z6812 u21 21) u68 68) u85 85),Z1712,Z1712⟩,⟨(R u56 (R u52 Z2666 52) 56),Z7397,(R u56 (R u52 Z2666 52) 56),(R u56 (R u52 Z2666 52) 56)⟩,Z3663⟩,⟨⟨(R u27 Z941 27),Z5760,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1960 37),(R Z6950 u70 70),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2952 57),(R (R Z7630 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4147⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4582,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1387 91),(R Z6261 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2273 108),(R (R Z7129 u71 71) u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3258⟩,⟨⟨(R u91 Z557 91),Z5100,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1547,(R (R Z6720 u68 68) u70 70),Z1547,Z1547⟩,⟨(R u108 Z2473 108),(R Z7270 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3432⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5432,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1788,(R (R Z6848 u68 68) u104 104),Z1788,Z1788⟩,⟨(R Z2800 u120 120),Z7530,(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3746⟩,⟨⟨(R u52 Z1009 52),Z5854,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u121 Z2093 121),(R Z6992 u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7745 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z4276⟩⟩,⟨⟨⟨Z317,Z4642,Z317,Z317⟩,⟨(R u91 Z1424 91),(R (R Z6413 u21 21) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2329,(R Z7162 u71 71),Z2329,Z2329⟩,Z3276⟩,⟨⟨Z621,Z5140,Z621,Z621⟩,⟨(R u91 Z1580 91),(R (R Z6743 u68 68) u71 71),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2577,Z7317,Z2577,Z2577⟩,Z3538⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5587,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u52 Z1824 52),(R Z6881 u68 68),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2854 u120 120),(R (R Z7578 u21 21) u85 85),(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3858⟩,⟨⟨Z1168,(R Z5992 u68 68),Z1168,Z1168⟩,⟨Z2148,(R (R Z7014 u70 70) u104 104),Z2148,Z2148⟩,⟨(R u57 Z3112 57),Z7782,(R u57 Z3112 57),(R u57 Z3112 57)⟩,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4510,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6100 u70 70),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2201 108),(R (R (R Z7055 u21 21) u71 71) u85 85),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3186,Z7842,Z3186,Z3186⟩⟩,⟨⟨Z471,Z4726,Z471,Z471⟩,⟨Z1503,(R Z6540 u104 104),Z1503,Z1503⟩,⟨Z2388,Z7212,Z2388,Z2388⟩,(R Z3316 u120 120)⟩,⟨⟨Z689,Z5266,Z689,Z689⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z6771 u68 68) u104 104),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u52 Z2651 52),Z7368,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3619⟩,⟨⟨Z920,Z5723,Z920,Z920⟩,⟨(R u101 Z1897 101),(R Z6916 u70 70),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2935 121),(R (R (R Z7606 u21 21) u85 85) u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4084⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4556,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1357,(R Z6203 u104 104),Z1357,Z1357⟩,⟨(R u108 Z2260 108),(R (R (R Z7096 u21 21) u71 71) u85 85),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3209⟩,⟨⟨Z511,Z5078,Z511,Z511⟩,⟨Z1519,(R Z6625 u104 104),Z1519,Z1519⟩,⟨Z2435,Z7251,Z2435,Z2435⟩,Z3373⟩,⟨⟨Z739,Z5392,Z739,Z739⟩,⟨(R Z1737 u38 38),(R (R (R Z6817 u21 21) u68 68) u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2708 37),(R (R (R Z7493 u21 21) u85 85) u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3691⟩,⟨⟨(R u27 Z953 27),Z5772,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u37 Z1970 37),(R Z6958 u70 70),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2972,Z7691,Z2972,Z2972⟩,Z4178⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4590,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1394,(R (R Z6350 u21 21) u85 85),Z1394,Z1394⟩,⟨(R u37 Z2278 37),(R Z7136 u71 71),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3263⟩,⟨⟨Z567,Z5116,Z567,Z567⟩,⟨Z1552,(R (R Z6725 u68 68) u70 70),Z1552,Z1552⟩,⟨(R u57 Z2503 57),Z7281,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3439⟩,⟨⟨(R u80 Z810 80),Z5443,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1799,(R (R Z6857 u68 68) u104 104),Z1799,Z1799⟩,⟨(R Z2805 u120 120),(R Z7540 u104 104),(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3758⟩,⟨⟨Z1095,(R (R Z5956 u68 68) u70 70),Z1095,Z1095⟩,⟨(R u121 Z2106 121),(R Z6998 u70 70),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7757,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z4302⟩⟩,⟨⟨⟨(R Z324 u8 8),Z4662,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1430 91),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2342,(R Z7170 u71 71),Z2342,Z2342⟩,(R u56 Z3281 56)⟩,⟨⟨Z643,Z5152,Z643,Z643⟩,⟨(R u91 Z1591 91),(R Z6748 u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2587,(R (R Z7322 u21 21) u85 85),Z2587,Z2587⟩,Z3563⟩,⟨⟨(R Z852 u21 21),Z5606,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1831,(R (R Z6890 u70 70) u71 71),Z1831,Z1831⟩,⟨Z2858,(R (R Z7583 u21 21) u85 85),Z2858,Z2858⟩,Z3868⟩,⟨⟨(R (R Z1200 u71 71) u85 85),(R (R Z5999 u68 68) u104 104),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u108 Z2156 108),(R Z7025 u70 70),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z3137 121),Z7790,(R u121 Z3137 121),(R u121 Z3137 121)⟩,Z4438⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4462,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R (R (R Z6050 u21 21) u70 70) u85 85),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2161,(R Z7034 u70 70),Z2161,Z2161⟩,⟨(R u121 Z3149 121),(R Z7806 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z429,Z4672,Z429,Z429⟩,⟨Z1476,(R (R Z6438 u21 21) u85 85),Z1476,Z1476⟩,⟨(R Z2353 u38 38),Z7178,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3293⟩,⟨⟨Z668,Z5172,Z668,Z668⟩,⟨Z1603,(R Z6755 u68 68),Z1603,Z1603⟩,⟨Z2594,(R (R Z7331 u21 21) u85 85),Z2594,Z2594⟩,Z3575⟩,⟨⟨Z894,Z5616,Z894,Z894⟩,⟨(R u37 Z1879 37),(R (R Z6896 u70 70) u71 71),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 (R u52 Z2870 52) 56),(R (R (R Z7589 u21 21) u85 85) u104 104),(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4522,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1328,(R (R (R Z6118 u21 21) u71 71) u85 85),Z1328,Z1328⟩,⟨Z2214,(R Z7063 u71 71),Z2214,Z2214⟩,Z3195⟩,⟨⟨Z484,Z4919,Z484,Z484⟩,⟨Z1508,Z6580,Z1508,Z1508⟩,⟨Z2406,(R (R (R Z7219 u21 21) u85 85) u104 104),Z2406,Z2406⟩,Z3327⟩,⟨⟨(R u80 Z701 80),Z5342,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R Z6796 u68 68),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u52 Z2657 52),(R Z7375 u104 104),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3637⟩,⟨⟨Z929,Z5737,Z929,Z929⟩,⟨(R u101 Z1903 101),(R Z6926 u70 70),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2942 121),(R (R Z7618 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4564,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z1379 91),Z6221,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2266 108),(R (R (R Z7104 u21 21) u71 71) u85 85),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3239⟩,⟨⟨(R u91 Z541 91),Z5090,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1530,Z6672,Z1530,Z1530⟩,⟨(R (R Z2458 u16 16) u44 44),Z7260,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3382⟩,⟨⟨(R u80 Z753 80),Z5402,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1761,(R Z6839 u68 68),Z1761,Z1761⟩,⟨(R u101 Z2738 101),Z7516,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3715⟩,⟨⟨(R u91 Z982 91),Z5782,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1996 101),(R (R (R Z6966 u21 21) u70 70) u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2977 121),(R Z7733 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4216⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4614,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1399 27),Z6383,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2310 101),(R Z7144 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3268⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5128,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1560 27),(R (R Z6731 u68 68) u71 71),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2541,Z7290,Z2541,Z2541⟩,Z3465⟩,⟨⟨(R u80 Z816 80),Z5462,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1813,(R Z6869 u68 68),Z1813,Z1813⟩,⟨(R u56 Z2813 56),Z7555,(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3830⟩,⟨⟨(R u88 Z1132 88),(R Z5974 u68 68),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2124,(R Z7004 u70 70),Z2124,Z2124⟩,⟨(R u108 Z3090 108),Z7766,(R u108 Z3090 108),(R u108 Z3090 108)⟩,Z4324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4470,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1254,(R Z6068 u70 70),Z1254,Z1254⟩,⟨Z2181,(R Z7039 u71 71),Z2181,Z2181⟩,⟨Z3172,(R Z7811 u104 104),Z3172,Z3172⟩⟩,⟨⟨(R u65 Z443 65),Z4686,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1495 u85 85),(R (R Z6448 u21 21) u85 85),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2376,Z7186,Z2376,Z2376⟩,Z3300⟩,⟨⟨Z676,Z5180,Z676,Z676⟩,⟨(R Z1629 u16 16),(R Z6761 u68 68),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2632,Z7350,Z2632,Z2632⟩,Z3594⟩,⟨⟨Z905,Z5661,Z905,Z905⟩,⟨(R u101 Z1890 101),(R Z6901 u70 70),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2915 57),(R (R Z7596 u21 21) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z4050⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4530,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1344,(R Z6160 u71 71),Z1344,Z1344⟩,⟨(R u108 Z2252 108),(R Z7085 u71 71),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3200⟩,⟨⟨Z497,Z5014,Z497,Z497⟩,⟨Z1512,(R Z6605 u104 104),Z1512,Z1512⟩,⟨Z2427,(R (R Z7226 u21 21) u85 85),Z2427,Z2427⟩,Z3339⟩,⟨⟨(R u80 Z709 80),Z5368,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z6808 u21 21) u68 68) u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2663 52),Z7389,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3644⟩,⟨⟨Z933,Z5754,Z933,Z933⟩,⟨(R u101 Z1939 101),(R Z6931 u70 70),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2946,(R (R Z7624 u21 21) u85 85),Z2946,Z2946⟩,Z4126⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4572,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1383 91),Z6232,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2270 108),(R Z7119 u71 71),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3251⟩,⟨⟨(R u91 Z550 91),Z5094,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1541,(R (R Z6714 u68 68) u70 70),Z1541,Z1541⟩,⟨(R u108 Z2467 108),(R Z7266 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3390⟩,⟨⟨Z763,Z5411,Z763,Z763⟩,⟨Z1773,(R Z6845 u68 68),Z1773,Z1773⟩,⟨Z2784,Z7526,Z2784,Z2784⟩,Z3724⟩,⟨⟨(R u52 Z999 52),Z5840,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u57 Z2067 57),(R Z6982 u70 70),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2981 121),Z7740,(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4242⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4626,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1421 91),(R (R Z6406 u21 21) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2317 101),(R Z7158 u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u56 Z3273 56)⟩,⟨⟨(R u80 Z603 80),Z5136,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u27 Z1570 27),(R (R Z6738 u68 68) u71 71),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2557 52),Z7310,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3495⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z5491,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1819,(R Z6875 u68 68),Z1819,Z1819⟩,⟨Z2850,Z7564,Z2850,Z2850⟩,Z3841⟩,⟨⟨(R (R Z1146 u70 70) u85 85),(R Z5986 u68 68),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u108 Z2144 108),(R (R Z7010 u70 70) u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z3105,(R Z7773 u104 104),Z3105,Z3105⟩,Z4384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4482,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6091 u70 70),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2197 108),(R Z7050 u71 71),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3181,Z7835,Z3181,Z3181⟩⟩,⟨⟨Z459,Z4704,Z459,Z459⟩,⟨Z1500,Z6534,Z1500,Z1500⟩,⟨Z2380,(R Z7207 u104 104),Z2380,Z2380⟩,(R Z3312 u120 120)⟩,⟨⟨Z680,Z5192,Z680,Z680⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z6768 u68 68),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R Z2644 u116 116),(R Z7362 u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3614⟩,⟨⟨Z911,Z5709,Z911,Z911⟩,⟨(R u101 Z1894 101),(R Z6911 u70 70),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2931 121),(R (R Z7602 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4078⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4548,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1353,(R (R Z6184 u21 21) u85 85),Z1353,Z1353⟩,⟨(R u108 Z2257 108),(R Z7090 u71 71),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3205⟩,⟨⟨Z508,Z5062,Z508,Z508⟩,⟨Z1516,(R Z6620 u104 104),Z1516,Z1516⟩,⟨Z2432,Z7246,Z2432,Z2432⟩,Z3353⟩,⟨⟨(R Z722 u70 70),Z5377,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1726,(R (R (R Z6813 u21 21) u68 68) u85 85),Z1726,Z1726⟩,⟨Z2700,(R (R Z7490 u21 21) u85 85),Z2700,Z2700⟩,Z3670⟩,⟨⟨(R u27 Z945 27),Z5768,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1961 37),(R (R Z6951 u70 70) u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2953 57),(R (R Z7631 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4148⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4584,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u91 Z1388 91),(R Z6262 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2274 108),(R Z7131 u71 71),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3259⟩,⟨⟨(R u91 Z558 91),Z5101,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1548,(R (R Z6721 u68 68) u70 70),Z1548,Z1548⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z7271 u104 104),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3433⟩,⟨⟨(R u80 Z806 80),Z5433,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1791,(R Z6850 u68 68),Z1791,Z1791⟩,⟨(R Z2801 u120 120),Z7536,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3749⟩,⟨⟨(R u88 Z1016 88),Z5872,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u121 Z2096 121),(R (R Z6993 u70 70) u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7746 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z4286⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4644,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z1427 91),(R (R (R Z6417 u21 21) u85 85) u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2330,(R Z7164 u71 71),Z2330,Z2330⟩,(R u56 Z3278 56)⟩,⟨⟨Z639,Z5141,Z639,Z639⟩,⟨(R u91 Z1584 91),(R (R Z6745 u68 68) u71 71),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2584,Z7318,Z2584,Z2584⟩,Z3539⟩,⟨⟨(R u80 Z826 80),Z5588,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1825,(R Z6882 u68 68),Z1825,Z1825⟩,⟨(R Z2855 u120 120),(R (R Z7579 u21 21) u85 85),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3860⟩,⟨⟨(R (R Z1170 u21 21) u24 24),(R Z5993 u68 68),(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨Z2150,(R (R Z7015 u70 70) u104 104),Z2150,Z2150⟩,⟨(R u57 Z3118 57),Z7786,(R u57 Z3118 57),(R u57 Z3118 57)⟩,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4514,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6102 u71 71),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2203 108),(R Z7057 u71 71),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3187,Z7846,Z3187,Z3187⟩⟩,⟨⟨Z472,Z4728,Z472,Z472⟩,⟨Z1504,Z6564,Z1504,Z1504⟩,⟨Z2389,Z7213,Z2389,Z2389⟩,Z3317⟩,⟨⟨Z690,Z5295,Z690,Z690⟩,⟨(R u88 Z1647 88),(R Z6773 u68 68),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u56 (R u52 Z2652 52) 56),Z7369,(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩,Z3620⟩,⟨⟨Z922,Z5724,Z922,Z922⟩,⟨(R u101 Z1898 101),(R Z6921 u70 70),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2938 121),(R (R (R Z7607 u21 21) u85 85) u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4086⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4558,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z1363 27),(R Z6204 u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2261 108),(R (R (R Z7097 u21 21) u71 71) u85 85),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3211⟩,⟨⟨Z512,Z5082,Z512,Z512⟩,⟨Z1520,(R Z6627 u104 104),Z1520,Z1520⟩,⟨Z2437,Z7252,Z2437,Z2437⟩,Z3375⟩,⟨⟨Z742,Z5394,Z742,Z742⟩,⟨Z1752,(R Z6829 u68 68),Z1752,Z1752⟩,⟨(R Z2722 u21 21),(R (R Z7495 u21 21) u85 85),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3692⟩,⟨⟨(R u27 Z954 27),Z5773,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1971 37),(R (R (R Z6960 u21 21) u70 70) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2973 121),Z7699,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4186⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4594,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u27 Z1395 27),Z6368,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2285 37),(R Z7139 u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3264⟩,⟨⟨Z579,Z5117,Z579,Z579⟩,⟨Z1553,(R (R Z6726 u68 68) u70 70),Z1553,Z1553⟩,⟨(R u121 Z2516 121),Z7282,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3441⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5444,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1800,(R (R Z6858 u68 68) u104 104),Z1800,Z1800⟩,⟨Z2806,(R Z7541 u104 104),Z2806,Z2806⟩,Z3763⟩,⟨⟨Z1112,(R (R Z5960 u68 68) u71 71),Z1112,Z1112⟩,⟨(R u121 Z2109 121),(R Z6999 u70 70),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7758,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z4304⟩⟩,⟨⟨⟨Z326,Z4664,Z326,Z326⟩,⟨Z1446,(R (R Z6425 u21 21) u85 85),Z1446,Z1446⟩,⟨Z2345,(R Z7171 u71 71),Z2345,Z2345⟩,(R u56 Z3282 56)⟩,⟨⟨Z650,Z5154,Z650,Z650⟩,⟨(R u91 Z1592 91),(R Z6750 u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2588 u116 116),(R (R Z7323 u21 21) u85 85),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3564⟩,⟨⟨(R u65 Z859 65),Z5608,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u52 Z1834 52),(R (R Z6891 u70 70) u71 71),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u56 (R u52 Z2860 52) 56),(R (R Z7585 u21 21) u85 85),(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩,Z3874⟩,⟨⟨(R u88 Z1229 88),(R Z6005 u68 68),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u108 Z2157 108),(R Z7026 u70 70),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z3138 121),Z7794,(R u121 Z3138 121),(R u121 Z3138 121)⟩,Z4442⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24592 ok24592)
