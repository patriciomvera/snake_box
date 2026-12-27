import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s17964 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035945575126450262) (lf 57349) (lf 57349)) (node (lf 96218878664867) (lf 9445624753240890982408) (lf 96218878664867) (lf 96218878664867)) (node (lf 121510599237781) (lf 122060286967896) (lf 121510599237781) (lf 121510599237781)) (lf 1153060609606975676)) (node (node (lf 1155211) (lf 136352327729216) (lf 1155211) (lf 1155211)) (node (lf 12953460909) (lf 8559955861018387841038) (lf 12953460909) (lf 12953460909)) (lf 192420910907422) (lf 3211553)) (node (node (lf 119307280507017) (lf 9297996777246626889772) (lf 119307280507017) (lf 119307280507017)) (node (lf 94905178124558541550665770) (lf 130851816718356) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 57731139051561) (lf 3211631)) (node (node (lf 105563922088088) (lf 1704115) (lf 105563922088088) (lf 105563922088088)) (node (lf 106115557105825) (lf 122056797306916) (lf 106115557105825) (lf 106115557105825)) (lf 2056371) (lf 783713205909569566))) (node (node (node (lf 1597603) (lf 94568200896536) (lf 1597603) (lf 1597603)) (node (lf 97318390292645) (lf 130851011411976) (lf 97318390292645) (lf 97318390292645)) (lf 9076770979996205891734) (lf 70926889590849)) (node (node (lf 1204243) (lf 900803493189877784) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 990888684574605326) (lf 103915996881045) (lf 103915996881045)) (lf 14966988961) (lf 3178801)) (node (node (lf 1270031589472165906) (lf 9298023799943902789678) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 33539064504349) (lf 14765211674) (lf 33539064504349) (lf 33539064504349)) (lf 9150634525732254580904) (lf 3187075)) (node (node (lf 95119098552453) (lf 990869992474001416) (lf 95119098552453) (lf 95119098552453)) (node (lf 1468220762355195910) (lf 108863462883376) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 16712114405) (lf 878297596391964716))) (node (node (node (lf 1006706695) (lf 16643981340) (lf 1006706695) (lf 1006706695)) (node (lf 26941189316623) (lf 120957017620512) (lf 26941189316623) (lf 26941189316623)) (lf 14564384981) (lf 3227907)) (node (node (lf 83418980840616371454885892) (lf 7084324430306089467934) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564839) (lf 6493947549655459119124) (lf 1564839) (lf 1564839)) (lf 6778806309) (lf 3350935)) (node (node (lf 18144022454287) (lf 9371909869724328706120) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100905971885) (lf 936857584882204704) (lf 139100905971885) (lf 139100905971885)) (lf 16040911023) (lf 13087703092)) (node (node (lf 15503515811) (lf 7969687068957837836296) (lf 15503515811) (lf 15503515811)) (node (lf 57730333745161) (lf 108864268189756) (lf 57730333745161) (lf 57730333745161)) (lf 2023639) (lf 1135014320159031342))) (node (node (node (lf 22541666164743) (lf 95669054717996) (lf 22541666164743) (lf 22541666164743)) (node (lf 8781442908838841073806) (lf 127557308612712) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 14967087323) (lf 3195157)) (node (node (lf 10671546515) (lf 9298023796645367906344) (lf 10671546515) (lf 10671546515)) (node (lf 8120639513) (lf 7969786154746709934100) (lf 8120639513) (lf 8120639513)) (lf 128108608413863) (lf 3359063)) (node (node (lf 8191075032088930599054) (lf 806241099852414990) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325087) (lf 6494019616045590200356) (lf 12819325087) (lf 12819325087)) (lf 140753462165680) (lf 900827138058944536)) (node (node (lf 128104447385737) (lf 8781415865796572561416) (lf 128104447385737) (lf 128104447385737)) (node (lf 1794243) (lf 8560262136579375169606) (lf 1794243) (lf 1794243)) (lf 16980599019) (lf 1026927930309902400)))) (node (node (node (node (lf 286727) (lf 1117018065000661092) (lf 286727) (lf 286727)) (node (lf 129205167038635) (lf 1153035862943989768) (lf 129205167038635) (lf 129205167038635)) (node (lf 1098997070630109332) (lf 14899970142) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 70927023726687)) (node (node (lf 9463480452) (lf 138551887888456) (lf 9463480452) (lf 9463480452)) (node (lf 1482931) (lf 7969687072256372719630) (lf 1482931) (lf 1482931)) (lf 14967038111) (lf 3195173)) (node (node (lf 119307817394313) (lf 9371846803936382615596) (lf 119307817394313) (lf 119307817394313)) (node (lf 138001394393243) (lf 7969732114849716273178) (lf 138001394393243) (lf 138001394393243)) (lf 15638257893) (lf 3309935)) (node (node (lf 15235063971) (lf 2023644) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595545760) (lf 7969786166841337839658) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 9224480056518695862450) (lf 1144021518340046878))) (node (node (node (lf 2483101701) (lf 105563317338136) (lf 2483101701) (lf 2483101701)) (node (lf 103915460059277) (lf 891794099475628052) (lf 103915460059277) (lf 103915460059277)) (lf 48934106603593) (lf 2105599)) (node (node (lf 14161191059) (lf 8412471985918548705304) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 103363622961166) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 17248788689) (lf 3391797)) (node (node (lf 120409073901723) (lf 9371981913024715604014) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723839311925) (lf 127553684439066) (lf 68723839311925) (lf 68723839311925)) (lf 15772442795) (lf 3416479)) (node (node (lf 8412490009117514285188) (lf 6493920521460625080328) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035937878814244998) (lf 990910677089189936) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16980549845) (lf 954870334929666092))) (node (node (node (lf 4764852231) (lf 95668115193886) (lf 4764852231) (lf 4764852231)) (node (lf 97318524477583) (lf 11007000612) (lf 97318524477583) (lf 97318524477583)) (lf 14564384921) (lf 3178761)) (node (node (lf 954846693886673028) (lf 9150359772062875484200) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 2023591) (lf 8191075026037589147668) (lf 2023591) (lf 2023591)) (lf 134705812644005) (lf 3178821)) (node (node (lf 86441664369572614550798358) (lf 9150620998433449492552) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362592315) (lf 1044949473497514016) (lf 4362592315) (lf 4362592315)) (lf 1144045712696983726) (lf 14228676692)) (node (node (lf 26940786647049) (lf 8560009900915381501960) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107668906183) (lf 122058407919676) (lf 128107668906183) (lf 128107668906183)) (lf 113643749955258445950812216) (lf 963877534721294388))) (node (node (node (lf 9740205152082650513412) (lf 126455380754476) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941189365801) (lf 127558113919080) (lf 26941189365801) (lf 26941189365801)) (lf 14967070875) (lf 3408153)) (node (node (lf 14429642887) (lf 9150485872852442087464) (lf 14429642887) (lf 14429642887)) (node (lf 16711622837) (lf 7969840197942238478356) (lf 16711622837) (lf 16711622837)) (lf 9076843046387410583718) (lf 3277151)) (node (node (lf 1318945) (lf 12013748250) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 990888686051000356) (lf 17114325151) (lf 17114325151)) (lf 140753059315888) (lf 1144021517937393688)) (node (node (lf 6789194545579406164104) (lf 8191147077034557440008) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128657491771530) (lf 127556637229126) (lf 128657491771530) (lf 128657491771530)) (lf 17114816731) (lf 1026930679290298440)))) (node (node (node (node (lf 1204357) (lf 1135033563021803622) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 118756383326216) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 52232775721043) (lf 127558247841886) (lf 52232775721043) (lf 52232775721043)) (lf 9445881521099734106302)) (node (node (lf 148436083138566) (lf 139654620758136) (lf 148436083138566) (lf 148436083138566)) (node (lf 1482805) (lf 7969714093854136991758) (lf 1482805) (lf 1482805)) (lf 1144036915530088606) (lf 3457321)) (node (node (lf 7969714099905612644488) (lf 6862999539014284247086) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9224227824150620029082) (lf 8191147086930162090010) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15638257833) (lf 3539315)) (node (node (lf 55528894308389) (lf 16577839214) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630403) (lf 972891880130543658) (lf 1630403) (lf 1630403)) (lf 8121131093) (lf 878307491728326696))) (node (node (node (lf 303109) (lf 126454038577176) (lf 303109) (lf 303109)) (node (lf 103915460010125) (lf 9933258772) (lf 103915460010125) (lf 103915460010125)) (lf 48934106505241) (lf 17249050873)) (node (node (lf 29139004497941) (lf 9150611964845915668504) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515699) (lf 1044949472289554446) (lf 1515699) (lf 1515699)) (lf 14564335777) (lf 3359031)) (node (node (lf 8043618172539877081226) (lf 7379562422871689527354) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557187765) (lf 90170691190816) (lf 106115557187765) (lf 106115557187765)) (lf 69826438291503) (lf 3383707)) (node (node (lf 1368103) (lf 7969660047360073564168) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 999920075367235632) (lf 7047028807) (lf 7047028807)) (lf 16443416757) (lf 1135014320024813612))) (node (node (node (lf 13355786375) (lf 105564391079976) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971431) (lf 1044938477039059004) (lf 131403384971431) (lf 131403384971431)) (lf 14564368537) (lf 3326217)) (node (node (lf 954862087250813060) (lf 9150368779262130241576) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362543157) (lf 6493992585651732906004) (lf 4362543157) (lf 4362543157)) (lf 134155788370084) (lf 3162439)) (node (node (lf 88521357582479) (lf 806234502379896840) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228341791) (lf 118757993938976) (lf 4228341791) (lf 4228341791)) (lf 17248936145) (lf 15436636262)) (node (node (lf 89464347826477860678582308) (lf 7305649318299359805448) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 119311039013001) (lf 972891882009591878) (lf 119311039013001) (lf 119311039013001)) (lf 9445854497302812360888) (lf 1144021519816441908))) (node (node (node (lf 110512261111941) (lf 105564793733166) (lf 110512261111941) (lf 110512261111941)) (node (lf 1369129474381430828) (lf 1153043559793819742) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 14832853205) (lf 3244315)) (node (node (lf 48930482233365) (lf 9150620980841263448104) (lf 48930482233365) (lf 48930482233365)) (node (lf 12416524441) (lf 972891878654148628) (lf 12416524441) (lf 12416524441)) (lf 66527500755045) (lf 3391845)) (node (node (lf 10625612834976808796184) (lf 806241101731463210) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 70922862567473) (lf 8781541981979301953572) (lf 70922862567473) (lf 70922862567473)) (lf 2007267) (lf 107214463729692)) (node (node (lf 8560118009301034123400) (lf 103363220307976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14430150867) (lf 14899871838) (lf 14430150867) (lf 14430150867)) (lf 9372081034554964132026) (lf 1144024269602144328)))) (node (node (node (node (lf 1335431) (lf 1144052856904466556) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 14765064200) (lf 26941055131685) (lf 26941055131685)) (lf 122610110881991) (lf 2105473)) (node (node (lf 86871016292486) (lf 774702701744455704) (lf 86871016292486) (lf 86871016292486)) (node (lf 93091568025198314593337380) (lf 90169483231246) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14967087265) (lf 3244331)) (node (node (lf 7969822190145161560200) (lf 7084387489496965791790) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35738222026805) (lf 972891879056801818) (lf 35738222026805) (lf 35738222026805)) (lf 16712016073) (lf 3424633)) (node (node (lf 88255274414894044026257412) (lf 9396355080) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1459221260487163908) (lf 8781650071668893925418) (lf 1459221260487163908) (lf 1459221260487163908)) (lf 7852564565) (lf 1035935127954047016))) (node (node (node (lf 10000375941) (lf 11274616860) (lf 10000375941) (lf 10000375941)) (node (lf 846773498580074636) (lf 999883789067599898) (lf 846773498580074636) (lf 846773498580074636)) (lf 66526426865689) (lf 2105593)) (node (node (lf 83417800140907063963435012) (lf 1134999473395925020) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 2023609) (lf 8560262105793049591822) (lf 2023609) (lf 2023609)) (lf 15504023779) (lf 3522871)) (node (node (lf 33537319477269) (lf 9372062987713613070400) (lf 33537319477269) (lf 33537319477269)) (node (lf 139100906021045) (lf 8191147090228696973344) (lf 139100906021045) (lf 139100906021045)) (lf 1648386740300070958) (lf 13087522846)) (node (node (lf 11342766243) (lf 81372987424776) (lf 11342766243) (lf 11342766243)) (node (lf 57729259986953) (lf 127555160834096) (lf 57729259986953) (lf 57729259986953)) (lf 974935) (lf 954870335063883822))) (node (node (node (lf 13355901063) (lf 126455112319016) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 1044943974597197894) (lf 131403384938639) (lf 131403384938639)) (lf 14564270233) (lf 3260687)) (node (node (lf 5838725143) (lf 9297969753449839362088) (lf 5838725143) (lf 5838725143)) (node (lf 4362543145) (lf 90169885884436) (lf 4362543145) (lf 4362543145)) (lf 108203214782563847118798886) (lf 3342663)) (node (node (lf 105014032031887) (lf 12013600776) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575599) (lf 122056528871456) (lf 12953575599) (lf 12953575599)) (lf 17248886961) (lf 107212584484888)) (node (node (lf 97318121824393) (lf 90169080578056) (lf 97318121824393) (lf 97318121824393)) (node (lf 972891882211819656) (lf 1071971073811923014) (lf 972891882211819656) (lf 972891882211819656)) (lf 8523849851) (lf 1144021520219095098))) (node (node (node (lf 900812293645844612) (lf 125356405981236) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 106114751783081) (lf 17181016192) (lf 106114751783081) (lf 106114751783081)) (lf 138553297944788) (lf 3490077)) (node (node (lf 84628054252196339615170568) (lf 7084360466799689891884) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1531963) (lf 14765162516) (lf 1531963) (lf 1531963)) (lf 66527500754985) (lf 3539303)) (node (node (lf 1297071879269613592) (lf 1071960077420576828) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 96716463925156082222497824) (lf 8191327236412815376420) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 2023651) (lf 125357412614172)) (node (node (lf 1342097980676988962) (lf 8191246156226359771144) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 1744981) (lf 15973613678) (lf 1744981) (lf 1744981)) (lf 1711436586065756220) (lf 1117009268907638868))))) (node (node (node (node (node (lf 155653) (lf 1117010368419266646) (lf 155653) (lf 155653)) (node (lf 102816082665643) (lf 972891877848842248) (lf 102816082665643) (lf 102816082665643)) (node (lf 134705007206549) (lf 127557845188696) (lf 134705007206549) (lf 134705007206549)) (lf 1153060609606779068)) (node (node (lf 1171595) (lf 138551351017536) (lf 1171595) (lf 1171595)) (node (lf 12953460905) (lf 81373390077966) (lf 12953460905) (lf 12953460905)) (lf 192422991355934) (lf 3244321)) (node (node (lf 101715094446217) (lf 7379562415175108132908) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558541550665754) (lf 140747421515796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 66527500509225) (lf 3244399)) (node (node (lf 2885984291) (lf 1704055) (lf 2885984291) (lf 2885984291)) (node (lf 106115288670369) (lf 127554355527716) (lf 106115288670369) (lf 106115288670369)) (lf 1859795) (lf 878300893987373086))) (node (node (node (lf 7158066364012550996100) (lf 95667712540696) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 140746616209416) (lf 97318390292621) (lf 97318390292621)) (lf 9076798002144061472918) (lf 17249067261)) (node (node (lf 1812111379) (lf 1026904284635299864) (lf 1812111379) (lf 1812111379)) (node (lf 134702859460757) (lf 8560081961807954444302) (lf 134702859460757) (lf 134702859460757)) (lf 14832836817) (lf 3244337)) (node (node (lf 1270046982769180699) (lf 8412616113201252728878) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 68723570860085) (lf 8560289133987883630618) (lf 68723570860085) (lf 68723570860085)) (lf 16040943843) (lf 3219847)) (node (node (lf 125905692565637) (lf 8559928836122088685576) (lf 125905692565637) (lf 125905692565637)) (node (lf 1468229558448218118) (lf 972891880533196848) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 16712114389) (lf 878300894926897196))) (node (node (node (lf 1543577607) (lf 16912449564) (lf 1543577607) (lf 1543577607)) (node (lf 61026184060943) (lf 999887087602483232) (lf 61026184060943) (lf 61026184060943)) (lf 119311441764505) (lf 3318163)) (node (node (lf 83418980840616371656237060) (lf 8412616104405159706654) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1564823) (lf 990876590349172756) (lf 1564823) (lf 1564823)) (lf 7047258149) (lf 3408193)) (node (node (lf 52229017165851) (lf 8486529204579442917448) (lf 52229017165851) (lf 52229017165851)) (node (lf 864795044787683500) (lf 7969885240535582031904) (lf 864795044787683500) (lf 864795044787683500)) (lf 17114718383) (lf 13087752250)) (node (node (lf 15503581351) (lf 84671522357256) (lf 15503581351) (lf 15503581351)) (node (lf 119311039013063) (lf 13960183868) (lf 119311039013063) (lf 119311039013063)) (lf 2039929) (lf 1144021519413788718))) (node (node (node (lf 40134926082057) (lf 105564659515436) (lf 40134926082057) (lf 40134926082057)) (node (lf 8781505959783715651726) (lf 1704076) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 14832853203) (lf 3227925)) (node (node (lf 14429642899) (lf 9371810772940340330536) (lf 14429642899) (lf 14429642899)) (node (lf 12953526453) (lf 990888684977258516) (lf 12953526453) (lf 12953526453)) (lf 131407143297191) (lf 3211609)) (node (node (lf 8191210140627843104918) (lf 846775145766289422) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325179) (lf 93469494558756) (lf 17114325179) (lf 17114325179)) (lf 130857454665904) (lf 954870333587488792)) (node (node (lf 101716705222793) (lf 936845488643506184) (lf 101716705222793) (lf 101716705222793)) (node (lf 1925315) (lf 8781623065464292442182) (lf 1925315) (lf 1925315)) (lf 16980599003) (lf 1035935129564659776)))) (node (node (node (node (lf 286739) (lf 1135032463510175844) (lf 286739) (lf 286739)) (node (lf 129204361715875) (lf 990910674404835336) (lf 129204361715875) (lf 129204361715875)) (node (lf 1098999269653364884) (lf 15571058792) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 115457138711704186634747966)) (node (node (lf 94567463469188) (lf 139651399532616) (lf 94567463469188) (lf 94567463469188)) (node (lf 1532083) (lf 8559982882616152113166) (lf 1532083) (lf 1532083)) (lf 17114587295) (lf 3227941)) (node (node (lf 119309428072601) (lf 8486529189186280128556) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015911211163) (lf 90170288537626) (lf 105015911211163) (lf 105015911211163)) (lf 136904835916005) (lf 3342703)) (node (node (lf 1351717) (lf 14899634270) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595480224) (lf 8560081977201117233194) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 2007157) (lf 878296496611885096))) (node (node (node (lf 73733) (lf 109961363914776) (lf 73733) (lf 73733)) (node (lf 103915728511141) (lf 120956212314132) (lf 103915728511141) (lf 103915728511141)) (lf 66526426882133) (lf 17249067201)) (node (node (lf 10403111059) (lf 7084333434206809341976) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 990900779202691086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14832771233) (lf 3473717)) (node (node (lf 981871590588432522) (lf 9298276001523035996206) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 68723839311901) (lf 130852219371546) (lf 68723839311901) (lf 68723839311901)) (lf 16846250155) (lf 3441021)) (node (node (lf 8412526037914533249156) (lf 6936642379230459625480) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575395639430) (lf 8191327243009885143088) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16980549813) (lf 1026927928967725100))) (node (node (node (lf 9597689991) (lf 105563719991326) (lf 9597689991) (lf 9597689991)) (node (lf 105015240155279) (lf 11409653802) (lf 105015240155279) (lf 105015240155279)) (lf 119311441666201) (lf 3211529)) (node (node (lf 954862087250813074) (lf 6641611585233067819048) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 2023575) (lf 8560009907512451268628) (lf 2023575) (lf 2023575)) (lf 134155989721314) (lf 3195205)) (node (node (lf 86441664369572614550765582) (lf 9150611997831264501844) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362592303) (lf 13959954464) (lf 4362592303) (lf 4362592303)) (lf 17248936169) (lf 14362894422)) (node (node (lf 57727649128485) (lf 87970057289736) (lf 57727649128485) (lf 57727649128485)) (node (lf 119310502125705) (lf 127555966140476) (lf 119310502125705) (lf 119310502125705)) (lf 113643491687329514818043960) (lf 1026927929504596020))) (node (node (node (lf 79791760605869319544422404) (lf 136350985551916) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 35737416622121) (lf 1802380) (lf 35737416622121) (lf 35737416622121)) (lf 14698569883) (lf 3522841)) (node (node (lf 7895918115861830975622) (lf 9371846801737359360040) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526441) (lf 103364025614356) (lf 12953526441) (lf 12953526441)) (lf 9076870068535266164902) (lf 3318163)) (node (node (lf 18144022470681) (lf 12013797408) (lf 18144022470681) (lf 18144022470681)) (node (lf 1581121) (lf 96768029491236) (lf 1581121) (lf 1581121)) (lf 111830139851395718072385586) (lf 107212987154460)) (node (node (lf 8560118009301034123428) (lf 8560081958509419560968) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1712329) (lf 1044953874765250648) (lf 1712329) (lf 1712329)) (lf 17114816699) (lf 1035937878545055816)))) (node (node (node (node (lf 1335429) (lf 1144040762276560998) (lf 1335429) (lf 1335429)) (node (lf 8633913990596238000266) (lf 8781623031379431981064) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 52232775721031) (lf 140752387571806) (lf 52232775721031) (lf 52232775721031)) (lf 9445881521099733975230)) (node (node (lf 148437156880390) (lf 139654889193596) (lf 148437156880390) (lf 148437156880390)) (node (lf 31339638464533) (lf 8560009904213916385294) (lf 31339638464533) (lf 31339638464533)) (lf 14967087321) (lf 3522857)) (node (node (lf 7969822190145161576596) (lf 7084360467899201519662) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224218816401005428890) (lf 96767358402586) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 16712016101) (lf 3252619)) (node (node (lf 55528894341157) (lf 17181335680) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728707) (lf 13960036394) (lf 1728707) (lf 1728707)) (lf 8121131061) (lf 900827139132686376))) (node (node (node (lf 9463472261) (lf 136349643374616) (lf 9463472261) (lf 9463472261)) (node (lf 846773498580123812) (lf 738675010679635994) (lf 846773498580123812) (lf 846773498580123812)) (lf 66526426882073) (lf 2105597)) (node (node (lf 46731190542357) (lf 810740295393411100) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564857) (lf 13959806990) (lf 1564857) (lf 1564857)) (lf 1153043565163249824) (lf 3408183)) (node (node (lf 18143888236565) (lf 9150449853951027707962) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115557187757) (lf 93469226123296) (lf 106115557187757) (lf 106115557187757)) (lf 201219084509286) (lf 3408255)) (node (node (lf 3154452519) (lf 990873291008933896) (lf 3154452519) (lf 3154452519)) (node (lf 4899528713) (lf 14765391920) (lf 4899528713) (lf 4899528713)) (lf 991351) (lf 878300895061114926))) (node (node (node (lf 10134610055) (lf 109962437656616) (lf 10134610055) (lf 10134610055)) (node (lf 105015105904783) (lf 12617613372) (lf 105015105904783) (lf 105015105904783)) (lf 119311307448473) (lf 3162383)) (node (node (lf 1237015) (lf 9297942731852075089960) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 936838892378947604) (lf 3825639465) (lf 3825639465)) (lf 134155989721252) (lf 3227975)) (node (node (lf 105014166282383) (lf 806241099449761800) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341883) (lf 8781623044573571514400) (lf 8523341883) (lf 8523341883)) (lf 17248936113) (lf 16644595832)) (node (node (lf 89464347826474012186542088) (lf 936838891573641224) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 128107132035209) (lf 999913479773864006) (lf 128107132035209) (lf 128107132035209)) (lf 9445854497302812229816) (lf 900827140340645946))) (node (node (node (lf 110512261243017) (lf 109962840309806) (lf 110512261243017) (lf 110512261243017)) (node (lf 1369129474381430824) (lf 15570403432) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 16980353243) (lf 3277083)) (node (node (lf 48929945329673) (lf 9298194933431208296488) (lf 48929945329673) (lf 48929945329673)) (node (lf 16711622825) (lf 13959856148) (lf 16711622825) (lf 16711622825)) (lf 57731273498697) (lf 3457381)) (node (node (lf 1297054836638056472) (lf 12013879338) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 70922862567457) (lf 972891879727890468) (lf 70922862567457) (lf 70922862567457)) (lf 2007251) (lf 109964249595932)) (node (node (lf 8560118009301034107016) (lf 936857583271591944) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14698602707) (lf 15570960488) (lf 14698602707) (lf 14698602707)) (lf 2072701) (lf 963886881576763476)))) (node (node (node (node (lf 1597575) (lf 10200776728) (lf 1597575) (lf 1597575)) (node (lf 33538393350187) (lf 1071977666720940040) (lf 33538393350187) (lf 33538393350187)) (lf 119311441649815) (lf 70927023841401)) (node (node (lf 95667109314694) (lf 783709901133414424) (lf 95667109314694) (lf 95667109314694)) (node (lf 93091568025198314593337364) (lf 936842190511226894) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14967054545) (lf 3260715)) (node (node (lf 1269787) (lf 9150422825756193669166) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 13959905306) (lf 35738222026781) (lf 35738222026781)) (lf 16712016041) (lf 3449251)) (node (node (lf 95119098552483) (lf 5460875831733246869512) (lf 95119098552483) (lf 95119098552483)) (node (lf 1630279) (lf 127554758180906) (lf 1630279) (lf 1630279)) (lf 7852564533) (lf 1116999921246863400))) (node (node (node (lf 11074117765) (lf 11543085084) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 1044919785341386778) (lf 1433647) (lf 1433647)) (lf 66526426767385) (lf 2105537)) (node (node (lf 83418980732527781374738436) (lf 810743593928343580) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564851) (lf 118756785979406) (lf 1564851) (lf 1564851)) (lf 15772459235) (lf 3359035)) (node (node (lf 10478020867438799962132) (lf 9372081002112122585152) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 106115557138605) (lf 8560081971703559094304) (lf 106115557138605) (lf 106115557138605)) (lf 17114718443) (lf 13087604776)) (node (node (lf 11745435815) (lf 8781316786604770230280) (lf 11745435815) (lf 11745435815)) (node (lf 7047159881) (lf 8781695110963702595632) (lf 7047159881) (lf 7047159881)) (lf 2040055) (lf 1026927929101942830))) (node (node (node (lf 13356032135) (lf 136350717116456) (lf 13356032135) (lf 13356032135)) (node (lf 131404458745999) (lf 13288702022) (lf 131404458745999) (lf 131404458745999)) (lf 16711884953) (lf 3293455)) (node (node (lf 10671562903) (lf 7084387486198430908456) (lf 10671562903) (lf 10671562903)) (node (lf 4362543129) (lf 6494019607249497178132) (lf 4362543129) (lf 4362543129)) (lf 108203214782563847118569510) (lf 3293523)) (node (node (lf 122606218076303) (lf 98418102992944) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575583) (lf 127554087092256) (lf 12953575583) (lf 12953575583)) (lf 15638077617) (lf 878297595049787416)) (node (node (lf 128104447402121) (lf 6494019600652427411464) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044949476249747592) (lf 1153035867104739398) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 8389615675) (lf 900827140743299136))) (node (node (node (lf 7379454317793297612932) (lf 125356808634426) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879702697) (lf 1153052355886841966) (lf 11879702697) (lf 11879702697)) (lf 1826911) (lf 3359007)) (node (node (lf 84122774184073) (lf 9150395803058917769260) (lf 84122774184073) (lf 84122774184073)) (node (lf 33539064422427) (lf 122055723565076) (lf 33539064422427) (lf 33539064422427)) (lf 57731273269289) (lf 3178857)) (node (node (lf 10805829785) (lf 1112516664597741638) (lf 10805829785) (lf 10805829785)) (node (lf 96718788228421268288241696) (lf 118758262374436) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 2023603) (lf 136352529055772)) (node (node (lf 1342104577880981547) (lf 8560181037701221892104) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 5973385237) (lf 17181573248) (lf 5973385237) (lf 5973385237)) (lf 139105067049149) (lf 1135023667417153620))))) (node (node (node (node (node (lf 286725) (lf 1144031966183538774) (lf 286725) (lf 286725)) (node (lf 129204361732267) (lf 1044949471886901256) (lf 129204361732267) (lf 129204361732267)) (node (lf 1098999269854716114) (lf 130856380121176) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1153060609204125884)) (node (node (lf 1269899) (lf 139650862661696) (lf 1269899) (lf 1269899)) (node (lf 434227) (lf 9445399576558056931342) (lf 434227) (lf 434227)) (lf 1576329145188270110) (lf 3277089)) (node (node (lf 119307280490633) (lf 9298023798844391161900) (lf 119307280490633) (lf 119307280490633)) (node (lf 105016045559979) (lf 7969714100451206758426) (lf 105016045559979) (lf 105016045559979)) (lf 13282196222757368004680) (lf 3260783)) (node (node (lf 11208532131) (lf 2023632) (lf 11208532131) (lf 11208532131)) (node (lf 7121298999747529801888) (lf 130852890460196) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1859763) (lf 900827138461597726))) (node (node (node (lf 1089541) (lf 98966247473176) (lf 1089541) (lf 1089541)) (node (lf 103915460059301) (lf 9445804897225986129928) (lf 103915460059301) (lf 103915460059301)) (lf 9076798001593970114710) (lf 17249067261)) (node (node (lf 10134659219) (lf 8412426949922274918424) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 96766553096206) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 17248788697) (lf 3309873)) (node (node (lf 1270046982634954770) (lf 9150620984139798331438) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 68723570860061) (lf 122056126218266) (lf 68723570860061) (lf 68723570860061)) (lf 16846282987) (lf 3375485)) (node (node (lf 6641602578041397330052) (lf 78074452492296) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044231) (lf 1044949474571255856) (lf 127008023044231) (lf 127008023044231)) (lf 16712114357) (lf 878304193461829676))) (node (node (node (lf 2617319431) (lf 17046683676) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810447) (lf 1044923083876270112) (lf 61026049810447) (lf 61026049810447)) (lf 14564384969) (lf 3547567)) (node (node (lf 117110136316053) (lf 8412490009113151242280) (lf 117110136316053) (lf 117110136316053)) (node (lf 2023615) (lf 6493974571253223391252) (lf 2023615) (lf 2023615)) (lf 13134604255219359170596) (lf 3522881)) (node (node (lf 52229017165839) (lf 9150611991234194735176) (lf 52229017165839) (lf 52229017165839)) (node (lf 1135012671898730676) (lf 108862389141536) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 131407411994799) (lf 13087801408)) (node (node (lf 8486285992611741450374) (lf 7305631303900850290696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107132035271) (lf 118759872987196) (lf 128107132035271) (lf 128107132035271)) (lf 70926621024345) (lf 900827139937992756))) (node (node (node (lf 9740061028098481635332) (lf 109962706092076) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8781505959783715618958) (lf 1044953870201847896) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14832853147) (lf 3277077)) (node (node (lf 10671546503) (lf 8412616109902717845544) (lf 10671546503) (lf 10671546503)) (node (lf 12416622761) (lf 8191147083631627206676) (lf 12416622761) (lf 12416622761)) (lf 9076870068535266394310) (lf 3277145)) (node (node (lf 8191210140627843104910) (lf 12013649934) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819226783) (lf 936845490522554404) (lf 12819226783) (lf 12819226783)) (lf 140753461969072) (lf 1026927927625547800)) (node (node (lf 128104984289417) (lf 7969786148149640167432) (lf 128104984289417) (lf 128104984289417)) (node (lf 1925339) (lf 9445705852119044259910) (lf 1925339) (lf 1925339)) (lf 16980598971) (lf 954873085252239432)))) (node (node (node (node (lf 1161947396767268868) (lf 1144039662764933220) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 129205167055019) (lf 8191327221019652587528) (lf 129205167055019) (lf 129205167055019)) (node (lf 1098999269854716052) (lf 15973711982) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 140203773386943)) (node (node (lf 11543879818) (lf 126459138850916) (lf 11543879818) (lf 11543879818)) (node (lf 1466531) (lf 84671925010446) (lf 1466531) (lf 1466531)) (lf 122610245099679) (lf 3260709)) (node (node (lf 119309428007049) (lf 9150611975841031946284) (lf 119309428007049) (lf 119309428007049)) (node (lf 7010609527555859234970) (lf 93468823470106) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16712016103) (lf 3482023)) (node (node (lf 29140078370853) (lf 15570722920) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445602264933327044768) (lf 96768432144426) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 8389599349) (lf 878297596123529256))) (node (node (node (lf 2483200005) (lf 116558433779736) (lf 2483200005) (lf 2483200005)) (node (lf 97318390243469) (lf 999880490532716564) (lf 97318390243469) (lf 97318390243469)) (lf 48934106603545) (lf 17249067201)) (node (node (lf 7748434236364146507923) (lf 8412616101106624823320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 108861181181966) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 17248788641) (lf 3506485)) (node (node (lf 981886983952621706) (lf 9150449850652492824628) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 68723570810925) (lf 140747824168986) (lf 68723570810925) (lf 68723570810925)) (lf 1126030764498763946) (lf 3539325)) (node (node (lf 8412526040113556504708) (lf 7305577260705321746440) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 8560262124484747264048) (lf 1646665) (lf 1646665)) (lf 16443547861) (lf 1035935128222482476))) (node (node (node (lf 10134560903) (lf 109961766567966) (lf 10134560903) (lf 10134560903)) (node (lf 131403519221903) (lf 11812306992) (lf 131403519221903) (lf 131403519221903)) (lf 14564368585) (lf 3227913)) (node (node (lf 7822230218758660702340) (lf 7084333443002902364200) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361316282518) (lf 87970862596116) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1099005867797004452) (lf 3260741)) (node (node (lf 88521357615247) (lf 9150621006130030886998) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592287) (lf 8191327234213792120864) (lf 4362592287) (lf 4362592287)) (lf 16040927441) (lf 15301959780)) (node (node (lf 57727112224777) (lf 6493992579054663139336) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 130854501072956) (lf 128106595147913) (lf 128106595147913)) (lf 136905641238745) (lf 1035935128759353396))) (node (node (node (lf 9740205152083657170950) (lf 138550008840236) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11215908654132681343016) (lf 1044957168736731230) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 16846119067) (lf 3162395)) (node (node (lf 1253401) (lf 8486529186987256873000) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 990900779605344276) (lf 12953526425) (lf 12953526425)) (lf 9076870067985174806694) (lf 3342687)) (node (node (lf 35736342749213) (lf 16577200160) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356162593) (lf 103365099356196) (lf 35738356162593) (lf 35738356162593)) (lf 2023669) (lf 107213926793244)) (node (node (lf 8560081976655523119240) (lf 96766150443016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5839167571) (lf 14497218648) (lf 5839167571) (lf 5839167571)) (lf 16846250171) (lf 1117002671837872200)))) (node (node (node (node (lf 1597573) (lf 1135043458626453624) (lf 1597573) (lf 1597573)) (node (lf 8633913991695749628042) (lf 9445705818034183798792) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 103367511432038939215151126) (lf 9445804944504986124382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9445881518900173848766)) (node (node (lf 148437157003279) (lf 711652306021744664) (lf 148437157003279) (lf 148437157003279)) (node (lf 33538661720085) (lf 87970459942926) (lf 33538661720085) (lf 33538661720085)) (lf 14967087313) (lf 3162411)) (node (node (lf 7969822186296669536392) (lf 9150395804158429397038) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9224227823600260169882) (lf 103364428267546) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15638241481) (lf 3375481)) (node (node (lf 88253503491431971867082756) (lf 972854494453497864) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1859779) (lf 14765342762) (lf 1859779) (lf 1859779)) (lf 8389566565) (lf 954870334661230632))) (node (node (node (lf 10000343173) (lf 138548666662936) (lf 10000343173) (lf 10000343173)) (node (lf 792728653582860428) (lf 891797398010511386) (lf 792728653582860428) (lf 792728653582860428)) (lf 66526426865737) (lf 17249050817)) (node (node (lf 46732801155093) (lf 837761893560287260) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515687) (lf 990910674807488526) (lf 1515687) (lf 1515687)) (lf 1153043564894748832) (lf 3424567)) (node (node (lf 33537319477275) (lf 9371810782835944980538) (lf 33537319477275) (lf 33537319477275)) (node (lf 139101174472891) (lf 7305703374689027883040) (lf 139101174472891) (lf 139101174472891)) (lf 201218077802542) (lf 13087473688)) (node (node (lf 6912548903) (lf 8191020976244990836744) (lf 6912548903) (lf 6912548903)) (node (lf 57730333745223) (lf 1071977669405294640) (lf 57730333745223) (lf 57730333745223)) (lf 1040503) (lf 878307492130979886))) (node (node (node (lf 11208351879) (lf 116559507521576) (lf 11208351879) (lf 11208351879)) (node (lf 131404458746027) (lf 114362497990726) (lf 131404458746027) (lf 131404458746027)) (lf 136903762026649) (lf 3211535)) (node (node (lf 2080579607) (lf 6862999535715749363752) (lf 2080579607) (lf 2080579607)) (node (lf 3825639449) (lf 7969732111551181389844) (lf 3825639449) (lf 3825639449)) (lf 1892455) (lf 3260743)) (node (node (lf 122606352326799) (lf 1044933528968298504) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341855) (lf 14765260832) (lf 8523341855) (lf 8523341855)) (lf 16040730801) (lf 16913031292)) (node (node (lf 89464347826477860678582280) (lf 7969732104954111623176) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107668906121) (lf 1044949476047650886) (lf 128107668906121) (lf 128107668906121)) (lf 9187586568371679461560) (lf 1116999922454822970))) (node (node (node (lf 756688309476966532) (lf 126455514972206) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1369129474381414440) (lf 1153049057351958632) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 139103053766869) (lf 3293467)) (node (node (lf 48930482233353) (lf 7379481350381815316524) (lf 48930482233353) (lf 48930482233353)) (node (lf 16711622809) (lf 118757188632596) (lf 16711622809) (lf 16711622809)) (lf 57731273498665) (lf 3359079)) (node (node (lf 1297071879269629980) (lf 891811144321777712) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 35737953509409) (lf 13959987236) (lf 35737953509409) (lf 35737953509409)) (lf 2007219) (lf 116561319460892)) (node (node (lf 1400875) (lf 7969885227341442498568) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 1071984268622545000) (lf 14430134419) (lf 14430134419)) (lf 14020102025499227619388) (lf 1026937276360065108)))) (node (node (node (node (lf 1335443) (lf 86871619387416) (lf 1335443) (lf 1335443)) (node (lf 33538124898341) (lf 122054918258696) (lf 33538124898341) (lf 33538124898341)) (lf 9076798002144061571270) (lf 70927023841345)) (node (node (lf 95668115988618) (lf 810731499300290584) (lf 95668115988618) (lf 95668115988618)) (node (lf 93091568007182266614972436) (lf 93468018163726) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 14967054497) (lf 3309867)) (node (node (lf 32437673631771) (lf 9297996778346138517550) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311931) (lf 8191327230915257237530) (lf 68723839311931) (lf 68723839311931)) (lf 15638012073) (lf 3473785)) (node (node (lf 99517413499043) (lf 6051171642093026263048) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687899719) (lf 103365904662576) (lf 56630687899719) (lf 56630687899719)) (lf 7852433461) (lf 1135014319756378152))) (node (node (node (lf 11074183301) (lf 12885426204) (lf 11074183301) (lf 11074183301)) (node (lf 26941189349391) (lf 10335911962) (lf 26941189349391) (lf 26941189349391)) (lf 12691760790363645214744) (lf 3162371)) (node (node (lf 83418980840616371656237074) (lf 864790088797028380) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1466535) (lf 14765113358) (lf 1466535) (lf 1466535)) (lf 15772475619) (lf 3440955)) (node (node (lf 1279055281669775380) (lf 8486466154184659615816) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 139101174472885) (lf 96767761055776) (lf 139101174472885) (lf 139101174472885)) (lf 16040943791) (lf 13087637548)) (node (node (lf 11342766215) (lf 9445399573259522048008) (lf 11342766215) (lf 11342766215)) (node (lf 5973286921) (lf 130853695766576) (lf 5973286921) (lf 5973286921)) (lf 2089207) (lf 1035935128356700206))) (node (node (node (lf 7305658333200028598407) (lf 138549740404776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7010555477762724118670) (lf 1153030365654286406) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 136903761928345) (lf 3326223)) (node (node (lf 10268893319) (lf 9297996775047603634216) (lf 10268893319) (lf 10268893319)) (node (lf 8120705081) (lf 936842190913880084) (lf 8120705081) (lf 8120705081)) (lf 128108608643271) (lf 3391829)) (node (node (lf 122608365592719) (lf 1466508) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114341567) (lf 130852622024736) (lf 17114341567) (lf 17114341567)) (lf 17248690353) (lf 878300893584719896)) (node (node (lf 97318121808009) (lf 936842190108573704) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769480) (lf 990910678565584966) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8523833403) (lf 954870336271843392))) (node (node (node (lf 900812294652502150) (lf 109964048269376) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12953460911) (lf 6051198666989325418510) (lf 12953460911) (lf 12953460911)) (lf 69825364418591) (lf 3490079)) (node (node (lf 119307280507029) (lf 9297969755648862617644) (lf 119307280507029) (lf 119307280507029)) (node (lf 34638576050203) (lf 8781650059574266019860) (lf 34638576050203) (lf 34638576050203)) (lf 66527500738633) (lf 3211625)) (node (node (lf 12953329823) (lf 13289021510) (lf 12953329823) (lf 12953329823)) (node (lf 106115691421857) (lf 8781623046772594769956) (lf 106115691421857) (lf 106115691421857)) (lf 2056419) (lf 138551552344092)) (node (node (lf 1342104577746755618) (lf 108860778528776) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 12544308436063486623764) (lf 1044956074325377112) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 139104664395965) (lf 1144030866671910996))))) (node (node (node (node (node (lf 155655) (lf 1035953271707844708) (lf 155655) (lf 155655)) (node (lf 102815948431523) (lf 13959757832) (lf 102815948431523) (lf 102815948431523)) (node (lf 990910679573217428) (lf 140751984918616) (lf 990910679573217428) (lf 990910679573217428)) (lf 2089087)) (node (node (lf 1400971) (lf 136352864600136) (lf 1400971) (lf 1400971)) (node (lf 483379) (lf 6051225688587089690638) (lf 483379) (lf 483379)) (lf 17114587351) (lf 3178789)) (node (node (lf 119309428007061) (lf 8486403088396713525292) (lf 119309428007061) (lf 119309428007061)) (node (lf 103916399583387) (lf 87971265249306) (lf 103916399583387) (lf 103916399583387)) (lf 13282128667113555558440) (lf 3285391)) (node (node (lf 11476967587) (lf 1802419) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933595545776) (lf 936845490925207594) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1728691) (lf 1116999920575774750))) (node (node (node (lf 1409359877) (lf 102264782405656) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 9530605582) (lf 95119232770189) (lf 95119232770189)) (lf 1777753) (lf 141304359002305)) (node (node (lf 10403094675) (lf 7822176175558769311768) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 8560136005003482988558) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14832836769) (lf 3375413)) (node (node (lf 1270046982769172498) (lf 9298194936729743179822) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 35738221977629) (lf 8781650062872800903194) (lf 35738221977629) (lf 35738221977629)) (lf 16040943787) (lf 3391869)) (node (node (lf 8412526040113757855906) (lf 6051198663690790535176) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 963880284776317062) (lf 13960085552) (lf 963880284776317062) (lf 963880284776317062)) (lf 16980549861) (lf 900827139401121836))) (node (node (node (lf 4764803079) (lf 94568603549726) (lf 4764803079) (lf 4764803079)) (node (lf 97318524510351) (lf 10738565152) (lf 97318524510351) (lf 97318524510351)) (lf 16711885015) (lf 3383707)) (node (node (lf 810731505810817156) (lf 8486276985408123666472) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1368215) (lf 7305631310497920057364) (lf 1368215) (lf 1368215)) (lf 128108474425509) (lf 3547567)) (node (node (lf 52228882915343) (lf 9371972920119112007752) (lf 52228882915343) (lf 52228882915343)) (node (lf 1135012671898681516) (lf 972891879459455008) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 140203773452463) (lf 13423370312)) (node (node (lf 1384489) (lf 7969714090555602108424) (lf 1384489) (lf 1384489)) (node (lf 114912455614601) (lf 14765490236) (lf 114912455614601) (lf 114912455614601)) (lf 113643749955258445950943288) (lf 954870335466537012))) (node (node (node (lf 9740205143286557491204) (lf 125355869110316) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1450033) (lf 14496661592) (lf 1450033) (lf 1450033)) (lf 16846151899) (lf 3375385)) (node (node (lf 14429708439) (lf 8486403086197690269736) (lf 14429708439) (lf 14429708439)) (node (lf 12416622745) (lf 96766955749396) (lf 12416622745) (lf 12416622745)) (lf 9076870068535266394278) (lf 3211615)) (node (node (lf 8191210140627843072142) (lf 12013699092) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325167) (lf 7969786163542802956324) (lf 17114325167) (lf 17114325167)) (lf 1153052362061512880) (lf 1116999920173121560)) (node (node (lf 128105521160329) (lf 990888684171952136) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925259) (lf 14765572166) (lf 1925259) (lf 1925259)) (lf 17114816747) (lf 963880284506996808)))) (node (node (node (node (lf 1106053) (lf 1117019164512288870) (lf 1106053) (lf 1106053)) (node (lf 6862972516324592599178) (lf 8560262102494514708488) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1761367) (lf 17181671552) (lf 1761367) (lf 1761367)) (lf 9445881521099734106334)) (node (node (lf 1171471) (lf 138555109113976) (lf 1171471) (lf 1171471)) (node (lf 1466515) (lf 9445426598155821203470) (lf 1466515) (lf 1466515)) (lf 140202699612319) (lf 3309861)) (node (node (lf 6789122479188201341064) (lf 9150620983040286703660) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9224227824150620029098) (lf 7969786158045244817434) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15638257865) (lf 3391859)) (node (node (lf 55528357437477) (lf 15973376110) (lf 55528357437477) (lf 55528357437477)) (node (lf 9445602263833815416992) (lf 103365502009386) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 8121131109) (lf 878300894658461736))) (node (node (node (lf 172037) (lf 125354526933016) (lf 172037) (lf 172037)) (node (lf 103915728511117) (lf 1044916486806503444) (lf 103915728511117) (lf 103915728511117)) (lf 66526426882121) (lf 17249050873)) (node (node (lf 1220629) (lf 8412670144302153367576) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123072213014) (lf 972891878251495438) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 17248755921) (lf 3522869)) (node (node (lf 981886983751221386) (lf 9371810779537410097204) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570810909) (lf 7969732118148251156512) (lf 68723570810909) (lf 68723570810909)) (lf 1957999) (lf 3359103)) (node (node (lf 8412526040113757855876) (lf 936830095480487944) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973286983) (lf 118759067680816) (lf 5973286983) (lf 5973286983)) (lf 16443547829) (lf 1116999921515298860))) (node (node (node (lf 11208302727) (lf 94569274638376) (lf 11208302727) (lf 11208302727)) (node (lf 96218744414351) (lf 120958896668732) (lf 96218744414351) (lf 96218744414351)) (lf 16711885013) (lf 3260681)) (node (node (lf 954862087049461892) (lf 8412499016312405999656) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515577) (lf 8781370836397368541204) (lf 1515577) (lf 1515577)) (lf 127558718603428) (lf 3293509)) (node (node (lf 105014166282395) (lf 9150621013826612281444) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523358271) (lf 8560262115688654241824) (lf 8523358271) (lf 8523358271)) (lf 16040927409) (lf 15302418532)) (node (node (lf 57727649128457) (lf 6936714436824497684488) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668971721) (lf 140750105870396) (lf 128107668971721) (lf 128107668971721)) (lf 9445854497302812360920) (lf 1116999922052169780))) (node (node (node (lf 9740205152083657170948) (lf 139649520484396) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1369121227842879528) (lf 14899314782) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 9224371956933029675162) (lf 3195163)) (node (node (lf 18143619751945) (lf 9150611973642008690728) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711688377) (lf 8560181044298291658772) (lf 16711688377) (lf 16711688377)) (lf 1908841) (lf 3514795)) (node (node (lf 35736342732825) (lf 12013830180) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738221944865) (lf 108862657576996) (lf 35738221944865) (lf 35738221944865)) (lf 2056437) (lf 107214061027356)) (node (node (lf 8560118005452542083208) (lf 7969840191345168711688) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1522263958689046546) (lf 1802448) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 16846119099) (lf 1135017070347386952)))) (node (node (node (node (lf 1204359) (lf 1144050657881211000) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 1044956068956667912) (lf 1417261) (lf 1417261)) (node (lf 103367511405016791359471638) (lf 130857453863016) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 9408965512754617893054)) (node (node (lf 1215997190170861574) (lf 756688302966538264) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 64324987297813) (lf 7969732108252646506510) (lf 64324987297813) (lf 64324987297813)) (lf 17248805085) (lf 3195179)) (node (node (lf 7969822190145161576584) (lf 9297969756748374245422) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548349) (lf 108861986488346) (lf 1548349) (lf 1548349)) (lf 15638241449) (lf 3408249)) (node (node (lf 88255274378863047984037892) (lf 1044912088491556872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6778691657) (lf 122057199960106) (lf 6778691657) (lf 6778691657)) (lf 8389566517) (lf 1026927928699289640))) (node (node (node (lf 11074084997) (lf 139648178307096) (lf 11074084997) (lf 11074084997)) (node (lf 846773498580123788) (lf 120956614967322) (lf 846773498580123788) (lf 846773498580123788)) (lf 48933972287513) (lf 17249050817)) (node (node (lf 46732801187861) (lf 864783491727163420) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515671) (lf 8191327224318187470862) (lf 1515671) (lf 1515671)) (lf 6913040483) (lf 3506487)) (node (node (lf 33537051025429) (lf 9371981922920320254016) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399665325) (lf 7969786161343779700768) (lf 103916399665325) (lf 103916399665325)) (lf 201219084509230) (lf 1597468)) (node (node (lf 6912598055) (lf 8559955857719852957704) (lf 6912598055) (lf 6912598055)) (node (lf 48933166964745) (lf 122057602613296) (lf 48933166964745) (lf 48933166964745)) (lf 974951) (lf 900827139535339566))) (node (node (node (lf 13355835527) (lf 125355600674856) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971407) (lf 972886380559138886) (lf 131403384971407) (lf 131403384971407)) (lf 16711885001) (lf 3244303)) (node (node (lf 5838675991) (lf 7084360464600666636328) (lf 5838675991) (lf 5838675991)) (node (lf 8120639541) (lf 990882087907393556) (lf 8120639541) (lf 8120639541)) (lf 61029942616135) (lf 3293511)) (node (node (lf 87421577519247) (lf 1112516660436992008) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575611) (lf 1153042461624369184) (lf 12953575611) (lf 12953575611)) (lf 17248886993) (lf 17047249022)) (node (node (lf 128104447402149) (lf 990882087102087176) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044953874766045382) (lf 13960265798) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 9445854497302006923448) (lf 1135014320964337722))) (node (node (node (lf 900803497552822404) (lf 116560312827956) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11879702701) (lf 15973056622) (lf 11879702701) (lf 11879702701)) (lf 16980353237) (lf 3326235)) (node (node (lf 84628054252200188107210772) (lf 6862999537914772619308) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9150449853405299277976) (lf 8781623037976501747732) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 66527500755017) (lf 3457383)) (node (node (lf 1297071879269629976) (lf 12013928496) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 70922862469153) (lf 990910676283883556) (lf 70922862469153) (lf 70922862469153)) (lf 2056439) (lf 117660831105052)) (node (node (lf 32438747504683) (lf 990900778800037896) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698569875) (lf 1153049061915361384) (lf 14698569875) (lf 14698569875)) (lf 14020102025499227619388) (lf 1035944475614822484)))) (node (node (node (node (lf 1597587) (lf 92369177608216) (lf 1597587) (lf 1597587)) (node (lf 33538393350181) (lf 127552476479496) (lf 33538393350181) (lf 33538393350181)) (lf 9076798002144061571222) (lf 70927023808577)) (node (node (lf 783713206178758790) (lf 864774695634042904) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973625493) (lf 936845489046159374) (lf 101716973625493) (lf 101716973625493)) (lf 17248805073) (lf 3326251)) (node (node (lf 32437539397651) (lf 8486367060699206123566) (lf 32437539397651) (lf 32437539397651)) (node (lf 33539064504365) (lf 118757591285786) (lf 33539064504365) (lf 33539064504365)) (lf 136904835670185) (lf 3539321)) (node (node (lf 99517413531813) (lf 936826796945555464) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468229559387750471) (lf 990900781484392496) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 16980582645) (lf 1144021519011135528))) (node (node (node (lf 1105927) (lf 14227767324) (lf 1105927) (lf 1105927)) (node (lf 61026184060971) (lf 114359947853856) (lf 61026184060971) (lf 61026184060971)) (lf 12691900403601361141784) (lf 3195139)) (node (node (lf 83418980840614172431630340) (lf 864793387331960860) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466519) (lf 127552879132686) (lf 1466519) (lf 1466519)) (lf 15504007331) (lf 3506491)) (node (node (lf 1302559) (lf 9150548940839411433544) (lf 1302559) (lf 1302559)) (node (lf 139101174472877) (lf 103364830920736) (lf 139101174472877) (lf 139101174472877)) (lf 17114718439) (lf 13087653934)) (node (node (lf 15503532199) (lf 6051225685288554807304) (lf 15503532199) (lf 15503532199)) (node (lf 7047028745) (lf 140749300564016) (lf 7047028745) (lf 7047028745)) (lf 2023655) (lf 1116999921649516590))) (node (node (node (lf 1122313) (lf 139649252048936) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715651750) (lf 14765654156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 9150562459341049888920) (lf 3178773)) (node (node (lf 14429659287) (lf 9150449844055423057960) (lf 14429659287) (lf 14429659287)) (node (lf 8120639529) (lf 7969759133148945661972) (lf 8120639529) (lf 8120639529)) (lf 131407277777095) (lf 3539285)) (node (node (lf 7010483411371519295630) (lf 2023564) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325103) (lf 140748226822176) (lf 12819325103) (lf 12819325103)) (lf 140753462165712) (lf 878307490654584856)) (node (node (lf 101716168319113) (lf 93467615510536) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044953874766045320) (lf 8191327255104513048646) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 17114833147) (lf 963877535526600768))) (node (node (node (lf 900812294652502148) (lf 125357211287616) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879686313) (lf 990873291411587086) (lf 11879686313) (lf 11879686313)) (lf 192422991355990) (lf 3178785)) (node (node (lf 119307817394327) (lf 7084387488397454164012) (lf 119307817394327) (lf 119307817394327)) (node (lf 67623924883483) (lf 127553281785876) (lf 67623924883483) (lf 67623924883483)) (lf 66527500738601) (lf 3309929)) (node (node (lf 12953329817) (lf 1703987) (lf 12953329817) (lf 12953329817)) (node (lf 106115557171377) (lf 14765293604) (lf 106115557171377) (lf 106115557171377)) (lf 2056403) (lf 139651063988252)) (node (node (lf 1342104577880973346) (lf 8781541966586139164680) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 121510330785941) (lf 14765719640) (lf 121510330785941) (lf 121510330785941)) (lf 1153060609606975708) (lf 1026938375871692886))))))
set_option maxRecDepth 524288 in
private def p17964 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x316a60cc5bf189d04b6042812c825f02140974131810a04c2109c0870425083e043820e87570e441d5409f8106027a307c5bd0c1d0c56145831486270a2c18946178b7a185a308c5bd0c210c3e145830e842b021c10a4211810e0842095c08502550236040808c8bab16ec2ea45d18b7617422e7c5bb0b9d18562de8614815b0a3c05645d38b76174a154c289055113a62df84e8929b16fc60d44ed8b7e13b2272c5bf09c91c162df8c1889cf16fc27344eb8b7e13aa1d3c391074d0276041809c8133020c04c444b8b82112a370c5c1129910762e0841c884b1704212441f8b82107a211c5c1084515ee2bd8caa8c5f18bc37044bf888612fa26cc5b309b114de29b84830dd31c14103c7070dd10076042801d040e04ba635c22118d532c601b818700451c2612482cc8dd71bac384470f8c1214da027c04d009e0b32359c0871961141626b85048ca3009c079806681130204019808880ff1b04328407d80fa003c03f4259808e33ca0d7c2af0ad61c3c35941a7835e004c0d3409b8106015412c809a99ef055c16646b9855e1b1c35c466f8e4619ba678c08308d2056c6784cf5839e01b2679c0f5076e019a657c085195d30761458c1c99e304ac00b809899df17a4153425384a60b3266cc2ed19b2045a676c04b006a01d2188c28b06c20c42675c0f500cd33a65208135146d339e1458310884317042104ce58b1214941ca83e88cdb19b405d87210cbd338e01c80a7019d338600c81a899bf0a44067467d8dde19f266ec0db1949336e0e780f500d91986325864d8e461982037c7130c9a01b6037800100d93366161838499af193438986a28cc71c4c33145298a5614a42c44cd58cda1c8433f4cd380963142668c3e90a4b14942918588999f0dbc0ba429f83560a7c1664ccd814602e2665c01f07d1332607680c8998f17941874cc5872a1622661c52707d133060c381a4997f237418c88d8997b089c62f4cbb830e089c0d246858e0e1a1234ac6950e421a8265cc2570a4e31aa659c081196532de04280a70c0932d60418cb380960262658c527042932be0538469025532b60418088970b130c5c24cab857a161427346738e0e19ca654c28f051a008a653c54118a11a9637586a4994b01e403b82f102251ac60a881530599184e0da83e68a7714ec1f440e381c6107a186c5bd06c61ac2153c5bd0c250676145833705520a9c186803d033a029c01145f58bb217d2651c09100ce194e32987210c9132860348c9f8e2619322ebc5bb0bad30de2dd8c36993b0bd461b4b61831a2d8264dc35d0c560e32181c287023a0c0a64cc2870605057e15b82b302bd1b1636286c70e5a17d2397c7310e5d325e0a381208d970b0c1c6451f8e461b2a206c51f08193256163815e99271b4c38986569923024400381208d771cc435d4c8f8a2206fe0df84e8990f0d646434c8d81b20fb420b4c8b82ca0a6a644c5bd090e184c16184248cd319a414d4c87837609e412e4c858b4e17fa63dc5b305ae31ea370c5bb05e6167c3704c8185d60d7414183868dc3146c2e844158b66164420a85cb19021b82641c5ab05551abe09b8a368c8b1914357429b850a0a6a36ec7290db93206398871483ab0b7c2d981d48d231c343484c7f867e180a38cc71b0e310ab614482ac83ab07542e58c7d8d221c3438e4c7b8b960a640b2c6a90e2d05860b082c302c931e632286c48def1c3437b44b98b76168425c82b50ba131de2dd85a505d21742334c66901ed199e63686668cd31aa433444b9897213a2354c7290d511ac62f586128c8f191c35882ae8deb1cc437a49b780c626dc1d889ac985703dc1578c2b0ccd31d614585bd0bd61622639c289054d0aae14482aa98e3176c180c287060131be0c781d098db1cc437042638bbe1842130c2610582098a635c087030e0842634c8b70175319e06f8114916f1b34332c7070cc91816232812a854b0a2415246038c0a15bc30144d3916e235c19088da899f0a2c2f28312897f170406f83f1083d07062df81c1097e139a1c7c4cf0ae2134a08cc3fb14fd044608c82b702210e2e1c782b3071531961788117058e07ba631c5ad099518b6316835d0c25318617881f098bf00ec0454c5d8102317237fc419074d1b3e36785070c87190c37f4c5d8072022262dc2ef0bad1b8e21f86cb0e461b8a1d4c391075131662dd840d85e6175a203c4070ae6103262bc56f0afe10120f9c0df022d07b60f682b503e53156062840898a70bd42eb4c518106026a627c1c30972139a626c5a10b9d312e0418099013601e403b80e706ca0bc460f4c3b877230ea624c0810111022e040808a988f1c8434a422d845a022a34ec6430d391a3e375868e988b30840fc46978e461a5a621c041012531060248c3f8486024a610cc210d2d30f623483e89877011c0344c39847e07e261bc59f0ba530d601881cb0986065a619c1e500f130c603c807705e207aa617c2ed07191c3e394870e8da31c843684c2d855e1a9c615c7310d612f961d98be49853077403c462586d2177c3124c278e42194a612c7210cd9308e3378c218e461952345c7130d1510561f684148c4b16f424586250c25307e2df81bf059930761b185eb0621151e2de85471837070c2764c19837e139a225c44b129b037c20f44d98b6e16e44a643e7896e13620d0c3e707c6066e0cd81a10045) (ReplayFast.packedGroup 6 0x88c1234dc188b6313a6dfc609111533860078ce08dd700640e083a88a671b5c37585328e1700dc689469f8d3e1c2a6dec3c700a20ea2330c3eb110d01ae0358661017136ee647806a9b7300cc0454c3b808e0ee461d8c8f0e5136de17282a49b6b015c38d45378132314409f823b0a6d36ce14383510d7136c60a288fc9b5f00cc69e4ccb810a11b41848cca848f091c045800f18a119761d080490cba1b624a1c3d10066250a6d6c0330452022a6d5c441083d30662848c18994b01dc1d380df194903de16a80f69a37016468d4da98c1214ca6d3c71f0b9536960e88c7d0b950ff61f683fc9b472fb41de8a069b430e441f4489d852a22726cfc057074d367606f84209b37011c67c46d38da61c5a665cccb025d349e0078d269b330d841874d979a4e01d26cac3fb01e220b26c9c51d03d91c860a38720990300ec6244905887216442e4450b88b6142a480c48b06d2185247fca9909862afa31fc5b305c2035431f43dd80e614741ee48fd8082320403448f995d60fec5e248f791ee241447e8319120123de47b88ff064623e247bc31d065223da5e8c3b317a1364650283bd17d5363e34586709b1b294c6c5c21f1491362607080228e67176430585f70db61cca6c3c3bf076227ca6c2c1cf039627626a6c5931a99360e322872c94ab0ec452a4d81808201a26bfc3e50116004c1094d03807a031a0d1c1a3071d330e6818c239846325a128c21304220d7c12882cc810f021c6614d3b848634ea6bec0e501b601da66ec07700f233740dd81009ac304bc6b0812a9af718242414d79845e02321d0c41300920e826bbc27718a135d60a68098889b11341eb4d738cbe309c69c4d71860e04ba6b7c3b3140535b60318503087607526b5c5df090e18b22f1c4870c5a15fc370444387e2110c21045e18bc2178c1f4425b89e20f9a0a9c25b02a602726b4c3cd00a21c6a4a4c05718a1182e2ec860a928701441d3844900ed188e31183670a86098a1bdc61d069e0dea161c56f0ae6121c20f82c3054d23a629f86148a7714ec30840f7816a03da473c94311d2239c27888e49287252427f84f9128525264a484f51289359e2ef82a69acb11841f4461786d2185a6b1c6910d5534fe69f87229ac30d843604d5f814218126aec0390115042e232812e81ff042c07f82cc99033204324415582aa02626adc5830a5935660c1800c832f060c0cb4d57984e1a82668c39119a130f62938c3c9a5f34bc1f44d55808200ac6514caf82b632ba673c52719cd09661db82589aa7106c1d343d587aa01f232ec65d1a2d354612180949a9f01441d48707074d353616b85c69a97028c0178d151a93197c612812080cf019c05d4d4787921c6a033c00700cd35160518d2a9a8717ac1b1c3630c21350623281671a7f0d840974097848a025a69ec223011534ee0a080950a6a342e375865a8123009c0208d0b0c92309c0484cdd99ba01da69cc1410e4134de0fe80a105f204ba69ac04b0e1207640818cec9a67039c2114101821a0404166470981321c246284253849e094a384c3650e1134c601b804b1851316e053812e84b30964023841318b534be09785ed061d34b615981629a57050c0904cf782b233da694c3630bd60c3a693c0190355349608380fd0599348e610809499d70ef46754d21828a345c0b98d1f8d0a196268ec649184e345a68ac3fb1a29346e02d82cc812305040484d19814602ea68bc1450121345607880ba9a27061c11081a89a23091404a4c3d810a30f2687c0f51a1b01040334d0b81de019a208c1bb04bd0bfe108821303760d7c13242fd847a024a0d7c2fd05fe06ba1f7c41107dd342633186709a0f169417485d2873f104c1cf493d89ae24f2682c2eb03d5340e0a380949a03031c2d880c899ff055465a439f89ae0e7a67ec5af055933ee09f860499f3104c1d04c4b8306312a679c0a90b110346068819499cf095c10a406598aa194c03240d18522032e06880110195331e2208406874700241d14c43848a310a658c057048e3142655c09900a60b32364c6d10d9132761af8ce6991f1b44324422d807608b2188c5ef0621323607080e5004532066138090988b028c0904097988a025a63dc18303f1316e32486d1074131560208c3e989709140fc473181460492394c4d707451c9e1d185350dd61b5a391c0a7025509361268c508e430104048471b89be0ea20ecc1d903c60b32389c05701311c4661380928e1b021c028839119611c1e0258c4a8de7164c63d441588561052378c5b91919184e2db86128ddf086452646c78b623152116c08104590f9e2db83e689b716dc26d45c98b6617222e3c5b30b8d172e2d985ca882f16e420b460b8b6a182a14cc28505310a76142829c8d830a2c66346938d8e1a4a335c6c70cd518fe38d863e8d3f1b0434f46778d8219da32ec6c10cb90036391800c8d131c8c34446798dde19e2372c70d0de51b6e39487268da71ca4378467b8e6219ea35bc7070dc9190638986408d6b1c4c369463d8e4218f22b5c7110ad50fbe36d83ee855f1adc157463f8d6a0aba006c63f00191906320800c8c7b18f40064c53810a020c0b0450b8b763272206c5bb081906fe2df81be87eb16fc64740e387ea038a131c5bd04c512e628584b88c5718ac640462d8b7a18b2302c0850c09313e2dd8c52989b16ec6264c1b8b76)) (q (ReplayFast.packedGroup 6 0x3354667406780562fb412c8bd701ea0fec3368b1b00ce2f0c6e48cb316ea2e4c0e48219030601b4325864f0d2e1adc61c843d17f2103c26f406781ea0dbc09c8d030d021a0c3268c9f00cd002e503800d17e232045ba8bef00162bcc01c81c9005610041b08b1b028604945e1836f026a01a4325864f0cde1a14090817101423322034c06d00d203b4004800701a2363c695412580162bcc2008d5d042e00e40e4802b04522e4c0c181250c961a2434b8cdf186a30e40238bf317f234745eb412580162bcc6ae82291726060c20083611636085c0e4802b00da01a4076800701a21a1c3458c250d4634ac0b782748017072401580ef00da2fbc32586490c9a19bc34486971a8a2c6c2328125172632cc5e1821f052a04e40ca800b017104960158219030630e461a8bf917e634745eb80471a6e18f208fc0f501de2bc2006ca07169638945f680f5024a2dd40e4806d0c961a5c5f7800d1636056c09686050022005c045809f042e08ec1018c7b172500360158bed01ea2dd40e4806d0c9619340fd8af30c9e1a14041800d17860dbc09a8178801b357410b86970d122dd40e48985130200ac1148b93030630e40ca8bf90522125c1ff84031c3622fc5eb81fd008e047c00644979aba118401c84791c32033c2fd85fd0a4633ca0fdc3fb1a3104965038b4b1c4a2fb407a8083024a2c6c6578af302222fbc6e48bc306de04e424b838b113d04965f68b4b024a2bcc5f7811b130a26045a58dc91aba2f0c10b822706de04d45c982fb099e0ffc20188bf17f208fc0fd48bf88c214946688d6507b21dca267c46108f2125c267838b117d049609980a31a2a197c6e48c251786049417d8cbd172538962498bee99bf1a2410c8183001a06540508cde9c4718ec1c54d0381e2340a710c35d0c29386e2308e1b0806334270fc5ed062538761148b8c9c370e44230808719a211e46ae85fd0465137e1d383ab09be0f7a091c2fb024507ce07180cf01920b9c0f940d19aba085c06849f3847e27ca70cc4611aca11e400f8341019d385e38a85ca9c2b02245314e138286352a6e5cc5d15e5371e1948bd09b6b0a2414681aa9b130a2414685750b0a132c0d54d8784ae31426bfc4030b1134d606d82cc99c7008c052825281f703ec05280ea999f050c4484cb9844a32e2654c35f04bd27ce10d81fa912304d46674707930a26043838ca9156d1bce44886f313e52ade5eb83b3140d0d8667184651aba2adc1b04d03827205e2383c70719520eb46da8d031b4519b60778d450266028c3364d0397de12942b2448182861202659c229060e35fc6e3808a83f70dbc17d827103f61a82652c0a71a0504b6232812c94ab1c4c65289488e0f1c1c52a4ca9875a32a45314bd586b60e1252ac3ad14aa32a4530cd8717aa0ecc5024a5594aa2982654c04b006632cc66e8cd28e0f0eb402b83a70752298c3838bf3077e281a60fc4651b9516fe2328c5a82eb0dcc0ba41e587220f6c3a341e380aa1c22038c07100f9076603889490496092438983910096020c01a8de719da32a40818d351b1207062df83aa80e325241258713049a012c0f281e3038201c41d483a70af6039c60f41c183c607944a4824b04921c4c1c8824d0096020c6548d4f1b120eac2df81c103b136ae1f88daa9c17011c70541238286048a708c28f051604ba707c0a7007a0a840674c9d842632741084dcb8106372c65b4def82b234ba655c05518a11ac63588caa9b13170407382cc83b3012c04181d900e236226f3c0fb19d935be06d81128d8b1874362470780661c1a691c2451a4534560178d1499d700ac6754d4b8266352a619c3d318652f4616b8de6912716546f74891877a2f42379c3af1add18c614286f28bc711242f1461389ea184a285c6310a15110e06f844281c7170407148859122221431088929c1b11946d04e0b87621ca2614c051078e30a2704c0db02cd381e1ac82648b5f16bc26546ff87221bfa702c46508f1380e00386810c9a02ea614c037185132961b2825e82e703c40b94943806601441e389431949380634586989bff130c42b447388e60fa268ec0571a8d33160208d1698e70e4c66247238082347467546c188ca0204624808d00220054302812f07d205641048d2e86c3357401c80a708ca1c8c671812f019211e42d583610d820b9c1138c729a8b04cc6a24d1982663462188c48b054d04a609483109bfb072402080291bf737dc0344df9844602326fbc649184e0bf26fac17b00ed0936025824c812f060c04b4de79bce05946a646c58bb21b141bd4df38b360a6a674cce9149d37c616f85c69bdf0cb40c98298920b0b844824c718d7631c26f6c1b303a137ae2cb829a9bd3146c62c4de78b260a626f2c5ab18e5378e2e28a729bc3176c64c4c478682180a0fdcc4703f5348e6918c4a9bbf0d9c6b34b1d828a2c725a6c3c50e350aa617482a8956f0d0423c4a91969a2a440a18ab6969b051c0a08b4c9afb0e441c98d9c99bb0d9403b80791afa337408181bb0599324e620804919261ca26eecc4f18b201f26edc0951aae09c26ecc0770a3a01d26ebc183187135c62328d709bab015c0114dd3830607f26e8cc550486373e6ab826e9b9300ec6e44dcd87c615226e5c159014e34ba6e4c231011531160998c44854b0b9c1524dc7802204ba6e2c05100f1370e0248728848f) (ReplayFast.packedGroup 6 0x2cfc28f8b9d178a2f0c0208d0f0c92309c1d08d17187e2f045e48bcd07220bf42308087171d0e86368849507422f22325cbc709562f0a28fcbc3178e147c2558b3e8a3f2f145e889f1077a00ac5e180f514a22aa46868a530c9608b462e855b0a3e2db447c8a45073129465288bc5178e1c4c09f8a5318ba1b045758d4b16292f465e18a5118522db41e38dbd178a15542ad855d09ce2f2c1c78a45179e0eec2e2894494a329444f8808914a529960a08d4a94a32f045e18a51179212545e3493d876a24f24c2c0ef1309295e0a6871294a32f144c18aeb18ba294a522c4c31795283e1bb8bce8253020c6c3852704ae006400d83e9013a04a43594a0b877e33d2055c5411831016602c80ab074e039c3024a09891236aa500ccb5009637d24ffc54306ce18424fdc34704060d12009c019002601e24fcc3fb1455160e2c186e093eb0d941324587857e161c20f499184f20bac033498f94e6130c524498b9b9e024a034c27b00d126160a2826293070edc0238d9b12ff323c328496d9892004430245458a8a070c25e46b188da1ac20ffcc2103fd25ae38984891b3d25a6041818719c5255e06a843b1b66369a4aac45b1a0d175e3108dc68b9f0a646b181d2853b0b5405a829c89cf14342e785d70ae20ad427340dd81b6037404c490b8c36220a45fc2c7056a04522eecc5106ca0262180c5dd0601223602b83a88e170724384c0411bf51c1e0048c348e07020c146828f0722375211dc23b0e0308f41218700800f00240034695987208fc34a826e8def1bdc3554701851a0a2c4b986b3131d1bb66ab826c8dcf010417e46e3864e2352107c2bd05760a34145820f0426149c132446985160a3c4b484691315040e0c1802d020511a623481308dab119470846b581920b9c06746b1814e0c24097469d883e1a6e2bf8d5a8cef039c20f44bd897a139a299c4d71c161824299464183061902332c22d14c5120e0a184831a8911fe2098d9b0c12081e36a820708fd190605182fb0c821a646e945358052073461d44eb810631242328011002a37bc30243a3897614b20fcc5350e021c0c34b86b5074607e2240cd4509020e7e33b86ec849b0ed41cf41d98f4606443d541998afe1802081c295033101c603881d903ba00d4126822d1b12257c081424d83b208b40ec8d3107a6298a124c22f0115040e038804b19da379c081870883b301c462e824d14ee01c40ec824d009600d45318c3319a60924275838f1492296c3328a7280e3334c03882771b7101c634d807107d634c2038c07114911a6e0388a63045a2dd2038c0711b7209dc669468d8986302a332c4d709862232038c24d14ee012c5318a3114d615742518a7914ce01c467f8a6f0c1214da038c3fb19a6092c1248031148e156c0788a7300e2130c2e286e3073104060808a590776295a080c3b1075e2992038c95d12be29cc1dd83b114ce296c0808070890719bc3738482879719943464071879601c2345ca51026a2912343c90b118a13e44864673931e26441664181829a0602336c96b12da0b32327c0db02c51936244841e8c7b064431846278ae214b22fec3fb15f117ee1fd8bfe8b1304fc13140b980a20f1c1d34061858e0ad40894007832a001c03080b88a47051c6bd44df9a0e174c2d081aa899f0a2414681a489930f1c6e244c7986e174c2d18478853f00f46da801900a60a7a03fc07f1a19130630d8bd0892f0efc504443d85be369221cc3bd075e27fa0d7c1af077a0ecc5ef4197832e0ef41d98bdc8803100450a83af140110061de8be487e30fc420083bb076227d2200c3f1141e0ebc4fd43f1877e0ef41d98be087df27541d789d086c3134429042978afe17fa149c1dd0e150a464ab8955059909d621c85ca84c7010465142338442084a0fec6570d6a0e820f9c4c9098e16220d7ca0d075e27e20cbca0b075e27da0c4c2a1194905e60258cd319ba32d20b8c3070b7d056e60184c316f505561af820304bd048e0918bf482a70e540c48022824f109422f412586ee05da091c3b117b103b60e184ea8017002c0918da30016298c0918033075a26045f68d4f075e2f5a05fcd9107760efc50140a180ae0ea4021c94903862952005c0430016298c58d804581423122021c00b14c603b40078155007200ec019802502462e9c5f68a0716ea2bcc5f881c901e6054c5fc8043027e1c4c5eb80471b7633e2021c0a301e60fec4c1897f011a085c0218b9304522f0c14a81371a92030a021c0a301e60fec0e4823f030631ec34c869b0d3a198c34586410ce60fbc05f81970086011409382930249054e0aa8bf10146281c5f680f307f607244c28981130625fc0a9809b1b0e026462886b1172604fc11d82cf0432060c63d86990d361a74331868b0c8219cc1f780bf032e010c0228127024b0a5c26081ae8247002c2538bee81db32b453140d184660232050c00f1ae901b6313826280d306ec0f5406786b20e1a005c7071c2a298c0058ba6801b04d407782951999002e5a5800d140e002c0158bf117da096407a8bd700ae019c579806916ea0724036864b0c9e1a2434b868517de35740508b9304522f0c1b78ccf02ee2c6c09f8cb68143357410b8039030630e40ca8bf90522137c07181f307e21b84063406980562fb412c8bd700ae019c57983911b922fbc5e18cbd1726307c58d81350246))) (q (q (ReplayFast.packedGroup 6 0x1c44ac805d02b6161415e82b1051613b44be89810ab60a344c681ef12de073426b823b118e23cc140825c85170c5c084803f05160a244a4827d04ee23dc4c0828d8b0215d42ae8600841f243446488fb121e13d45c741098212083c6dc895c841f2604084815b007e156c2bd8dbd056215d42ae85d105761604308805d04ee0a044b28993131a25f426b820f048a25cc111895c841f247c494861f124904264ae803f0212156c4c041098b0a15d4107818b09a20af4158820f031607bc2ba81090ba2056c2bd855f131a09c61f58414841f00fc116896e821300fc2ae898080bb056c02e403f92ba00fc15d815b057a042412f8a5318a10426084819b84520232084c2bd12ee02241588cbd03d20aec1448c5d12b225bc17e896703920a5418d88d705220e1a01fc977057a0aec0ad82b1057e19cc0ad803f0336259410782bd057609941388981007e04246de897c84e3135c43a420f857a0aec13287008213259401f819b057a0aec0ad82b1057e25640e78041064219ca01fc9651302056c15e858509da15ec2ab850f007e0aec15882bf041e01441d3899308d219b408484a10b0d083e4ac815b130215ec2ab803f041e01720cdc9810336155c4c6420f8082090c190820f051a09c20cdc9650576056c15e82b1057e066c12186728337066c4ac803f041e09c4137828d839225bc4c9895d06e200ec17e8231099d083e02087110d41066e01f8981033626341e9807d0aae0f4c2c2857506c215d415881a188b6174a0cdc98100be00fc0ad803709a6066c6c4818b057a0aec13285810aea0ac414582890aae144c1c386010342083c46689131232247c49082d30b2e0a32107c28b05120a3c16c85d7122e247449589270632164c10745d785b20a2c14485d7124a246c48a81b5063a165c2e745d785160a2431085d7179e0c74488428f919623442eb88d283430684135823b12f2090c4b141a185761604308828b0512068449c892f127624d449b88e305be1634146c323041f06d42e741a18342220c0d9828b0512083c496893305a6165c19185ce841f1634478861b0d261c7c6f841a185160a2446b88db11be238419184c0833700fc01b84cf0462257201fc15b1302071c01f82b1057a07c43718dbd12ee1acc02ec2bd05760ac415f8672807f056c15e82bb05620afc339897702b61b8c28e805d075200fc0e3832112c901760e38981057a0aec0ad82650a3a1b8c38181e10d660af415f805d03420a3c4b0897512a625c44ad83b3048a02043db819b11e90686146828b051e083c0d082148e070af415881e91b7a0aec0e382bf12ee19cc359c9650d6625f2371c5110af5134e01b8db485230a2c144831b09a60a443718323064a22ca371c28b0512235419788b486370a2c144870306361b8a381c28b051222cc18c88b48d670124190c24313150a4614582890c6a237446c832111710976145828911ae0c8c46d423b85160a2465f828b05120c7419488d482b730d44ae8c1f0b0a15d415e82b1051a0a2c4c08959131a15542a8897703e217444c98291039e25f438184cd02b61acc2a0885882b725bc2ba8585099a26344bb81cf130208ec4f8885b10ae0f0c2e2815a847725cc0148977039e0af415d825d12ca08ec38588cf09fa2342381c99312ee0af415d82b1051a0a2401d8cbb034a1c0c4b9823104ba259411e838705fa0dc446642918b0a0af41cd84e9056215d42e881f1186e30841488858986f15d42c284ca986b02244ae4c338eae309630f875288d308ec1bb8ddb027e05040a2846890b3216c42c84f110ad254627b8808927f0fac49f429195d60af415d82b1057e0a440e58950984300ec6da4c1f8a9a26025b6cbe519362db260cc5f118e52fd630d885e97cb0d6413e838c97c30b7c21a85030b952f7e51b8a2b0266290232fcc270cbd15a631d856896db15242b041e38592078a3bcc17f0c760e32181c35106051d363bc874d004518de31b838a9477210c422861b1081253e63e88f185be06cc0e948ef85be2db2476c2690879239e17e8a4d0436292a357c4ef09d21052345c17f1c4514060c281a8887b06cc21e444b8896293a27dc68b1475112e3578a2a882b239c20a84f30a0213f44784415882a13dc27d88ee882b23b4281894e87ab0b7c20a41bd88960ea421241b9837a06e2084c10907a92f660a28d211c0605ca5ebc3af0cb92f460a28d50967f067c59f4bcd87d60f5a0dcc1b900452c762f3860e960b06ec13244238e260264029842295232a445828b1d15112f2e2f78c9c951b2c940a28a8c978f122469943a5874a2d6a5e2c0db1783122c0b14b23828a050459143a589862cc2074c0e300460e940748422973b14045c7c19117051b2636483988177028c09b80ba96db06cc1348c6e967f0b946f244e7888e18e42734b158b26322c6a64aeb8392073c5c14aa9810a38321a9c2191bad0c060538d3e853b167414e423386a60c0207dc1870465013602680fa94a7003c6244a0981ce2822528c0851a5d01ae013806a948b179c1f449f1911a015c65342fd85fa2f0c2518bc691f30edc6cd464b876a324a17ecbc517860bf41de83af077627c45e08bcb14a6147e6de80330a22132217eca53178e022417e89f08743050413142fd978a192c59f80f500be0bf455486c118ba2c5457581110266206a17ec02b0c96) (ReplayFast.packedGroup 6 0x16e406c86a70d5217ac18686470cf61b0c4ff847b02960de412081de851705b4057832b002a007c06782a30faa0d2409dc11d027509c600a801f051609c44aa80ce8517005400f80c70192113c683413d8b6e1acc3e0881906d602bc1958621072a0e4c2018c750faa0a1c1a48289018a1d9c16d816f027604743c387b51412150c40181df01ae06dc157867902790a26057832b002a007c3e780c705a237ac35386bb07521e1c0bdc36902f62f120cbc5b70d661f041b586210726101462b85b1058627fc3e7880303be0a141688deb069606dc353864701b21e1c1b4831082270f840cb85a105121acc310836302260a2c3e741138d661f0440c836b065618841ca839307220a141688deb0d4e10b43af844308a2200c20485b90ade16b44ff880903be0d2c19186e307ea0bc436c8113036e191a216c32b05a237ac356867902de04f21b1c363080e331c3e7842708a2200c3b3816f01ae10b2144c479051116860cb88cb051300546248a2a832f065c3d888cb11920f8c11d85bb051216946398ccb17be341c2588a5e86c70e4c2d8840a85170f8400a839308f216c420484a7094611443b3816f189228fa0cbc32b0d6618841b583e1072a0e4c1c8819708f2232c3e087cf10320a14168859701621d7c2218451100610242dc856f0b5a27fc40481df06960c8c37183f505e21b640db81130c8e1ae435387250df20a2c26185f907ce176c29783630fa9044e06980d9022605ec3c34323869616e41688285032206cc135828b0d4e1aa432386c301a603641bc878702d20da45e0419786561acc19188cd0ba20e4428c81a108b637042c585a11bd213bc286819707f602dc45a8bdc832f0e443fa87c70fca1e543fb82d1032e06440da805f0b9d0c8e310836b0f9e02c405b875f06461fe22e8c5d10f8e02c43b148cd889e101a465c3e1072611e42d1844f081123261158dc9047521662d5879c8d8f114436342a3872a0e4c60e82a318e920661f0801f025e216409547c18f82188430f88188bcb16f42ef803f18e50ce62d585e506721802289c3950b42144c26548c78a2e0e3a28cc3910a32115c5e648b986ce150c58247b18f621aca243c3930722121a45ac39307221f443e687c5073a121c3e448b380360264628854312011df635983e1002a0e4c00f877d08f218843bd8883889e09c468385a3018e10220b5c11d02d62c1a43ac28107152166245830c902b005400f80c708a2033a3d2c39507221e92408c4f90ea1112e225873680bb006c02e480f86b2097a0ecc395072215044a6418d83b206340c787ca8fc706d40ea47d78b521012107c2e1041d1f0640b861d10291ed635986210c3a240440b47b18c421d4a3afc7670c421d7a3d2c53f09c906fe1ca8391100e06fc3cb4487888e121c20e479d8b7a177c639428b85a20a2a3c8c9910c56373238fc7af09e21eaa388c4f10ea51c2e1f1868705d62f942a446e58dca25443f446e589e61b92381c61b0ea51c063f687ef0c361fc20efc1df0f691b8e371879c89f313e439d46ef87ae0f6c22c807488bb117403a46e589e21fb236cc6d910211b8e3c886210f351b6640786210fc51b2e32e8a70876f0f841db44f989f21d4a248c3e1092211246be432d993e33aa191c451080d0c7e18f87a5065a1f5a18fc31f06461ec235fc015189107961c88a6103c91ace00a8c4914f11aae15b86ca888312442208420833315cc0cc43b7803e04aa182ca41149e04e4515407f91f20edc03f86d884ab0954293821504220c1411c428d85e20a32350c0b50bad1a1e1758283193519f627f88ee8cef0cf431a82e304fa019a0efc7c10c421efa009c1df006e01f400982e7034919ce1ad8359013919a62c8827484f30d6413c838c8b37165c0c682991ac6166a216c2d50162165c197866881ef10b406b80f68c9b039c326466d85e235ba333c341167d166e1348dec85b30b6425b81910b360a6435586e5098904ee6f0813b0cf21afa29dca450a75052608e81488baf0b546f545d1816e02cc3ae438785c60cec1c3459387d614541eb458f82be2f52117c22f1b7116161ff840319c915ee1228b8c8abf292c3778a48851b06ec146453992fe382a269c57f0ade17bc2048478899f0adc1598166853702dc14d44cd88560ff2246c2e305d606aa241c2d7162911fe0e48029055111a63298c5488ab123433b41bd836e14c41f340df81be06f20a4c3511932052433e86be882f0d6c0b343cd989202340078d76877301441e6807a8753176c181437198461c821b0ca470637085c04640a9815200f415083ff019d0ba62ee825e857f073c6e842bb8486182429c42b18bba058a0fcc23f03f10aa60208d810ca630fa148c1cd16610a3e01e8968851b0d9469a428b8b2e0ca414c42718b460bd422a85d284bb00d403b41a185ea068211dc5a5055108ae2d282e90555083e2c7843b0b9503e606b83ed016a105c33380f883df0f0c1d4415b876e11fa084c609090501760be8098807f00fc10b808d12b900fe4c08109007e056c2c2857505620a242ad855d0af626342e8805d12fa015c4a483a904f609dc26583ad0476069c10784f10d0d017601f855b056215d42ae85d102b607bc17e898d0af60424038895900ba16141dc84d7047609fc11584cd04e108ee1f5890683df00fc0f7822d12b907be18b803f0212)) (q (ReplayFast.packedGroup 6 0xa643e640b18d0e0fac00a801b0722099c140827d00ea0f641ed87530e761cfc39e842709de14542c6843d031e1d3a04fc09f1032035204fc0670eae0314064801f013e326c459815f0e71027e34383eb002a006c1c8807507b61ce42a7890080f70d742f588190629007e09e80c50192019c35983e307c20e541c9801b003e0e4401f807b05d60a0c34383f504f21aac1c688170e02204c3e1835b06ae03dc2d9858d09ee06dc3c4809f02621f6405881130b6211043e8842505ae20144ab842f0ed2114454840b185060bac28b8b6c80f704f406280c9037e035439d874702960d742de803f0042005400d80b105da178c5f28c9b038a099c166807901b61d4c2c6807b084e114408e850303ae31b416f8e1683af07541d9874b0e721bc43a4407b872201ec2ad86f28163052c3a9858d05be140c0eb81b303b2326c1c582e30e6a10ec2e587170d520c5c3a085d701621cda0ecc2671ada1cd20ebc58d03ae099c13e875b0f7a06d46b641d78a060b7c2c68c9b07160b8c18b81d10f661d6c21d85cb0e2e1aa42eb80b10edd074664d82b50a8622cc70341bf807e04f406280c900ce1acc0df881702262034380879f0b1a07445f287c30366075c3e885b101a603dc3b4838d04ce35b20ebc4fd072206440eb8769088620143bf842f065e18c20ebc4fd041e018c4a741d1901a205c27e879f0042005417682e3091a1da43e8820f00c62e740c8871d0a421a440ec88f10f8506fe09e80c501920e541c881bf056a1abc0e880c5019204f41c58317037e0bb41ca8391056a1abc17187530e761d3c3a387410e6a10ec31e41d1818a0b8c16783e300420a0413e837f042234a439d873d0e7e1d0418f859a837f005400d839117ca326c1408079029206fc0f287530e761d3c39e873f0e8e13bc2c6818f0de6109c47641bf86ba155471086110936125462b413d827a06c628985190291064e524818d0f2e1e3c0c9878a82fb1eec3cb87ab0f960b4c2cd41498e9e1d1c1cb8748823b06cc0da87bc81d7051c58340c9818a05241f082ef027a11e40df80d5019215d42c085d3093a18b206ac0670ead03261c0837d062e007c09e801502fe03241f0817d02560bbc2dd802100360e4424380eb059a06c408e874301aa31dc68383870456075c22b81a909721d2c3a38751073a2f9a08ec3e300420ccc2f58d4304a20c5206ac01f002a03241f0812b01aa1e0c3ae87710f8e04740598ac281ab007c00a8c4907c204ac06a8a37023a1ce206ac2870eea1dac3ac877706a20b5406a86a10b7230b20dfc01f002a05fc0648c4907c205f4095844a818b03143a24149818a1d143a980670e6e05a41f0801f02fa05fc09587390eae1cd40a481bf0e85052606a835d050e176c19283510606052435e847b0c7e388447485430ea206dc39f41bf983a0d741f180210bd60ccc4ff82110629065e244816282f71ebc3e78021002a1e6c0d2826916c1019e03387550e061aca07cc2e306ae0cc41c440f787c60f8416283571831034e1c986c680f7005400d839100f503361c883eb089901ee03c83f080cf1464289806710161fbc1cb80f680cf144c01f817b05de181c1f1839100ce04f428c81df0fea1fa403d817f08b637045f28d7d0a1a1eec2a487ff100e14c4214839d17c501ee28987cb0a321fa409e87f5002a006c00f83910eca033421b80b501a6143428d880700f61e5c03189b1135a111c1ce87fe81a704f43fa8765016a0b543f484370722306c22387ff01a606fc1ce80f9077e2bba069c01500360e440e3807b136d019e28c806701a603de01f817b05de181c0108015072204f40ef87c701ee05fc22d8dc117ca37a46be84df0a1a37343dc87950fe61fdc2988191073a2dc207bc13d0f8e005400d80f70316064c0c887a90f2a0a0428d807703d903de09e82ef0f8e03dc22387f3002a007c0668513072a0e440cb87950a360fd43fb84f3073a2bbc2e88774832f1d8c3e38021002a006c1c881c700c606ac03d89d1173a0e7428687f681ef1d8c010801500360e446f484df0f2a01ec0c8806307dd034e09e87e480cf00fc0bd82ef0c0e16d41c9839107f20e5c0cb84ef0a1a146c3f58793036a077c3e2828505a6064403387e7088e10846be8bc701a61d843c2829d06aa30b2033c19105a606d41cb85950bb20fb403386450d2603dc14c81d10ec20c5c133868a83bf16ec1f183e1002a007c4aa85a518e617c419880c90475019e25b85b50df215ac0de8285050e1edc3e287d304fa0cc40334197872e165460d8dc118ee109c22387610f8a1f9c05a80f70dbe0ff207bc2d5072e191433588930d4203dc3d3831702d221d20bdc0c5027a1f7428985190fc20e5c3ed40c58d660314303861d0f82146409e85130fde1fec1cb880a829714243d240c5818a1d5209ec0150726007c44141138fe220341cb87fc818b03143d88021002a0e4c00d801f0a321df43b985130e9a0e5c08987748277144c3a741138b46113c20240d7872a0e443f583f50f250316359862106d6005400f832b022602bc13887c110320314063876701920a8c16d816f0faa0a1c1a4813b0f0e0da43da8a09091623a42a188030db213640ef80d7027a065c0db84271855031635982710f8220641b580af065618841c8817b0f0e05b4145834d018a110c3e7828910060a141688deb0faa) (ReplayFast.packedGroup 6 0xfe40a440b387f202cc00380b50a1603360668148816b02cc05a844701aa03341fc802101a61acc3a78113072e187c3f640d581a6001c1c983910bbe3222066c02101a61acc036cc25000e169c03640b581660fe40d8845e8167109c0108457088a116405982db05ba1d9a059c007016602d42d3874e816b008406986b3072a02d430f88090a2a132a05ac03f000e1e7405a8515101902d601f80070f3a035440640b3872a005400d8391016613bc1ed807507ea1c443a840b3819a02cc05b80b50eb102ce06680d70ece02cc3bd40d78042034c359861f01ae00fc003875d10b21da206bc0b30e6d033601f800701ae1d4c06c80cd0f39036606986b30042187c3ab40d78ea6166401085cb0e2e1aa436e8df3064e057c3bb40d5872a132a069c633000d019e23b8066819b16ac3a0402180421d12036c5e50ead019e1c987d68043001c31a80070726008423b85a90816101440a833d0c05017631a887480431d24003806706ba01746b3847b00da00840e383f90c4a35ac39c874b01b206c429f875310220f52033c75707f201740108007072a06c43a982df00ce169c26584d109de1454284818b0e8e1d4406a81b50e2a1c7437a869103a60ecc03184db0e6a14c4176817f17ca1cfa033c3f903621d4c01081c7002a006c1c8874f029213fc1f580670e7e03340de87510a1e1bba066c0670e7e0fe40d8875300421d3c27f80070df21bd434987150cfa03dc39e873505020cfc345406787f201740d8875300421d3c27f8591038e001c13e83590cee034c3a080cd0e6a0a740b2813080bb18d4003402187f21cec0108007050618d406b81490a3a0fac2b340218e76001c1f1839500420e4401f83f50c6a18bc38587910ea60cd419f821300ba019c3ce405d9b9a017464340d78a2e1582033c0070b56169c3178283072a0e441fa83e300420054036862b0c4614bc18b86bf066a0cfc10a81ad0abe1eb43d187a10eda1eac38f82d7036e052c37b83e6800f001c06f8067002a006c03a845900f1019e03386390ea6001c00a801b01be019c03c83910c760fac1eb84ef01ae1d14033875505be055206fc0670c72001c39d875501be1d4c16f863b0e8a055639b832b0c3216342e387170db618a42fa875681bf0e541c884ef01be07943a8855109c904ee2618bb881bf001c39d84f5027613e206bc0070e75034e0bf8c2e819b1cec3a081910e9d01ce17e8d8b1499007e00f8243047e2a6a00fca9f048a2e1a003c755000e0e541c883f5038e0e4c00f807307d618e425784a9093e107406687530ea21d1c27b8bfc819b007c31c80cd01be1d4c00f863b0c7218641ca817901ae1f6c3f3842b0fca034c63184070f8a1b940aa4179803e186421784350fbe20043f984f701a6101c3e48155815e0ca424140df802a006c1c8807707e21d82066c0cd0fda10c440140cd886610ec3f340c583763142039c0c502aa1d141a7800701be01cc39a801f0c3205ec31c80cd0ea61d2448287150e5e182c091c52f0ac5037e0628007072a0e441fa803f0c0e0f8c00a801b07221d443a381e500ee05e406f828d0a921cfc298812281bf1d44303839300360e4439c849101be1d2c1ce847d17a505e61c885c10b761d2c3a9839d09ee25ea0aac63b003d01ce1c8807307b503163ab8629003d001e003863b00cd001e0bd8015018a155c2a5818d000e022c39e83e30042157c00582fe800f0634062854b0c32146c0bd801b0e8a001c62885dd037610440aa81f50eaa13bc0bc87530e860b742e38349063a31c438a40078e8a0634062854b0c32145c28d84ef072a0e441fa817b0eaa1d443a9874f02f20b742e387150dea1aec0d481bb000e0994130835f0eae07d40c98742836706ec4fa41a98e7e06f4314875683270c74119418d8316145c28d84ef072a0e441fa80c50c321d543a887530e9e1d142c682dd096e171c36984c482f705ec3aa801f002a15642ae827f03ca022c0ee88c7131e1d3a0bdc01500360e443aa801f02f615642ae81e507ae01e20bdc755003e05ec0c98753031a15740f2418d802a006c0c641938eaa05ec213801f0b1a170c39d8267072a0e442a9855d09ca07943a8881100be1f8a0c6c45d00f105f61ca8391036606d439f85470ea105ee3aa8559003d05e61ca858b0b2a1634268880882d728040bc415f8b2213320a5c59d053504c61708274823b093c655407b81e201ea07bc2e10cd103562c88be081930fcc22a406d86ba01b200fc5f3003d001e13d88b88003000400340b1843a190204fc055053d0036014800c80f700bc0fd4067803e1d52026c12f17bd007e06280c9003e0fac03d82ed08b212d4026828119361de41ad8490809b0314064807b05da2f9400f839107d611641ee801b00420f5c28781c507b21afc25a85930726367401f8067002a06a43ab85bd06ba326c24582cd0a9e0134308856f0556064a03dc0670eae027c09f801f027a031406480b1071601ec19983b70e6a1d0c0b5873680f70324062813d003e02c40e88c9b05c61a1c1f18021042201ec07b842701aa1f543d787bf03ee05ea07bc3eb002a006c1c883d91bb20f5a06ac0c5019204f400f80b103a2326c1718687059e0fac2b4858d018a03241c58317003e0fac277850f0a2a172c0be87150e2e159437a86a90a5e03543cc878d036e096a06ac18d0c26)))) (q (q (q (ReplayFast.packedGroup 6 0x90c1d9887308fe098465e8b2e826f04dc0fe42a7805e0fec0518c69073107f662e89cb03fa2b14563812315910a8e1e983ad16a2317456689cb03fb083c59e41e38ab62d2a09bc3af077a271201cc039026e12ac0448da282430ebc52d4039807204dc2558c5d1566281c64081e309322e9c6bc814f178612b45fd8af317e2048458d41e388fe2b4c1078b72826f12ac531412383fa310208cc0f307f6028c09b81190175030609b80c10233342464b40478826250201cc4ab1c29009e0918027054600e45fe83bd142d00e6091802705460efc50c4027824600e41518a6b181631740238407057a28640138a7f15422ad407981cf023220b40f18854804f28645d982bf004e11fc10b8c5f15ad011e62e82a7008e27dc5768aab004e2e7a023c2a9192629fc55a804713410aa65718ba9008e279a153cc5d05610a8e0448a6b024700e41548a47024602241518b4f077a2722151c3bf0776271a091ca470546048c62e8a93139201045a78acb055e19442348b3a82470a8c5238c5d055e2a5459e812313950a8e5ad8a4718ba250c15382a3168a324c54a42a398ba250c1518b34854f31744a1826705460a9a16aca1f08fe2afa169c3bb077e2652168c5c514f10b3e1de8996841f01041078c548587192c5264047808e14e2154c4ab00730b0c01c4123839e00ac154403994c600e409142c398ba298a15ec27f05631574605822d080e0e3c57c8bff045a0fec50c80f316fe303c26185c5115e313c4a5427f806636e413f84c8855f08b41d28b5b159a2d44017855d07f60eec1cc86cd0d6e272c079843f0b8a2d7a01ccab31af237e45e18b9317e62bcc624803b00722dd2155c4c303961b3c1cc42a789562d12151c2a309562d6a151c2a30112312401d89ed0a6a2daa151c3b1045a12ac1d28b51152a2cc4566829f9b8600c41fd86c8853b0bec4984039898600e20a9c08502a50a6e572801d162100e606c8e0100710a6654485c5151d060e0e581828523089c04542198a8a03920c1c18304321a52013c1cf004d0a3e14780f501e62b3a147caf701de2d4a0cac3cb0329009e01382a8830f37242938087030e089c55480d483ff0914688818303fd05e6232817885170eac28783a682eb04e40ba4129833604a2144cbbb048a2e2a016cd5f00590a1e54c8b3115b202445854275960e0bf4566801504ea01ac598428582822a32141cd130b5e3302140c4651ac101ae0518137052a01aa13ccb3d01ea2eba11dc23b045603cc562412b81c6107c235812a84cb17b41324015802a084e07a821284eb0a445ad40c381861a62138c057083610640e942698892367a132c5ef01c9048609b81470146148c1cf812084b7378c5334251989e341c62c8c4d1b2d09060158722847703d4115cb3713ca03bc570418988ca06220a9c0a702a606a20c4ccb7060238240c4421b83c20ee20e8c13503a222420bfc041039205fc19042159372284407889ca842703cc566406d8b2e01b2108cd330845031e07180c7019d083e329865083f704e444e40c7897e031a0fac0f1023e280a000c029000102c658e860f0bd20392000c295043a02c417d81370e6219d4000867083c722fc63041c1879207040fa41a98daa06a20d3cc4d034d03561f280d4809f0af4027405d867e0172027c2c703c5004e01b80790026013a0ebc1d71111069e63b8c59034d07e616886c483ef125c5fb41f59a36354c16641e5907a210430f8844817b221405e890b1101077e42e8bf510b507661b480cc83af221c30d888a838317040e040018d1e198c00041d586d2359a0e9c2b101310746340867f0cde309c64841bd806a06f20e3c38b1181071615a8384829305240f540eb828a03aa0dfc3b50cb906f604280a7004506ee2aa8bee837307345b541b7836e28140db89e30396274a056c3f7015906de5758ba5039a2d920dac55514c506c61748c50835b04fc0a08cb7147906a60548e0f0d6235fa0cec08508ca03920c9c465010d030605181370181053e6248011011a088c6bc8465094e18140978d61029e134c187418d831a0bf20c8cd7905f9063626b80da805b00b46ac417f843e0bf20bec165177e0dcc17e417b847e0d4c34f870e82f3029c18080f682cb0dbc50740df8092037a0afc11308dd001e003853a82ab001c239414b800e32320a4c007037103a600380e8827b001c1474087800e021a098c0071879044e00385e08207001c6b240f7800e2942072c00707d1008e003802281bf091439340db843607e206cc21d1895035e1b28c9504c903565e5821281a717bc18940c38cc6000a01cc21d020500766ae808108ca001c053803918b604ac1808167099e036c64680e51a02031c00e819c817b187430f888e8007030c00180bc819b001c6778a45054d02d61e18d9e8167033c22980c680db17dc6c18dea80cf080c130402197062e6c6fe8a1e803717ec2fe8af4802b2d440778af4800f001c0d88007002a0332003c06d00ce001a00ac06d07220fac1eb801500360f646ec8d7d00be147427780210ea61d2c3a480b30e76164421580b502fa09ac0ea40b5800e00fc3ce85ab0c460fac036839107ae143c28e84ef0b2600843d987bd0f761e343b7832705b101b6069813d00da1d2401f80070b521e74059c02101a630cc359406d8042034c35980b3016a144c03640b587d6) (ReplayFast.packedGroup 6 0x90c078889b026e04fc0b6812d0c0a22ac0b9c0110666022a09bccb301f2277a03dc169022207d403d89ab06de087c09b8145092a26d209bc2431bb504864d480d71966276c07c8145092a27a207ccd2303fe085c17c808b0022042a06bc1f500f7048417e406780ce02545b54067831a14bc4e689a70486019c65982610486208a033c9cd02d2273c1b78139113e226c032ce0706b20712012c0030112317400f855b004a019407a802901f2019a032c169022227b44dc82430a5e03c44e18169028204cc44a80d71135009601289cd134e26fc121807a805300a402081c900c9019e56083bd02e5009604a80f915a1007e0d98c5d02d214bc088811f026e31244b6808d10360044012813f021606dc033813910462f0c0cd801e826f047c09b8249196600440128605021604fc17c81dd03fe078c4ee41dd83c6274a09bc11f02d204445e18b7503ba07d409089af026e2b720fac2ad0b5616c470241dd9786088c69e8011004a181409f81b7024204e46db8cfd1132225c0c788a2836f078c4d741b398ba037a08fc11f03ea26ba0c6c0f501e2269a090c0f103f503a618b8169028221242c788708007000c0908abb02422afc090822d156603a45528dc9197a0bf454e89a506de08fc0e780f51416335c13940e99b9200ec040852f197a03a45528aad153a0eec0c64121811208b40908c030a5e32f40d98095143d06ce4f58289018504861168089007604840458217175e0afc5084121845a37242978121197a09840bc8169022206dc1218095042a0bf40d989b8836f0bf40db89a9026e2b6a0dbc0f1027215ec44d41b38272226a0b9c169028229944d4802b0476098a090c22d1b9204846ae8227077605cc04a89df05fa27cc4e14173962605a40a089ed04f23552090c22d02d20eec09080f913522b04015823b0741048604a812081f32994589400381f2000c044817317062a8c4d18ab9077a0b520b9cabb011207b454c8aa5039631740b48111103e03d4078899a8073141c37e86fb0d121b443838728800703e404480031706300c5dc820f143d000e0018b7b175e28441df847e800707b41c780390006072c6ff400380720e3c0f684c3000605cc4f681cd018623141228e1c82e7130c0b482171aba04444f68279039a22a2001c3bb09860bf40018c5d15cd00e65b589d901ea2bac62a83c1007102fe0f681b707be02fc4294003806203c409c829507f60e6445b8002826b090c0e48c5506de087c3764123828a2f4468f817281f303e455d808911fe35e407d8c5d0246268c5538a8b150203d41de813482470224091838f11fe06cc6bc816918ba044407d89a501ea07341e088a9115a157420688b10b8a0a645e78a85026b04d415341b382d22ac44cf8aaf07be07341e080f511ca3194456412381122e0c54b899d18ba03d41e08a7d1af20bf409c88ff01f60a9c54340f9811203ec07c8c0318ba2bd458f8a11077e024207cc0fb02d23174088812301f103ee6bc8c5d08ca31244b6808d0022088c0858d6101f5048e1c78c5d0246287c57f8b29077a0242091c12101ea130c4174121938629944dc40f99af231746fc80f9189225b40088281021603ee2698d9881f32e0c0b480f907820a1a07cc9bf14ca269a06fcaf314ca2c6a061c0410185004e535802714c6048c5138a67092a004c07c804101be309c6628a6e81f3004c4cc40df8c9233ac4cc4013944e037c0908dbd09ba00dc10d80b9002605a429780fb0486125407186e10e1a15fc23182610a5a03940428c5301f10486533812101f7004c52640f98f0205140fe40df843a004e513855b14ce30a408080370aba0944614801314b229742e28660802714bc61484950aba00dc128801301be19745364013807e077401b8169052608841418cc10af215f425d860f01f631ac19c835f01f2004c05e83ad0d96297206fc4d701be292a091ca63004e048c5138a67133212540d9421d8a5e09720fec141147106f64cc81b3848229ba091ca63004e07f451381b3149a06f40918a66837b36f42ab84d514f212545378bd11a160aea091ca4d0243125452d8121024629ba0d9ca2714ce08742978a5b1b7a01441e386eb09aa0a7c53981bd071e14bc52682430546072c1dd898f11ca248c0d681b311850a8e69d8a32853f29cc5268a49077600c415583fb146109762548560843b0b0c53941fd944e298c0fe855b043a0a7c533421d8a5e296c01a80b91b7a01441e384c904ba12542c1870481d302e46de83c70dd612540744097843a025a14fc38f0736157414f8ddd024229e44c7825b12890a7e2ae83ad14e629e44c782a304b61b5c321850483fb298c2ad8a6303fa0a7c53341fd83fa299a151c3b51b850a7e1c7898f14e614bc1dd8a5b017236f41e3855d09ce0b444a241fd875e263c5398a31053e292204ac041012a31520f1c3bd04c504de02082450187024c04ac32d0cad01ee0a0807b0cbe0252037c139052a030c06c403980de195a013c039026e009c55e8c8117fe02240f18c5d03fa2b8c10789b283fb02245d981fd077a2862107c3bd08fd07f61078a1883c731745b48ad716ee02240fe89d6804f009c01c855b17dd04de5358039804e00e4523813718ba2a545a5851f03c62cf44e58b51159a07f61de820e826f291c0f18a95169614bc1518495011204dc4e38b371686)) (q (ReplayFast.packedGroup 6 0x7e0098a46803b057c07240138026007c01340138042125401d8c5d003e00740068029011e058402c84270026044440e401d8042125402c803b009e008400f803104ce0034213808f003a004c088808506de025409c8afd00a226ea04ac89f09520e2a042c04f05f90166044803a80a303d40a28cc51a3e05da027c01f004e00ec62e8021092a013c213803b01120444006801f0026023c0b080291039013e0108495004212a401d803104ce023c02786ab082e04b40b98604809f00c4006801f007600840448013196612a4213811104ce023c130800d009e22ac1bb8c1504822892027c00d047a27841208b988077007c07b4029828205145934021801a2fe400fc021005200ec0188267003e15441c5401f80a2007c014803b006215440b2804f04ce04c402c4051803e125401d404f99d220f200fc031005202e45e4836f009e017c00f8095010a014204ac031011e0584142805f04ce109c4258cd9012902e6120804f809e022450e804f011200a400f8031011e051417e81d11386007450c404f809e00c413380290472363453780290076007c018808f14d602140b08267028a12a40b281c6810b064c0bc404f803e31744cc8a6b010a013c018802905fa00ec0c9854d01ae030a027c085005200c4133804f046e29ac018802905fa0dbc01d801f04ce023c09081610172155c1c58285118102e6047816101be030a042c029007600c41338427017235a41e3858701c61c340278237010a29aa06bc14103a10216014803b003e00c4047808501ad037e0a0884681af023c0b082670aa205941c588c112060eec59140bf877a37f2028ca1904823022014c02100a229ac00f803b0a9a26640d6802901ad0146535803b003e00c4133842700a202fa061cb25162e06fc59440bf94b62f5c24a8a6e80a300d46de80b900a235a41e384e318620a8424a80c6810f218c31b886c80b308dc02788628077298c010cc5d003f007c57c80df00b2047c00f803104ce26e41208afb0a9a02fa00fc427023e044400f84071b29007e06f854d003e0eec1de811f143d007e00f854d01bd007e532811f006200844e18241003e2c943248461184e021c3738b0c80430164213811f022203c4018826708ca02fc043803b02720bf46e480e9004100ee1fd802f007628745cb823d018503a61338c8103da361440f40df823e00c40748a0701be04c4020801f1bee2e4a08fc08900b329ac02c806f892a298a02cc1bd011e298c02c816100de047c5168145145e06fc51483c7145e0eec426411f805e0fec091803b023e04cc2078413017228d2091ca651471047e2408a3c80b30164037cd6914de2f5c52d405994c629bc213808f00b229cc0df8a5a80b30f1c05c805901c635040954031801a00c45de803100de15345d3406f826a048c08f803100de02fe2138495190202fa09ac031024627b41208bb68247022408fca4d006301bc2138031023e317407d800d16022994595411f806203de0068a76806301bc0da855518ba0224213811101be109c044811f045a2dd40188a0715e6368c0498249002233ec13140e9940e09045f840d781ea3552042c08508ca029c65b85bf010e0c0407b8167061238241658585019638142548338812b03d440e406f976600340dd8c0c804f0034606401f808233aa009c427051e03c44dd400d884e023c013800d011201bc00980950486003406b8427011e007c6e482fd06de03a450389b90272048c24a8a1c81d33724297808f197a098404482fd011e05e407489c281af0034009808914310256009806f012a02244f6409580de293201dc0f117b1004e06b806f084e023c04a80c3048a004c5d9801f00760a445c64121831205e203fc42716b2005403f8b4481af023c213802680df01bc02f80d7084e00341168c5d022200540478427003e046620385fd105903e61f5882a80df003411680f90ab6003462e80d7011e109c013801f080e01bc08889b3142e275c07883fb09860e3c457406f98ba36bc1178af901e20fec5bf806f172903e60478427003e2fba006c08f001901be03782fc81af023c2138169004d01ee015811880cf005410a406580be08ea027c26711cd00b615a804e8053109c16982ce804b044c2ff400d884e004a001c027002605a400f8089004a000c03d80fb16f60034659802d14223154014865501de03e2016cae113ca2e2402082450059003629781f5001a090c03281c918aa00a432d80ef0d4a2ba41b7821f04d90196006816913de01944d8400d82d204441158ae103f60bf2001c089000631740128067001a35e406b8af481f31a5c1a98ade81af03e406b82431382028c0998cc3092a283207cc9e5161e028c0998371092a2eaa006c55b001a26c4574813515c100360068a1101af03bc014400d93ca2c3c17e8d730019019e5848ad513aa028c0998371092a2de2012c067163231745018b7302d2044408f8af100522e8c0498249196600445c880250c09024e5e181f503f5019e50181411a72195462e866f188a2bc2032c139052a0dbc45e80651175009609f80f8803f009c00981690112007c012806700f7125400e4067803e03ec08d81690222019c03d80f50052048406b8cb30af6030a016c0f9012604fc0168654824305a41208495053501ee00f80fb02d20444033852f024201ec65982611372) (ReplayFast.packedGroup 6 0xe2001c02913da0f34001402984ce2864503802907d6281a014c003094612ac4e5802900820674529853d18a10206250849917dd01ee0e1852080b32bac0dc40478b3e17fa004c00903290106010800301ce01044e1819d08ca1b045298c49003e32cc62885dd002215840d88411025e0ad40e18309098e0e8c29040418042000c0408495016205a462e81110236037c1088041141a06bc4da813301e22282020c143008201646a589bd137626b4304804680b310041d78439021226b2020c02108f6046c0b48041096615740144041823600842548c5d142a26c40848a130aaa00a64e18021008215342ab8a23133228840108029092a317450e810913710106020800302d201ec50f80590776367c1388a1080832664073804113d9039e01084a90aa200a2020c081138605a4511837701ce372465e82fd0716277c020829c81cf287c0f6838f1b0a276426188e481bf015c3898d9f0bba039c0cb40d98c12036206dc60901ad03662098207049902fe308815d017d035e1f5888a81a70f0c44640d199020342066ca6f133229e453b8a5b02b6299a061c367019902fe1b3809c8147015c05140b98362014c0b1825f013900a60148a1a8147010c1d540838102020c04740258b52009204bc3ff080614a204ac0570a6d000e00189a48127000c54a409180062a0a047c003144d01260018aba805f000c559402980522ecc50c800300e22af2014ca1904ce00a4017803b1816334c0248b7f071e060c0e584c3172a219c42b824f040607ac68282e510f621fc43c8319012a29aa024c03b17de334c4c48c0b130e14bc01b816b075a0f1c5f380ed09ae21a40248b95197a29aa024c4d701b60bf41188a6a8077000c55e402f80062af45f78a1907a6261c4c4816b006629aa014ca19042e36e4535401f894603ea006c6e90909000e05c803b0052000c5d98c0d005e286462a86550d2e0d4c5ca801f0172066c0bf4003812202e40c5800d011e000a01dc0b903160034047803b00072ffc0148003180900ee01d849b009102166068a1917ce14d46054049807612c401d8085005200ec00f8c5d01222d546068af9028a012450c8cc50cb215743428c0f02ea0642024c03b003e02e413f8daf045e2f9c5ca82fd0092025a048c4a30075007e0068a67003e00ee531802901722fe401d8b930122195434b835301b206445d340918112281c0148bf90076310c5c9403b9c2a00ec1118ba7045200a45fc80b902fe281a01dcbef1aba2bcc0068bed0172062c04780911636022c65980110066042c3028a07061600ec5a580ef0126124c704403b80522fe45f780b9007605fc5d3409197de3574579800d17da022c00780330122129c5a54091940e028c0068bed026602441b883ad156e1bfc5f840b9817e02e46408a62817f02fc05c40c1981e155c60540bf9902003400f8a6681732dd4006808f01722ddc001802916f902e62518b7e812b36b417e407f88ce179c072405b80b613840f7404f89de013c0f6881e809f073c0e68b66800b073c02780050d29013e11f81cf04de1a543518009194100a6014804f001a299a03dc3b30762287a033c4b11c29016603d89fc80a3126c712404f809e00a662e8028809f29ac2518a62805300a4028800d093612545ff402980a2013c033802915f6003457a802b15fe0efc02c8db109622b3202cc1cf039a2b9c56c822d146100a60338051009e00a402c800d00fe12c4600407f805600342588c03077e15545d781cf11fa04fc0a38b1f12da2ffa014c02b14e629bc1df8555149a073c6c08649184e00a4535405980fe00ac0068b5118020164601407f80fe02162518c0880ff128c0158b5500b2302a03dc3bf07662fa2033c54d00a301440068e2517d901465f7804f15e6014400684a717d901465f8802b169626141df83b317de2fcc53180510a9e2e9a028c05f001a01445f58b49130a019c25281f680a300342a5807b1892003c6a3871b00a22d1a03dcb4117b6019e0778145198a347c0924059877e2612028c3ad1309013e0178a19140e00342518a10805f38540448a6b01120034013c4a314cd008670a8a06803f128c535400d8042009c027800d0942014400f8c5d00b201ec033819b05fa008457c8b7f18122c842fe802f01460a54060406780b2014400f8021172a2dfc5d9808900cd0086010804e80f7014400f804f18ba109c044807b0336064c17e840715f22dfc50c82950bfa03cc41682a510ed01ee006808909562e545bf8bb300cf02fc50c40598aaa013a028cc81003d013e5f7801f001a013c24c8bf0809f109c0448da3009e2f0c5038c5d15e603cc015807b163616244b6404f99022dd40448a071af2066c5d38dfd1725010670f80d301c900ee62e814e806315cc14b40298e421b9c51e819314950086255800c803f00345318013895629aa006c00d00262d52006c01f002600345ae401f803e1254010401f8042007c2a6801316b5007e00f8c5d0052004c015807f0026109c00f8029078200ec027805f022213bc018818703da0e3c1d28041039e019c4544041811e058402f81111672019407588a4806300ac1e08013008200c2027c19300562cf4020c1cf0e122cca01dc0290082007c009842701f608b462e8d79084e0f0427782748053007c00980288063004c59e40298112272a010c0131695))) (q (q (ReplayFast.packedGroup 6 0x59c00583c50276002c000804302ce0f1409a80010086059c02f806502a20214095404380ca036404180b50002010c2958157001615142ab89ff02d60f140b282050a2202ac038813f025a0ef4098412d828e04b43048909031e23aa0a3c9470c1204b209fc0b5028d020e03880650002055c00f805f00160244055808309de0efc06d812b0986073409cc3eb11c904ae03280d88107000400f807100ae04d4041828a8123015c04840b580e200040ab853d01690196000800b00ca0f140b3850d00ca01c40958001003e002c1e2815f0912015c5a6864d0afe185c2ab800b0002028c0af801f0c9a12240b584b301c60664064c11b01790196000800b02ae0194064854101a50326032800102ae14f4064412b817e002a064c001016a019205fc4ab190229aa05ac157003e015c2a080918756020e064816c80e3002c251813880cb019465e814080cb0004640815b030a0ad400580a10786007c04180c900ae058c0ab818100a6010c02f816d01ce175405f80b518ce1a6c20f808100ca01c424a8090816b00f405a81ab0542042a05fc4bb0995029600b80a5030501fe03f80be8003000462e81408003000409f41218c12053a000c001024202bc0058089025504de24a800a8243000400584950259000609b8141076602bc4c18173024204e40918c810001048e251800a8243002c23d818d02460f3c2ab854d02d6023c6df8120831b002c251813082e704e4255800a81c7128c0b9815f0142038c6b840fd8402008a06fc0390689013e08380fd02990006000804e81730004473402f800202e401740a381be00ba041c001014600ba01cc083007102fe05f802e81d300bc00080e880830004020802e831700040d8802e81a7034c01740d18002034203fc08300fd0626108802e810f0004043401d81060072081c0830205061e000880e8293020c000814880cb000403240b1810602c2021c001008600ba0c1c1d3005d05f6000817c825304a4017413b800204ea0c0c001082105fe00086aa82ef00042af40078106001a0bac673005d055604181548297020c0a5411d823a00ba0b9c9f1005d05b60418da082d700045df40dd81ba00ba0b3c88d005d05964b5802e82c717740174161800232a209ec13d005d027e04f802e82bf367c01740a180020284017400b805e0004005415d9b0e00ba0adc00114aa00ba0acccf7005d0116022802e82af252401741518002364a0a7c537005d044e0418112829b094c017409b813600ba0a3c00117790516000856082830004526413f80022b9a09cc001176504de0008ba0826b00045dc413380022e32098c001175d04b60008bb6825700045d8412380022ea2090c0011769039604180e4823f000412f411b80020e2a08cc0010719042e00082368213000411c40fb800208d207bc00103d503be00081f081d700040f4404b809600ba06dc00103d903660008b6a8047020c011409d813a00ba04cc099005d035e628802e819b0544017405780ae00ba062c00102fa030e414887d00c62142012c083004901ee01780010bba104403d81b0816b00bc00080b480b300045758059177101ce0008072816b140467081b080a700bc00082c700a606c202ac02f00aa031204ac001056a0b041c6408f810600bc0ec80c3013901c66018833105e13c4418400d805e020c6cf888d12921c4c0648218800300042aa802f079a00045358495005e00042ae8a7914ee0034213807114de03343048094801b023c0068a6f14d61254000400d811e000400680d714ce296c25880b481af29dc06b855b0001035e53980010aba29e401780710a66000a05ac02f04e202d2042c1cd10ad00065318665000235e45e14001805e091c006807100062c6c5c98b750002372a01dc02f08b209a2016c2b71a5900360068a63005e091c006802d09d62fba016c00d1af2298a00fc713005d0036006801f0ab6128c605400d803e00bc03880030936128c2578c09181e155460685330c122f9c06980b50e261354207813f001a36a200fc55d0aaa007c075803b0c2a035c016856d0aee17fc259802f029a027413e85bb017900b601780ed005a00fc07582cd0076007c2598383030200bc01d855b003e0364259814d1aea027413b827b0032003c17381a501090366017801f0076295c25940d78076007c06b81690965035e0178b57008a29e200fc02f0ab600ec076802d003e067425e80d701b203bc06d8a7a81df00bc02b8cb10d3a0eaa06dc02f0076304c00f855b0422297453a841307d624f206cc02f01ae156c016819d097a007c075803b0c2a01c400183bd01b629bc53b80d914b60fac44640db982e036c60840d7805e156c075803b0c2a01c40018c07180630046028609077e035a076c02f00a6055c04c40eb805e092c0ac809c81271a345bf404f80be04445d6822b009d0226044849b17fd02160178071010a2dfa047c3cd005d02260488089011d024621380810006044410984270231023e040803b17be109c20389f9107d00ee678802f807600ba024c3c7000500ee62e808e805f00ec024802f0956024a024c09102d200bc07580ed00060444077804901e30ef407c40ed8112023a075c4a3005d03a665c82571b0e027400c805319ce095418384b102c5039e2b7862680830f1405040038006266201cc265062900a626184d70762) (ReplayFast.packedGroup 6 0x1400880130016037408882b301de31740858109092a008401e864f014a027435a820508e20392002c0050022004c00a80050022004c62e8044804311940ce8209026204bc00b80d6800b008400580130022001401b8113005220941a086670b56207c30080830aae2d6a014c037103600840098029064e01744144029800a0bf4030800b002600441d68029092a038c051406181f2002a01bc005103600840058835092a00dc412832f0952004c008808f106e01844148067023501862cb81f8806f002c24a8835000a206c0108013006e018418b832b023620a2030c08f1a0e20dc419861b0bb216345e785f706761cb44148c7905ba0dea002c021042e0044000800b002600dc0308317092a023c41b806710520ddc1b6837500d220d42ec8065066e341c41388330b1a1ccc2fb872b0e4a1c6435d85c70b9208cc1e0800480cb00dc0058495011e20dc03488350bb20044000801300420184033882906ea0ddc18b881b104a01b405b882d08e20194072406980220004009800b004200dc0308495011e20dc033882906ee206c1a08477104a032c41680b71605019601b800b092a023c41b88350bb20044000801300420184033882906ea0db41bb8317104a0d142cb806d04121ccc057852f00c9019e18b80010036008c177833b067e207c4198825106a020c0e484c080c3046c0be882880430044009808d0042011653380f5148d00de254800a8043002c0468a6701e2004600880138026002a008c021006e012c0b18117007e004405384a30a9a062c0c082c900fa043c03040378952125402581630132045c1f58045028a14f40ce402d81ae060c10281028023012c0058495022e0264008818301c200b401980fd011500b600584a9092a012c008818302fe02640b1864f02ba01ac03f811707d601f40a2851b005a08140aa80bc805b002c0258163092a0264008864f00d605740c1802d095205fc1f58003006e051403e851b05960384034806700fe045c05e85f302aa320c106834300e605f404340118016045c0ce820d07d616fc232804b0132048c0978011000619b403c406b80ce002c2548117092a048c035819d040a023453c407180fa04ac0a2406b9826012c0b180990306193c01682cb01c201a46038b2d1c262c0a034c117007e012c0878035027a029c0a4807480cf002c2548b5f0096002c04c815d022e048c03380a700d20f94106820b00d616fc097801100f2000c0958d6e80d7012c04c84950306052c0198a4302422d72034c0a7009602640b184a900fe12540aa819d0306193c0bf807d0a3602f2033c00b009612a40ae814480b7043409582cc808b193c016800300fa00dc034402b85de008a014c3b3077a2d0a011c1750231006e0ba8070802712ac004c00900ce008c2778013017e01da009c00900ce008c04183bf10a60f0c00984ef0056028400d80590252130c5c2808516dd008e0048067010200fc6058c0913120f3c2a68557181a02c4607860911160ecc5f3805701a6016c0b1851101fe217c031883680132ffc5358c5d008a028400d85fd03360bf4011802b00020ef457c8b2116fe03cc0e4821f052a02ec004806a8047011462e804b022e00cc04c808b019a08041028029004501661c7807700b2215a050ccbd003501be02a80ea8093002c00dc01b009212ac5ca40498092128c00d8b948093006c0688c5d1b922d8c0998c4900660724024806e8037006c068404183e6349a014c0ad01c9006e00d801d8066312200dcc5d1b92000400d84a301122dfc60481c9003a153403b838f0126302c1df8138803b00340218c0d17ce00a40bd80c08037000462e8dc9003607245758ad916f62dfc0208b6f130612545c0401b8092317400d80a117fe022457c840701e6229c07780dd022a0b9c1768c49008a0ad4159800f0072062c06b83450aa214f4018801c8143012462e80a08037012462e801b014312ac037c0ef002a207a024cdc900aa01dc624800f0a9a062a006c31b0019010e1e180a0801b003453540278096045c073803700920262006ca63004e298c00684ab06c100360a0842714c605dc10b806f14de04d453c8043020a00340d3825b0202062452d8413127d010e213806f14de257c0b48a63017205dc01583bd01ea096452d8057015628f402180ef01f102ae213806f14de298c015825914b603d41de813514f202e40bb81431c2604945188683007a0a8464f80c70156057c1e28a72826b12a4531409185ca067c06d401f82ae007c2a0853d01a60242098c205021504b61768110820b00dc08280a700f1045e02580d6821f012c01a809901ae012603c828d00050036024800c81c70fac071405f80be043a08ac05f0229044602f811681df017c08840eb80be03ba06dc05f01d501de02f80da800701dc001407980f2000a03ac075000501f603e80028257079c001410d83b6000a082c1e10005039e1e8800281b3041400140b5821a000a053c3d30005019e0338002806700cc0014035806a000a01bc0370005012e025800280f701ec06b4029839600a2002c0050001029605380a480ff01fc05840ab99b60002042c083187501062a6804080ef012c03b4079809601e203ac04b00e9020e0e7800080e30bac08c406581ce1a6c2044043807a054a000c0650002002c0218167078a0e3c09580010086)) (q (ReplayFast.packedGroup 5 0x5600f80130c3200ac01380150069006600c8030804f00140058011006600dc0098bdf01da00e42dd802f007e116c22b803b0096009c03e816300aa016c07b403b800a0044019803700262f7c07680390c3200ac2dd801f007e00ec02a809102b20b341a2835f013900ee000802f0c32004c015845708b600440198037006100e60098011006600dc017845705e60bd403e80010c3200ac018c0c306ee291a010c051005d007e017800b0936001400581130c3200440178013006600dc19f8039008e011401f83eb03ca2f7c076801f022e009c07d80e90041007e002803717be03b41f581130bfe15c401280470062321401d809b0a9a007c2748a69082a1094026403b800a0fac0188341067e00dc01f814500860474112805300ae034c01d81630382144417b405389da148406d805f056e049a021c04301f601ec02984251a4e013602f845e806718640268015006501760178051011d00ce00286190026046c0198305006900ce30c8013023600bc0058061003200cc0248129028a0f3c2e681a1018a0172030c6190026032202fc0dd05e2017a019c03301ce01e2017c00500160024017405d800a2d52026c0050c050116002856d0aee17fa01ccddf03aa027201ac845107a1874421402f805e00d201bc229009100d60028619096500be002800b01123174016c00514d500a6002804c8007036401a80028043053405a80708033015401f85bb0a3637a4179806f004e03da008c00b002a21bc00c88630c3a187c436886b0c5e142c00840198026002c30c802300360bb4008c3eb0021005630c8007800e023a008c821109e2194031807c800f01fc30680070a86123c04e400d85720b1408c40058016128c00580130022001407780dd18ba044415a82b305e200540108495003200340bc883b109e00bc041854d09f500660098011000a03bc0058495014a037408882e7057200fc00c819d0b7e025c10680cf001e035a00cc01300220014077800b00421254052801501ba044415c803f0306003c00c86b501aa025c0724021802a0014008801301ba044417882e705660ad4077812d06860d1c014813702e202940c1864f001e027435a820d004100a60088001001a00e4431884f033a09ac430853d02c1005600280110026002c06e811105ce0acc15c812d01de317400a802901f602a401e802d006e125405280ce806f00fc201852501ca067423a80de805b0044009800b01ba044417882b3056a0ae4077811f0316027c04e84950c9e067425d81a88053005400280110026037408882e7056604b4077813702e200b432780a5001e027435a820513f6008623a80e4802b) (ReplayFast.packedGroup 4 0x2d003a002c0018557000a000460740038016001401680a101260162000c001042e02340164001800a002c0048005001600bc00683cf0026000c00886190002046c00d8c7f005600dc30c8007000a077c0418a6880030054005802f001a0f3c00980110c32005c00c8045000202cc24d80a48003000c00083cf007e003c01e81a301ae03ec03b8aeb10ae013c40f8851107205bc1d24019801a00bc22b8018802f1864024812902890056005802f001a0f3c008861918ee005400b80198c32001c05e40158676046a006c00d18ba004a006c02f001a116c00a4017800a311a00ac013001600bc0018001001a18640158018801b186402e8005001600bc0098011007e1864006849b188e02940228025019e032c007803d01ba041c06b814d01f50036005802f0026000c008803f0c32075c05e817502360254006801b1a4a009c0ef400381ce000a009c0210c32023c0028015003e00440198037002600bc0058619017a0254006802300360ccc19d8a3b05da077c0188083005229a4112854d002d00c6073807c8053007c00a800b0026186405e801b03be008c1768033005e00440008aeb079e075c013c06300ce20da00bc00517be00fc0c3818b022e005c041802914d211b4235804101f5)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17964 : (runProg 6 (evenMask 217) (s17964,get4 s17964 0) p17964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h78 h98 h103 h112 h118 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u40 := (R u38 (R u37 (R u34 Z1906 34) 37) 38)
  have u46 := (R u38 (R u37 (R u34 Z1910 34) 37) 38)
  have u54 := (R u38 (R u37 (R u34 Z1911 34) 37) 38)
  have u6 := (R u38 (R u37 (R u34 Z1912 34) 37) 38)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s17964 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4632,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1069,Z6855,Z1069,Z1069⟩,⟨Z2156,(R (R Z7824 u54 54) u118 118),Z2156,Z2156⟩,(R Z3206 u118 118)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4856 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u120 Z1242 120),Z7049,(R u120 Z1242 120),(R u120 Z1242 120)⟩,(R (R (R Z2404 u39 39) u45 45) u48 48),Z3470⟩,⟨⟨Z600,Z5452,Z600,Z600⟩,⟨Z1469,(R (R Z7290 u54 54) u118 118),Z1469,Z1469⟩,Z2663,Z3820⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R (R Z6618 u40 40) u54 54) u118 118),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1646,(R (R Z7558 u54 54) u118 118),Z1646,Z1646⟩,(R u121 Z2941 121),Z4198⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4736 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1122,(R (R Z6881 u54 54) u118 118),Z1122,Z1122⟩,Z2220,Z3277⟩,⟨⟨Z406,(R Z4911 u78 78),Z406,Z406⟩,⟨Z1350,(R Z7112 u46 46),Z1350,Z1350⟩,(R u112 Z2470 112),Z3545⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z5540,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1506,(R (R (R Z7385 u46 46) u54 54) u118 118),Z1506,Z1506⟩,Z2697,Z3866⟩,⟨⟨Z921,(R Z6742 u46 46),Z921,Z921⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z7657 u54 54) u118 118),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u121 Z2974 121),Z4316⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4765 u8 8) u72 72) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1154,(R (R Z6940 u6 6) u46 46),Z1154,Z1154⟩,(R u112 Z2250 112),Z3321⟩,⟨⟨Z484,Z5211,Z484,Z484⟩,⟨(R u91 Z1387 91),Z7176,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u34 Z2551 34),Z3613⟩,⟨⟨Z726,Z5767,Z726,Z726⟩,⟨Z1544,(R Z7453 u40 40),Z1544,Z1544⟩,(R u120 Z2839 120),(R (R Z4000 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),Z6772,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1838,(R (R Z7702 u54 54) u118 118),Z1838,Z1838⟩,(R u121 (R u91 Z3041 91) 121),Z4416⟩⟩,⟨⟨⟨Z149,(R (R Z4799 u8 8) u72 72),Z149,Z149⟩,⟨Z1197,(R (R Z7012 u6 6) u40 40),Z1197,Z1197⟩,(R u101 Z2304 101),Z3413⟩,⟨⟨(R u91 Z550 91),Z5371,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1404 27),Z7231,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2630,Z3716⟩,⟨⟨Z772,Z6122,Z772,Z772⟩,⟨(R u91 Z1591 91),Z7489,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u120 (R Z2907 u118 118) 120),Z4084⟩,⟨⟨Z1031,Z6816,Z1031,Z1031⟩,⟨(R u101 Z1898 101),Z7778,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z3136 121),Z4532⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4684,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1077,(R Z6862 u40 40),Z1077,Z1077⟩,⟨(R Z2167 u98 98),(R (R (R Z7834 u46 46) u54 54) u118 118),(R Z2167 u98 98),(R Z2167 u98 98)⟩,Z3219⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R Z4866 u8 8) u72 72),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7061,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u112 Z2415 112),Z3489⟩,⟨⟨Z609,Z5472,Z609,Z609⟩,⟨Z1483,Z7313,Z1483,Z1483⟩,(R u120 Z2674 120),Z3824⟩,⟨⟨(R u65 Z866 65),(R (R (R Z6664 u46 46) u54 54) u118 118),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1655,Z7571,Z1655,Z1655⟩,(R u121 Z2945 121),Z4252⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4740 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,(R Z6908 u6 6),Z1129,Z1129⟩,Z2225,(R u120 (R u112 Z3298 112) 120)⟩,⟨⟨(R u65 Z441 65),Z4946,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,(R (R Z7125 u54 54) u118 118),Z1356,Z1356⟩,(R u112 Z2475 112),Z3564⟩,⟨⟨Z660,Z5580,Z660,Z660⟩,⟨Z1513,(R (R Z7392 u54 54) u118 118),Z1513,Z1513⟩,(R u101 Z2745 101),Z3875⟩,⟨⟨Z932,Z6752,Z932,Z932⟩,⟨(R Z1814 u103 103),(R Z7667 u46 46),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u121 Z2978 121),Z4336⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4770 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1180,(R (R (R Z6956 u6 6) u54 54) u118 118),Z1180,Z1180⟩,(R u112 Z2256 112),Z3351⟩,⟨⟨(R Z507 u78 78),Z5324,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1391 91),Z7197,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2582,Z3632⟩,⟨⟨Z747,Z5780,Z747,Z747⟩,⟨(R u27 Z1554 27),(R Z7464 u40 40),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2858 u103 103),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨Z1001,Z6789,Z1001,Z1001⟩,⟨Z1852,(R (R Z7724 u54 54) u118 118),Z1852,Z1852⟩,Z3075,Z4440⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4808 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1202,(R (R Z7023 u6 6) u46 46),Z1202,Z1202⟩,(R u101 Z2317 101),Z3433⟩,⟨⟨(R u91 Z558 91),Z5379,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1424 91),Z7241,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2644,Z3754⟩,⟨⟨Z777,(R (R Z6282 u54 54) u118 118),Z777,Z777⟩,⟨(R u91 Z1598 91),(R Z7506 u46 46),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u120 (R Z2911 u118 118) 120),Z4120⟩,⟨⟨Z1036,Z6824,Z1036,Z1036⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z7791 u54 54) u118 118),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,(R u121 Z3143 121),Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4704,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1091,(R (R Z6866 u54 54) u118 118),Z1091,Z1091⟩,⟨Z2171,(R (R Z7843 u54 54) u118 118),Z2171,Z2171⟩,Z3259⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z4902 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1307,Z7075,Z1307,Z1307⟩,(R Z2434 u103 103),Z3512⟩,⟨⟨Z613,Z5509,Z613,Z613⟩,⟨Z1496,Z7338,Z1496,Z1496⟩,(R u120 Z2680 120),Z3841⟩,⟨⟨Z898,(R (R Z6704 u54 54) u118 118),Z898,Z898⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z7605 u40 40),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u57 Z2949 57),Z4272⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z4746 u8 8) u72 72),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1138,(R (R (R Z6914 u6 6) u54 54) u118 118),Z1138,Z1138⟩,Z2232,(R u112 Z3302 112)⟩,⟨⟨Z471,Z5044,Z471,Z471⟩,⟨(R u91 Z1378 91),(R Z7148 u40 40),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u112 Z2479 112),Z3572⟩,⟨⟨Z670,Z5653,Z670,Z670⟩,⟨Z1527,(R (R Z7408 u54 54) u118 118),Z1527,Z1527⟩,Z2824,Z3881⟩,⟨⟨Z936,Z6757,Z936,Z936⟩,⟨(R u34 Z1821 34),(R Z7673 u46 46),(R u34 Z1821 34),(R u34 Z1821 34)⟩,(R u121 Z2982 121),Z4364⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4788 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1187,(R Z6988 u6 6),Z1187,Z1187⟩,(R u112 Z2262 112),Z3359⟩,⟨⟨(R Z511 u78 78),Z5337,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u27 Z1395 27),Z7203,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R (R Z2592 u98 98) u118 118),Z3642⟩,⟨⟨Z755,Z5974,Z755,Z755⟩,⟨(R u27 Z1565 27),(R (R Z7471 u54 54) u118 118),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u120 Z2893 120),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨Z1011,Z6797,Z1011,Z1011⟩,⟨Z1862,(R Z7769 u40 40),Z1862,Z1862⟩,Z3100,Z4468⟩⟩,⟨⟨⟨Z183,(R (R Z4815 u8 8) u72 72),Z183,Z183⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z7030 u6 6),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,(R u112 Z2356 112),Z3445⟩,⟨⟨Z578,Z5409,Z578,Z578⟩,⟨(R u91 Z1428 91),(R Z7265 u40 40),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2649,Z3776⟩,⟨⟨(R Z798 u8 8),Z6402,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1621,Z7537,Z1621,Z1621⟩,(R u121 Z2932 121),(R Z4140 u78 78)⟩,⟨⟨Z1040,(R (R Z6836 u54 54) u118 118),Z1040,Z1040⟩,⟨(R u121 Z2093 121),(R (R (R Z7809 u40 40) u54 54) u118 118),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3155,Z4588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4732,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1096,(R (R (R Z6871 u46 46) u54 54) u118 118),Z1096,Z1096⟩,Z2201,Z3264⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4906 u78 78),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1329,(R (R Z7092 u54 54) u118 118),Z1329,Z1329⟩,(R u112 Z2465 112),Z3521⟩,⟨⟨Z617,Z5521,Z617,Z617⟩,⟨Z1501,(R Z7370 u40 40),Z1501,Z1501⟩,(R u120 Z2690 120),Z3860⟩,⟨⟨Z908,(R (R (R Z6728 u6 6) u54 54) u118 118),Z908,Z908⟩,⟨(R u34 (R Z1736 u33 33) 34),Z7625,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,(R u57 Z2954 57),Z4296⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4752 u8 8) u72 72) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1147 u118 118),(R Z6927 u6 6),(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z2239,(R u120 (R u112 Z3307 112) 120)⟩,⟨⟨Z480,(R Z5086 u78 78),Z480,Z480⟩,⟨(R u91 Z1382 91),Z7154,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u121 Z2516 121),Z3579⟩,⟨⟨Z683,Z5751,Z683,Z683⟩,⟨Z1533,Z7429,Z1533,Z1533⟩,(R (R Z2831 u39 39) u56 56),(R (R Z3984 u8 8) u72 72)⟩,⟨⟨(R u91 Z964 91),(R (R Z6761 u54 54) u118 118),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1828,(R (R Z7682 u54 54) u118 118),Z1828,Z1828⟩,(R u57 (R u27 Z3015 27) 57),Z4388⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4794 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1193,(R Z7005 u6 6),Z1193,Z1193⟩,(R u112 Z2267 112),Z3386⟩,⟨⟨(R u27 Z531 27),Z5350,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1399 27),(R (R Z7212 u54 54) u118 118),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2616,Z3651⟩,⟨⟨Z764,(R (R Z6018 u54 54) u118 118),Z764,Z764⟩,⟨(R u91 Z1584 91),(R (R Z7480 u54 54) u118 118),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u120 Z2903 120),(R Z4052 u78 78)⟩,⟨⟨Z1021,(R (R Z6803 u54 54) u118 118),Z1021,Z1021⟩,⟨(R Z1866 u98 98),(R Z7774 u40 40),(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R u57 Z3106 57),Z4512⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4832 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1232,(R (R (R Z7035 u6 6) u54 54) u118 118),Z1232,Z1232⟩,(R (R Z2380 u78 78) u102 102),Z3456⟩,⟨⟨Z589,Z5432,Z589,Z589⟩,⟨Z1447,(R (R (R Z7280 u46 46) u54 54) u118 118),Z1447,Z1447⟩,Z2656,Z3792⟩,⟨⟨(R (R Z803 u8 8) u48 48),Z6526,(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨Z1627,Z7547,Z1627,Z1627⟩,(R u121 Z2936 121),(R Z4168 u78 78)⟩,⟨⟨(R (R Z1065 u5 5) u53 53),Z6851,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z2117,(R (R (R Z7815 u40 40) u54 54) u118 118),Z2117,Z2117⟩,(R (R Z3183 u46 46) u54 54),Z4612⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4640,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1070,(R Z6856 u40 40),Z1070,Z1070⟩,⟨Z2162,(R (R Z7827 u54 54) u118 118),Z2162,Z2162⟩,(R Z3208 u118 118)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4857 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u120 Z1245 120),(R (R Z7050 u54 54) u118 118),(R u120 Z1245 120),(R u120 Z1245 120)⟩,(R (R (R Z2406 u39 39) u45 45) u48 48),Z3471⟩,⟨⟨Z605,Z5454,Z605,Z605⟩,⟨Z1470,(R (R Z7291 u54 54) u118 118),Z1470,Z1470⟩,Z2667,Z3821⟩,⟨⟨(R u1 Z836 1),(R (R (R Z6619 u40 40) u54 54) u118 118),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1649,(R (R Z7561 u54 54) u118 118),Z1649,Z1649⟩,(R u121 Z2942 121),Z4204⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4737 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1124,(R (R Z6882 u54 54) u118 118),Z1124,Z1124⟩,Z2221,(R u120 Z3292 120)⟩,⟨⟨(R u1 Z411 1),(R Z4915 u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1352,Z7114,Z1352,Z1352⟩,(R u112 Z2472 112),Z3547⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z5545,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1507,Z7388,Z1507,Z1507⟩,(R u101 Z2738 101),Z3868⟩,⟨⟨Z928,Z6744,Z928,Z928⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z7660 u40 40),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u121 Z2975 121),Z4320⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4766 u8 8) u72 72) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1158,(R Z6941 u6 6),Z1158,Z1158⟩,Z2253,Z3326⟩,⟨⟨Z485,Z5271,Z485,Z485⟩,⟨(R u91 Z1388 91),(R Z7182 u46 46),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u34 Z2557 34),Z3615⟩,⟨⟨Z728,Z5774,Z728,Z728⟩,⟨(R Z1547 u78 78),Z7454,(R Z1547 u78 78),(R Z1547 u78 78)⟩,(R u120 Z2841 120),(R (R Z4004 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),(R (R Z6776 u54 54) u118 118),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1849,(R (R (R Z7709 u40 40) u54 54) u118 118),Z1849,Z1849⟩,Z3052,Z4420⟩⟩,⟨⟨⟨Z161,(R (R Z4802 u8 8) u72 72),Z161,Z161⟩,⟨Z1198,(R (R (R (R Z7013 u6 6) u40 40) u54 54) u118 118),Z1198,Z1198⟩,(R u101 Z2307 101),Z3415⟩,⟨⟨(R u91 Z554 91),Z5372,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1421 91),(R Z7232 u46 46),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2639,Z3726⟩,⟨⟨Z773,Z6126,Z773,Z773⟩,⟨(R u91 Z1592 91),(R (R Z7498 u54 54) u118 118),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u120 (R Z2908 u118 118) 120),Z4088⟩,⟨⟨Z1032,(R Z6821 u40 40),Z1032,Z1032⟩,⟨(R u101 Z1899 101),Z7780,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z3137 121),Z4536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4688,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1081,(R Z6863 u46 46),Z1081,Z1081⟩,⟨(R Z2168 u98 98),(R (R (R Z7837 u46 46) u54 54) u118 118),(R Z2168 u98 98),(R Z2168 u98 98)⟩,Z3233⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4867 u8 8) u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7064,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u112 Z2418 112),Z3491⟩,⟨⟨Z610,Z5494,Z610,Z610⟩,⟨Z1487,(R (R Z7317 u54 54) u118 118),Z1487,Z1487⟩,Z2675,Z3825⟩,⟨⟨Z883,(R (R Z6678 u54 54) u118 118),Z883,Z883⟩,⟨Z1656,Z7574,Z1656,Z1656⟩,Z2946,Z4256⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R Z4741 u8 8) u72 72),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1132,(R (R Z6911 u6 6) u46 46),Z1132,Z1132⟩,Z2226,(R u120 Z3299 120)⟩,⟨⟨(R u65 Z443 65),Z4968,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1357,(R Z7139 u46 46),Z1357,Z1357⟩,(R u112 Z2476 112),Z3568⟩,⟨⟨(R Z666 u78 78),Z5584,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨Z1516,(R (R Z7395 u54 54) u118 118),Z1516,Z1516⟩,(R u101 Z2746 101),Z3876⟩,⟨⟨Z933,Z6753,Z933,Z933⟩,⟨(R Z1817 u103 103),Z7668,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u121 Z2979 121),Z4348⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4773 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1182,(R (R (R Z6968 u6 6) u54 54) u118 118),Z1182,Z1182⟩,Z2258,Z3352⟩,⟨⟨(R Z508 u78 78),Z5327,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 Z1392 91),Z7198,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R (R Z2588 u98 98) u118 118),Z3633⟩,⟨⟨Z749,Z5804,Z749,Z749⟩,⟨(R u27 Z1558 27),(R (R (R Z7465 u40 40) u54 54) u118 118),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u120 Z2890 120),(R (R Z4020 u8 8) u72 72)⟩,⟨⟨Z1002,(R (R Z6790 u54 54) u118 118),Z1002,Z1002⟩,⟨Z1853,(R (R Z7727 u54 54) u118 118),Z1853,Z1853⟩,Z3076,Z4448⟩⟩,⟨⟨⟨Z165,(R (R Z4810 u8 8) u72 72),Z165,Z165⟩,⟨Z1206,(R (R (R (R Z7024 u6 6) u46 46) u54 54) u118 118),Z1206,Z1206⟩,(R u101 Z2320 101),Z3439⟩,⟨⟨Z560,Z5381,Z560,Z560⟩,⟨(R u91 Z1425 91),(R (R Z7245 u54 54) u118 118),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2645,Z3756⟩,⟨⟨Z778,(R (R Z6338 u54 54) u118 118),Z778,Z778⟩,⟨Z1606,(R (R Z7509 u54 54) u118 118),Z1606,Z1606⟩,(R u57 Z2929 57),(R Z4124 u78 78)⟩,⟨⟨Z1037,Z6825,Z1037,Z1037⟩,⟨(R u120 (R u112 Z2054 112) 120),(R Z7799 u40 40),(R u120 (R u112 Z2054 112) 120),(R u120 (R u112 Z2054 112) 120)⟩,(R u121 Z3144 121),Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1093,Z6867,Z1093,Z1093⟩,⟨Z2175,(R (R Z7847 u54 54) u118 118),Z2175,Z2175⟩,Z3260⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z4903 u8 8) u72 72),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1321,Z7078,Z1321,Z1321⟩,(R u112 Z2462 112),Z3515⟩,⟨⟨Z614,Z5510,Z614,Z614⟩,⟨Z1498,(R (R Z7340 u54 54) u118 118),Z1498,Z1498⟩,(R u120 Z2684 120),Z3854⟩,⟨⟨Z901,(R (R Z6706 u54 54) u118 118),Z901,Z901⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z7609 u40 40) u54 54) u118 118),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 Z2950 57),Z4276⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4748 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1143 u118 118),(R Z6918 u6 6),(R Z1143 u118 118),(R Z1143 u118 118)⟩,Z2233,(R u120 (R u112 Z3304 112) 120)⟩,⟨⟨Z472,(R Z5075 u78 78),Z472,Z472⟩,⟨(R u91 Z1379 91),(R (R (R Z7149 u40 40) u54 54) u118 118),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u112 Z2484 112),Z3574⟩,⟨⟨Z672,Z5660,Z672,Z672⟩,⟨Z1528,(R (R Z7420 u54 54) u118 118),Z1528,Z1528⟩,(R (R (R Z2827 u39 39) u53 53) u56 56),Z3882⟩,⟨⟨(R u27 Z941 27),(R Z6758 u46 46),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u34 Z1822 34),(R (R (R Z7675 u46 46) u54 54) u118 118),(R u34 Z1822 34),(R u34 Z1822 34)⟩,(R u57 (R u27 Z3003 27) 57),Z4372⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4789 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1188,(R (R (R Z6989 u6 6) u54 54) u118 118),Z1188,Z1188⟩,Z2264,Z3382⟩,⟨⟨Z512,Z5338,Z512,Z512⟩,⟨(R u27 Z1396 27),(R Z7207 u40 40),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R (R Z2593 u98 98) u118 118),Z3645⟩,⟨⟨Z758,Z5982,Z758,Z758⟩,⟨(R u27 Z1566 27),Z7472,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u120 Z2894 120),(R (R Z4040 u8 8) u72 72)⟩,⟨⟨Z1013,(R Z6798 u40 40),Z1013,Z1013⟩,⟨Z1863,(R Z7771 u40 40),Z1863,Z1863⟩,Z3101,Z4476⟩⟩,⟨⟨⟨Z187,(R (R Z4816 u8 8) u72 72),Z187,Z187⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R (R Z7031 u6 6) u54 54) u118 118),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,(R u112 Z2358 112),Z3446⟩,⟨⟨Z580,Z5410,Z580,Z580⟩,⟨(R u91 Z1429 91),(R (R (R Z7269 u40 40) u54 54) u118 118),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2650,Z3780⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R (R Z6438 u54 54) u118 118),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨Z1622,(R Z7539 u40 40),Z1622,Z1622⟩,(R u121 Z2933 121),(R Z4152 u78 78)⟩,⟨⟨Z1041,(R Z6848 u40 40),Z1041,Z1041⟩,⟨(R u121 Z2102 121),(R (R (R Z7812 u40 40) u54 54) u118 118),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3158,Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4733 u8 8) u72 72) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1097,(R Z6872 u46 46),Z1097,Z1097⟩,Z2205,Z3265⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4907 u78 78),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1330,(R Z7099 u40 40),Z1330,Z1330⟩,(R u112 Z2466 112),Z3522⟩,⟨⟨Z618,Z5529,Z618,Z618⟩,⟨Z1503,(R (R (R Z7374 u40 40) u54 54) u118 118),Z1503,Z1503⟩,(R u120 Z2691 120),Z3861⟩,⟨⟨Z910,Z6731,Z910,Z910⟩,⟨Z1765,(R (R Z7627 u54 54) u118 118),Z1765,Z1765⟩,(R u57 Z2955 57),Z4304⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4753 u8 8) u72 72) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1148,(R Z6928 u6 6),Z1148,Z1148⟩,Z2243,(R u120 (R u112 Z3310 112) 120)⟩,⟨⟨Z481,(R Z5102 u78 78),Z481,Z481⟩,⟨(R u91 Z1383 91),(R (R Z7155 u54 54) u118 118),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u121 Z2519 121),Z3589⟩,⟨⟨(R Z694 u46 46),Z5752,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1537,Z7430,Z1537,Z1537⟩,(R u120 Z2834 120),(R (R Z3988 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),Z6762,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u34 Z1832 34),Z7683,(R u34 Z1832 34),(R u34 Z1832 34)⟩,(R u121 (R u91 Z3029 91) 121),Z4400⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4796 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1194,(R (R (R Z7006 u6 6) u54 54) u118 118),Z1194,Z1194⟩,(R u112 Z2268 112),Z3388⟩,⟨⟨(R u91 Z544 91),Z5352,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1400 27),Z7215,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2619,Z3704⟩,⟨⟨Z765,(R Z6054 u6 6),Z765,Z765⟩,⟨(R u91 Z1585 91),(R (R Z7483 u54 54) u118 118),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u120 Z2904 120),Z4068⟩,⟨⟨Z1025,Z6806,Z1025,Z1025⟩,⟨(R Z1867 u98 98),(R Z7775 u40 40),(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u57 Z3112 57),Z4516⟩⟩,⟨⟨⟨Z191,(R (R Z4843 u8 8) u72 72),Z191,Z191⟩,⟨(R u120 Z1234 120),(R Z7036 u6 6),(R u120 Z1234 120),(R u120 Z1234 120)⟩,Z2382,Z3460⟩,⟨⟨Z593,Z5440,Z593,Z593⟩,⟨Z1455,(R (R Z7284 u54 54) u118 118),Z1455,Z1455⟩,Z2657,Z3793⟩,⟨⟨(R u112 Z810 112),Z6588,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1629,(R (R Z7549 u54 54) u118 118),Z1629,Z1629⟩,(R u121 Z2938 121),(R Z4180 u78 78)⟩,⟨⟨(R (R Z1066 u5 5) u53 53),Z6852,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u34 Z2132 34),(R (R (R Z7816 u40 40) u54 54) u118 118),(R u34 Z2132 34),(R u34 Z2132 34)⟩,Z3194,Z4616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4648,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1072,(R Z6859 u40 40),Z1072,Z1072⟩,⟨(R Z2164 u98 98),(R (R Z7830 u54 54) u118 118),(R Z2164 u98 98),(R Z2164 u98 98)⟩,(R Z3210 u118 118)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4858 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7052,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R (R Z2407 u39 39) u48 48),Z3472⟩,⟨⟨Z606,Z5462,Z606,Z606⟩,⟨Z1475,Z7300,Z1475,Z1475⟩,(R Z2668 u56 56),Z3822⟩,⟨⟨(R u65 Z859 65),(R (R (R Z6620 u40 40) u54 54) u118 118),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1653,(R (R Z7564 u54 54) u118 118),Z1653,Z1653⟩,(R u121 Z2943 121),Z4216⟩⟩,⟨⟨⟨Z35,(R (R Z4738 u8 8) u72 72),Z35,Z35⟩,⟨Z1126,Z6883,Z1126,Z1126⟩,Z2222,(R u112 Z3293 112)⟩,⟨⟨(R u65 Z434 65),Z4931,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1354,(R (R Z7115 u54 54) u118 118),Z1354,Z1354⟩,(R u112 Z2473 112),Z3550⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z5578,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1510,(R (R Z7389 u54 54) u118 118),Z1510,Z1510⟩,(R u101 Z2740 101),Z3873⟩,⟨⟨Z930,(R (R Z6745 u54 54) u118 118),Z930,Z930⟩,⟨Z1811,(R Z7663 u40 40),Z1811,Z1811⟩,(R u121 Z2976 121),Z4324⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4767 u8 8) u72 72) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1164,(R Z6942 u6 6),Z1164,Z1164⟩,(R u112 Z2254 112),Z3339⟩,⟨⟨Z501,Z5321,Z501,Z501⟩,⟨(R u91 Z1389 91),Z7190,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R Z2563 u54 54),Z3619⟩,⟨⟨Z733,Z5776,Z733,Z733⟩,⟨(R Z1549 u78 78),(R (R Z7458 u54 54) u118 118),(R Z1549 u78 78),(R Z1549 u78 78)⟩,Z2845,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z985,Z6784,Z985,Z985⟩,⟨Z1850,(R (R Z7715 u54 54) u118 118),Z1850,Z1850⟩,Z3069,Z4432⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4803 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1199,(R Z7018 u6 6),Z1199,Z1199⟩,(R u101 Z2311 101),Z3417⟩,⟨⟨(R u91 Z555 91),Z5376,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1422 91),Z7233,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2641,Z3729⟩,⟨⟨Z774,(R (R Z6158 u54 54) u118 118),Z774,Z774⟩,⟨(R u91 Z1596 91),(R Z7504 u40 40),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u120 (R Z2909 u118 118) 120),Z4100⟩,⟨⟨Z1034,Z6822,Z1034,Z1034⟩,⟨(R u101 Z1901 101),Z7781,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z3138 121),Z4556⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4692,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1083,Z6864,Z1083,Z1083⟩,⟨(R Z2169 u98 98),(R (R (R Z7840 u46 46) u54 54) u118 118),(R Z2169 u98 98),(R Z2169 u98 98)⟩,Z3257⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (R Z4889 u8 8) u72 72),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7065 u54 54) u118 118),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2421,Z3493⟩,⟨⟨Z611,Z5496,Z611,Z611⟩,⟨Z1494,(R (R Z7329 u54 54) u118 118),Z1494,Z1494⟩,(R u120 Z2678 120),Z3830⟩,⟨⟨Z894,(R (R Z6690 u54 54) u118 118),Z894,Z894⟩,⟨Z1657,(R (R Z7575 u54 54) u118 118),Z1657,Z1657⟩,(R u57 Z2947 57),Z4260⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4742 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1133,(R Z6912 u6 6),Z1133,Z1133⟩,Z2227,(R u112 Z3300 112)⟩,⟨⟨Z455,Z5015,Z455,Z455⟩,⟨Z1358,(R (R Z7142 u54 54) u118 118),Z1358,Z1358⟩,(R u112 Z2477 112),Z3569⟩,⟨⟨(R Z668 u78 78),Z5605,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨Z1518,(R (R Z7396 u54 54) u118 118),Z1518,Z1518⟩,(R Z2748 u118 118),Z3879⟩,⟨⟨Z934,Z6755,Z934,Z934⟩,⟨Z1818,Z7669,Z1818,Z1818⟩,(R u121 Z2980 121),Z4352⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4774 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1184,(R (R (R Z6979 u6 6) u54 54) u118 118),Z1184,Z1184⟩,(R u112 Z2260 112),Z3353⟩,⟨⟨Z509,Z5329,Z509,Z509⟩,⟨(R u91 Z1393 91),(R (R Z7199 u54 54) u118 118),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2589 u118 118),Z3637⟩,⟨⟨Z752,Z5829,Z752,Z752⟩,⟨(R u27 Z1559 27),Z7469,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u120 Z2891 120),(R (R Z4026 u8 8) u72 72)⟩,⟨⟨Z1005,Z6794,Z1005,Z1005⟩,⟨Z1854,(R (R Z7730 u54 54) u118 118),Z1854,Z1854⟩,Z3092,Z4452⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4811 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1222 u8 8),(R Z7027 u6 6),(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u101 Z2322 101),Z3441⟩,⟨⟨Z565,Z5403,Z565,Z565⟩,⟨(R u91 Z1426 91),(R Z7259 u46 46),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2646,Z3757⟩,⟨⟨Z780,(R (R Z6340 u54 54) u118 118),Z780,Z780⟩,⟨Z1614,(R (R Z7519 u54 54) u118 118),Z1614,Z1614⟩,(R u121 Z2930 121),(R Z4132 u78 78)⟩,⟨⟨Z1038,(R (R Z6826 u54 54) u118 118),Z1038,Z1038⟩,⟨(R u57 Z2067 57),(R (R (R Z7800 u40 40) u54 54) u118 118),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3149 121),Z4580⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4724,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1094,Z6868,Z1094,Z1094⟩,⟨Z2193,Z7848,Z2193,Z2193⟩,Z3262⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R Z4904 u78 78),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1324,(R (R Z7079 u54 54) u118 118),Z1324,Z1324⟩,(R u112 Z2463 112),Z3517⟩,⟨⟨Z615,Z5518,Z615,Z615⟩,⟨Z1499,(R (R Z7350 u54 54) u118 118),Z1499,Z1499⟩,(R u120 Z2685 120),Z3858⟩,⟨⟨Z904,(R Z6724 u6 6),Z904,Z904⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z7620 u46 46) u54 54) u118 118),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z2951 57),Z4280⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4749 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1144 u118 118),(R Z6923 u6 6),(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z2237,(R u120 Z3305 120)⟩,⟨⟨Z475,(R Z5076 u78 78),Z475,Z475⟩,⟨(R u91 Z1380 91),(R Z7152 u46 46),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u112 Z2486 112),Z3575⟩,⟨⟨Z674,Z5662,Z674,Z674⟩,⟨Z1530,Z7425,Z1530,Z1530⟩,(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R Z3976 u8 8) u72 72)⟩,⟨⟨(R u27 Z945 27),Z6759,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1826,(R Z7676 u46 46),Z1826,Z1826⟩,(R u57 (R u27 Z3012 27) 57),Z4380⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4790 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1189,(R (R Z7001 u6 6) u40 40),Z1189,Z1189⟩,Z2265,Z3384⟩,⟨⟨(R u27 Z518 27),Z5340,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1397 27),Z7208,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2594,Z3647⟩,⟨⟨Z759,Z6014,Z759,Z759⟩,⟨(R u27 Z1572 27),(R (R (R Z7476 u46 46) u54 54) u118 118),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u120 Z2895 120),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨Z1014,Z6799,Z1014,Z1014⟩,⟨Z1864,(R Z7772 u40 40),Z1864,Z1864⟩,Z3102,Z4504⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4821 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z7033 u6 6),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2361,Z3447⟩,⟨⟨Z583,Z5421,Z583,Z583⟩,⟨(R u91 Z1430 91),(R (R Z7275 u54 54) u118 118),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2651,Z3784⟩,⟨⟨(R (R Z801 u8 8) u48 48),Z6458,(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨Z1623,(R (R (R Z7543 u40 40) u54 54) u118 118),Z1623,Z1623⟩,(R u121 Z2934 121),(R Z4156 u78 78)⟩,⟨⟨Z1042,Z6849,Z1042,Z1042⟩,⟨(R u121 Z2106 121),(R Z7813 u40 40),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z3180 u54 54),Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4734 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1100,(R (R Z6875 u54 54) u118 118),Z1100,Z1100⟩,Z2217,Z3268⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4908 u78 78),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1331,(R (R Z7104 u54 54) u118 118),Z1331,Z1331⟩,(R u112 Z2468 112),Z3524⟩,⟨⟨Z621,Z5530,Z621,Z621⟩,⟨Z1504,Z7378,Z1504,Z1504⟩,(R u120 Z2692 120),Z3862⟩,⟨⟨Z914,Z6734,Z914,Z914⟩,⟨Z1773,(R (R Z7640 u54 54) u118 118),Z1773,Z1773⟩,(R u57 Z2956 57),Z4308⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4757 u8 8) u72 72) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1151,(R (R (R Z6929 u6 6) u54 54) u118 118),Z1151,Z1151⟩,(R Z2245 u48 48),Z3317⟩,⟨⟨Z482,(R Z5116 u78 78),Z482,Z482⟩,⟨(R u91 Z1384 91),(R (R (R Z7160 u46 46) u54 54) u118 118),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u121 Z2525 121),Z3593⟩,⟨⟨(R (R Z697 u6 6) u46 46),Z5763,(R (R Z697 u6 6) u46 46),(R (R Z697 u6 6) u46 46)⟩,⟨Z1539,(R (R Z7431 u54 54) u118 118),Z1539,Z1539⟩,(R u120 Z2836 120),(R (R Z3992 u8 8) u72 72)⟩,⟨⟨(R u91 Z970 91),Z6763,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u34 Z1833 34),(R (R Z7685 u54 54) u118 118),(R u34 Z1833 34),(R u34 Z1833 34)⟩,(R u121 (R u91 Z3038 91) 121),Z4404⟩⟩,⟨⟨⟨Z139,(R (R Z4797 u8 8) u72 72),Z139,Z139⟩,⟨Z1195,(R Z7008 u6 6),Z1195,Z1195⟩,Z2269,Z3390⟩,⟨⟨(R u91 Z546 91),Z5361,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1401 27),(R Z7219 u40 40),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2623,Z3708⟩,⟨⟨Z770,(R (R (R Z6090 u6 6) u54 54) u118 118),Z770,Z770⟩,⟨(R u91 Z1586 91),(R (R Z7486 u54 54) u118 118),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u120 Z2905 120),Z4072⟩,⟨⟨Z1027,(R Z6810 u40 40),Z1027,Z1027⟩,⟨Z1869,(R Z7776 u46 46),Z1869,Z1869⟩,(R u57 Z3118 57),Z4520⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4849 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u120 Z1236 120),Z7039,(R u120 Z1236 120),(R u120 Z1236 120)⟩,Z2401,Z3465⟩,⟨⟨Z595,Z5441,Z595,Z595⟩,⟨Z1461,Z7285,Z1461,Z1461⟩,Z2661,Z3794⟩,⟨⟨(R u112 Z813 112),(R (R Z6590 u54 54) u118 118),(R u112 Z813 112),(R u112 Z813 112)⟩,⟨Z1635,Z7550,Z1635,Z1635⟩,(R u121 Z2939 121),(R Z4184 u78 78)⟩,⟨⟨(R (R Z1067 u5 5) u53 53),(R (R Z6853 u54 54) u118 118),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R Z2140 u46 46),(R Z7819 u46 46),(R Z2140 u46 46),(R Z2140 u46 46)⟩,Z3203,Z4620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4676,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1073,(R (R (R Z6860 u40 40) u54 54) u118 118),Z1073,Z1073⟩,⟨(R Z2165 u98 98),(R (R Z7831 u54 54) u118 118),(R Z2165 u98 98),(R Z2165 u98 98)⟩,Z3211⟩,⟨⟨(R u101 (R u65 Z239 65) 101),(R (R Z4865 u8 8) u72 72),(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7054,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u112 Z2414 112),Z3488⟩,⟨⟨Z607,Z5468,Z607,Z607⟩,⟨Z1481,(R (R Z7304 u54 54) u118 118),Z1481,Z1481⟩,(R Z2670 u56 56),Z3823⟩,⟨⟨(R u65 Z862 65),(R (R (R Z6662 u46 46) u54 54) u118 118),(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1654,(R Z7570 u40 40),Z1654,Z1654⟩,(R u121 Z2944 121),Z4244⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4739 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1127,(R (R (R Z6898 u6 6) u54 54) u118 118),Z1127,Z1127⟩,Z2223,Z3294⟩,⟨⟨(R u65 Z437 65),Z4943,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1355,Z7124,Z1355,Z1355⟩,(R u112 Z2474 112),Z3563⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z5579,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨Z1512,Z7390,Z1512,Z1512⟩,(R u101 Z2742 101),Z3874⟩,⟨⟨Z931,Z6750,Z931,Z931⟩,⟨(R Z1813 u103 103),(R (R (R Z7664 u40 40) u54 54) u118 118),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u121 Z2977 121),Z4332⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4769 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1177,(R (R (R Z6943 u6 6) u54 54) u118 118),Z1177,Z1177⟩,(R u112 Z2255 112),Z3341⟩,⟨⟨(R Z506 u78 78),Z5322,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u91 Z1390 91),Z7193,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2571,Z3620⟩,⟨⟨Z739,Z5778,Z739,Z739⟩,⟨(R Z1552 u78 78),(R Z7461 u40 40),(R Z1552 u78 78),(R Z1552 u78 78)⟩,Z2850,(R (R Z4012 u8 8) u72 72)⟩,⟨⟨Z989,Z6786,Z989,Z989⟩,⟨Z1851,(R (R (R Z7720 u46 46) u54 54) u118 118),Z1851,Z1851⟩,Z3074,Z4436⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4807 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1201,(R (R (R Z7019 u6 6) u54 54) u118 118),Z1201,Z1201⟩,(R u101 Z2316 101),Z3432⟩,⟨⟨(R u91 Z557 91),Z5377,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1423 91),(R (R Z7235 u54 54) u118 118),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2642,Z3752⟩,⟨⟨Z775,(R (R Z6222 u54 54) u118 118),Z775,Z775⟩,⟨(R u91 Z1597 91),Z7505,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u120 Z2910 120),Z4112⟩,⟨⟨Z1035,(R Z6823 u46 46),Z1035,Z1035⟩,⟨(R u101 Z1903 101),(R (R (R Z7784 u46 46) u54 54) u118 118),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z3142 121),Z4560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4700,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1089,Z6865,Z1089,Z1089⟩,⟨Z2170,(R (R (R Z7841 u46 46) u54 54) u118 118),Z2170,Z2170⟩,Z3258⟩,⟨⟨Z300,(R (R Z4901 u8 8) u72 72),Z300,Z300⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7067,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2424,Z3495⟩,⟨⟨Z612,Z5500,Z612,Z612⟩,⟨Z1495,Z7336,Z1495,Z1495⟩,(R u120 Z2679 120),Z3835⟩,⟨⟨Z896,(R (R Z6702 u54 54) u118 118),Z896,Z896⟩,⟨Z1658,(R (R Z7585 u54 54) u118 118),Z1658,Z1658⟩,(R u57 Z2948 57),Z4264⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R Z4745 u8 8) u72 72),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1135,(R Z6913 u6 6),Z1135,Z1135⟩,Z2231,(R u120 Z3301 120)⟩,⟨⟨Z459,Z5023,Z459,Z459⟩,⟨(R u27 Z1377 27),(R Z7145 u40 40),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u112 Z2478 112),Z3570⟩,⟨⟨(R Z669 u78 78),Z5607,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1519,Z7404,Z1519,Z1519⟩,Z2806,Z3880⟩,⟨⟨Z935,(R Z6756 u40 40),Z935,Z935⟩,⟨(R u34 Z1820 34),(R (R Z7670 u54 54) u118 118),(R u34 Z1820 34),(R u34 Z1820 34)⟩,(R u121 Z2981 121),Z4360⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4784 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1186,(R (R Z6986 u6 6) u46 46),Z1186,Z1186⟩,(R u112 Z2261 112),Z3355⟩,⟨⟨(R Z510 u78 78),Z5334,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1394,Z7200,Z1394,Z1394⟩,(R (R Z2590 u98 98) u118 118),Z3639⟩,⟨⟨Z753,Z5854,Z753,Z753⟩,⟨(R u27 Z1560 27),Z7470,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u120 Z2892 120),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨Z1008,Z6795,Z1008,Z1008⟩,⟨Z1861,(R (R Z7731 u54 54) u118 118),Z1861,Z1861⟩,Z3099,Z4460⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4812 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R (R Z7028 u6 6) u54 54) u118 118),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2325,Z3443⟩,⟨⟨Z576,Z5405,Z576,Z576⟩,⟨(R u91 Z1427 91),Z7261,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2647,Z3763⟩,⟨⟨Z789,(R (R Z6390 u54 54) u118 118),Z789,Z789⟩,⟨Z1620,(R (R Z7536 u54 54) u118 118),Z1620,Z1620⟩,(R u121 Z2931 121),(R Z4136 u78 78)⟩,⟨⟨Z1039,Z6832,Z1039,Z1039⟩,⟨(R (R Z2086 u33 33) u45 45),(R (R (R (R Z7805 u40 40) u46 46) u54 54) u118 118),(R (R Z2086 u33 33) u45 45),(R (R Z2086 u33 33) u45 45)⟩,(R u121 Z3150 121),Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4728,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R Z6870 u46 46),Z1095,Z1095⟩,⟨Z2194,(R (R Z7849 u54 54) u118 118),Z2194,Z2194⟩,Z3263⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R Z4905 u78 78),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1327,Z7088,Z1327,Z1327⟩,(R u112 Z2464 112),Z3519⟩,⟨⟨Z616,Z5519,Z616,Z616⟩,⟨Z1500,(R (R Z7367 u54 54) u118 118),Z1500,Z1500⟩,(R u120 Z2686 120),Z3859⟩,⟨⟨Z906,(R Z6727 u6 6),Z906,Z906⟩,⟨(R u34 Z1726 34),(R (R Z7624 u54 54) u118 118),(R u34 Z1726 34),(R u34 Z1726 34)⟩,(R u57 Z2953 57),Z4292⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4750 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1145 u118 118),(R (R Z6926 u6 6) u46 46),(R Z1145 u118 118),(R Z1145 u118 118)⟩,Z2238,(R u112 Z3306 112)⟩,⟨⟨Z478,(R Z5077 u78 78),Z478,Z478⟩,⟨(R u91 Z1381 91),Z7153,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u57 Z2490 57),Z3578⟩,⟨⟨Z677,Z5746,Z677,Z677⟩,⟨Z1531,Z7427,Z1531,Z1531⟩,(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R (R Z3980 u8 8) u72 72) u78 78)⟩,⟨⟨(R u27 Z954 27),Z6760,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1827,(R (R Z7679 u54 54) u118 118),Z1827,Z1827⟩,(R u57 (R u27 Z3014 27) 57),Z4384⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4793 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1190,(R Z7002 u6 6),Z1190,Z1190⟩,(R u112 Z2266 112),Z3385⟩,⟨⟨(R u27 Z522 27),Z5341,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1398 27),(R Z7209 u46 46),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2600,Z3649⟩,⟨⟨Z761,Z6016,Z761,Z761⟩,⟨(R u91 Z1580 91),(R Z7478 u46 46),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u120 Z2902 120),(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z1019,(R Z6800 u46 46),Z1019,Z1019⟩,⟨(R Z1865 u98 98),(R (R (R Z7773 u40 40) u54 54) u118 118),(R Z1865 u98 98),(R Z1865 u98 98)⟩,Z3103,Z4508⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4829 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u120 Z1231 120),(R (R (R Z7034 u6 6) u54 54) u118 118),(R u120 Z1231 120),(R u120 Z1231 120)⟩,(R u112 Z2367 112),Z3449⟩,⟨⟨Z588,Z5431,Z588,Z588⟩,⟨Z1446,Z7276,Z1446,Z1446⟩,Z2655,Z3789⟩,⟨⟨(R (R Z802 u8 8) u48 48),(R (R Z6482 u54 54) u118 118),(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨Z1626,(R Z7546 u46 46),Z1626,Z1626⟩,(R u121 Z2935 121),(R Z4160 u78 78)⟩,⟨⟨Z1044,(R Z6850 u46 46),Z1044,Z1044⟩,⟨(R u121 Z2109 121),(R Z7814 u40 40),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z3181 u46 46),Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4735 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1106,(R (R Z6878 u54 54) u118 118),Z1106,Z1106⟩,Z2219,Z3271⟩,⟨⟨(R Z352 u103 103),(R Z4910 u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1347,(R Z7110 u40 40),Z1347,Z1347⟩,(R u112 Z2469 112),Z3525⟩,⟨⟨Z624,Z5537,Z624,Z624⟩,⟨Z1505,(R (R Z7380 u54 54) u118 118),Z1505,Z1505⟩,Z2693,Z3864⟩,⟨⟨Z920,(R Z6740 u40 40),Z920,Z920⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z7654 u46 46),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R u121 Z2973 121),Z4312⟩⟩,⟨⟨⟨Z88,(R (R (R Z4759 u8 8) u72 72) u78 78),Z88,Z88⟩,⟨Z1152,(R (R Z6938 u6 6) u40 40),Z1152,Z1152⟩,(R Z2249 u48 48),Z3319⟩,⟨⟨Z483,(R Z5127 u78 78),Z483,Z483⟩,⟨(R u91 Z1385 91),(R (R Z7167 u54 54) u118 118),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u121 Z2529 121),Z3595⟩,⟨⟨Z724,Z5765,Z724,Z724⟩,⟨Z1541,(R (R Z7441 u54 54) u118 118),Z1541,Z1541⟩,(R u120 Z2837 120),(R (R Z3996 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),Z6765,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u34 Z1834 34),(R (R Z7686 u54 54) u118 118),(R u34 Z1834 34),(R u34 Z1834 34)⟩,(R u121 (R u91 Z3040 91) 121),Z4412⟩⟩,⟨⟨⟨Z141,(R (R Z4798 u8 8) u72 72),Z141,Z141⟩,⟨Z1196,(R (R (R Z7010 u6 6) u40 40) u46 46),Z1196,Z1196⟩,Z2273,Z3412⟩,⟨⟨(R u91 Z548 91),Z5370,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1403 27),Z7220,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2626,Z3715⟩,⟨⟨Z771,(R (R (R Z6092 u6 6) u54 54) u118 118),Z771,Z771⟩,⟨(R u91 Z1590 91),(R (R Z7487 u54 54) u118 118),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u120 (R Z2906 u118 118) 120),Z4080⟩,⟨⟨Z1029,(R (R Z6815 u54 54) u118 118),Z1029,Z1029⟩,⟨(R Z1870 u98 98),Z7777,(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R u121 Z3132 121),Z4524⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4853 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u120 Z1240 120),(R Z7047 u46 46),(R u120 Z1240 120),(R u120 Z1240 120)⟩,(R (R (R Z2403 u39 39) u45 45) u48 48),Z3469⟩,⟨⟨Z598,Z5443,Z598,Z598⟩,⟨Z1467,(R (R Z7287 u54 54) u118 118),Z1467,Z1467⟩,Z2662,Z3799⟩,⟨⟨(R u112 Z822 112),(R (R (R Z6617 u40 40) u54 54) u118 118),(R u112 Z822 112),(R u112 Z822 112)⟩,⟨Z1643,(R (R (R Z7554 u46 46) u54 54) u118 118),Z1643,Z1643⟩,(R u121 Z2940 121),(R Z4188 u78 78)⟩,⟨⟨(R (R Z1068 u5 5) u53 53),Z6854,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z2150,(R (R (R Z7820 u46 46) u54 54) u118 118),Z2150,Z2150⟩,(R Z3205 u118 118),Z4628⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17964 ok17964)
