import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s31197 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114603713) (lf 57349) (lf 57349)) (node (lf 88255274414894044227608610) (lf 1116999920575774750) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125908377215173) (lf 6936714439023520940044) (lf 125908377215173) (lf 125908377215173)) (lf 9003074083391570215076)) (node (node (lf 11342651529) (lf 3375401) (lf 11342651529) (lf 11342651529)) (node (lf 3959791651) (lf 1135014320561684532) (lf 3959791651) (lf 3959791651)) (node (lf 5436465167) (lf 129751902421006) (lf 5436465167) (lf 5436465167)) (lf 7449976939)) (node (node (lf 7822230220957885309074) (lf 3195229) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1396149973103722518) (lf 1135032459752079460) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 122060220809414) (lf 8191345245313766752282) (lf 122060220809414) (lf 122060220809414)) (lf 1974385)) (node (node (lf 86322065875085) (lf 878300893584719896) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399665325) (lf 8855220876281263800364) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699612375) (lf 130854501072956) (lf 140202699612375) (lf 140202699612375)) (lf 2056315))) (node (node (node (lf 1204359) (lf 1135043461647171776) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 1026913083346157608) (lf 99517413499013) (lf 99517413499013)) (node (lf 7896134315035445444742) (lf 114358605185036) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1071984270166769830)) (node (node (lf 1216014783430647814) (lf 3408183) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 59927477723149) (lf 963877535526600768) (lf 59927477723149) (lf 59927477723149)) (node (lf 1712209) (lf 122055723565076) (lf 1712209) (lf 1712209)) (lf 62129722712165)) (node (node (lf 1253401) (lf 3457383) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 9371657643955939688476) (lf 8120639529) (lf 8120639529)) (node (lf 16846135515) (lf 1540156) (lf 16846135515) (lf 16846135515)) (lf 132507057856721)) (node (node (lf 1302559) (lf 774704907143184412) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401632412) (lf 5460866824533992112136) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15101321437) (lf 114362497499206) (lf 15101321437) (lf 15101321437)) (lf 68727329366109))) (node (node (node (lf 2483134469) (lf 3178765) (lf 2483134469) (lf 2483134469)) (node (lf 11745435815) (lf 1008913530458210348) (lf 11745435815) (lf 11745435815)) (node (lf 128106595147973) (lf 84671925010446) (lf 128106595147973) (lf 128106595147973)) (lf 66527500738633)) (node (node (lf 1812111379) (lf 3547567) (lf 1812111379) (lf 1812111379)) (node (lf 11142328850567594819598) (lf 1117002668079775816) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14698586323) (lf 129752305074196) (lf 14698586323) (lf 14698586323)) (lf 139104396091621)) (node (node (lf 828746454143238280) (lf 3506547) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105016045559963) (lf 6862999529118679597084) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555767837) (lf 129755660517446) (lf 53332555767837) (lf 53332555767837)) (lf 137455329886418)) (node (node (lf 14966841503) (lf 1008913529384468508) (lf 14966841503) (lf 14966841503)) (node (lf 12819325087) (lf 1114120) (lf 12819325087) (lf 12819325087)) (node (lf 8634112179769926238370) (lf 129756331606096) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 16980484317))) (node (node (node (lf 4764803079) (lf 3424537) (lf 4764803079) (lf 4764803079)) (node (lf 10920940896786378424328) (lf 1008913530592428078) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 876611) (lf 129751902421006) (lf 876611) (lf 876611)) (lf 136905372803301)) (node (node (lf 46731190542357) (lf 3342667) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973625493) (lf 1080981571400237142) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 129752707727386) (lf 117112149942421) (lf 117112149942421)) (lf 110621361578709332567834702)) (node (node (lf 8043618172539877081226) (lf 3539325) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064438813) (lf 9150666010240467468316) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135028616763703452) (lf 130856648556636) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 16980549861)) (node (node (lf 1335331) (lf 878297595452440606) (lf 1335331) (lf 1335331)) (node (lf 1581241) (lf 129751499767816) (lf 1581241) (lf 1581241)) (node (lf 130307497681061) (lf 8781713156148537688168) (lf 130307497681061) (lf 130307497681061)) (lf 17114718431)))) (node (node (node (node (lf 155655) (lf 16980517089) (lf 155655) (lf 155655)) (node (lf 88255274414894044227608580) (lf 1144021518340046878) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1026930679425286276) (lf 114358605185036) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 13208364209916567371814)) (node (node (lf 1155211) (lf 3506473) (lf 1155211) (lf 1155211)) (node (lf 1342130966965370924) (lf 954870335869190202) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 7449862223) (lf 8707908115977032499214) (lf 7449862223) (lf 7449862223)) (lf 7449960547)) (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (node (lf 1564839) (lf 1080990367493259366) (lf 1564839) (lf 1564839)) (node (lf 999917328870719638) (lf 1343524) (lf 999917328870719638) (lf 999917328870719638)) (lf 62129722695761)) (node (node (lf 121508719730843) (lf 954870333587488792) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021037) (lf 7084387488397454164012) (lf 139100906021037) (lf 139100906021037)) (node (lf 8265145767599913156766) (lf 8560226106682844512324) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 8255266875))) (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 6641602578041397330052) (lf 1116999921246863400) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 122055186694156) (lf 1646665) (lf 1646665)) (lf 66527500755045)) (node (node (lf 9597722761) (lf 3359035) (lf 9597722761) (lf 9597722761)) (node (lf 130304812884109) (lf 1035935129564659776) (lf 130304812884109) (lf 130304812884109)) (node (lf 1513262256791076936) (lf 103364025614356) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 62129722662957)) (node (node (lf 1261021641035644936) (lf 3244397) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12416622745) (lf 7822176177757792567324) (lf 12416622745) (lf 12416622745)) (node (lf 14967070875) (lf 114362363281476) (lf 14967070875) (lf 14967070875)) (lf 1007733)) (node (node (lf 52228882882575) (lf 810733704162213916) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362592303) (lf 7231763262812585050120) (lf 4362592303) (lf 4362592303)) (node (lf 15101305041) (lf 122059079008326) (lf 15101305041) (lf 15101305041)) (lf 14020088513050675216444))) (node (node (node (lf 4630814725) (lf 3293453) (lf 4630814725) (lf 4630814725)) (node (lf 11745419399) (lf 1080958477897957420) (lf 11745419399) (lf 11745419399)) (node (lf 128107132035269) (lf 8117261024846317568014) (lf 128107132035269) (lf 128107132035269)) (lf 66528037642281)) (node (node (lf 10109185061857406386195) (lf 3260741) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 130854635823270) (lf 963886881576763476) (lf 130854635823270) (lf 130854635823270)) (node (lf 14698569875) (lf 8707908119275567382548) (lf 14698569875) (lf 14698569875)) (lf 1135039063399416036)) (node (node (lf 50029859676187) (lf 3408249) (lf 50029859676187) (lf 50029859676187)) (node (lf 137451705696443) (lf 7084387479601361141788) (lf 137451705696443) (lf 137451705696443)) (node (lf 12839366271999406669852) (lf 122059750096976) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8121131093)) (node (node (lf 1302685) (lf 1080949681804935196) (lf 1302685) (lf 1302685)) (node (lf 17114325151) (lf 129751499767816) (lf 17114325151) (lf 17114325151)) (node (lf 59930430971973) (lf 122060555403356) (lf 59930430971973) (lf 59930430971973)) (lf 139104664527037))) (node (node (node (lf 11208302727) (lf 3162395) (lf 11208302727) (lf 11208302727)) (node (lf 101716168319113) (lf 1116999921649516590) (lf 101716168319113) (lf 101716168319113)) (node (lf 1794255) (lf 8117414147233648443406) (lf 1794255) (lf 1794255)) (lf 136904835899561)) (node (node (lf 83418980840616371454885892) (lf 3260753) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702859460757) (lf 1026943869671735392) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470204565) (lf 8117414153830718210074) (lf 134704470204565) (lf 134704470204565)) (lf 132507192058031)) (node (node (lf 51129237069845) (lf 3441023) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738221977629) (lf 9371720695450234617886) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701915) (lf 129757942218856) (lf 69825498701915) (lf 69825498701915)) (lf 16443547829)) (node (node (lf 11208532131) (lf 864777999202385950) (lf 11208532131) (lf 11208532131)) (node (lf 811075) (lf 5682263784414951669772) (lf 811075) (lf 811075)) (lf 130307766132901) (lf 140204578824383)))) (node (node (node (node (lf 548899) (lf 16712081601) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 878297596123529256) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687899719) (lf 127552744914956) (lf 56630687899719) (lf 56630687899719)) (lf 128108608643271)) (node (node (lf 147336437276676) (lf 3309867) (lf 147336437276676) (lf 147336437276676)) (node (lf 4094009381) (lf 1026927929907249210) (lf 4094009381) (lf 4094009381)) (node (lf 14966989007) (lf 8117261028144852451348) (lf 14966989007) (lf 14966989007)) (lf 1007723)) (node (node (lf 5838725143) (lf 3514795) (lf 5838725143) (lf 5838725143)) (node (lf 1515577) (lf 1117024662070427760) (lf 1515577) (lf 1515577)) (node (lf 8255152219) (lf 130852890460196) (lf 8255152219) (lf 8255152219)) (lf 1657386792527921232)) (node (node (lf 12684861581) (lf 1080971123154092056) (lf 12684861581) (lf 12684861581)) (node (lf 139101174472885) (lf 9371909854331165917228) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371950412022486253726) (lf 130855037943876) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 16980598971))) (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 837764098019508268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 8560289126291302236172) (lf 57729796874311) (lf 57729796874311)) (lf 62129454243913)) (node (node (lf 1712271) (lf 3277117) (lf 1712271) (lf 1712271)) (node (lf 129754989961356) (lf 1144021520621748288) (lf 129754989961356) (lf 129754989961356)) (node (lf 15101206729) (lf 107762072190996) (lf 15101206729) (lf 15101206729)) (lf 13429734148749317144620)) (node (node (lf 1261038683667202056) (lf 3342703) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12416524441) (lf 9150341751067296202780) (lf 12416524441) (lf 12416524441)) (node (lf 1810525) (lf 127556503011396) (lf 1810525) (lf 1810525)) (lf 811091)) (node (node (lf 10671579287) (lf 864776899690758172) (lf 10671579287) (lf 10671579287)) (node (lf 4228341791) (lf 7231817306008113594376) (lf 4228341791) (lf 4228341791)) (node (lf 6913040483) (lf 8707854103567829532742) (lf 6913040483) (lf 6913040483)) (lf 16980599005))) (node (node (node (lf 10000375941) (lf 3244303) (lf 10000375941) (lf 10000375941)) (node (lf 1384489) (lf 1135001673426501676) (lf 1384489) (lf 1384489)) (node (lf 8560226109437932765320) (lf 8117306060842591354894) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 136904835916005)) (node (node (lf 10403111059) (lf 3211591) (lf 10403111059) (lf 10403111059)) (node (lf 1071961176664227982) (lf 1035944475614822484) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995624981) (lf 103364428267546) (lf 51132995624981) (lf 51132995624981)) (lf 1135039063399366828)) (node (node (lf 10404368998033204142098) (lf 3506553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1548349) (lf 8412616103305648078876) (lf 1548349) (lf 1548349)) (node (lf 121510733455517) (lf 1802332) (lf 121510733455517) (lf 121510733455517)) (lf 8389566517)) (node (node (lf 1843359) (lf 1134992877333479452) (lf 1843359) (lf 1843359)) (node (lf 1441187619047702584) (lf 8560136001704948105224) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 64328745918533) (lf 129757271130206) (lf 64328745918533) (lf 64328745918533)) (lf 2089087))) (node (node (node (lf 13355835527) (lf 3293467) (lf 13355835527) (lf 13355835527)) (node (lf 828755251310133384) (lf 900827139937992756) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1925315) (lf 8560172033800502018062) (lf 1925315) (lf 1925315)) (lf 132506789159081)) (node (node (lf 117108525670547) (lf 3490133) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098981675520925844) (lf 1117015865977405536) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1098995421161226388) (lf 108861986488346) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140203773452495)) (node (node (lf 33537050976269) (lf 94567328669740) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311901) (lf 7379535391378320605224) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825498701855) (lf 8560172059089269456956) (lf 69825498701855) (lf 69825498701855)) (lf 1693419988130267192)) (node (node (lf 1351717) (lf 963877533244899358) (lf 1351717) (lf 1351717)) (node (lf 1859779) (lf 8117234002149041668108) (lf 1859779) (lf 1859779)) (lf 134706081079493) (lf 17114833137)))) (node (node (node (node (lf 1204357) (lf 1144052860462170304) (lf 1204357) (lf 1204357)) (node (lf 95119098552453) (lf 878307491728326696) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821735768159698950) (lf 103363488743436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131407143297191)) (node (node (lf 11611119757) (lf 3424565) (lf 11611119757) (lf 11611119757)) (node (lf 7315365933) (lf 1135009370007896122) (lf 7315365933) (lf 7315365933)) (node (lf 13893165199) (lf 107762072190996) (lf 13893165199) (lf 13893165199)) (lf 16040943843)) (node (node (lf 14429642899) (lf 3539301) (lf 14429642899) (lf 14429642899)) (node (lf 4362543145) (lf 1144052856904466556) (lf 4362543145) (lf 4362543145)) (node (lf 6107586587) (lf 120957285662756) (lf 6107586587) (lf 6107586587)) (lf 16175194345)) (node (node (lf 121506572181645) (lf 711654512359882780) (lf 121506572181645) (lf 121506572181645)) (node (lf 139100905971869) (lf 7084387492795500675124) (lf 139100905971869) (lf 139100905971869)) (node (lf 193520556818512) (lf 8707863109667572662340) (lf 193520556818512) (lf 193520556818512)) (lf 16846119099))) (node (node (node (lf 1409359877) (lf 3178761) (lf 1409359877) (lf 1409359877)) (node (lf 6912548903) (lf 900827139401121836) (lf 6912548903) (lf 6912548903)) (node (lf 44535120437257) (lf 6936642382528994508814) (lf 44535120437257) (lf 44535120437257)) (lf 57731273269289)) (node (node (lf 1712265) (lf 3440961) (lf 1712265) (lf 1712265)) (node (lf 4228243471) (lf 1026930679290298440) (lf 4228243471) (lf 4228243471)) (node (lf 5839167571) (lf 8560226080294565445652) (lf 5839167571) (lf 5839167571)) (lf 139104396091627)) (node (node (lf 10268876937) (lf 3539313) (lf 10268876937) (lf 10268876937)) (node (lf 1531963) (lf 7084324429206577840156) (lf 1531963) (lf 1531963)) (node (lf 68725718605909) (lf 1622086) (lf 68725718605909) (lf 68725718605909)) (lf 2007251)) (node (node (lf 10671546511) (lf 954848892238331932) (lf 10671546511) (lf 10671546511)) (node (lf 12953575611) (lf 90169080578056) (lf 12953575611) (lf 12953575611)) (node (lf 15369789603) (lf 8781713137456840015942) (lf 15369789603) (lf 15369789603)) (lf 139105067049149))) (node (node (node (lf 13221666949) (lf 3227925) (lf 13221666949) (lf 13221666949)) (node (lf 57727112224777) (lf 878304193596047406) (lf 57727112224777) (lf 57727112224777)) (node (lf 647235) (lf 1163278) (lf 647235) (lf 647235)) (lf 132506789404841)) (node (node (lf 15944596496403) (lf 3195211) (lf 15944596496403) (lf 15944596496403)) (node (lf 11363716799950966136852) (lf 1144030866671910996) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327135043605) (lf 1261594) (lf 64327135043605) (lf 64327135043605)) (lf 62129856897071)) (node (node (lf 6862900449933387776138) (lf 3375485) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723839311931) (lf 9371909845535072895004) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053717661) (lf 1949806) (lf 139103053717661) (lf 139103053717661)) (lf 16980582645)) (node (node (lf 1581209) (lf 756691608145297438) (lf 1581209) (lf 1581209)) (node (lf 12953575613) (lf 114358336749576) (lf 12953575613) (lf 12953575613)) (node (lf 130307766132963) (lf 130857722298476) (lf 130307766132963) (lf 130307766132963)) (lf 1720444884026638398))) (node (node (node (lf 40134926082057) (lf 3490079) (lf 40134926082057) (lf 40134926082057)) (node (lf 1044936279962452104) (lf 1026927929504596020) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1053962173398139018) (lf 8117504219226196017166) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 8855486620552901755048)) (node (node (lf 117110136316053) (lf 3473751) (lf 117110136316053) (lf 117110136316053)) (node (lf 466967) (lf 1080989264223535204) (lf 466967) (lf 466967)) (node (lf 1540282755446358038) (lf 122056126218266) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 9372026984762366017710)) (node (node (lf 10537361557) (lf 878294296514854936) (lf 10537361557) (lf 10537361557)) (node (lf 68723570745373) (lf 9298059825442386935848) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025195735) (lf 120958896275516) (lf 123710025195735) (lf 123710025195735)) (lf 16712114409)) (node (node (lf 55528357437477) (lf 1026927928028200990) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953940565910847266882) (lf 84671790792716) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 9003074085041039229124) (lf 17114800353))))) (node (node (node (node (node (lf 155653) (lf 16980582641) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 1134993976845107230) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111478853765) (lf 90169349013516) (lf 117111478853765) (lf 117111478853765)) (lf 9003074085041038983332)) (node (node (lf 13490135177) (lf 3408169) (lf 13490135177) (lf 13490135177)) (node (lf 7181033507) (lf 864793392365174842) (lf 7181033507) (lf 7181033507)) (node (lf 6375989319) (lf 8560280120191559106574) (lf 6375989319) (lf 6375989319)) (lf 7315742819)) (node (node (lf 7822230218758660702340) (lf 3277149) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564857) (lf 1135032463510175844) (lf 1564857) (lf 1564857)) (node (lf 122060220809366) (lf 107763145932836) (lf 122060220809366) (lf 122060220809366)) (lf 62129856946281)) (node (node (lf 103914386186389) (lf 878304192119652376) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399665309) (lf 6862999537914772619308) (lf 103916399665309) (lf 103916399665309)) (node (lf 122610245099679) (lf 8560280145480326545468) (lf 122610245099679) (lf 122610245099679)) (lf 8523849851))) (node (node (node (lf 1335431) (lf 3162371) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 1026927928699289640) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486430125394151096454) (lf 8117504218126684389388) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1071983720075411622)) (node (node (lf 1216014783430770703) (lf 3424567) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 103915460010125) (lf 1008913531800387648) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192783) (lf 127553281785876) (lf 62128917192783) (lf 62128917192783)) (lf 68727060930667)) (node (node (lf 13745439023113) (lf 3539303) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639513) (lf 6641584557038233780252) (lf 8120639513) (lf 8120639513)) (node (lf 14832853147) (lf 120958896275516) (lf 14832853147) (lf 14832853147)) (lf 16175177937)) (node (node (lf 17044242358287) (lf 878296495806578716) (lf 17044242358287) (lf 17044242358287)) (node (lf 9298010295745849426076) (lf 76974940848136) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15101321425) (lf 8191291226307494019142) (lf 15101321425) (lf 15101321425)) (lf 68726792364093))) (node (node (node (lf 4630618117) (lf 3195149) (lf 4630618117) (lf 4630618117)) (node (lf 15503532199) (lf 1026915282369413164) (lf 15503532199) (lf 15503532199)) (node (lf 110514274869385) (lf 6936669404126758780942) (lf 110514274869385) (lf 110514274869385)) (lf 66527500738601)) (node (node (lf 5570207763) (lf 3178821) (lf 5570207763) (lf 5570207763)) (node (lf 131403384938639) (lf 1117002671837872200) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 130851816718356) (lf 14295916691) (lf 14295916691)) (lf 132507057823917)) (node (node (lf 1269787) (lf 3539315) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 7084360458003596869660) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057693) (lf 130855172161606) (lf 68725987057693) (lf 68725987057693)) (lf 2007157)) (node (node (lf 122606218076303) (lf 1026906486276390940) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325179) (lf 120955406614536) (lf 17114325179) (lf 17114325179)) (node (lf 1876069) (lf 130855843250256) (lf 1876069) (lf 1876069)) (lf 16980484285))) (node (node (node (lf 1543626759) (lf 3473689) (lf 1543626759) (lf 1543626759)) (node (lf 92919941079177) (lf 1026916381881040942) (lf 92919941079177) (lf 92919941079177)) (node (lf 876635) (lf 130851414065166) (lf 876635) (lf 876635)) (lf 132506789388489)) (node (node (lf 46732801155093) (lf 3178833) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025317) (lf 1117010368419266646) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206597) (lf 130852219371546) (lf 134705007206597) (lf 134705007206597)) (lf 110620845065368920025317422)) (node (node (lf 1286173) (lf 3359103) (lf 1286173) (lf 1286173)) (node (lf 68723570860077) (lf 9298275991627431346204) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135030266232471708) (lf 127558247841886) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 16980549845)) (node (node (lf 303139) (lf 810734803673841694) (lf 303139) (lf 303139)) (node (lf 565315) (lf 130851011411976) (lf 565315) (lf 565315)) (lf 125909316706469) (lf 17114718399)))) (node (node (node (node (lf 286727) (lf 16980517057) (lf 286727) (lf 286727)) (node (lf 95119098552483) (lf 774711504212951080) (lf 95119098552483) (lf 95119098552483)) (node (lf 8412670170696942895236) (lf 1146892) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13208337187768711561254)) (node (node (lf 1171595) (lf 3162411) (lf 1171595) (lf 1171595)) (node (lf 1342130966965354530) (lf 1008908580441292858) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6375989263) (lf 84672327663636) (lf 6375989263) (lf 6375989263)) (lf 8255299691)) (node (node (lf 2080579607) (lf 3375457) (lf 2080579607) (lf 2080579607)) (node (lf 1564823) (lf 1117019164512288870) (lf 1564823) (lf 1564823)) (node (lf 1794139) (lf 120957285662756) (lf 1794139) (lf 1794139)) (lf 13577312605488510992464)) (node (node (lf 10537312397) (lf 1008913529116033048) (lf 10537312397) (lf 10537312397)) (node (lf 139100906021021) (lf 9297996777246626889772) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918371161194654) (lf 120959433146436) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 17114833147))) (node (node (node (lf 1597579) (lf 3293443) (lf 1597579) (lf 1597579)) (node (lf 8412526040113757855906) (lf 1135014319756378152) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120453701) (lf 127552744914956) (lf 44535120453701) (lf 44535120453701)) (lf 57731273498697)) (node (node (lf 1171597) (lf 3391803) (lf 1171597) (lf 1171597)) (node (lf 103365704188044) (lf 1080971125838446656) (lf 103365704188044) (lf 103365704188044)) (node (lf 1513271052884099144) (lf 8117414150532183326740) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 68727060930605)) (node (node (lf 1261038683667218452) (lf 3309933) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 16711622837) (lf 8264898035527627112476) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 1605700) (lf 14698569883) (lf 14698569883)) (lf 958547)) (node (node (lf 52231030431759) (lf 878300893853155356) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362592287) (lf 81372987424776) (lf 4362592287) (lf 4362592287)) (node (lf 15101305041) (lf 127556637229126) (lf 15101305041) (lf 15101305041)) (lf 14020088513050138345532))) (node (node (node (lf 10000343173) (lf 3326221) (lf 10000343173) (lf 10000343173)) (node (lf 15503581351) (lf 1080958476085649452) (lf 15503581351) (lf 15503581351)) (node (lf 128106595131529) (lf 8707556835206096961550) (lf 128106595131529) (lf 128106595131529)) (lf 62129453998121)) (node (node (lf 10134659219) (lf 3293509) (lf 10134659219) (lf 10134659219)) (node (lf 130853629116558) (lf 1008922877850550356) (lf 130853629116558) (lf 130853629116558)) (node (lf 8043744303020015894674) (lf 8781713109969049321492) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1080994218402152620)) (node (node (lf 50031738724379) (lf 3424633) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004373065261210) (lf 9297996768450533867548) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 12839492374438441861148) (lf 127557308317776) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8121131061)) (node (node (lf 1302681) (lf 1080971123422527516) (lf 1302681) (lf 1302681)) (node (lf 1581121) (lf 130851011411976) (lf 1581121) (lf 1581121)) (node (lf 59930430971941) (lf 127558113624156) (lf 59930430971941) (lf 59930430971941)) (lf 139104664395965))) (node (node (node (lf 13355786375) (lf 3195163) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160357) (lf 1135014320159031342) (lf 128105521160357) (lf 128105521160357)) (node (lf 1925327) (lf 107761669537806) (lf 1925327) (lf 1925327)) (lf 128108474212521)) (node (node (lf 99516071190675) (lf 3293521) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322458773) (lf 1026943873429831776) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364932) (lf 107762474844186) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140203907735727)) (node (node (lf 33537051025421) (lf 3473791) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311925) (lf 8855211866882985787432) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690034719) (lf 130857453863016) (lf 53332690034719) (lf 53332690034719)) (lf 16443416757)) (node (node (lf 15235063971) (lf 878307491057238046) (lf 15235063971) (lf 15235063971)) (node (lf 1614019) (lf 81373255860236) (lf 1614019) (lf 1614019)) (lf 134705812644037) (lf 140203773386943)))) (node (node (node (node (lf 9518817198302440767492) (lf 16711950529) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692565667) (lf 878300894658461736) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768226848834) (lf 129751768203276) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 131407277777095)) (node (node (lf 147337511018500) (lf 3326251) (lf 147337511018500) (lf 147337511018500)) (node (lf 3020201997) (lf 1035935129162006586) (lf 3020201997) (lf 3020201997)) (node (lf 16040730831) (lf 90169885884436) (lf 16040730831) (lf 16040730831)) (lf 16040960235)) (node (node (lf 10671562903) (lf 3375461) (lf 10671562903) (lf 10671562903)) (node (lf 4362543157) (lf 1135039060579942512) (lf 4362543157) (lf 4362543157)) (node (lf 6241869851) (lf 103365099356196) (lf 6241869851) (lf 6241869851)) (lf 132507192107241)) (node (node (lf 14832345229) (lf 1116999920173121560) (lf 14832345229) (lf 14832345229)) (node (lf 106115557073053) (lf 9371954890327439704108) (lf 106115557073053) (lf 106115557073053)) (node (lf 1843297) (lf 8560280149878373056580) (lf 1843297) (lf 1843297)) (lf 17114816731))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113757855876) (lf 878304193461829676) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 44535120453641) (lf 8781713105571002810380) (lf 44535120453641) (lf 44535120453641)) (lf 62129454243881)) (node (node (lf 1155209) (lf 3350935) (lf 1155209) (lf 1155209)) (node (lf 1062952877763625100) (lf 954873085252239432) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16174948553) (lf 8560172037099036901396) (lf 16174948553) (lf 16174948553)) (lf 13429788193594314407980)) (node (node (lf 10268893333) (lf 3441009) (lf 10268893333) (lf 10268893333)) (node (lf 16711622825) (lf 9297915703657241051164) (lf 16711622825) (lf 16711622825)) (node (lf 53332555817045) (lf 129755526299716) (lf 53332555817045) (lf 53332555817045)) (lf 1666398940121808978)) (node (node (lf 10671579279) (lf 878307490923020316) (lf 10671579279) (lf 10671579279)) (node (lf 4228243487) (lf 84671522357256) (lf 4228243487) (lf 4228243487)) (node (lf 7181492323) (lf 8560289158177139441734) (lf 7181492323) (lf 7181492323)) (lf 16980598973))) (node (node (node (lf 11074117765) (lf 3293455) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 1135014320024813612) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 107761669537806) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 128108608659657)) (node (node (lf 14161240211) (lf 3227975) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 1080980471888609364) (lf 1482805) (lf 1482805)) (node (lf 64327672045637) (lf 107762474844186) (lf 64327672045637) (lf 64327672045637)) (lf 1957999)) (node (node (lf 10404369013426366930962) (lf 3539321) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738222026805) (lf 8855337961075482624028) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218709) (lf 1818718) (lf 139103322218709) (lf 139103322218709)) (lf 7852564565)) (node (node (lf 1286297) (lf 1135014318951071772) (lf 1286297) (lf 1286297)) (node (lf 175926223028284) (lf 107761266884616) (lf 175926223028284) (lf 175926223028284)) (node (lf 64328745918501) (lf 130856782774366) (lf 64328745918501) (lf 64328745918501)) (lf 1720444884832075870))) (node (node (node (lf 13355901063) (lf 3326235) (lf 13355901063) (lf 13355901063)) (node (lf 1044936279962468516) (lf 954870335466537012) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1925339) (lf 8707745986390446866446) (lf 1925339) (lf 1925339)) (lf 136904835670185)) (node (node (lf 117110136283283) (lf 3359063) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098979476296204436) (lf 1135030264486920288) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9003002017000365523092) (lf 114359544709146) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140203773452463)) (node (node (lf 51129237020685) (lf 702645114081869848) (lf 51129237020685) (lf 51129237020685)) (node (lf 33538661785629) (lf 7379562412976084877352) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364418591) (lf 108864268189756) (lf 69825364418591) (lf 69825364418591)) (lf 206716307144760)) (node (node (lf 24741763391523) (lf 1008893187278503966) (lf 24741763391523) (lf 24741763391523)) (node (lf 1613893) (lf 84671790792716) (lf 1613893) (lf 1613893)) (lf 134706081079461) (lf 17114833121)))) (node (node (node (node (lf 1335429) (lf 1144052860462039232) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 900827139132686376) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 8117414146134136815628) (lf 127008023060679) (lf 127008023060679)) (lf 1071984270166999238)) (node (node (lf 774704907278172292) (lf 3506485) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7315234829) (lf 1135014320964337722) (lf 7315234829) (lf 7315234829)) (node (lf 16040845519) (lf 114359142055956) (lf 16040845519) (lf 16040845519)) (lf 16846282987)) (node (node (lf 14429708439) (lf 3359079) (lf 14429708439) (lf 14429708439)) (node (lf 4362543129) (lf 9150395792063801491480) (lf 4362543129) (lf 4362543129)) (node (lf 8255135771) (lf 122056797306916) (lf 8255135771) (lf 8255135771)) (lf 132507192074449)) (node (node (lf 121508719730837) (lf 878288799225069596) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100905906333) (lf 9297996781644673400884) (lf 139100905906333) (lf 139100905906333)) (node (lf 193520556802128) (lf 8707908145663846449220) (lf 193520556802128) (lf 193520556802128)) (lf 9372081034554964132026))) (node (node (node (lf 2483101701) (lf 3211529) (lf 2483101701) (lf 2483101701)) (node (lf 3154436131) (lf 954857688331354156) (lf 3154436131) (lf 3154436131)) (node (lf 57729259970569) (lf 8191020979543525720078) (lf 57729259970569) (lf 57729259970569)) (lf 66528037642341)) (node (node (lf 114358739894408) (lf 3473729) (lf 114358739894408) (lf 114358739894408)) (node (lf 7449468943) (lf 1035937878545055816) (lf 7449468943) (lf 7449468943)) (node (lf 6107619411) (lf 120956211920916) (lf 6107619411) (lf 6107619411)) (lf 132507057873069)) (node (node (lf 12416393365) (lf 3359091) (lf 12416393365) (lf 12416393365)) (node (lf 34638710399003) (lf 7379472334386467536924) (lf 34638710399003) (lf 34638710399003)) (node (lf 51133398294557) (lf 120959567364166) (lf 51133398294557) (lf 51133398294557)) (lf 2056419)) (node (node (lf 14966579351) (lf 954870333855924252) (lf 14966579351) (lf 14966579351)) (node (lf 12953575599) (lf 107761266884616) (lf 12953575599) (lf 12953575599)) (node (lf 15772475619) (lf 120960238452816) (lf 15772475619) (lf 15772475619)) (lf 16980549869))) (node (node (node (lf 13221798021) (lf 3277077) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999369) (lf 878307492130979886) (lf 57728185999369) (lf 57728185999369)) (node (lf 745551) (lf 120955809267726) (lf 745551) (lf 745551)) (lf 136904835915977)) (node (node (lf 46730922074131) (lf 3244363) (lf 46730922074131) (lf 46730922074131)) (node (lf 11363716797751741415444) (lf 1008923977362178134) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12544308438262509879316) (lf 120956614574106) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 69826572574767)) (node (node (lf 8043492070650799079562) (lf 3391869) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33539064504365) (lf 9371954881531346681884) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135030266232520916) (lf 122060555403356) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 16712114405)) (node (node (lf 1843353) (lf 878294296917508126) (lf 1843353) (lf 1843353)) (node (lf 1581247) (lf 120955406614536) (lf 1581247) (lf 1581247)) (node (lf 128108474425541) (lf 8707908158857985982556) (lf 128108474425541) (lf 128108474425541)) (lf 17114816751))) (node (node (node (lf 9740061028098481635332) (lf 3195173) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3154485283) (lf 1035935128759353396) (lf 3154485283) (lf 3154485283)) (node (lf 5436465223) (lf 120955809267726) (lf 5436465223) (lf 5436465223)) (lf 9150666052579047833768)) (node (node (lf 117110136348821) (lf 3490135) (lf 117110136348821) (lf 117110136348821)) (node (lf 516135) (lf 1080989267981631588) (lf 516135) (lf 516135)) (node (lf 122609976631495) (lf 127553684439066) (lf 122609976631495) (lf 122609976631495)) (lf 8855513644349823500462)) (node (node (lf 10537361549) (lf 774702708119928856) (lf 10537361549) (lf 10537361549)) (node (lf 95509714816837451367415836) (lf 8265096200508301541416) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 140202833862871) (lf 122058407919676) (lf 140202833862871) (lf 140202833862871)) (lf 136905641238713)) (node (node (lf 55528894308389) (lf 1080950781316562974) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953868501719538221060) (lf 8117261023746805940236) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 9003074085041039229092) (lf 17114800321))))) (node (node (node (node (node (lf 286725) (lf 16980582625) (lf 286725) (lf 286725)) (node (lf 88255274414891845003001860) (lf 1135014319085289502) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026937276696404162) (lf 103363488743436) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1892455)) (node (node (lf 13490266249) (lf 3424553) (lf 13490266249) (lf 13490266249)) (node (lf 1342104577880981538) (lf 878307492936286266) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 7449731143) (lf 8707854072781503954958) (lf 7449731143) (lf 7449731143)) (lf 8255283307)) (node (node (lf 7822230220957683957892) (lf 3342685) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515687) (lf 1144039659006836836) (lf 1515687) (lf 1515687)) (node (lf 118211594469526) (lf 108862657576996) (lf 118211594469526) (lf 118211594469526)) (lf 62129856946257)) (node (node (lf 121506572230805) (lf 878307490654584856) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100906021045) (lf 7084360466799689891884) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699579551) (lf 108864805060676) (lf 140202699579551) (lf 140202699579551)) (lf 8389615675))) (node (node (node (lf 1597575) (lf 3195139) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 1035935127954047016) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466154191170060422) (lf 8560226075896518934540) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1908841)) (node (node (lf 11745353871) (lf 3473719) (lf 11745353871) (lf 11745353871)) (node (lf 130304812884133) (lf 1026926277485690944) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192777) (lf 129752305074196) (lf 62128917192777) (lf 62128917192777)) (lf 68726792478821)) (node (node (lf 31337759285257) (lf 3178861) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526453) (lf 6862945485923151052828) (lf 12953526453) (lf 12953526453)) (node (lf 14967070931) (lf 122058407919676) (lf 14967070931) (lf 14967070931)) (lf 16175145169)) (node (node (lf 34636696870927) (lf 783712106397941788) (lf 34636696870927) (lf 34636696870927)) (node (lf 9298023808193998979228) (lf 76974940848136) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101321425) (lf 8781587036667273412678) (lf 15101321425) (lf 15101321425)) (lf 14020088513050675347548))) (node (node (node (lf 2483200005) (lf 3244301) (lf 2483200005) (lf 2483200005)) (node (lf 11745419427) (lf 1026927928967725100) (lf 11745419427) (lf 11745419427)) (node (lf 128107132035271) (lf 7674539167076483022862) (lf 128107132035271) (lf 128107132035271)) (lf 57731139051561)) (node (node (lf 1812127763) (lf 3195205) (lf 1812127763) (lf 1812127763)) (node (lf 131404458745999) (lf 1135017070347386952) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698602707) (lf 8560280123490093989908) (lf 14698602707) (lf 14698602707)) (lf 139104396091565)) (node (node (lf 17044376608787) (lf 3252619) (lf 17044376608787) (lf 17044376608787)) (node (lf 138001528610971) (lf 7379508363183486566428) (lf 138001528610971) (lf 138001528610971)) (node (lf 68725718556701) (lf 1704016) (lf 68725718556701) (lf 68725718556701)) (lf 8389599349)) (node (node (lf 122608365592719) (lf 1026927927893983260) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819226783) (lf 122054918258696) (lf 12819226783) (lf 12819226783)) (node (lf 59930162520133) (lf 8781650092559614853200) (lf 59930162520133) (lf 59930162520133)) (lf 16980353213))) (node (node (node (lf 4764852231) (lf 3490073) (lf 4764852231) (lf 4764852231)) (node (lf 128104447402149) (lf 1026927929101942830) (lf 128104447402149) (lf 128104447402149)) (node (lf 1486246157188972610) (lf 7231970431693979353102) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 132506789388457)) (node (node (lf 46732801187861) (lf 3211601) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996881045) (lf 1135024766928781398) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330671253) (lf 7231970438291049119770) (lf 121510330671253) (lf 121510330671253)) (lf 132507192090855)) (node (node (lf 15944730714125) (lf 3383707) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860061) (lf 7895981169550786134046) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 129757271130206) (lf 1826911) (lf 1826911)) (lf 16980549813)) (node (node (lf 319523) (lf 837756401438113822) (lf 319523) (lf 319523)) (node (lf 581699) (lf 78074720927756) (lf 581699) (lf 581699)) (lf 134706081112293) (lf 17114587327)))) (node (node (node (node (lf 286739) (lf 16980385985) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 878296496611885096) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026937276495052932) (lf 120955675049996) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 13208364209916567142438)) (node (node (lf 1269899) (lf 3195179) (lf 1269899) (lf 1269899)) (node (lf 1342130966965370914) (lf 1008913531397734458) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 7449731087) (lf 6936669407425293664276) (lf 7449731087) (lf 7449731087)) (lf 909419)) (node (node (lf 1677910023) (lf 3440993) (lf 1677910023) (lf 1677910023)) (node (lf 1368215) (lf 1135033563021803622) (lf 1368215) (lf 1368215)) (node (lf 6376104027) (lf 122056797306916) (lf 6376104027) (lf 6376104027)) (lf 1657386792662171752)) (node (node (lf 12684861589) (lf 1026904287253135384) (lf 12684861589) (lf 12684861589)) (node (lf 106115557138605) (lf 9298023798844391161900) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918371161129118) (lf 127556503011396) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 16980599019))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 1144021519011135528) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259987013) (lf 8191345237617185357836) (lf 57729259987013) (lf 57729259987013)) (lf 57731273498665)) (node (node (lf 14026924173) (lf 3506491) (lf 14026924173) (lf 14026924173)) (node (lf 129754989961380) (lf 1116999922857476160) (lf 129754989961380) (lf 129754989961380)) (node (lf 1513271053890756686) (lf 8560136008302017871892) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 68726792429613)) (node (node (lf 10330428896601853558792) (lf 3285391) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526441) (lf 8412471988117571960860) (lf 12953526441) (lf 12953526441)) (node (lf 16846119067) (lf 120959433146436) (lf 16846119067) (lf 16846119067)) (lf 1007715)) (node (node (lf 10551960982613777399830) (lf 837755301926486044) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 8707529810309797806088) (lf 8523358271) (lf 8523358271)) (node (lf 1843421) (lf 129755660517446) (lf 1843421) (lf 1843421)) (lf 14020088509751603462204))) (node (node (node (lf 11074084997) (lf 3162383) (lf 11074084997) (lf 11074084997)) (node (lf 15503515783) (lf 1116987274916986924) (lf 15503515783) (lf 15503515783)) (node (lf 1044949476249747652) (lf 90169483231246) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 66527500509225)) (node (node (lf 10403094675) (lf 3342661) (lf 10403094675) (lf 10403094675)) (node (lf 130854635823246) (lf 1026937272601968724) (lf 130854635823246) (lf 130854635823246)) (node (lf 1744981) (lf 90170288537626) (lf 1744981) (lf 1744981)) (lf 1135039063399415980)) (node (node (lf 50031738740763) (lf 3449251) (lf 50031738740763) (lf 50031738740763)) (node (lf 137451571470490) (lf 9298023790048298139676) (lf 137451571470490) (lf 137451571470490)) (node (lf 12839492372788973043740) (lf 129756331606096) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8389566565)) (node (node (lf 15100797081) (lf 1116978478823964700) (lf 15100797081) (lf 15100797081)) (node (lf 1441187619047702584) (lf 7231970428395444469768) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 64328477483045) (lf 129757136912476) (lf 64328477483045) (lf 64328477483045)) (lf 139104127525053))) (node (node (node (lf 10134610055) (lf 3244315) (lf 10134610055) (lf 10134610055)) (node (lf 128104447385737) (lf 878304193998700596) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695883) (lf 8117450176030667472910) (lf 1695883) (lf 1695883)) (lf 136905372803273)) (node (node (lf 117108257235091) (lf 3342673) (lf 117108257235091) (lf 117108257235091)) (node (lf 846777897163456660) (lf 1035951072684589152) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 990909030104334484) (lf 8117450182627737239578) (lf 990909030104334484) (lf 990909030104334484)) (lf 131407411994799)) (node (node (lf 51129237069837) (lf 3506559) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221912093) (lf 7084360464600666636328) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825498701911) (lf 130857722298476) (lf 69825498701911) (lf 69825498701911)) (lf 2039929)) (node (node (lf 15235080355) (lf 900827138461597726) (lf 15235080355) (lf 15235080355)) (node (lf 1630403) (lf 6936642381429482881036) (lf 1630403) (lf 1630403)) (lf 134705812644005) (lf 1148555359906676926)))) (node (node (node (node (lf 1106053) (lf 16175079617) (lf 1106053) (lf 1106053)) (node (lf 125906229436579) (lf 878304193193394216) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 130851279847436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 128108608413863)) (node (node (lf 147337511141389) (lf 3440943) (lf 147337511141389) (lf 147337511141389)) (node (lf 7315234853) (lf 1116994971498381370) (lf 7315234853) (lf 7315234853)) (node (lf 14966972615) (lf 6936714443421567451156) (lf 14966972615) (lf 14966972615)) (lf 15906726115)) (node (node (lf 14429659287) (lf 3391845) (lf 14429659287) (lf 14429659287)) (node (lf 3825639449) (lf 1135043458626453624) (lf 3825639449) (lf 3825639449)) (node (lf 8255168603) (lf 108862657576996) (lf 8255168603) (lf 8255168603)) (lf 16175194349)) (node (node (lf 14832607389) (lf 1135014318682636312) (lf 14832607389) (lf 14832607389)) (node (lf 103915996946589) (lf 8855464070661142249516) (lf 103915996946589) (lf 103915996946589)) (node (lf 53332690051153) (lf 8707854102468317904964) (lf 53332690051153) (lf 53332690051153)) (lf 17114816699))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 864785695783780396) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 6051198666989325418510) (lf 57729259986953) (lf 57729259986953)) (lf 66527500755017)) (node (node (lf 14026907785) (lf 3375425) (lf 14026907785) (lf 14026907785)) (node (lf 1433647) (lf 963880284506996808) (lf 1433647) (lf 1433647)) (node (lf 16175079633) (lf 8707745989688981749780) (lf 16175079633) (lf 16175079633)) (lf 13429788191944845590572)) (node (node (lf 84122774184073) (lf 3457393) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622809) (lf 6641602571436743295004) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057755) (lf 130855037943876) (lf 68725987057755) (lf 68725987057755)) (lf 2056437)) (node (node (lf 12819095707) (lf 900805696709787676) (lf 12819095707) (lf 12819095707)) (node (lf 8523341871) (lf 8191047997842755108872) (lf 8523341871) (lf 8523341871)) (node (lf 15504023779) (lf 8781650087062056714310) (lf 15504023779) (lf 15504023779)) (lf 139105067180253))) (node (node (node (lf 13221601413) (lf 3326223) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 1144008872681259052) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044949476249747592) (lf 108861181181966) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 128108608659625)) (node (node (lf 945840594210685075) (lf 3342663) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 33538661720085) (lf 1117009268907638868) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132995510293) (lf 108861986488346) (lf 51132995510293) (lf 51132995510293)) (lf 62129856929895)) (node (node (lf 10404369013426501148690) (lf 3187075) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738222026797) (lf 9150485866255372320796) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890928797) (lf 1900648) (lf 123709890928797) (lf 123709890928797)) (lf 7852564533)) (node (node (lf 1581213) (lf 1144000076588236828) (lf 1581213) (lf 1581213)) (node (lf 175926223028280) (lf 108860778528776) (lf 175926223028280) (lf 175926223028280)) (node (lf 59930162274341) (lf 129757942218856) (lf 59930162274341) (lf 59930162274341)) (lf 1720444884832075838))) (node (node (node (lf 13356032135) (lf 3408159) (lf 13356032135) (lf 13356032135)) (node (lf 1044928033423917192) (lf 1008913530995081268) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1794187) (lf 108861181181966) (lf 1794187) (lf 1794187)) (lf 9150666052579048063176)) (node (node (lf 99516339658901) (lf 3408215) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098981675319459988) (lf 1144037463741677664) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1098999269653250196) (lf 8117504225823265783834) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 140203773255855)) (node (node (lf 51131384569877) (lf 878287699444989976) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810925) (lf 7822320299542938452008) (lf 68723570810925) (lf 68723570810925)) (node (lf 105785658228184424664186958) (lf 8781541995173441486908) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 1693419988130267192)) (node (node (lf 55528088969251) (lf 1008913529518686238) (lf 55528088969251) (lf 55528088969251)) (node (lf 55531042054213) (lf 6936669403027247153164) (lf 55531042054213) (lf 55531042054213)) (lf 130307497435301) (lf 17114833089)))) (node (node (node (node (lf 1597573) (lf 1144052859925168320) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 954870334661230632) (lf 125906229469349) (lf 125906229469349)) (node (lf 127007083520135) (lf 107761535320076) (lf 127007083520135) (lf 127007083520135)) (lf 1071984270166999206)) (node (node (lf 1171471) (lf 3522869) (lf 1171471) (lf 1171471)) (node (lf 33538124849165) (lf 900827140743299136) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966972559) (lf 1212436) (lf 14966972559) (lf 14966972559)) (lf 1126030764565946594)) (node (node (lf 14429642887) (lf 3408231) (lf 14429642887) (lf 14429642887)) (node (lf 8120705081) (lf 7895918118056491204636) (lf 8120705081) (lf 8120705081)) (node (lf 14967087323) (lf 127554355527716) (lf 14967087323) (lf 14967087323)) (lf 16175194321)) (node (node (lf 121508719730829) (lf 756690508633669660) (lf 121508719730829) (lf 121508719730829)) (node (lf 7084401006900703232156) (lf 9298023803242437673012) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 123710025212113) (lf 8781695121958818873412) (lf 123710025212113) (lf 123710025212113)) (lf 2072701))) (node (node (node (lf 4630585349) (lf 3227913) (lf 4630585349) (lf 4630585349)) (node (lf 6912598055) (lf 954870334929666092) (lf 6912598055) (lf 6912598055)) (node (lf 57729796874249) (lf 8559955861018387841038) (lf 57729796874249) (lf 57729796874249)) (lf 62129454227529)) (node (node (lf 1204243) (lf 3506497) (lf 1204243) (lf 1204243)) (node (lf 61026049777679) (lf 1080973871060746312) (lf 61026049777679) (lf 61026049777679)) (node (lf 6107586579) (lf 122055723565076) (lf 6107586579) (lf 6107586579)) (lf 139104127639781)) (node (node (lf 101715094446217) (lf 3391859) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094124059) (lf 9297933718055750565916) (lf 4094124059) (lf 4094124059)) (node (lf 68725718605853) (lf 122059079008326) (lf 68725718605853) (lf 68725718605853)) (lf 2056403)) (node (node (lf 12819095695) (lf 963877533110681628) (lf 12819095695) (lf 12819095695)) (node (lf 17114341567) (lf 108860778528776) (lf 17114341567) (lf 17114341567)) (node (lf 15504007331) (lf 122059750096976) (lf 15504007331) (lf 15504007331)) (lf 16980549853))) (node (node (node (lf 1006706695) (lf 3375385) (lf 1006706695) (lf 1006706695)) (node (lf 10920940896786378440740) (lf 900827139535339566) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 876623) (lf 122055320911886) (lf 876623) (lf 876623)) (lf 136904835915945)) (node (node (lf 46731190509587) (lf 3260747) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916265447589) (lf 1026938375871692886) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510330785989) (lf 122056126218266) (lf 121510330785989) (lf 121510330785989)) (lf 61030076833839)) (node (node (lf 8043618172539944263818) (lf 3416479) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 33539064504349) (lf 8855464061865049227292) (lf 33539064504349) (lf 33539064504349)) (node (lf 1008927827197329564) (lf 127558113624156) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 16712114389)) (node (node (lf 1843393) (lf 774706006654812190) (lf 1843393) (lf 1843393)) (node (lf 12953559225) (lf 122054918258696) (lf 12953559225) (lf 12953559225)) (node (lf 128108474425509) (lf 8781713149551467921500) (lf 128108474425509) (lf 128108474425509)) (lf 17114816735))) (node (node (node (lf 9740205143286557491204) (lf 3227941) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3959808045) (lf 1080971125033140276) (lf 3959808045) (lf 3959808045)) (node (lf 6376005711) (lf 122055320911886) (lf 6376005711) (lf 6376005711)) (lf 9150666052578913616040)) (node (node (lf 6641530511650192507012) (lf 3539287) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516119) (lf 1117018061242564708) (lf 516119) (lf 516119)) (node (lf 118211661586583) (lf 129752707727386) (lf 118211661586583) (lf 118211661586583)) (lf 9372026984762365821102)) (node (node (lf 12684861595) (lf 878296495538143256) (lf 12684861595) (lf 12684861595)) (node (lf 106115557187765) (lf 9298113868637915480104) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025162911) (lf 127555966140476) (lf 123710025162911) (lf 123710025162911)) (lf 16712016057)) (node (node (lf 55528894341157) (lf 1080971123556745246) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940559313576148996) (lf 8191048000041778364428) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8707908163813707907236) (lf 17114734817))))) (node (node (node (node (node (lf 548869) (lf 16980582593) (lf 548869) (lf 548869)) (node (lf 88255274414894044026257412) (lf 1144001176099864606) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 954873085387358340) (lf 108861046964236) (lf 954873085387358340) (lf 954873085387358340)) (lf 61029942616135)) (node (node (lf 7379454317793297612932) (lf 3457321) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1342130966160048162) (lf 900827140340645946) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5302181903) (lf 8781650056275731136526) (lf 5302181903) (lf 5302181903)) (lf 893035)) (node (node (lf 7822230220957885309060) (lf 3162463) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515671) (lf 1144039662764933220) (lf 1515671) (lf 1515671)) (node (lf 122060220711062) (lf 114360215797796) (lf 122060220711062) (lf 122060220711062)) (lf 62129856913489)) (node (node (lf 121506572230797) (lf 900827138058944536) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399599773) (lf 9297969755648862617644) (lf 103916399599773) (lf 103916399599773)) (node (lf 9371954918371161194702) (lf 114362363281476) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 8523833403))) (node (node (node (lf 1204363) (lf 3227907) (lf 1204363) (lf 1204363)) (node (lf 125906229436549) (lf 1080971124227833896) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466157489704943750) (lf 120955675049996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 62129454243941)) (node (node (lf 7600842271574514024582) (lf 3522871) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 130303739076749) (lf 1026927930309902400) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716473473078771784) (lf 130851816718356) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 68727060930661)) (node (node (lf 10330428896601853558792) (lf 3195245) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416622761) (lf 7379454319987958022172) (lf 12416622761) (lf 12416622761)) (node (lf 16846151899) (lf 108864805060676) (lf 16846151899) (lf 16846151899)) (lf 1085498367919587536)) (node (node (lf 52228882915343) (lf 878297595318222876) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592315) (lf 78074452492296) (lf 4362592315) (lf 4362592315)) (node (lf 1843423) (lf 120959567364166) (lf 1843423) (lf 1843423)) (lf 14020088513050675347516))) (node (node (node (lf 4630683653) (lf 3260685) (lf 4630683653) (lf 4630683653)) (node (lf 15503515811) (lf 1035922481624170540) (lf 15503515811) (lf 15503515811)) (node (lf 128106595147913) (lf 84671925010446) (lf 128106595147913) (lf 128106595147913)) (lf 66528037642313)) (node (node (lf 5570256915) (lf 3227973) (lf 5570256915) (lf 5570256915)) (node (lf 104465350049934) (lf 1144024269602144328) (lf 104465350049934) (lf 104465350049934)) (node (lf 14430134419) (lf 8560289130689348747284) (lf 14430134419) (lf 14430134419)) (lf 139104127590573)) (node (node (lf 32437673631771) (lf 3375481) (lf 32437673631771) (lf 32437673631771)) (node (lf 104466222637210) (lf 9297969746852769595420) (lf 104466222637210) (lf 104466222637210)) (node (lf 12839492374438441861204) (lf 120960238452816) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8121131109)) (node (node (lf 8191210140077751713934) (lf 1035913685531148316) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 127552476479496) (lf 17114325167) (lf 17114325167)) (node (lf 59930162520101) (lf 8781695128555888640080) (lf 59930162520101) (lf 59930162520101)) (lf 139104664527069))) (node (node (node (lf 10134560903) (lf 3522841) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402121) (lf 1080971124630487086) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695939) (lf 103363622961166) (lf 1695939) (lf 1695939)) (lf 136904835899593)) (node (node (lf 83417800140907063963435012) (lf 3244369) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702859460773) (lf 1144031966183538774) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206549) (lf 103364428267546) (lf 134705007206549) (lf 134705007206549)) (lf 140203907735783)) (node (node (lf 33537051025429) (lf 3408255) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738221977645) (lf 8264916051025648255006) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690034775) (lf 130856782774366) (lf 53332690034775) (lf 53332690034775)) (lf 16443547861)) (node (node (lf 811043) (lf 878304192522305566) (lf 811043) (lf 811043)) (node (lf 680003) (lf 6936615359831718608908) (lf 680003) (lf 680003)) (lf 130307766132933) (lf 140204578824415)))) (node (node (node (node (lf 548883) (lf 16712081633) (lf 548883) (lf 548883)) (node (lf 125905424130211) (lf 783718703467708456) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630279) (lf 122055186694156) (lf 1630279) (lf 1630279)) (lf 131407277777123)) (node (node (lf 1155085) (lf 3244331) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 1026922978950807610) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 84672327663636) (lf 14027448519) (lf 14027448519)) (lf 876643)) (node (node (lf 5838675991) (lf 3490145) (lf 5838675991) (lf 5838675991)) (node (lf 104465954029718) (lf 1117024658312331376) (lf 104465954029718) (lf 104465954029718)) (node (lf 6241869907) (lf 129753378816036) (lf 6241869907) (lf 6241869907)) (lf 1657386792662138960)) (node (node (lf 14832345237) (lf 1026927927625547800) (lf 14832345237) (lf 14832345237)) (node (lf 106115557138589) (lf 8265105209906579554348) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918370892693662) (lf 129755526299716) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 16980599003))) (node (node (node (lf 1597587) (lf 3326211) (lf 1597587) (lf 1597587)) (node (lf 8412526037914533249156) (lf 878300894926897196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 40136939708425) (lf 8560280119092047478796) (lf 40136939708425) (lf 40136939708425)) (lf 66528037642343)) (node (node (lf 1171593) (lf 3522875) (lf 1171593) (lf 1171593)) (node (lf 129753983254668) (lf 1135014321366990912) (lf 129753983254668) (lf 129753983254668)) (node (lf 1513271053890756680) (lf 8781496937186935144468) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 13429788193594314408036)) (node (node (lf 1261038683667218440) (lf 3309935) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16711688377) (lf 8855193845887406506012) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675162) (lf 122058944790596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1007699)) (node (node (lf 10551960982613777367054) (lf 878304192388087836) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4228341807) (lf 84671522357256) (lf 4228341807) (lf 4228341807)) (node (lf 1843409) (lf 130855172161606) (lf 1843409) (lf 1843409)) (lf 16980599021))) (node (node (node (lf 13221568645) (lf 3211535) (lf 13221568645) (lf 13221568645)) (node (lf 8486285992611741450374) (lf 1116999921515298860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 936859236700815496) (lf 90169483231246) (lf 936859236700815496) (lf 936859236700815496)) (lf 132506789404901)) (node (node (lf 14161191059) (lf 3162439) (lf 14161191059) (lf 14161191059)) (node (lf 1071961176664227982) (lf 1026937276360065108) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995625029) (lf 90170288537626) (lf 51132995625029) (lf 51132995625029)) (lf 1135037413930598572)) (node (node (lf 50031738707987) (lf 3473785) (lf 50031738707987) (lf 50031738707987)) (node (lf 137451705688218) (lf 7822320292945868685340) (lf 137451705688218) (lf 137451705688218)) (node (lf 123709890978005) (lf 130855843250256) (lf 123709890978005) (lf 123709890978005)) (lf 8389566549)) (node (node (lf 1581215) (lf 1116999920441557020) (lf 1581215) (lf 1581215)) (node (lf 1441187619047702584) (lf 103363220307976) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 57731139018789) (lf 127558247841886) (lf 57731139018789) (lf 57731139018789)) (lf 9335178535360133824700))) (node (node (node (lf 11208351879) (lf 3277083) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160329) (lf 878307492533633076) (lf 128105521160329) (lf 128105521160329)) (node (lf 1794243) (lf 8191237152325639897102) (lf 1794243) (lf 1794243)) (lf 136905372803241)) (node (node (lf 99516339626131) (lf 3391829) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098981675520925860) (lf 1080987068958376032) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269653364884) (lf 8707745992987516633114) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140203773485231)) (node (node (lf 51131384569883) (lf 3539327) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311917) (lf 7379508369780556333096) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332690001951) (lf 107764756545596) (lf 53332690001951) (lf 53332690001951)) (lf 206716307144808)) (node (node (lf 124255955353763) (lf 954870333990141982) (lf 124255955353763) (lf 124255955353763)) (node (lf 1728707) (lf 81373255860236) (lf 1728707) (lf 1728707)) (lf 128108474179749) (lf 17114833145)))) (node (node (node (node (lf 1138821) (lf 1144052860462170336) (lf 1138821) (lf 1138821)) (node (lf 99517413531813) (lf 864783496760524840) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 7305757406889440149516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407143526599)) (node (node (lf 1206988891270258692) (lf 3391797) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 4094009357) (lf 1116999922454822970) (lf 4094009357) (lf 4094009357)) (node (lf 16040714439) (lf 90169885884436) (lf 16040714439) (lf 16040714439)) (lf 16846266603)) (node (node (lf 10671546515) (lf 3457381) (lf 10671546515) (lf 10671546515)) (node (lf 8120639541) (lf 1144050657881211000) (lf 8120639541) (lf 8120639541)) (node (lf 6376087579) (lf 114360215797796) (lf 6376087579) (lf 6376087579)) (lf 132507192107217)) (node (node (lf 103914386137229) (lf 1144021517937393688) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100905971885) (lf 8855473077860397006892) (lf 139100905971885) (lf 139100905971885)) (node (lf 193520556818524) (lf 8560289157077627813956) (lf 193520556818524) (lf 193520556818524)) (lf 16846250171))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 3154452519) (lf 878307491996762156) (lf 3154452519) (lf 3154452519)) (node (lf 57729796874309) (lf 81373390077966) (lf 57729796874309) (lf 57729796874309)) (lf 66527500754985)) (node (node (lf 1712269) (lf 3408193) (lf 1712269) (lf 1712269)) (node (lf 3154436111) (lf 1008916280780783688) (lf 3154436111) (lf 3154436111)) (node (lf 1080987069898670280) (lf 114359142055956) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 13429788193594314358828)) (node (node (lf 10268893321) (lf 3482023) (lf 10268893321) (lf 10268893321)) (node (lf 9150449853405299277976) (lf 6862963500321660567580) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332555816989) (lf 114362497499206) (lf 53332555816989) (lf 53332555816989)) (lf 2007267)) (node (node (lf 14966579355) (lf 900827138327379996) (lf 14966579355) (lf 14966579355)) (node (lf 8523341855) (lf 90169080578056) (lf 8523341855) (lf 8523341855)) (node (lf 15772459235) (lf 8781695123058330501190) (lf 15772459235) (lf 15772459235)) (lf 139105067180221))) (node (node (node (lf 11074183301) (lf 3391763) (lf 11074183301) (lf 11074183301)) (node (lf 31338833158153) (lf 878300895061114926) (lf 31338833158153) (lf 31338833158153)) (node (lf 1044949476249731208) (lf 114358739402766) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 132506789404873)) (node (node (lf 1220629) (lf 3162443) (lf 1220629) (lf 1220629)) (node (lf 11363716799950966136868) (lf 1135023667417153620) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 64327672045589) (lf 114359544709146) (lf 64327672045589) (lf 64327672045589)) (lf 69826572574823)) (node (node (lf 102815008792731) (lf 3219847) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026781) (lf 8265105201110486532124) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218653) (lf 1933420) (lf 139103322218653) (lf 139103322218653)) (lf 7852433461)) (node (node (lf 1843357) (lf 1144021518205829148) (lf 1843357) (lf 1843357)) (node (lf 175926223011896) (lf 8117459179931387346952) (lf 175926223011896) (lf 175926223011896)) (node (lf 107598678076773038304280612) (lf 130857453863016) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 1720444884831944766))) (node (node (node (lf 1122313) (lf 3440927) (lf 1122313) (lf 1122313)) (node (lf 1044936279962468488) (lf 1026919680415924276) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1925259) (lf 114358739402766) (lf 1925259) (lf 1925259)) (lf 9150666052579048063144)) (node (node (lf 117108525703317) (lf 3424599) (lf 117108525703317) (lf 117108525703317)) (node (lf 516153) (lf 1035953271707844708) (lf 516153) (lf 516153)) (node (lf 1761367) (lf 120956614574106) (lf 1761367) (lf 1761367)) (lf 9372026984762366017742)) (node (node (lf 51131384569869) (lf 756688309610414104) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810909) (lf 8412616109902717845544) (lf 68723570810909) (lf 68723570810909)) (node (lf 105784551419033653416149022) (lf 114361826410556) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 206716307046456)) (node (node (lf 29140078370853) (lf 1026907585788018718) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042021381) (lf 7674539165976971395084) (lf 55531042021381) (lf 55531042021381)) (lf 134705543946405) (lf 17114800369)))) (node (node (node (node (lf 1138823) (lf 1144050660901912768) (lf 1138823) (lf 1138823)) (node (lf 125905424130181) (lf 963877533915988008) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486466157489772093634) (lf 108861046964236) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1044962122311188646)) (node (node (lf 1216014782356905990) (lf 3359031) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 59926403915789) (lf 954870336271843392) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714383) (lf 120956211920916) (lf 16040714383) (lf 16040714383)) (lf 1941613)) (node (node (lf 7895918115861830975622) (lf 3424615) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825541145) (lf 8264852999531353325596) (lf 3825541145) (lf 3825541145)) (node (lf 14832853203) (lf 129753378816036) (lf 14832853203) (lf 14832853203)) (lf 16175177961)) (node (node (lf 8117414155484147122316) (lf 878294296783290396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9298023808194401697948) (lf 9298023806540972556346) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101321437) (lf 8781713136357328388164) (lf 15101321437) (lf 15101321437)) (lf 68727732019293))) (node (node (node (lf 1409392645) (lf 3326217) (lf 1409392645) (lf 1409392645)) (node (lf 11342766243) (lf 1008900883859898412) (lf 11342766243) (lf 11342766243)) (node (lf 114912455614661) (lf 8707529813608332689422) (lf 114912455614661) (lf 114912455614661)) (lf 62129454227497)) (node (node (lf 1543675923) (lf 3522881) (lf 1543675923) (lf 1543675923)) (node (lf 61027123585039) (lf 1080973874818842696) (lf 61027123585039) (lf 61027123585039)) (node (lf 14430150867) (lf 127553281785876) (lf 14430150867) (lf 14430150867)) (lf 139104127639725)) (node (node (lf 12416393353) (lf 3473779) (lf 12416393353) (lf 12416393353)) (node (lf 11585104751533025091610) (lf 6862972507520915324956) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 68725987057749) (lf 127556637229126) (lf 68725987057749) (lf 68725987057749)) (lf 1859795)) (node (node (lf 14966579343) (lf 1008892087766876188) (lf 14966579343) (lf 14966579343)) (node (lf 12819325103) (lf 114358336749576) (lf 12819325103) (lf 12819325103)) (node (lf 15772442787) (lf 127557308317776) (lf 15772442787) (lf 15772442787)) (lf 16980549821))) (node (node (node (lf 1543577607) (lf 3408153) (lf 1543577607) (lf 1543577607)) (node (lf 10920940896786378440712) (lf 954870335063883822) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 745539) (lf 127552879132686) (lf 745539) (lf 745539)) (lf 128108608430249)) (node (node (lf 29139004497941) (lf 3293515) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 1080981565829988419) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510330785941) (lf 127553684439066) (lf 121510330785941) (lf 121510330785941)) (lf 69826438291503)) (node (node (lf 8043618171440365453450) (lf 3441021) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 9150611967044938924060) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232520860) (lf 129757136912476) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 16712114357)) (node (node (lf 1008911880251736216) (lf 783713205909569566) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1581245) (lf 127552476479496) (lf 1581245) (lf 1581245)) (node (lf 130307497681093) (lf 8707908159957497610334) (lf 130307497681093) (lf 130307497681093)) (lf 17114816703))) (node (node (node (lf 9740205152082650513412) (lf 3309861) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7181033517) (lf 1116999922052169780) (lf 7181033517) (lf 7181033517)) (node (lf 7449747535) (lf 127552879132686) (lf 7449747535) (lf 7449747535)) (lf 1925227)) (node (node (lf 7822122132367603810436) (lf 3178845) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 319511) (lf 1117018065000661092) (lf 319511) (lf 319511)) (node (lf 122609976533143) (lf 130852219371546) (lf 122609976533143) (lf 122609976533143)) (lf 9372026984762097385646)) (node (node (lf 14832345243) (lf 878297595049787416) (lf 14832345243) (lf 14832345243)) (node (lf 106115557187741) (lf 9298167911833444024360) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202833862815) (lf 129754989428796) (lf 140202833862815) (lf 140202833862815)) (lf 136905574121656)) (node (node (lf 88253503491431971867082756) (lf 1116979578335592478) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940565910645915652) (lf 90169349013516) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 9003056068993060733092) (lf 17114734785))))))
set_option maxRecDepth 524288 in
private def p31197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ec45f858d151522fe23b808908da22741d0839f152a0b9417487f70efe0abc3648667096d22667848eff10ca1db44f1889913d2051c78888bf1505278e7848eff10ca280c0a38f11153222fe44e881a9133271c1a8831d07ae22fc46089611172253444c876d1e123c0c06b8eff10ca1d1416c89e5113a206c78889e3140e0b941c0878313ba1e9c34f8e689e23022c2d385ad15172a2c0b68c5b034e356a545c08901162f940d38c0e93cb3c247818eff138e0d440b188650112022c1d0839f05ca0abc34f87ad0f4e05b42a1878517ca2a2c4f281a70b4e303a784ceff1e1202246a8816d18153c3e0f1887c9e1b150c6a84f0b80fa2136426895510713c2623a816303a2157a783c66b0d913c0e77f816308ea02247818beb02d2227c6064f05860e0c0c0e34f039dfe059464e4f018b42157a470c8e108c93bfe0468cd89dfb231447249c7811a271c66c4efb80863be60498d258952348e42588b311d933461e08346938f02244e3816308ea227e2d6855e90cb11d404481dd03aa157c1ef8865113e271e4e3816f02da30124e3cc0d02d6348a44fc08d01123342432c3df1242073c0ec81d503ba0224236808b13a225cc4cc89ad02160ec41ed83e11a4a1ffc3fd89cd0e8a0c8c3b9894712a22594488889f10ca0c04097823500ee0b1c05d89a5096e08dc11e899d138e197c13b4d25933226fc23a808d08da16344ea85711a4a0cf466e48978116225a77bc093108a01fc41ec9451079277e16589de99a333445f9817719b53bd6163824b0ded3bce4ab89269de30a6c6ab4e879d0e0b62776c08b1dd93bbe2b68d529ddb316415d8d589dd7051c19f4ee98e8a1dca4a5cee7011222743fe87f913ca27ec4ff878506b20c743a283cf117222fc4a688c1129625843b887a70c9218ec34f86ab13b227dc4ee821b055d3b9e1d383ad13ca22745034ee592ca258a771c517034e0542770c0c102a13b7e0e881d713313b7642788c592ae231276dc08701753b660a88ed79c0a2102768ced101213b5608d8ed3897e1412768c3fb1d9f212c45988cc9d9b234c4a288509d97241c4aa88e29d9322fc46089609d8f022404584b3010a02ea762c94d11313b0e07182d8915325944544ec1878a0b1a32cc6591d6d3afe04683851ca93af66a58d3f085634c213cc6590dce09e275bc2430c3d225e1dd8eb6906320c444b82d89d7717643a04eb99d260b6275bc241058d3a5618b8e9485a30f1c375824105a13ad61e386fa9d570974708c3011c222202656c17719592fee0ba8bfa913b0f0c7554835906a2272477c95d11dd3ace750812c87230e441928eb18eca0bc273cce7902553abe1908e9e910f24dc4434ead8afe39c2755c08d0f2a0d3a754c22f05553a9e45c8ea5929a252a751c12f1d4320cc4a84921811a248274fc25f1d3b1dd474dc887126e253a74cc32505e13a5e190874b03ee3a563ba82d71d273a144a44e91991a05b4655493b906a22fa430c94d10c124861dc834691f323e449b8920906f20dc49d87329d1f23cc42e4e8d88ea06542ae4e8b9d0a217a744c5b50c3d3a1e45b8e8592ba225a741c837113e0c02740c8b9110b2534442491b92ca246a73fc12b1cfb0c04708885c9cf70f3473cc861129a22e249ac937126939de18f825f025e221c49b88629ceb1e2c3a04e738ed20bca738c11f061d183636c84110c1920ce41988649cdf1e543a042cd8b620b32736c0890052005c117822d072e0ac2734c0891cd239ae1498295182537d63ca8df49cd30224733cd0f05362ffa732c1f904b9398e48d89651101398614d86870d6523ce4b288f2859b104430542cb85960c241664e5f822a050272ec1e9049d216e496885a9cb712fc2784e598a46056a72bc1b503620c3a72ac79106992db618e831716d9394e08a8e51897e140a727c75b1c7939363b087cf0e7617ea725c7630f9d39261d483d51c8f0c0470888b49c8b091c2de861c8c071cd439e84ee8bfb17f439b86029c871f04410855b1c830ccc3ae877e9c7f063c272855c86630cc413b49298fc6207a463c929112b251446344f580aa1022160c2c1060222544a688a288470fb421144ed89da1ce427a46218e6a1cf427542798486188213ac275060a09e271ec3330efd38ee19a877e9c73092c71bc5b50c39385e21a8e16911725544454e3587c6172401e83fc9c6717243584e31908e38be49689029c5b0f8c2ea83fc9c570f8c2ea804907f938a62608740912300ec12c807e905b20b44484e278d2611e2712c2ef065203fa711c3fd105320a44634e2180920f8c1fe82071c3f232c43fc90910fd387629287409c371c5c34986ca911b255c4464e019c02223270cc52908f121f6020887d0125385e030807e91eb13e439988f51c2b257449e48299052211404948cf92aa233a709c87b12ae20ea708c965113d383e44589551081383603280a09c172104704c9551099381e09b830e9c0b25544344e0390d638064ab884e9bff24ac484884890fb080c422894510f937f62e586b09bf714fc3a787a8921f24444874df9897213e26fbc243061d37d61e1834e9be70f0c3ca834a9be3127c053421f841e087c0194def87560f526f6c6f31bd7092c3114de9848618726f3c31303fa0d9c16b4de5822a140a6f1c31306a60f3a10cc5b10c11082e105821900652c6e189831b1635) (ReplayFast.packedGroup 6 0x11cc37b4f8183d63e027e6c63d0c7e01fa7e5c1791f5d3f2615d8286883313dc20c4fc78a1a23827e2c1e900653f0e27087409f8305cc01f80969f7f01642064f3982f23ce27dec5e30bee1d027ddc52912813ee626a83fe9f6f1f8440e4fa380ae3e8a7dac9090dc53ece2898f469f63181c20b4faf819a056a7d6c03701213eae02c84e508193ea622089e89f4f184c37d4f9380ba027a7c8c13302760c3a7c3c49708413e062ee860f0b813dfe02e80a09ecf3b243d44f59893201c40534f39819a03fa79ac51f0a42178c3a04f278f2a0f0c1a44f23834e3b8c004809e9e2300b407e4ed98b42147424d858c9d2b184c2114e2380e223026f1c0a100160a1a6dac0371f21368e0218e22950700fc76c49f388f63e1a4aec47b1f01256e23d8f7e92af0f8c7ac46318e963a52306c6310c1925561f18f92929b127c7b349458d363c9a4a1c04b13e5250624d8f10927f127c79c493d89363cd21fdc3e307f50ffe1f183fe87f30f8c1fc43fd87c60ff220cc3e50831104e1f28412882f0f9420b441587ca105249bc3a71bc524be0bc892e9223368c23d8db49183125c54148b389363c8a457c8c1115d219e460886690af253442b482f916620ba449c8b3112521ce459887290ab22cc42a48a592ae2292009c957002521ee4ab887a91f7244447d48f1922223c248bc937122d24564ae893c81932574064490792ba256a46fc95d122922ae4ae88aa904f251441348d3928a234a450c9551141208e4aa882291bb2554483473392861cca46dc9410e65236649f873288cb237423248d791b61192452c8d908c9228e46f84649143235c2324301914a0c0242bc8a30601209645083008193215c0644013904a004a417c82f002520ae4158012904f209c00948239046004a463c3e30876172401e88c69c1b121c7064e59809e10224b2c3b512c9277e26389de9c6b023472c4b6d86422db20aec08d02b90566046815882bf02340af4161811a05826f8c43b1c69109e1f68426883f0fb420f4de7811637c2053c08b014d2c6e18e8b1a82b702340ad44cb87de132a04dc08901351d563aa8de6884b0fb4212442187da10822e0c3f10b8110161f58404881b0fac206440b87d6102a204c3eb08113e7e1f58f9e93d30fac4f44ee787563b9a727c6691c9d13d61f584f49f4b13342ae4ed982ca030476c80969f470c3c09d82e101f93e86462883a9f3f016c27185f708193c7624b84789b8b14846e2492f81163c72484c909125d280e24e8a029f3b176c2f587409f370fac22a84089f33127428e85a114053e5e02b822c9f2b01941f2883b109e234403e807f013e028420a810f076608dc7c84f9380860a7c2ea8e2280d3019c034830e9f233c4c03e8eab863e3aaa7c7c79d1f1b170c35b4f8b893614742d085889cc7398c12e48c787fa231c3584f898856010c7c284aa9f0f00dc7c3483f916620fa7c3cf7f1f0b23947c1c84301213e0621884aa9eff10cc2554f7d88b63dee3d1854a9ef301847894e1586021ccc70a88a0846709ac187422b8466006c1154f778ec21f3a7bac4c10a5d371628f87409b47368c24184851b89229e18088c1114d3cbe40e8f2f103d21ae4ab886a9ee719f433d85b50c453dc63bc88209edf113c33c440787d6101a7b6c83b1087255c4214f6b843609d278cc3ef08f134061f5805b081124b60468f189207240c49688c8985b14742ae4bfd9a0230b40b78bfc9a0305ac0bb8d009e3b06cc78e4f698f461aca7b3c7e3058a1bf27b2c3c106953d8e3a08f3b07e211e248fc94d123d3d860a9800d05153d7e25f8740927b24f43994f5d80a20604066810490f3244443c4f5b87d6112c4f44f59808617247114f578a923d5648088e4924f249c4ab88e49ea711247a04f4d87d63d342ad4f5189c6137479d4f4f9bfe025a7a6c4e309ba3cf27a5c71b096d3d2608d850490b3251442c4f478182054a434c86912aa230a7a2c90d11ef253447b4f4384820b227a0c725096d3cfe19a830e9e0314747804f3d88f23cee34d86990e813ce60df8f109b4736d46d284891b4536d623f847d1b693cde09080fe9e23169c7884f358fd61632799c7e10df93cc64cd81cf13653cbe3ac87ce9e5b1e441a44f2b87e21d02458c92d1161212e459884a9e5305ac04a4f278e321f6c37e490192ae2402792c51d0b193c8e28e87e10b3e1632790c3eb00aa17bc2044f1f811a3c760668e589e3700dc78a4f19819a14a40ad4f17806e024a78ac45d1da11dee3bd87409e2700dc03f486f925a21ba788c7e10b193c3602780869e131ecc3df87409e0701ac22184229da32a2c0494a998f460a840bb86b31bfe025254ac3db07c20c3a545cdff0d652a0e30984410845281e41086eb1035280e0df858893ff010c76849fb804e006404d49f384de04f404349e980b2139420349e5837206f4187492b847208622c7c9091255162e2c784690b15278e23584730b11277e08c8502938f0ccc13b49658f061b6c3ea496381ea252e19482f0917f02346684899802e009c0b189c71e06226416f813b01f922664e3835110ca022c7848899117e27a45018ee713fe0f4c45a896512c6278c407894b13f6281c3c187d50da61b6c4ef49e39e1222fc501816308ea157c78689f2917f22647848f031dfe271c0b1886508ea0224236808b028e3c442af81df0272)) (q (ReplayFast.packedGroup 6 0x1ea28a8c7830fa9453e3a4812b1d421dca12ac777025e0954741514d875a0f427b2c3ab07a137c63a48df09d97038c095415782ae3d922bacecb0ae9452e1d59121863a37c68908772918f37c4463889508ba239c2555149890212ac47680a0a28f1a4c3664e638e4212da496c1a70a2e24b404f4e2d908a210c44a8e2d1cc60ff28a2c51d093611e2876c05b21d9450e020829f0125450623f8707095544fe4768e0ca27b1654253513b80c23ec43839139a1d6256a89bc28f012d44d633f879d0d9944ce38689332263247c47b86090e6213e2897c1e303ce07944415111a22208b2731c0611076234403e807f082e0c7c731512d8d261b2247ac0610a1a23d21e0c3c11f5d220e12e88830bad41fe83f815aa25714cc1fd512988e61b2a893c17f11bf148c2ae488391be220a892c4730ab9448e3b891219d4e0f3a88fc59f1fd1447602881990135446e2748fc2a23306047d75117a1ee12a288ac52302bd3fa624d8fe89fcb3f9441c414b911a210c343829b114a0254049814b000a0a2a889c179036e3eba888c1e10025415e36886cb0f1a415a887c5e71ffd44363e085ad0abe11cc364510b8e7e1a72884cce702ca32a2883c55b220b1a5c34a84e3220713743a051019c16401a87fc1e3002543f67f288e291db215447650f9840643e287dc70921f300ec83c895d21ef20fc47650f5802603260648824a1e31a1c87850f38fc2162a878c70900c211ec4ae88e511c6239c77988cf107a1ac486bd0d7082d43a623d90e913e543be3e0855aa1db17d47cd4203907620e443d88cf0406189c20b50e79092210443f88cf082e18cc3138202a1bf078c101505b88f600dc86f905b21cd43ae46988e6a1cf018441d88d121cd43a6030809110822114467883d21cf105c3198f78a1cb1a1c77986b0a1c71ac4870cdff0125437e01b895d21bb348c04950db8a26229286cc03f0125435e3168e168b730fb42dc85b500661094211849513bd42c61f690b0a1ab185418750d3892a108a868c2230201433e34986fc925b215447041c3838624b285bc769216d4336065830ea1970ff446588cd10fe20fc101800b00fd432622a84f4a18f1e441a54e139c26080a70fce1f04050b061d782c0a093121482450c58b6a1d02861c5270a4a428a860c8a712a542fe12281eea17b01242ea83fea1771a1c45050b980ca121c04f48d791a6235a79bc03d07f63cdc03e48f58a22143c01e842f082a01f408788f49e6f133479b48f587f60ff420a841709a616c447a50b784460bba85ac687114941962259064a1671f8437b50b1892e3cf2143c687050d41f60af907d02b542be18b8770a15b0aec70650ab861a0b22854c55f0aba1d8c3c6874087830f040af5015808e4052853c9070f4d4296296852b2147177c2f88740a143091c2de81eea13f110c4f445078236141a84ec4891141417682e8096a1370fd4553509985860b14187509789be416284ac4c70a09424e23c815f0f2e0d22848c83b10863eb2847c0cf09f6132a457c21500651cce457873280df1a34143406d80da01bc187508d80b614b42958fbd08193ec62428fb0a117146428d84db11b723c446d5089a0b211e2731c2391cc624aa843c023045d421670080a2a0d70fb4835508380ea0c3a840c09f1c16024270cc693011a386283fc56102be41f61e08f2ca0f717d47d5507984b2385a83bc29b12ad41d602e807ca0e7010c2e49071a0ba024274ac4971d2941be2f384f4a0db0a9c029809aa0d71a4c78e50699d9e3ee2833c09110b6211a541c1a7150541962f38e58a0c7122c0d380a2841b023406680fd041a00ca830c0fd0ed603fa82fc09320bb3b3c1fe505b9086024a82cc69720af1a543a050558f3a142c2a65053818205947715051882e0ad430286faa09f1e742a3504d85263f2634681e31f91412e6e287410d2e11e2824c68d1149411e2e183fca08b0fac23c50438f821b3a7d3c693092e1c4c7d3502189164082820c1eb0c22170281fc0cf099540f6016822ca07717d46804f979f2e0bc2083c4171d9a3832080c1070032040281ccf171eda3c4a43ec00b10f940de01b82591fea3e8478950358366029a819c5df0be210046e285610d7b1af423c50318a561d02817c5b1047218243a9902d923a237c2eb502b8d923c663e387b51b8a3c643a0502983663f2a813c3bf1e593b860b28ee0a04b05cc26a89fea047231441e8ff39fe63c5a810c1a7013d407e2169016a03b1eec3a0501b8f821b226f1c849108220b47048de2a033110c2fa8e58a02f173c1fe501589aa0fea809c843012940464208096a01f016c2fa840ca01b208440f878b0fd9402e0e480a6a0130f0c3ca87ec9d77179475d48d98bae245c46c5007891a0aec7bf500588d61b2a707ce0f050d400e3ce854ca0030f8c030842f105e23341fd4fff8d261c4c3654ffd8a26054a703c13f1c0d3fee27f811e9ff323347fbc84b01213fd62e7843b07f93fce021842f1ef23fc60fc83fc9fdf17c4367876308193e0e7c188d09fdb233c41c4feb905e23327e7c71912821f847e74fe98fc2161a7f3c0c102d205427f2ce09013d3f8e3ce86b49fc31d9c30046a58d4a15327efc1e3050d3f76309841e9fb7230c28988a09c33126c70c4fd9880e3f5e3b385fa9fab1a1c0f1882f11c13f4e7d083fc9fa30a1c44988e09f9f) (ReplayFast.packedGroup 6 0x234236867d0c2610a467880c7890e4142031c0c700ba018c73e812c818f209c95080c71c294a961cc8397134122c61ca838314610dee0b5833d012e0dec4588846a547022c62c52a1821649f494fc45b013d4a76044821705554a6e3b580fb1d314a661be8920a52f221412e529585263be2073c1cb01cd4a4e1498d1881cf022c62c80e7027211d407a80f903b6157477f808908da302c6a88bc102da00dc04889991082069c7048d53200e16343f08d5881cf0224605808d01ce3362948c7cd0d99419e3e2855e81cf0b4c0908c9d007e03040b2906701cd38860f18e20a51f27344e18747136226b41d39120a51b05a45fc528b87da0fbc90052898eba38ea943c24b059d4a163f281c10b194a0e1858502a503462c471513fa27e257293fc19d24f5397613286151cb91f2e3e58740a4fb03140858150a3e3122c8f8527b80a60a8c04d526d80c210cc936895aa4f307bc019527780ca3ec27aacf550a95258e3af89629fcb3f9403e4e35819a3f2c2958e3524eb418427580fea4e7235442a90aca0f300ec83c527180d6108a937c48100ba12ac936d0f700fd3fb6219895b21ee3de2230c061086a385c7f68fb088bf117c007846124d20cf4438926b905a0a2a934c33d02de054a068c0d10362056a933c2e5045149960388e948387060c0e15263831a0f7c1d2526184c607a4114525f82da0542718ce31012949762f985e10e81496e8c1917ea4b3074405352578b2a11f42564f0b85763c2a92ac31705b5494e22b848f08a549463d186811515493e1d888a6a49b08e492547d9876e1f62925c5b10c15492624f80710c2e108a86bc03d11ca238c47388c5119e20f486b83fca48f11fc38284aca317121c8c55245888a12dc2bd8fdca48717cc2f08dc4a48311fc25548d98d021a2c46c51db886e470c8ed523f8bd20a9c7ff505180ca382446790510141228e3438299067a1194451886f105a054c0069180a47b0b4c19c879d074548ee49386b0a47300f421c83faa46f010c1fd5235889639628c5c8cf1c1201948c5809f09ee467281bc43b00ba40da35cc4730d721582919c061082d48c62ef85f11b8a156a7d2c1631f4948be08d8502a45b10fc2034ff78a963fdc482522b8ec613ba914c7c30da1489e28e859f21dd0b06160828a9d970c547654131822237e2094c13105f204a23e9c7830fa5489618b8772a10701cc8415223807e024469191b691bf061c46f52219e46210290fc70123bd48760b58f22a4370154206521980ba120488bd11700f9485e030842f00f948562428414a42700b400d8102a4233a7412e520f81320ac2906c7010959482e3208774a41312e426d52078692057a902c8e90951349669280909e3b0fb478e484d80ba12047c9884d23cd480e038849908413f7624b8fdca403045428251ff887212a2843c015210d3a4e74982daa3fb015c08191fb805a08ba8fcc3a7218147de027840ca3eb121c8c551f3890212a28f8c1a71f2547be0b88090a3db0a7404b50d39afe17546b74f718e921dca5c2c19d01352e0e28290d30a050db61b6837306c22e6259ccb8306ba2cd41a98b3886bb2e0c1ab835d17092e2602e8fe500fd2e0e59b8b8306d22e225c6cdad1b1e10ac6e04b8b8f7a3dc25c3d1ed171a2e1c1a98b8aa3db47b45c4835f170947b61ac836b170536168f68da1087236128f6c42f0866361a8f5cd8f1b5a10bc5f051cd81f247328f4c18f09ca016408251e7887200f403e51e58086024a8f1c48101413c2e240805d1e1602828f0c1950f8a158a791ce051c12122c79151df9086239425551dd8bda0aca8edc5c9086e0ff28ecc715228d475e19180e3229d47562ec8dc4a0e3010c83851d3823200ca8e8c47308d21c6430786faa39f185c21351cd8ed60bca8e5c7bd0ece158a8b5c3a9046e45aa8e4c56d1bf1242e772890aa38f08dc72451c5890212aa8e1cefd0955470602383faa37f11cc8dec7150d9142be3a590aea3773a944994959915225628dcc04310520fea8dbc47b095546d602e807ea36701cc21151b180ae03f28d7c3e302e227fa6d1c3e31b4546b662f8be512ae314a8d5c43317bd231e21c88c6a353196c3bf4ee39c063b8a8d3c6531d11433602b90cd01fd46960348086a347210404951a189261c7425b519f8d0211fc450519d834216228cdc16d0a2605428ccc17322fe465e7188548a32b23944629014a327143423e88a4a3232114421889511ca0fec25484cd0b26158a8c7c065082d24c6425893095172a2c04b518d82fe38d28c5c0650829462629481b70b11461e7d980e906be15327f3c5131fcd4616481854ca307348c25651818d0e0a2a8bfc03f02e60242342c0610829068e01e83e30a26239447188e7118a2294704883d07f61a0c342809f00fa01fc26984cf122a068c0d2831f046e20928becefd07f545ee0b6917980860242352c3e3008613540b980911082211442388a1112a38bc35283fea2d70c648b551778ce638f28bac7470edd45ce215842f17b145c6125861ca2df14a40ae516d80660914187516b84be3a0674083d4a2d3042c097478f8f1a1e3c23c5167876a1f528b2c0af1781458e223806b1d29458621584a8a2bf064c2ae515d9c9e3904205515b903e20743ac8e3ca2b301042e590e2a2af0f8c21c8da2a2ab1e1c19f434b87720d2a8a9c74f0a8a))) (q (q (ReplayFast.packedGroup 6 0xf3445c8861021a04ba094c1e50392079c03d825502524a8a0f2c07b04aa4a8c4da808502532f04086c03700ba424403f407b811a33641c6807b13420a4c0f282dd254604a403d8999034e0e3422d8255133a26845e0805d006e0794214801710ca270c2048d53050213b46a889b9021a0fd4658428188ea11b42d08e8d0b121dac72d410d850245fa03dc45b178207940c68195073207541c6812904aa4a8c046803700ba043467b8c8f22fe21044228e09107a401c03d8cff23b233f414d885913ba018c51a410d806e4a8c086809100ba00dc64e8d51050321047028e09108a03047d9828104fa209c22c80a083cb0e340f282e7134107961c6845b0252075c0ea81e4821b039c4bd810d146907961738a3513ba039c4bd92a308ea02342368ee712e2018c5d981a7067a2f74518889d0b19018e18d810b006e018c0f28e83116a37ba4b8c08d179e2694673438d88b604a412a80e7071a4a744ce897713b2075c0ea810b12e1269601b810c92e34a742148971141e4a8c15b80e712ee285c18d8e4892e30224236808b059602ec15888978e2e12da1c6c45b0252039c044808b071a0e540ef85af0175116e094842901ce005c00f8077010e079c94e835107020e341ca89ad136225cc4cc83a70636042c73d812e83cf01dc07381e703ba075c76f8971136225cc4d0810b06360b9c09783511cf5079e193807701ce079c0ea889712f6216451a89dd147e0c6c8b4885d10ce20cc7728953117a0f441a8845b14620d64528876505e20bbc07d826d1476291c7b88a4c88b7023444e834d14aa1e0422d489788ee0b9c1cc818d10ca1b3c7784865864e1da410e82f285cf0a5c69041e781ce077c4d09299112e26b413e89a4825310a412a81c903ce267443282e700ee02e409489a105360a4c6a28d571a1240ec13689d19a56146e21b8d548253039c4b9831b051e4a741a892a5070227444d6878507a222e445a8861115204a419f803f02190b9e12a81c9133a0744214808908da022c1738217055e09d473180ba85cf07240e88255133a2684214808908da022c14d8293052e02ec6ab8d091a42398c10e82e71c7a35544e18641139909560738089002e007c04582510a36095476d48659dce0e9c1d681c913aa22744d64859934207540e48ee714690956432885904a925c60e881d71dce26c2432c28f0a36094495180e708ea02340448017003e11b40458cd91a8a02ec0438095085221044218f2311ca354c8e285a7231634e422184471a560dec6aa425584a2039c014801712f6268418f81d5039228d477389dd02160f5445c88b51d4a218412a812b149a035c195875f148e0bcc333822c90b30944147842905360a4c01480171aae3424432822c8a3711dc28d842909662164147829b0526355c68486cb10cb170c2fa90711a55216695180b91782017401b808d19b211d404b8063108200347048e051e4621948038d53034225046ac451ba54602e45e0805d006e023466c825108ea007c236851b012e018c420800d1c1238147918865200e354c0d08d590b4a163425b86e70e36108c6aa8d39086a462a28dc029002e0a3c14d82931aae342481d822d1a56170c2f490710876355228cc5c320e1116e2b887d686f718fc83841e78392073c4d841a5888a3a52086c06303ca018c951809710823824702800b001a219408681a505a625c40f3423b8ebe291a0f3c31b012e21040868e091c0a002c0068865034a211442c815308b6146c28c80a10476215c74188251172217409580e903ce24541e6874f06f525c618d885711720cf41e64865a53e054216ec2e51a1104367028e090219018e03189a112e2039c4bd8097254607540e48a3513ba3b9c18d810b1dfe0b740978833117a0f5216ec31b108a017441380c11cf20f52031c063071a3bfc16988651a421e741bd406385ba018c77682a51a1139f673e812e9ddb3bb494e899d01ce3bfc4d889731a420c6c04b88411c0a2124416833d05160a14231927d238d3bb604b90d31dfe0e54424882d08ea34840e4833d050a250477650d3a546023466c88411e46354a16ec08905ba0ac2740c3191d020972828c32b05e136060e481d70b19291e195877e821b043495042dd8112022c1a892a5071a0e541c082af04460b741738a4705963bb44d24a4793a2270c45889c9251e1c643bf48b18d4e355a031c097109220b443f92a305a602240f882070b86291c9528063209a0abc6ac84772379018e1698097109221fc1038a4713424a94528838f146a22c41d3835120a229341698097109221fc0ff8207148e26849528a5101ce25ec18f8d81071e28d445883a712e20d440f888411c0a3824416884525460cac17980d700c622dc1e740638f0a1d344558907067e1e9c14385c7056e018a828c74d224136061c78a3511620e9c3a683510ebe44845264a47812e212443f82d3040e170c0ff81f12546039c23b808d002e41444bd89a1063e38545268643148e4a9c6c087350ed61d941a6840d0d9e28c419e90d29b03170c0f8808d002e0bbc17a830301f60d1c2068a31067a434c6be8fff1b014a9e9518097109220b48264a47909220b44208fc9148d3856195875f05dd291e0468cff0b86094400b8a4d0e8e190c3ba8cfb128e3ffc48d8cfd125617545238ceb1c2a195c204505183e202241554e1588ee) (ReplayFast.packedGroup 6 0x16842ae4f2b80ae499a78fc04320d245fa783c70923b53bfe17286f51f2246c277ad2371f4a45e24ffc3e313fd3bb639186cc9dcf015404d4edf830a3c7a76dc4431cb13b262d484b69d8f14848514ebf80c2479a74ac47b086648ca746c17d068206d40ac4e7b836e14a40be815a9cdb1a4c37d4e699d9e3f02731c49508f139262158e2a9c3f11f42ca84a8996313348dc4c0587de3caa582c4931e952c060c080cd1e6d2bf615386ce95f348ec4ad4ae9818e20e22a7c3eb09ba153c79e4acd88fe1c142554aa588922a3e2f78d0089070f942868483114129de02c8f9a94c703ec1154a558a52444a528c4490bce1022526c54908fa38bc9024a47809e110c2034a4384b210f401d926e947f387c1fe4a3ba02a04aa51ac48b013d28c6028809a9443411c3654a17897e1402507c50d2139282e2188fb093ef10d47d846ff8e12257237cc389204d11ae37f846b0df1277606681588deb0fb403a8fc48ddf1bbc37a847893b31e143d448318e9a20c24e1c56f026126763b580f9129526661b786ad0f4d22ae3a38643113b0c843b848318d5a1e141b187a68d8b0c8c7b84477864219243bb445988ee11b40458ef505950f4608d81c68733043c095438d9d4a1dca1c1cc8b02da2faa188c3190c920b5e3a5912280f301e412f428586220b5c5478383050a022450582b087070b5c5478311011a02245218383124239545528b0106de039c602438385ae2a3c1888029002e0e6475f838307190b5e03182d7154a0c4404483d107be0ac21e8c3110052005c1ccc23108b10b5e18882d71486018c0148017046239a216bc3a7062202243628af905620abc1a882d711720f44189831910610b5e0448311055e07c415883511d8a0b5c57e831d134a29dc10b839885af022418882af03e20ac41a8880316022274510821705ad2276188825107311b16188808905620c44362899d115622e4762889c931b1d143248770913b022444e82ae92e308dc12e48ab874e022415888ab071a0e5449b8a7691570224158839714ee0c4c1e8489d83e222741cb87ef14ee2bf418989a4913b07c4580838d072a0b5e53b83130ea20b5a42fc75105b10a2603182888d8b2c1444e896f1276259c455870107961b144e181d715d220741cd885e8d8b0e9c1ab8970862311dc046831115f21b243e18e55151e1b1457e88070fde20145528b0515d20e9c42f89c306ae22744b3896f115624ec4b8d15507a2051c18d89f70396263244ec787074e022c4b887d514c61b4c165485f811a39545478787074e074c0e4898d13ee0c6c2b887d712de24ec4ce83d09063288410b8a768d8b023423b83110d921f0c72a8a8f0f821b2c57c80890d8a2a9418e889d1386074c0e4819f131a27dc06b810b00c604ac53b885f06a61d2c418489d874e0c74046808906ae0f4445c88b51d8a3a94454889d19d22fd419f81730e520b643b88a770c924a74510489d811230640b68d788d8b023423b83110d921f0c72a8a8f101a1fd45828ae908ea023423681d5039e270c4fb858d028e15c467c431188ea11b404587150596298c1888afd13b2227454786c5154a07740ea81cf10161ffc57489c313ee16345808b0506ca15c46bd46c5875e1a7c4ee8b010d8a26624eec31d0e8a0d643c283d11d921e9a44ecafd011a227449088bf1caa206c55289f71602075c3a289c306e2452a4ecc08b0e2a0b2c531869f06a21f0c1ef8b01154a1d1418e83a907a222dc48387a70f0a1e0c547889d16090c4604587150596298c38f869f08ee204440787f710062a945828b010d9e0ea43c189d906a227741888a8f14170e1c1c649dd8e861d7c3d38a7712c20c4c49d83d086230ce4552877f148e38f471d8311073e28844c681c9238e042c4fb49d996020224014801705562754547835913b2291c71e822e93b32c0457484750eba2b342ad853f1af127560468347069a0c0c39a877e934b1d2c16b49a18eca0bba49cc93b127126761a9806314ed266613e8a4292f7065483349778e9648924b8c6db0f0e459a44cc785067d222e3c187d690b30e7c22dc3bf069d11660448e69055e290a1e6c3bf0df90e6604482af056200a400b822f1cda0e541c6c89913850a260448029002e0ac41184285811a0e2472a42559dca1f520a9c88b1c0a0a241428463001a054a094c48d210a3f22031c0891816018c0b18475011a09542d6855f0eca1f143e087b102520e34884816b02e2323a1c6c47502c61574266855f0f3a11dc046846d09ca137c1c6816b19fa33ac3a08687008646e4049842910922114421858f112a239473086b5217a1c0431e8ccf096e33ec6798f81094a491c67f438d88ee00a42368d7f1ade1d0434380432372024c2148849108a210c2c7889511ca398435a90bd0e0218f42e18d13096e35f42e08d771f02184421584a5248e36ba16ec2930536347a140c745224109560318eff02da35420f3c51324be3b5c04a41e5933a19244e64129852e1f04073c29b1afd01ee1b786ab1afd018e12a812900f607944ce81d5142e07240738977063627640858063025e20cc45e8dee80c7095403d812903ca26740e481d5142e3b9c4ec80e712ee0a3c03141e588ee022410b929d055e0e5c1ca89b5010a3b1c7838274825304a403d82552546039c505899d12ee07540e48a1713b23b9c18d810b052e)) (q (ReplayFast.packedGroup 6 0x4bc634087050d654b3e34087050d614b062468de3857631de6f1809298eb31dc2158c74a44b13348bed17d0955455e0bb9224a02340443b0867ca02319f433d85b50c0136d608583b3057a36d20a9c33d02d6054c80850e39086231477a508b80e21082767c0430ab6157c26681631d9d062629181890abd3d0617292c09c5b16a47a0492f82ca0242375c5cf20e117466ab931b008635142e88d090baa0a7c8ab8bc112aa10dc2158d551a72458c6ac87050d02438a2e8d31b053635142e8843922c9174698d85d1193a351402183f307c639a46a880af1782231c8ab809323724cd46aa8841108a3564467883d093e1bac6a9847d256638b43508d39254a01c49788cd913be4c3a375cd590aca3e643758d3908f64bb22e8cd452636010c1f180af178210e48ab80931082210c47285d11aa611f470f92b31aa21a8449792a519b1174698d80431a8a02bc5e08093109220b421c884122ae17142e891b901ae0f8c0df8a5519b2422c9678687050e228415a847b1eb234e2481c9030a05470e382847f23854cd6382847f25614b3e0218093108a20f496746eb80e2127c0df81c5263e0b0c37552cf801607849675333837e3f3a998c33d02a54cbe6ea85cf1a3d4cb623d8efaa117144c84552bf82fe4afa995c3df02fa077a994c18f0ac54b3e02b808f1b464b3c78952cd885e3de26e3d2cd00f92d765ae8dc6a64f0fc40f580329b4b0c8c3ba4b5d885a369228ac68b0a2a2282370c64316b915a634087050126212442088431212467c47286e10ad212b2992c7610c01242e3eb890b0b2d4c6623f9318a1bb43748db502f80863c1a811c8e511ce408c8175323832a158a46cc68911b128fe2e78a3ea643033c275477b8b42147449e46eb8c263e042d0851d09fe13ec2c687e70dd61d042f6877aa63f12740df80a6a59f0944967531d8dd61bcc33b531b8156302a98cc6810dc5240e25f80fe8a934054481851309aa05a42a4531785c2040298ad0b511ca387a47ec8fd10ce28ea3bdc30f04661dec33b53138f4605bc2a552ed80c200f4976807ea623043c6fc52ed8d0a105c75f810f25d944f623e913ca61f06cc8c6530d855e0e92985c9a102014c2625f8de501f94c1e3b384eaa60b0f8c46788f511414c0e01691b0a6031a0424288a0a5ff1a0424288a4a5fb11fc6ac52fb8b2a129c8c988e4a5f313dc34252f78e0a356297ad0b511c94bce15a846a918f1c2446352f18842109c3098456a54f1864213502f80c211ec01e88e511c6239c95388c5119e20f491c83fd246640bc03f52ef83321572976cdf911f224aa904c1eb0b81236e187877d0ced12e625c88db24114bae3f3879aa5d308bc0168104a5cf04140168230a59b036c411502d8b6240b4304491d922a2474495413d827a4b32972c395045d4b8e289919ea1570c2c85552e19196163c35b52df9c56342296ec36b0c614b6e4468286a5b3175468452d7808e3c1a96ac049202d4b4e1348263061d4b3e2e192cea5a3060c0af52cf845a08bc17282b0a59b0b848d852cb826a032c08f52c98d0e0a547ef48a38a2605bc45152c78e121c146b550d58e1235524a1c4471286435421143bf877e0b22962c02d045107160e28265858a3d62119c26504654b0e066818101fd4b06066818323614afe291815ca57b42a423c52bb885636aa95cc18113b922be21b8bde844f089c457503d803240f295bc4730d994ad60d9815c8d731b4435c86cea10b12fc2754ecf812e3b3c1fd4fe7808605ac19e9085012d2ed6289850d176921a680a88691fcd39a67349014a567010c958d0dd09554abe2e781e3147d01be0f1806ea55b1b24239855aa55711fc38384a6a553121434252a788f6018486b52a588fa145c45052a39b7e10ec5ec4cc388fe330a950c42b09554a7e21591b6a53b1d9c278529b819a060c02b82e5020940c62969030a53311cc367528fa3060242942c457084549ae00e8031045149a63b482eea4cf1cd439d85fea4c3046c187525f8b9e411a92ac7cd032a3c02848c043085642448db44af8b2612ba928c48311c549361fe8efd9dfa387a922c2e504553f1608c8fc4947f012451f4e3582f238d2912c2a124a1471e2479244a0030c648e3492d891624b26f8c31d1be1266601e900086db1d344cc4129857604a20f3c16d03cd0d761b6835c9507145c54150e9806e43a28a7c323229d44ee21e913aa2b30a7c8ac4fcf89363f3a905c51324d148162d3928488bf004422f51ef808e47ba8f0c747241546ae21891aa9e530a84794505b886a416a80fc049203d3fd601d8ff49ff701cc7fd502587c640927dcc0471f71183611e860c934b0c5c4d251db809a49828e7c3ad1115463e243918ea39b18b492651bd8e9649528d4c497239d45563ae91a8a29716b48f04fbb836e3eea7d9c1691f6524ae316892a871f0e3c94d512380aa101a890c32923993e0634c8f8082ab380c0aa5113a12212aa884c823107201fa7cbcf970455434e1f68478a13b148c78e50919dfa0ff2842c8490d1a49aa834c52302fe157a823c43707fa3bf48a046af886e450229cc5390d5d15de28685769fa30a4c7e84eff80ae3bfa813c4cd1f353f1608a84fd24e93f0683084ea9f4b1da42fc420d8096033409c8179010e03f4193820d04e53e6e02581391e713ad675a86f69e9716d432a8de89e7b) (ReplayFast.packedGroup 6 0x10c7fc83fe9faf148c0c2855c9dc31bb412593b6868714b41a14ed79db6110c03585b91fad24be01f8ee11dae24ba9f9c7c1113d4fc690d8ee70d8e15826e3c0391b8d413e90d86c9099a413a9f7c5d10175398e294808d07da398a5c2c2a917094fb68829044a7d7010c1f1851327d53cf62728f3ca7d722849f4c8411ec14f9e00a80751c6e10228ecc1b723193ede2d38fb6a18b1494293847309361f8438a91d90d961bdc3dd90c49ea33d449ee53e585524f8e3e191d89faf3b6c7eb8a46a40f167428e87cd0336157a8dec03d07f9306e0b68fac969325843d34b39806e025a2dec2470b7a187a48ec0df23790b6e18a80e305b504f62d8891c80d313b4066813d011a18840268069167203e409a830f25a607a411780330ece301259cc4ed019a18848308f4109d61304903435d96720d745a48b4106aa2d0a5a4c36706b62d225fac05705ca08c25f6cc1b17da05a45fa53e18d2a17020a0c30d02814b6e96d884ea7bf428c76d4ed58a3a3fa476a88b2a7bb0fac8a251398f8247627b0c16d012128d6263811901a9224e02e8a3490e721cc4498f60829744e474a400790864c6c003814aa2b31c24020829f22b2117495853db80e21264211415190d60542037ce0100dd4f66467918ea6471f3499153d78d264512873d0e721b94f562f3844108114f4e25080baa7a310f444853cf887a12aa8c8c04320e2024c0b19190a79b179c36453cb8bea0aaa9e4c35f23014f1e01b843d0e124ac29c3c1e3008a4e1a9e2c8e3248d4f0e14b92c0a72311049c84d25807e34929e0c31306a63a1c49b4b4d969a0d7c5a453bf8ea2276293cc2a90135422e038849907da022c845842313be185493c53b98bca412a6ffc29f228637fc96753b188724ec2968c843277122be4578bd29fc7170c7f1855a8817170c266840a868703341a192d0a77b3c243f2c821103a1df43f2830ea777110454753b9853602529dbc5bb0c394ed63b48740a76710f49cc53b1887a36329d7cefb2372150483853ad90824c6a9d5d2f10b1e23ac4ad53a98a16411277bc0370866018424283e51dee024c9588841108a210c467883d11ca3a54954807d09521b54087831f114204ac25d856710ba23cc27c53a7806e4cd2971d2e311c547562f291d4a74b10ac5e953a18d024e829d1c29f26694e863828af89ef30a447ef4f2b8bea29da788c03705ca015c0308f7900fa09440908f111e554e7e4f48fab0bde1152710c5cf1c414366215843317a53db601b807d1eda436247acacd11ca238c47388c5119e20f447a90b49edf17a47b7539d91ca239c42188c5107a3eb491c80e11d7d4e6e20790eca7330a6c99a53978b864ab2763c51f1d8d27de03089f6a72b01049c9c29325614e462f38404a71f00ec12c8460a71b0c8412e4fb58d1a3ed291dc2950d0e172c384923b094d47b602091ec9fa31a340f18fd08bf716dc34e87350bf54e2e31f81fe9f6346dc8758fb0a71328bc0fd8a44a70f0b541035385924e4b3a95dc42b086e36da92fc04924bd470e60f842d18553a468e18e2a9b7f36fc21b92ba99d305946744c919d2205ac0bb8c90a707131428146b98086210c462809107fa0fec0b186b89c430b54710538182c2056c0be8348a6ff1f340c447cb8f8a06223dcc7b90f95460e8c18092a6fb137c06780fea5cf0b94973537b909e214470488c5107a238c1fe8fcd09554b9e02b92e6a6f3118c1454f7f89aa373277acf7f0b3a21044618ef4a68708ac81e934282830c140a04341836a0d0495f52e787fa0fec2e184cd25cd4dde1fe83fb0d73170c26686b8a2c311ec8b0530581a613c28b6d16d04920c3a811c7c10b5a4ab228cc6d1256e14642af4ff388f647fc23d804311ca238c4738843118a20f47f9902307fa0fec9828753099e23629bac29318694cee46280e107f5494e0b68f229c4b389408250d3a4a6434c2294f7f8922167499d4e7f863e01747bf809f046e39fa72bce5702b53cf628e818f1e794dce433812aa5db46dc23d8e9525da1b549824c8788fe321a9b8c0430126211444a83fd1086239442088cf1c1246e4880936b23e54b0634692c09cff042c1d98e7e8a33058c28c4c2d8b3a30b29b7c0cd02f203f29b6c44708414dae9ad88f88a6f14dc45053698f5e1d029b3c7cd0d9d4d967c881dea6c71f3435c52f38c0a4bca47cd18f23ea42e4706823d043223e44e15361877a1bf20c1c1831f5d4b0602192c0a6bf3b7c9aec1a121714d6e70686d9231d4d660af80d30e81437e12c90de86730ce40f19180a6af233c42047d79dca1f5a67ac17702d633d29aac52f08f14cf60bc933ca4230c84908535397ba10bc6d44dbd9b7a10ac6d45351a2e60fcc6c28bd49b4f372c2168da6a69f4d3c9a8842d17a94d465ef934f88764d362178daaa697122c450446588ca38bc2a6534980d610927edcfdb2029360e84184ff084d33160b88d82995b32b46624fe580ba3f929a3c50d0a8d4d162ea85c91a394c0e1729302a6870e140af5341805a006c08240a38902471447680a2a67f3c5c5dc533d819a3e8a981d3031e554cee28e918aa5c317549708e2aa67305c404b5337899a3ce282fc5c320bd4aee95d8dbf9b7e10b46d0510189024ac2870d1011e2d36d6246805d10822114704883d013e02846da807c9c674384719531b8536024a987c6871c65)))) (q (q (q (ReplayFast.packedGroup 6 0x16547fb414f9c16224a0a6c29503c63f540a78827109e223c04f814d2301523601e843b200e213c42888c5107a52341fe528580e212649424f25893a16840df8f24a09b170c9674e01a09a3804803548f85764522a46c62d2369522e70091e2a90f10f4a434af98d0e2be2a44c63515fd521e01b92b0972710e401e805d09021aa42559149166649bc4718237063e38245c9809f290b2204a41c3b302163a0a0a7c88d03c642d4009814f230142262f8908897472f0c5d18173175520a6021882907fd520666e8165194150361f783eb0abe13ca7f2c3eb0d9a18025bfd29318192df624084391fc92dee24092d696671204a064b2b8ba234ca594cb331656150c29f8b2896672df45bf854116652cae5bd8b2aa8ff11d42378032a8fb19f46fb8674a8f7148c28f80d4a8f31c7c3684bff9746304412c8bfe97df2fbc946d28d184d4ace21c92b292171e0c2b883b712153bae1d88eeaa8ef15c41db888aa8eb0d944ec5473938a0a140195471936a26dc019546f883a4c9aa23c6a7288e1c325b1c7490e9e2d8a9c6c237271951b6291855aa8d71a7c15652a7a16e1b32951c1eb0e8133a6690817702de2fca5bdcb7b0a8a2dfa5fecbfd1af5054e14b8152967f0aec59f4c9180ea125c9534bed88de15725adcb5b17da32440b98ce897db2d6c5f65211846e4842722c237271a0c843a48e9c9bc712343408de2826315cc0984bfb915e4a8a5f8d3490842125c7224be98dea18725acc13908ad2d5e2e18b5916ad2d6e5ad8bfb17d205bc5f84bfb82ce2fea5adc17119212d66321863b144d2d5e5148b110c7e2bfa590c5450a862b2a58fd38d0e8a3a6c3b74b1d963a2c7c5ab857316b52c7e2b8856f16b12c7658f8b1d0ada2c82a34cd350e0a34a2a33c6d920590b3e12080a5059d51960b990e8a8c710c44ae90eb23e93e260b68f88925f145c49754618a1a165426a90151186232444a84831c5e239c2a386a32279517e34d8478a8bb1ba47ac519d8f3a4bc2829ce091142027c285919c941701942188a0b0e0e414a977c4e525dd3bd628e8ef4a22f1b5491948fd88f600f4217806122c2445c47288e311ce2314467883d07f61a1403f84cf021e0c7c47e84f89c2f18cc70b545b8902230c44a8e09119e239ca2cd0b923ea15bc2544fb18e0e3ec25c8c2171721515e2a984eca6c71d1c31d87708337066c9b154558a3a1f04913855f099a058c4ff545389aa4662713c08b093e389a853c74b215e08268538948840308240028200a8a3342c6ae8259178515f6274921a8a0f15f4283473b8e7e1cec297544f865e1dfa86fc03b21bd4d5639a873b0c0116fe01881ef0e7e1cec2df9354a89b1cfc39b84ea97372e6c3b8544b8f0e1f5232ec65d1d6d1c3e36b870ea8931b6c387c7d50e1e511e49a896a9463065c518544386120c0c138508987d6430c844505789c213a482b4b2582de0cf459252af84b24aba0d1c4ab034645227c4c47b00863d84735c9ff20e23e244218e6b2885511685c88ed22c1510e4729160a88306ec0e092d29cff39fc03e4f83806e3e0c8c7543f8d26126c822543d8dfa1bdc125861ea877058c773543980b2428c204543780b24f52a1ad19f278950ce2349032a86302cc2275053a1d64712701d0531c0647c2a17c1731a4944260f19108a70b4e14923542d9e764f72a15d18b25bb11cc06351bb8b3a3fd624884b69d731d8c72d4dff8baa37fa352c50d09161a92735c841119e3824a0e936a9bcf0b146f34a31855228c2733cf6102da4882732d1b5107623147fa4b9ba3761c3a4acc7850f4e256419f4b998c8607ec96e4b93846e39925c8c32713411eae3d587290f590f4e31d917486f3085c70a42f787ae0bdc1e9437386f20d6c1ba837316950de65c88b4106f22e6a5c8c36306c22d1a5c7c37506c62e625b4c74b1d7242ba5b3ce6b1ccd2d965b28b8f16ce15cc5c94b6597222d942b68b68972315bc2b88b90a8530d541b7836717353b5e0278ed6a2130f9403084332211509e038931ea83f013c221806b010d039e14b80e6a77f0d7c9df53b186363d92457d3b1115d4276046909ca1d310f4874504987ca4122a09c5a1283d4b2e2f09412815b02b42e843c1819a0f0216dc75705b5423e292908e8ef707043bd406780ce4b2a84ac75d21092636190898c8233046484a4f95890e3e5277fc18d1dfd424e0469092a0670fac81950d78876435a878c43d21e142a623990a891af1a3446b89f6a84b20f444a8fcd07f9508e3ed86f6a8431d9c2774f398a4601642728edf1c7e073479c541f8a3a457a47cce09119e23e287ec48100ba43f48ff410780ca1f8424d86fd0dee0ad43028106a6331c1498c494380d6250a980c3e5260150764208845119e22548c7862707f9506e4a58086a6e310ac9b85419808610ac86e54178bde3b6a9dcc5d92771505602a93d4a82707ac30b93e0a8231f0495b93f2a81f21dc0d6540d895643dc83a453591ca14d49234ff1807a20f444a8ff12369384e01d8e132369445e23d8433222d502e75a82c6a81316bc8d054078e7e1cdc277540588922c12a01c4e52803016491653ff888a2c129fec44913d1378e14d8de2a7f746cc72853f986060b1a9fbccd31a5e069c62952e5a5ca08b2997d345265d307660e829b1b1d0b3e1e282cea7eb34ac6a884d5193937c61d68df09ff3) (ReplayFast.packedGroup 6 0x5434a8a8b10aa331e2c6025489aa32522455c55198c565462a91cab30c562b3aa90c6370c722b0aa8fc53f138154761f583ed010a1142a8dc75b0bfd54663148ac2aa2f09f453455158c6e289aa89cac30c92286a950c47b2542435e03090d6aa231a8c241550f959612c455949b7938212c44db54f588de53d2945c46f08ce4a2c2c8535b9c12233c9ad550d8c5e18cc514437b8c960deaa85c2430c4554263b2822eaa0f230c70490acaa0b29bc1af8a84a137426c54f550395f6288c3248afe86c70d8c1aa835914a50d8e51b8363155d5406a808a3706b629baa80c35506a628ba735c42b090e010c7359178a9ff0c8413054fd87da0fac226545f955e2a041a98a9aa8431d243b748ad82ce011c456527587d600741f7802f027249d27fdc9b3150a0d945574e65893a022c293945e8443096421d8e64826b04d47fd42118422088401941278216049a759c10f06463acc3b9536d80d64db25a6c04f0a4a3964a10840696972d341a9836b169553ee0b891eca9f30234291906aa9ef06ec76954f5805e056c1c38160a9e705f48b7c1b722dd52ee3ed879aa93b1a4c249949ca643040499080fc9fbb0c1417891da9f73140c73185049f07058c5ad852b20f93a26a6a8e890ded3d9e21e948d12b5379e3038f829b0f46147dc4bfb8a4a4972560cbfb1b0d2af66f380ba922f508c20447ad84763904081463d850a1eb431e863b15811eb655e8641161d1e962208fdc8e530c647b383ce85db252448388ef129e245c38086a70c7620843d687a5064a0d4439687290bae035c176528da9764a32176c1f105d9217e071885e86db07e4356874d0c8622ac4a78949122e241c2eb872d06d93a8e75394e09d3b0a8c77342fd8f221f3a140c74505021dcc17e8ea284c33a7413054f1898213aa743ce8705ed53be0878e76a9db042c1d58e82a8cf08f4a335485a90a0972a75c53f0f553dde3638f76a9d3026415754e78ab2392aa72c4c3098241f25c8c3971721538e31d81fd0c6153861d483ce9d2f192474b51df8472097a433c51d0abd1cae8ef80948733043c1cc885d10ce23cc4a984f90e561dcaa6fc0b3178553768418426a9b7009c00b80fc97df2fbca5f8c8e80db01b40534e8b8abe180a42fc31510bd25864ba8f311356274c4dd831512c2038c745885ea9b30394070898083f7267c4d581fb13893a868578ea10255535e024917ca9ab1bdc12586fca9a717d4365461f80820a7404945bd8b7a187c1f88032a9a31a4c38986f69ec7137c2738f62a99f1e148534b3586be2cd2931d43f1c4d3cd63e182e5054a498a71fcfab1c7e3e7c79a5341837e077a5fac2e526822fd2951c7b70f92403c2fa84e125462fd28c1c4812305419e2d69066a21b4fcc38f910ca99b077c3bf80af1e09532e52384dd09c63b6c0358443009e11d429085b90e815326373881aa98f0f7c7db54c5809e112c91a84070bb617ac26e8dc50f72157a886d1d52219530ea2d901ea57b1374763cdc525791c867639298880b1c842478445096d008e28f85211f3a1014271846908e6371430885c10046108aa60c8e5051e1ae2a5fc16519b152f66e284dd1e764112a5dc16502e633da647ccbb02da323aa3cc7c328f152e607282d8a77f14fc9df543f8a3e11d423493b8a847430ca1f4197832e49ea948c28f256148be34382950d612fd61528bf496d30c5c5b445ed88e20fc41f784670bda194ca118740a30f1ebc3dd8c04a19710e482fc03d219522b6060851309aa405446188c91c0a216c717918690f30c2418182768b07010c3e692910d920a3c82f43b18b0648ba10cc23d0dbe086219fc3b1067e06b443c88aca96f0ea414054b5869e0e7a4bdc51d12f544d648088a5226a152a9a5c50d269552ce2669412a96314a40ad548d807a018403f86331d29509602280c1029929362ca850d14994b7671788e91c3d31de24d88c325ba528a429c68109020a6c15d8c77000a0004a4582868dc7401c429890910a200dc02e868d0576123421d948d284a1b8aa57c59524b552b60358447010d3ec62188fb0a957115c924406f8576478c7f8806ea9531f846bd52ed8872387c46792ec8b0313142c0852e9dd742e447686fe8a2f1e147754155834e47c428b8154a94f3b8c8f854a58c06486a0a8d1f1034e145c0608151109d528e21588c3112a462c473859322c1528627d8426a8ab167ca2a4ff1887201747f8885123c5468e02191a29fa700f47e991b4a93f01d430c8422a93b1c5c37e44a79eae129a2a8c49f0aa1468e06391a2a9371d8ca4cc4c109dd4ba62e1901aa3a7112c5474f698d0e0a647b445518aaa15442ac8f4c8a9f138c2a74ae980c22ba403f4f9780b2103484790889e8b138407f4f3389361c54799490b8a7e242a3d4c54306ee03943d44ecb81c20a0417e914e92db0b9402b92e891f70cac3af8f971c290b6e16d8e8b1d951ca6394872f09b504be087812e826315cc1db8131111623ec4b649c38ade270c7a28596a0a31d7c82850c78ebe0cac1794e5b8e8e1dd208ec11d23a525860858eca825b043c09648f18eba396a41ac4bf17050e2e1c590c68f531d3c16c889b106a23c44b084db0e5e1ea2a4bc43d2281525683685f5201e44142ac8afca927155427545538aa613aa85ec68d090a238276ecedd2179524614992c09c17031c420488f8a1a)) (q (ReplayFast.packedGroup 6 0x22ac56392d9128e24ac55d436d95720e3455f864908e21e744c686a70d92254c49d8de110022a745cc836d2a9e29c451c8a8707023c9a6f0cabf158e4b642de8abb0dae378274bc7612a310c46188888b83ba2a721dbc3b70ae6222a188ca1b06420e3455f864907e20fbc1888ac50ec21fcc56383ad07ee254c49d83cf230e1d043d8877386a21d843b98a712a7e0bf451c8355150d1dce1a8876106a60d9c5438a390d8e0bf21fbc7710e92154c559431187960c843b68abf07e200c400e83ef004a00bc3ce898d103225244a98e851276553c54387951cde4ed43b38a7115660dac1888e9725fe0eac51c947113da0e1c0ab438d87ee286caa9880f1586205440487fd153a2b14563831d0f060e3436f877314b90e363a2838d12d11dce1d6878307de0fb48e787d50aca1b4c28082cf156a15cc4f643f7901e2b0c19083f710122b143a288150ffa2a7456383ad0ee6254c49d83cf06de0dac51c8a710aab1b0ca9f448987d60fbc3b3949287ef203c5618ab907ee12242a98ac489130c84018801d004a00bc40a87fd11562a74563895317320eb449d8a71079e15541b8947087ef203c5618ab90c861d1c19084b50e0200c400e8025005e2acc1fb8775128e254c772893b10122b1440a87fd153a55641b68783239e0eb451c87d5079e12241b88d45256251c404c8c0aab2b565456a5597939e0da453f559595860fd457f5593930e0fd44c7550d8ec21d9453c46298c4a0fc41f687610c525432ac8c7650e81512e1b38a32960f2c1ca258a9084ab35dc12a82f6ab1f0d4c49b8d7704ab35fc45a870504a9156600e802f137603fc5ad455387d60fbc2a944f381ee1d8c1f583ef0ab213caaa3d547138156364798df8aa1b0fc41f7950d16ae4b643b08e74a5b30fc41f685bd0c353a7e69592d91aad18de19082390c6e3a7aac5c3eb07da1c7c391844cab13173c2ea8d689257246c36b892aab0f0fac1f7876b09d52b4e56b86a715a554fe111953ea8e751cc4e952a788e24a9c364556588e20fac1f7869f0d921794ab287aaa6ab1a7c8534b9b8e222e6c34f86d326aa1fb282ec04320b91d2e3a58e92aa1b54345128b090c922c2aa2fd50528bd561651586a7144d16f6238801d00560094233802f07da53542de86f68c4f0fc41f695850d4e2bfc53c86310c4a3adc313558587e20fb453e8b110c621894314ceb70c5151ce018801d004a00bca3986a7139554fe1f883eb2a7d4ed61f883ef276955ee4c28a6f155a2a84abd8a9eab073c9ca82551b946e0dac5175505aa365412a8acb1115c2264453e957b15a551263138b110c53189c584862915f5189ea8a86270c5e2bfa334c6692891560615d8c568e171294385550b87e20fb4a85557f860e0c3413b557d88de0fbc23383ed0a02141408d858caaf7038c7594e93862e3a4c4bb450987de0fb408d8508aaf30c8c3b954b786460c6c556497f930a264c4c1897f06b252daabbc7510e8a29faa92c53f1b91459ea4495251576190458546df8dbe459aabacd290baa3532ab9c31d07aa22e475287710e8a1d1c5814f4987de0fb47a4557187d60fb46838d050856340aa24c47107e20faca24875b04361b342fc46ad8d5a1aac3548b0295cf15bc573556d864255b2ab7c9531276553aa8dc36b06b229b2549c3192a3622e4aa78a93152e55b612f8e9b1319553e18c94b895270c6417d8239079e0d64549551b9d4a22144c6825f04722c2aa23c62507e20fb46f586510da62ae4a2387d4a9730e9c1ac83cea93f0eb4387544987e20faca8d538d876a512209ac0cb0269485e01e9216a0cf065483352ff8eae52e24b8c31912e13b0e324938c92f7167c4bd4315862a3b0a765c3711d9542f61f290bc97e301ac5f8504189424bfa5c7c36f171d397e02183fc8bbb1774820451786ca145a19ac3351cbd225e2498896a58701449614e5d80ea39721d8c4c50761507624b949e9fe710ac7f94f95806e3e526dac0371b694dee21e937a820f121c08353a3885a50726c1c3071b054bfe34f85d09dab167c76a52bb80824e8a28ac4890a292d7695d8b5ca38f0f9497f4fe7852e3f9a38dc71b238d19761f883ed0cb9545e041844e941b2a5ca8b8a4e83ef07dc5118a1303fa2832aa4d54f159515561f583ef01f61554aa4556b87d60fbc3ae84f2aad32d6c4d1556783ba07544e055658a6213caab1c4111b5d55862088adcaabf2b5c1fa8b02aabb39bc54d555b8c9e540aaaccac7160e0fd456c555787da4d42aaac9f907ea27baaa9c3f107da2aec32c8a1aaaa320cc095554f87ea2baaaa6cafb07ea2b4aaa5c3eb07de55263b584f2aa8f29d40728acaa9b3536453980df131155163b19518aa871d8c1f583ef09d53e961f883eb1f49550633285fc8af70fbc1f6857aaa7f1da4300553d87e20fac3ad86009d43038c750553b83ba157aa84c031003a1d84a84536187764d82a9bc7630209549e00e9536aa070fc41f695268d5b2bec3568b1296af2d5ca81553981fa13c2a9bc1d5013554d603b844ea7130fc41f686e91bd507de9c481f703f229e2a99cf27152d54c67938a6caa5f37d41cf552d87d634aaa95c031003a17a41174e5b8646396a2a9c7630aa554a669a82bb18a5029e0e780a6aa4f1b9c30d46458c8a193457f552587e20fb457b8eb7144515ee2bd8500aa2b2c2c31d8af6aa1b) (ReplayFast.packedGroup 6 0x24ec17b83d506a20e9c7938a8c84ab2bc418e83f107de55143b38af31cde1d1454687711d4e52e20abcaf1063a2bac1fa87470c822b2caa295730ee20bec1d583a9128e27d4530891b1e924e2456d82cd15d901e63f8807906320c74a5b831314522c544c98a7f02ae2a5c3c2835905ee22dc4838dfb15aa448410b821d149e20c457f415787e20fbc3ca8e6f276a1dacaca40798fe201e417b8def07aa0d441d483a704aa29ac4f08a5906e21e540ab89a684ab08643f8807905ee0f541d3827904aa25444878def140e0be48048a9b13ce0dc40e489ae85f30fb42b2859905a310ac69c427986a254ca03cc2191172247c752888504aa01e410c8aff04f2189432282cfaa06459a13cc3f107d60fb41678b0b04f2540c6f68a290e3e1c94534897122d610e4aba42cf87da0b4421791cd14520b3c69f42d187d60fb48ef8a29059e3af405c8bc6859f0fac38f87250ba20b44534823d249610ac8b9957504da55c203cc7f111723a9412a8b15117a243c442955b16160b3c17c8a29047201e412f89930872074c2cd8543139d0be61f583ed0cca3af469f80b9085e2f1a167c3ed085a10dc21d8d3701722ef212ac7f123c23ba43bb8b030c6a556c586421984322adc1678a9d04aa0be4561831d05fe1fc4562831b11723a94774431b80620074012802f29720bdc6f78a8706a20dc44f6879502ae51c217fca9d156e0be440d8ac7075a2b0c18e83f107de0f5445c8ea51ee22acc17f8f091a410bfe1ab831a85f32a743fb8ac7075a0bfc1a88803158a0be41b7836b12de28e4538893b06f2286c18c83d486af0d44018801d004a00bc279899d28e20da4538431b95860c744c3831b0ec62b1c55b83eb07de55f42788ab501ae15b41cc431b930e2b0c5638ab715661b14abe8947156a23cc2b6931085ff200c56282f912de24ec4b389070f0637ec559914d06320c6c50d89870cde4a2217cd1cf28ee15942b689ed0a122ad212ac219059e2a7455f82f9103a207c3ac8ac7075a119c25b83f1006200741f78025005e461c78487410f021e443d88a872b1e29c419589a120a207c406b836d157209543948357143651c418c863f1d02258c1ea82ff1cf2261a1b6c7731a410be61678219156e2a7423883f1006200741f78025005e0be4562882106da1a7c36486690eb6286c737874106322a1c3c08359297222dc48387a729d61eac3a88ab30a62150c538956b01f651c21b6c2cf04322a7417c8821158a0fc41f583ef06da19a43ad85f92a7a286c73786250ca207c418c8a87157652e411c929711710db617c8abf158a22c455c42f9859e2a743f78ac307e20fbca8c8f090eca18a453882f9062342bc4a9893b126d0b3e16787f5059e202c1678ac704322adc55f880706220e341c0951306d90e361f883ed0da61b5c6f58aba87032afc4038ac30c5e0db656181d9130e073c191877713da251c2b88ee50fb10c461678ac704322afc4038467096e11c41f883eb14ba1bf436d8d4f230e17446b68c63258e0c44128950b0cea170c3b08fd30c0209b45e5431195862afc1f58a1b202208dc19081f103b23b0c0e789871102520c4f642cf958a0b3c3fd8ac30e8a0f7c0ec89872af2251c454846f00620074012802f039e07544f6947102b6145c6f98a8685f33c9c54342cf958a08642378467158e0b3c50d957d0b0e2ad417c8abb06222b0ca9087450ede251c77283b7039e27b2188cabb158e2adc2b6847108ce204455f86f70dae374a17ccac7156e55f455a856d08de119c2c38ac508e20be44088abf25b2194455c86c90d4e374217ccac7156e2ad42b68ac50f062b0c40b832127123ba452e8947076a1f5a167cac5158e086455b825106222afc40895532afa2b0c3a28ab50ada0b3c4b48ea511ee3ba43b789772af20be4a448a71130e472443280f915650b3e3c186df076e1f4c52e89ed0da60b3a188cac7158a086423884670e02205c32e866915761bdc55c86c90dae0db210cc38d06220e04561870f04320c741918a9d03b2261a10cc88b15862afc563862f07e20fbc1e5881907ee251c4a9891b127645343948a870f220864ac88a7084331ca4543879106a22b1c2388031003a0094233802f06d20d9ca388a390aae1be47bb86fd14ba2ae4a85821915751ca61a9835514e22e4451c470f871a2afc1888381158618bc3f98801158a2a743a2831d0ee2254c49d8031003a009401781d703a251c44f683711ec918be1f883ed0c4a18bc75b8aba87030e043fc8ac687030e044028ac487030e342338471062219743e886f7157e2aec36b879d0cd22ae4364836d8d4e3762188c38d157e164c1f68a1b06222b0c1b68ac510261fe454e8ac706321e0c1d6838125b216f455d86d70c6608e438791511b6e45844b4896b11ca221449a88c504ba3924386438186222b0c1b68ac510262a743fc8ac7075a1e0c50d838d157e0c641c083cf116a3b944b287d514ba1b5ca238aba87030e3455f8a1b06da2b141888ac310262a743fc8ac70f060eb43bc838114e21df4312859308e200c400e802508ce00bc1f6835106de0dc470a92a7147251c41118099157219e435394470dfa297436d938d18664cb46dc438186320fac1f7875106d60f3c39488b90a623b1427582d909aa2aca1b6c311100a2b0a188ca1b071a1db4188867d15720db45628abf0fe6))) (q (q (ReplayFast.packedGroup 6 0x20043ab81cd05b22ab4555864712ee2da44a484d501ca241c4ec87ab13662a143558387146d0b6603d8313043201e40a38801016a07341a882d912ee254c49d83d685b30c4c3ab835105ee264c17d88b9116e3b1448382d925fe13544e789d90f562a5c1c382ee85f70f3c1d581cb14010bde189875701c63a1a0e6c35116262c543238b6901c6265418b8aaf06a20b5c1d581cd140902d610c807b028e20042e182f7162a2abc05a83531e4e2a6a17bc80105ee2ab41b58d2085f30fac1f7930685ef0b4c2e19583016b0fb417b8d770b520fb46b98d79085e10b45e78b69016a3c7c60c42f7885635ca177cb110d56293a10ec2d306ea546a100ceb71611051e03d80790432119c25b8821028e2c4c57984a505a6007401781d9132a07544e980fd01be32da0a3c0791042119c25b807b0432051c5788aef0c8e0c5c85789491d0a087417781d9131608041bb956684030a3c3a882d30b860fb46bb82d910be10ac10088290132305a177caef08e21b3452086ab06ea35fa10ed0af12923a1418b875105a60d4416c820107260dfc5208a8d0d56533a100c0d70402551a0a3c07910420f7c03c821d162201ec18b8ee912a220cc4108147043210e403c81d9132245a40e789fc84fb0f7c410421d8432129403c882107be051a100c46f05ed051e03c882108ce12dc03d8d7706ee0d7c0a381d5135d051e2338079096e35dc410821907e20fac1f783ed0f2a39bc1a5876728da36fc6dd8ebb0f462e3203dc07904320be403d8801028e29f4abb8a7514fe1294323876f12a2243c0ab81d51355055e2a1859a828f01e403d880107be0c943b48467096e086400e802507da0bbc10e809783b2055a03dc2f900f208640a3807b14de4ed43ca87db150a025c18d836304f9025e3b483f107d60fb404b407b828e0be41008a7f00f20be40a3820114fa0864323807a840301e41f883eb07da4ed43b487db0402025e11190b7012e17fa100d3b50f2a01e410c831b04fa0dbc1ac8a32812f0c141938f7280f70be40a38079043201ec04b958305fe086c7938a6d0f0a51ac104407b94fa11c4366807b145d025e18e87450ee2170c1f883eb07da0a3c17d8a13043617fc68e8f6b0ece0124100808114e621fc4c088491d96025c4d5809923850bee4a9893b2a9e54c20a3c07905f2208410c83ed06a2051c53e957714de29fc323831d0ee2254c49d83610642284c1e782fb269a55b2190ca7d0c8e0c743b88949120e23bc1f883ef06421e145368e6f0ece29cc1ab835108e21eac2a289ab070e1b346ea436180f229f410c8a7f0c8e55dc18e877112a624ec4a4890711de253c49a894712360d441f883ef05fe195453d83210e5a1e145368e6f0ece0d5c1e7871105f610ac305435794e61e14536872f0d561e7c51784db070e26ac0ed94d886430d441f883eb04121a7c3558a2f043618043b38a7322a653a44d542ff94fe0fc41f6867b1bda0bfc52b414786a2170c03c821907e20fac00e93b50ed21e043ca87df0fb609f418d828f072a54fc11192790d3e17fc312867b04a23d0c0a38a5b041229a20a3c321155a2aac5428aa913661d141d787a712b2257c0a3891f13d618347a48aa0864308245888b0b0db234447878c1484131d1418e82090ee109f69da87db07e20fb46f6861b0c4a09f45558b1105fe299a13ed3b50fb6542c1f683f11bda1e5413e8a5b14d22964508956f131909f61f683f1276a1f6c30d86250c4608d4a8587dd0fbe1e541f5827d155a28643a2898d064255b458f894f087207c449a8b9a84fb0bfc54b8a290632553c13e88b91176293c44289352a7e097c34f84390e210bfe3a2831d1d461dc217cc07904320fc41f68b13162a2a0432393b505f22abc3ef87db063a0bfc1a883571bda542c5358a2b29c23a9c23b435786a22c5418e876916260fc41f58b0d063654fc111869f0bfe19ec7a18a6b0db2538449c870c85ff1da41f883eb05fe0c6c11190b70bfe0c9c33d431b8ed211c41f883eb0d9a3f942fc821d0cf50bfe9da87db0f2a2a6c1f883ed0c460c1485b83631a410be69da879515361da403c8b1304322c5432383f107d60fb419282f906a20bbc95390b703e208742fc8a53145619ec1b08ded13a629ac1c78e4515ad0be603c8b130432119c4008af3096e12941ef8d7680f31ffc3fe807885ef1d9ca0642cf872a483a166ca8907ea2a4212ac9bb07ea27120abc08726a101e610c846f07e20fac1f783ed00f22a8c55681572ab62aa431a8e97155e1d143b789491d0a241c12a87951cde4ed43b38a6f153e156c18b853f0f5226cc16689a50f5607c434f9541143234ec2178636859b0d441ba8a370d8602648ee8d5c84ab2abc3a28a8504aa0b342aa8362859b1e146fd89d9153e14c42a1954b01f626ca12aca850f0a29bca82935514de2a141f883eb2a0a4efc4d28a9f03e23f820abc07904322ab4553825507ea2a7c0ab91751292241c1678aa307ea2a7caa2917512a2243c4a48e85155e0b3417c9008859f55145578aad0e8e2a8c1f883ef0ed639bc5428831146e0b3c4ec8d210a860e544d942cf8ed60fac1f78ffb01f613c2166ca6f150a54143c289a50baa429a13cc21907da36fa12ac6250c9a0b3a0abc3eb07da1c648d086e71d7a19348b34079843201e4578831d02ae556c576863504aa2b2c3a4877512a6) (ReplayFast.packedGroup 6 0x1e2c0a3918724d60c5c0fb8d0f2a321d8c3a182ef07da0fc43f891870fde08743c5814724d60c5c33b8ded1e4e07dc31287f517160bec5068d0b1a42135414c8e93145d0c5e1f883eb26490bfe1cd920e85df0bbc8c381cd241d0bbe0e687ef0fea0874312878b028e025c1f583ed05de1d0c3b18761089e020c042826180ee007401781051a420bfc5b6826129b23272130c1fb04c2267a188c36906a626ba17fd59715590bee5398ad515120c4454f42ef8fe6461c3c58147012e11bc1f5801d07de00bc3e7855d04f254e2169c3ed07d6113a13cc3eb07da545a10ed4fd012d055e23784670fba161a06fc07904321d643ad955e816b02d4557821d14dd02d605a8a8106ce294a05ac36f2a35025e6a2821907da0b4203cc0df012e055c05a86c107e20fac3b085f90e4a199440480790432007401283ed010e072cabe928b04f1037e04b8157016a1b041f883eb0ec217e43929557043102d605a81d9016a01e40ed881a816b025c0ab80790432007401283ed016a206c25a8dbf26a2199404340b5812e01e410c846f08ce0fb440a957d0b0e02d40e78266816b36f46d48725085a373a04bc079016a037c04b82ef02ae086400e802507da1d84169926b05fe4d4417d941a85ff119c14042fb8432007401283ed26a204e404342d385f6037c1f591872021037e0ab83f107d60b4c06f8761230e1802169c2fb043209b416942fb80f202d40ab83f107d61d848c385f885ef1d24a7f409780f2025c0ab80df0ec20fc41f586c70c02086c00e802505ee021c0ed881e85ef0fb41008218812f055c1f880df0ec20fac36386010436119c40684b70432007401283ed012d0bbe03c81cd01690b661778b1485af26bc4dd89d309aa2762169c3ed040334e42178bc082af055c05c8200859b0fb49a7420182ae0864100846702ae0a062d784b684030fb4392934e82af055c100876307e20fbc3a087b12a8509e66de826784ce2bd45738a0884cf099c4fa856d13e1099e2b8857315b5090e1ef8d20840301e40ab821908de090c40d81d50abe080212acb672ad108061f583ed0401090e1f583ed03ae16b4100c4ed24ea4d420abc21907d60fb4aca815704ce557c10084b5102a076c0eb909b1b0a090c12a831d06e20a02137c0a50595099e0ab880904030864aa480792ab20fbc1f682010a02099c2b68add07ea2b22133c3ed1b7a02e49a9420188de119cabe8586839b0fc41f78f0882af01e4aac9595043211c4233954d0402037c133909b063a0eb40ab86d30dfa07341fa9363128e25247728e850faa1e043c38147059a29cc37c8755147907361d6831d159e50844a38ee50faa2c1c3c086f9028e291453c836705ad055e03c8267103e16bc03c815725b20864aa6955907da07345ae83f504f1099e06f80792ab20864aa6846707da203425b826707ea09bc0ab92d916ba09e636b8ad084df0864aa6959501be01e4406826707a62524742894f126a0fd4aa482010da616f4385867d0d52175451e81d9172207541218a73123a0952133d59501be01e410c880d08ce12dc10083eb07da2b3ca10895110660764121957d1b0a0c8c0978adc839b01e410c83ed02ae4b645ae86d715ed055e33e950b0ce9037e03c80b5902e077440c407bab0a288a03cc15700f6037caca821900f2553432380b5039a5554400909b075655ca121d593131107360e8815780f601e405a83ef004a00bc1f6826f04f219d4410950b04860ef419681d90fc20c3c28081cf023d037e03d847100f202d4364821908ce099c25b81cd04ce02d403c83f107de09bc03d82790cea542c3ed87410e8620840ec821901be0b4c57d8aff131e2bacabc84a512a2243c0ab81d513890b4e06f807b00f202d413383f107de09bc13c86752a161f6c3a0876b10421754353862714fa0ddc0ea89ca81bf01ec03c80b504ce0fc41f7826f04f219d4a8587db0e821dac3a1882103b22c5458189951502175474980df03aa274a13cc07908ce12dc13c426f80f601e423384b704320fb433e8dbe84cf086403c807b07e20fb413383090fc6188c33a82d284cf08641f682670b5e4d42133c07b00f2086413383ed04de19f4169426f84320fb413782d38b5e36fa133c21900f201ec05a84cd08e21b241f88025005e0fb42d785d11b7e4d4463a867d0cea51f413682670102188c3f08a17023e06840e682d3085642e476e8d1685a70fb469c41cd87d60fb45c640b58fe602d403d807904320fc41f78467096e0734aa28f092a9a55242528d7706a63c9c16641cd8f16051c03d821914f20fd4aa28a72828f0fc41f79590816b01ec10c95450fea426a03dce9707e20fbc03d82d3028e200405a81cd05b22b543b38e6f09120e7a16cc1cd016a0d4403c821900f60fac1f7820116d20b6406b929d15ad08061f883ed0c4a193431a86470402289a16cc21900f201ec0a38801016a0d440e682d9062e42bc3188b691292254c0f8890712760beca7082f685f70d442e1847107d617f434f86cd05521eac78f8c2a85ef42bc4a9893b1292241c5b480d70c6207c41f883eb07da0bdc300876714be37b433d824103b626249d889ef014a3b0217bc3f107de1a7c2f29565041239bc3c28a8885b30fc41f58aaf15562a7c3238767215e18c45b4894903e2035c48386012aca17fa0e6c0b506a201e410c807b028e)) (q (ReplayFast.packedGroup 6 0xbb46bb8ebb0fba1f6c48884a911ca23141fe80470092325217bc0e30212517a176c109059e025c071866710420b6e0eb839e85af1d145508eb313090b3e00e802507da0b3c10c8079269e1d6c71d8e3d010d0b3e10e847108de0fac01581fd8172434a097c7451d65038e08481dd01c611bc1f5801d005e04bc0ea855f09da076407e414788ce12dc04b412f88de0e3c2af958681c7051c40082db03fa18940a3810903aa09c4071812f15ae2b544dd87450ede2524483947515120df4793412f828e07f416782db021211bc2ad81d9025e075413880e3197618941f883ef09b20bdc4e989cf139650844a482ed120e27143b48e6f1d320d4416b42f781c2264c4c89421132a2524483899307e20fbc3a782ed131e51d43b48e6f1305038e0ea814703b2042417f8351025e11bc2ad802f039e056c6f982f7197653644ba80e313550bfe0ea81d9025e0424237855b07960f7c65594d912c104be00e802f025d0bee4c886a7131d04b656b8b15140a26544e9810b02590bde56b89bb06ca2a22177c4b104f10b6e3fd8146859f1ffc0a3424184821bea138c27115ae274c2a08af284e32c84a8f89ba84cf376c6d886071bb909566af8d5d0e0635820fec3df03aa11bc01781cf02b600740ec80ff021207742ad8255028e0f2c3fd807904ce2d6c2ac95671e62274c4ba89cf16c614fc08586c50ffe07f44e582ed1f4a271212ac1470ff611c4084814708de09543ff86c903aa00bc0e7815b003a076407f81dd0ab60f2c03c83df07c242dc1338b5b1e6225d408581fc84cf0fac1f680b70166114212ac4710ffe1b320a3c1dd028d08c67bf8cc0839b12c4169414788ce051c03c8097102212da0a3c1cd04f20734084846f0ab60fac00e802f07da075407f8147089d07f64e789751376475c4d54147879611bc01780b307be07540e7815b16b61564ab381471e610736084846f0ab610a4237801d005e02dc0ec83df03aa073c07f815b16b615644cd89b7028f275c48589d2825f075407f412781c61d2a084c127025e01e425884b308520fc41f5801d07de00bc1f681cd0e861d8c3b087650f7a051cabe85050a0248043fa8109060e0c342b287e10206188ca2480b908a619dc13881f103fa4fd44c441fd894252dc0fe8a7505b6543a0fec599121a3a944308da502562b540718a7e828f049c05b802f039a1d943b1801d04aa040c097812700f21ef43df87610852461c1f5803107da02e40a384530c4a0ac411882f703fa52dc1338aff159e2b740878ea12a19099e1f58e9e83fb26044be81fd131d095609381cd230e02dc12a87bf056109560939187039a1d8c3b087650f7e02dc3de846f0062007401782310396074c0ad810504a90736093812f00f212c425981472a32207a0a3c127025e01e4258846f0fea119cabe8587039e051a097c807039a049c40288030fde0bec1338d2108de00bc097815f08ce12dcabe858708520b3c4eb89b71dde26f2167c2cf19ee05ac05b8c26859f05bc0bb80b717f1099e3ac8127100a119c40184b722ee461c177812f0062099c16788fa84cf461c018801d045e0bfc13342fb8f620bea100c219010e08020fbc031003a08bc15881f70636300217ec08504ed0bbe1f883eb0cce17e2097c79105f5049e09382ef08de119cabe8587028e0724097426783ee0c6c689414784ce354a097c09707d60fb4a18812f024e2fb43b187b1180904be04b8429003a00bc0a382612b164fbc041812f0ec21d943df950920c20ac40fb82f7992e34648128c02825f051c04b958b27de020c1f883ef1e12049c177846f005e025c0a3958b05fa057c13083eb003a0fb4aa180ff16b604bc2274147824e0bbc17b9187028d0bde237802f02be056c3c881cf05f6207a0a3c09705de049c9f7814703f749d45f7414781060214097c07712ea267c18f89c113ae550cabe89bb137a15b4087812f1d1e37e2093c09708de0fac00e802f07da09e409387650aa620140fd8397172220240eb80ff05ea07c4111814716ae1e443d8815f089e01dc059855916b6273c17b899e83f7025c177812703ae07ec0178279003a154c07f809b08de07340a387910f62057c2ac8b5b13ae268c4e789af06aa37c20fdc12703ae07ec04b42618ce254720fdc02f04f200742a980ff07221d941f883ef07da201455681fb15421414784830705e107ee4c2810f13662a7c096c0e1229d049e0eb809704f20fac00e802f07da20340fd80fd04c21e44a2b89bb135626cc4ba875706220c4c18a80e3113620cc1698077024e04b44cd8507137909860fd831707d6007401780fd28ae53643d987b1191634840b78c9e83f70bec40682ef012e11c41f883ef08ce0fb440481fb29aa16f437b8c051e12189432f91a70e861d8c169808304c107ee17d809707e20fac00e83ef005e0fb41918309180a461c78487630ec21ef4082844f10120c5c04b85d1010a02cc1908b5b250e07ea191c3f107da188c17d83230ec23012191c809012e0c861f583ed089a113c042867683f72d5c4d589cb139e267c0fd89a7215e3a6c761431788de00bc1f883ef1e1241f217dc75918090bbe3f98317003a0bbc3c581470062087404b82fb0cd608c404291871a424fbca21809b02f6549c1c5831baa022a14a258a6c862f025c17d808505de461c00e93ef0322026a17dc1cd05de) (q (ReplayFast.packedGroup 6 0x34e400e84290cb6368c57b8c0b047202b462c8e0d109e39dc46291bc803b007401283ed040104be07180b514464004553411f81be189401880b50212038c1f883ed103219dc6f6811f16062bfc5118a650e8a08dc0fb8eae823f0fb41f880310212038c40c80df016a19dc6f68625025e1d3408f95850baa1a9c53392111621047e01880df016a19dc30280790212038c4108593085207ec10e820900ca00c408f8471016a042436485d1190108760188109023e11c405a86c91b81082623d916103fb43ac20b41fb8062042423880b50d920fb46d641f787da00c403c811f07d654d2097c3ed07e200c408480e31032037c05a86771bda01e4410857b05de2abc5158b15162626545728a6b06324d8c08783a9046e4302096c031016a0424a3940df81be00ae10e802b08e211bc1f581fd0431037e01880b501c600741f7802507da10a403c8097028e12843fc85a3059a4b6428080871c764a2406f82092a9a426c12795590f06192ca4f4031806204bc084812d101e02d423783f107da19640fb855b03f60864aa4824f04be36ac0fb80b5021207ec10c955f025a203caa483ed025e11bc2ad83f10cb2093c6d3853f0fee1044abe8ac884bf02d408482192abe025c1f6843b085a548c29f80b917ad093e05a8ad107ea2bda0fdc4b304c107de0978e41025900c6018812f825a1c943368096806304b440787f7016a11bc1f88031003a009423383ed043a12cc391871d0432186cabe823b269e161c117808725125564aa4932f07da288c56e8af7082215b431c8db2825b0fac1f680790966113403c84b307de0fb409781f7049e1ff4280807905de042407181d70b5a0744096825f021204b40fd89bb137a04c44cd41fb87d601e41f6844f08de00bc0ad80b303f5097e5588b1715b2275c7658996849f1c6403c84b303ee04bc38f865704c21c040718109103640241f689110ba201e421483eb07de113c2808083049e355c12f84ab1a89097e084846f0ab601e421480b50062007447288c51c56097c63d8c4f04e21e8c9728c6684bf038c084881b20120fb469c88e3119e382403c808300ee10a407180651c1a42e420a8417056a0ecc088823d12fe52dc73e41f780f212cc38f85d108521c04237846707da07dc13c8c811b5a097c6e0427983ee01e4259871f0ba21c64214846f08ce0fb46ac8d391a8a31649408acc83ef075c09781f684bf462c118c8e3253d07de23781090ac2169c1388d50825f01e42598279099a1c7c130842907d600741f7802f07da113c09784eb2b0e13b4310906102c627fc05a80e302f202cc0c6834d03ed04be03c810901c604bc2d6881a825f0fac25984cd02121c7c130842908de0fbc3fe855f02c627fc0c784f10ed602d4071819502fe064c6f981f6816b0b3c05a86610cc601e205ac2cf07d60fbc23380b50ece0be4278812f0462035c12f86671c5a025a12fc1091626038c1f583ed00f2208408f8b1105de15ec227874513222b8403b8eb2825f02d4167846705f204bc08f86671c5904be1f880b50ece0fbc17c82311cde0fac27880d7059e189408480e307da025c13c844f0cd6199c3298077104215ec12f82d7152628a450f812f12f10b5e07182d71559097e0848a2b15ca2c344ca823929dd08c6167810901c6207440c85a90cce025a104c47108ce1bdc1f68a27145a287c51286d72ac502d616780b5023e199c2d78146823f042407180790962208205ac10901c60b3c1f883ef012e19ac333865310422064177857b016a1da49da8e6f0f02047c1278209155a28a44c98ae3152e2c2c18c810f2a9e0e9c11c8e46841354fc34f82cf012e19ac31280e30462286450a8359041108c63a2953f0d3e088c3b4809705de0b3c312801d005e22744a489070f4e0d4411882f4849f04240718aaf15ae26545158b1515ca2c3454d831d0e9255e4087823923f1047e08480e3059e025c3338819016a0fc41f787691cde208408f81d70741047e1f8810901c60b3c04b866710320fbc05a87691cde047c9da87dd07da1f6c488882105de164c21485c3003a00bc6bb84a911ca23141fe8047195208c60eb80fe823f038c0848363150a2a6c1b78a32816b042404b80e3059e199c41088190ca60b6c05a82d91e4d02d608480e3059e025c33586530cce208440c82ef0af60cdc16d824f07e20fbc73785e50e860f0c017801d020618941f5802507da167c2bf844f023e01dc1879515046a0bb405a82f704be08c456b8ad52ada287217bc09705fe35da176c79505da3c9a127c3c308e200c40128467005e1bec1278ead20110b661e1879508e2119c3f686fb03a2042407182ed03ae0e9212fc35107e2042407182cf012e199c40c83ef05b639bc3a183c30f2a2084177866b066e15ec329862507d600c4012802f07da15fc227811f00ee0c3cabd8235049e2c6c17682d90ee2253c4a988871276097c1e783ab13b50bb6a7a845a85b700bc084809701c60b3c333882105de007408182f705da0c4416d8d7686230bdc08480e3059e025c333882105b60bfe08480e3059e199c4108593103219ac21485c31afe0c4447288c507fa0bfc023926b051e17b49c28cae86230fb456684a922c211f4a548d7485ff0ff4715804719290bb617b802f0212025c07182cf0cce2084177801d0206164c40c866b0852170c1f783ed2a56) (ReplayFast.packedGroup 6 0x83600e820c87a700743c743cf803a45121e1c01d2125087e00e821e877b007423c420b803a082a019c01d00650ede340870500820a7c8a18ed11082210c29a930084330074367878f04310ed63e683af88f60ebc147941923723bec8c88701099a164c9cb43af8d72239494f91610e02164c28c43ad918a397a1d5c043085611ec86e8ef9074f1c041d343a985561b2a1d3c59303f90bee00e87131c4e50fc17d439b853a41721ccd2d5147e230c31993d8872b1c246fe439390fe4e2c9c34391a30a0fe21c7c50d094d0e36771902087171c242188374870f4b8c56642b7856e45f21c2c18701a641fa1c0c4e30bd6486a103c2d5008a078c14c83e511ca238c43d90b5040e233c0ff85110a1e174c09ec13d231d0dfe85688ed15990cfe343847b07ca12a447288e3111a42d48c98e09119e0a2c28890b923ea044419f437d885611ec72485d5009231dc380911286f3501c2064377885615221bac4ab11ca3bcc7b443718e32041a1b7cf2311c50db63498715020d00960d3802486d71e641a643698a1a16542a5436788be228a1b2c71f20350d8e264925c86c300747cf849f0116102420385e30aa2153c95e435f8d1a144c19e887321790d5e030851d1166167c7f481a109ee027c766868486ab0a4c82d434b8076239447188e7118a20f41fe83fb00fe07d46e3415182ce0542190c291048d0af601d847b08660f9447288e31c12233c9ad8e0d21723a54342926d057a1b7415f811104ae22945078320864700ec030847b08660f9447288e311ce3824467883d1c1a42e474a868500fe08f41d9811104ae215c4538877124618242d988a52326144c0d6432190ae144ca07431d91c6239c467883d1c2e3a5218dc595285d0c6601c821c862f018470488cf23c64bcc74a4315829608f4219926d16660c7ca42431390ee23dc27c431188f610cc889917d253e4a840a5926d0b621d4c4738239107a220c18f921684e300f413843018a3a447a17fd11d09ca06648688faa85f70aac89442f98a2a12e217bc1711f590bbe030847b08660f944ad926d2226239412885c322210bb64f484e503323eaca1993f085b7444c8be875320590b060f182950d0e0b0496442d98e0231da16bc47b08660f9447a42d390d6482a167d01f1f4241e2166c3fd056f4d6c4614279918a44ac824427188f64a7c86b847b08664a7c936911322fa052c47188e70ea613542d888cf107a175c34292171232043c18f937284df11ec219929f222645f40a588e311ce1d4c2d88239119e20f42eb902d2552485c489810f2b19098687b8e1e84bf05dc7bd424f803a1a4c24f808b24c640aa103c68703c63bcc43d888d0d6a4f24103424d80ba120401d926f166612ac8a4825304ae23944718ef3111a382404f810b076620940f182950d0e460435986b10f0a1d342e3891507ce004c25e90b4848f0aeca458fc8846b1ebc80e421d80ba120447188e71c1220f4050809f236a41d415c82b702163aaa10cc22d045607ac3b58740841300740668059006508060bc89dc83fb1f0428c828f1d9e464423992e883f73f6472c41f7834e122c0b69080839b1a54822944c82af023429690b0828f1314263906b17d104c63b38f5e825f1104096d3db0c22422a08fc03d07fd044e69781098ba23172071d115070a062206fc01d048e093401940b5803a0f1c8b640ad88f607f44ae4097a992208203dc48f087e10849f3841e80f3358c018c2591a1900be74a93571e2d00ae01b8ae8803b54b4018801d005602140a385af012d00ae00e8471016a042401886c907d60fbc23383ed0056086403c8097028e0b3432e87f90b4616a43bc86f723d61404275824f2a9a557caac86d70d4e55846d7402b839a0074018810901c6051c41084290ce600aa00ec0310212007423880b50d92355a012c59528890076084803107de0fb400e920100f6044c56983f504320bbc0e981cb04e200943538ae113fa270c57740258212038c06f811f0efa00c400e807b02262b4c1fa821905de00bc40e8779180a1f7c18782350baa00943128aaf015a3a02089c01d00f60fb406f811f07de48043bc80b5180a044c09681cb13f1044e0ed801c805f007403d83ed01be042408f83ef24021de405a8113180a00bc5818add13f22b3c09682ef0ff204c4aac412d816a2b3c56e8109160611bc57581570ab615bca92407b81be042408f877908de0fac1f784eb09e203dc2af82ef0b52025a017c07b0212038c06f811f0ef200c400e8113061a0c2c1f7846f07e200bc56983f504320bbc169881d1cde05847c8810908de0864177855b03a602dc5f7812c80f7042406f811f0ef200c4602801d02260fb41f7920108ce020c0338219012e38b430183f515a50076018810907de0fb406f80e3023e00743bc8c050a021f742d3881c804b00c405a810900f5007605a810901be038c08f87790c4a00945578a2b132a2c0c57283190baa043c00e825d110e0c04056c3f107de0eb41d3955d163100760848a2b023e037c11c8b0d0cb60072012c0b50062042417d80252b0a17142ea86a715c2043c01880e315560c7c06f8625015a299c11b83a91c2225c2056c03101c62aac18f80df023e189400e865b161208e412e8881123653b430489fd0da609ba012c0b50062042435680df023e189423886c907da288c56e810f025e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40546888c771a1902f634f81e30e1a24cc47b8c9d202a13544618999119e02fc06184f923e902a65d580a92a0e4052054cbab179640543898c7728b62f12018c0bd006202cc8d54031806202a4083838b081e128405e82d9091614cc2a8819714ee170c6af8bc31a420a6457c44d380c2134c9e84031820e00c463d44d3907621ec86f42d9820e0b621c5c031017a02ac64141078062041c05e84a1081e134c24585570a6602ac0cb8d2108f60e2c630448b89a600c4245805108f6062c055809b051e31345d3806100764f4412c853983c643e2269c031017a134a299d06d054e17d481d900f14ee021453140318062354216cc1071a5900c605985330062041c05e84a1081e062c16c8a771dce170c14785390e121bfc87288e48a7300c46ab42d988f60f9469986ff1dd623940d08687216a436c285911919a500c608380bd05b202cc018818b20d900c668484a1146234840328fb100a2022423d840f03c60a4401884ab14862eec5e58a770d26508c29c86c30afb062c04d403180ca3ec423d8031179600ec9e88259040500c6380806508f61a4c1b685391c3e2f14018803b04064f4229cc8e311ce3824063883d217211a483c81a122322f140d38bae85b3019408380bd00a20224250840f031602cc836809b1a3a0a3c6988bc714ee091c0f185c31ad60c8c70994231c3e01e211fd01f28b601947d8901f0b9e129c6ad82d91ac1041e059823f020e14e45e192a10aa31c246af4539817a3574083c533047e12842e881070a724a843848c608a7312841f9856c87f34c5c86641078a6608fc23d80651f620fe495090d7007a1c0438491611c3e08846b68d0f1aca164c08343f988f60f945e487090dfe17244728ef3118a0fe43438539216914ce05e8d54847f08fc05e8051031602ac836809b051e134c28ccba7255e3132269c0ab18fd08fe05e8051031641b404d828f09a608fc6ae8bc3007a088468544d380ca134c7d88be30a2f00f41108d1089a7347428c8d6a847f062c836869f0da608fc380929f11ca2314269901f25422eda269c477178d08fe1b6869300a2062c04d828f20da08fc269929f1c3e34340f1839889a711ec47190d709a508fe349818b20da347411f83179c3e358a11fc6d311c60c8c26940bd816602f42a8843317c210cc214906f274902f62a78517031608fc05e86930e26354418b84d311c6387c1b68bdc89a7382406390b908d2126c0d08faf178a00945d743178c4a145c2a886d308ee0c5c1b68516817b08fc2a785510a2e15fc5f086d30c4a11dc70f8dd10c4a1b4c23b9161253e1c0423d803d00ca062c02883e518ee48e41fe84cd0a6623e441c91e71e6e46d409080bd019e134c68f81f506e220bc33f88e089a704040448f8105d6136c3a04477807a23944718323118a3824467827124720ff4706918f09a6519a11fc54f0a2e18946a88477247e08fc5dd85738da615cc70f836d1a5d15ce1918d02847f11dc28b87130d2635442a7818b0112179c9e6857d0ae608fc2c68e1f17b9163634988e511c6240470488cf018e42e48fa846903423ebc5da904f0ade2f7211fc0890a2e1a4c38993cd0bce15f42b9823f11c60c5e70f8d52847f145c3498713279a179c0c58e09062e031c85c878b0fde1bc40d0823e88ef15446ab423f88ee19dc9f087e30fea1fcc11f93648aff15446e6457b8b2a31f22b9c49b08de183c8594551816615422b8c69f0ab312842ac456d974e17445dd45598ba231622abc0ab18a51556068933c820f062c08387e108e61a6c93d8941039e3cba2a8c4b90a2e153c6a88bc10aa2354c3438553a4a2387a2a8c47b07ca29542a8895b0e023364343810721b611cc427935d128115464718e09119e42e48c781a10c0a3f3a26dc49b09b5153e0558c588a93149c1de454381662eea28bc5170a7f02cc5e04315807a0184219847b09564524889917d062a238c47c94448a2f145c0558d5908660dfc62c435f82de0d7a28bc5171aad14d65db8ba70a330194123451780a2062c04d828f20da02ac6ac8c590a2b342403082468a2310ac2198ba88a1317446954507854a4912280c42b1a5513ce38a94d289b7149c34d83bc87ff0ffc5fd44c78ba2365225ec03d086611ec936823905b510b68768d6885f71a4c38983f105f6475421644b988662f02176c08905d912de24d851d01120f3c34d81991ec6449225ac693203509be01e826f24d912ce2158e91007a11c2258c42b08f6535c94f84a711f2238a166c04908560b34253c47b0856012488944a58f9a0aa45c2819d006a4dda245c0a918b1081e23d820723e5122628590b4878703341e083c288f31f8408384731fd2163427b81a10d0a3b3485c4477a43615f47e1447180ca2b3438288e32292382418a90b888df126c1e9845088cf34ac22fd0651aa9114e063849b1aa5114624d8e1d07790ca69618f5d06522682226c437202d10b63e686c8882b0a7c1ca4411808210c423d81e30526439c0494313911e120c3519256857f1a04382806508f60f94566838722924bec47288e3057e471c70488cf0a1e42e420a8111062606b2108c2a525461b3a00ec01d04210ffe00e8e6487f7007435e43f7803a3b1a1fac01d22d9047600e811c87e3007471343ef803a38621f6c01d27ad0fae00e93b8844f007411343d7803a412a1eac01d0ddd) (ReplayFast.packedGroup 6 0x31619e8167018208c4032809d06a203140cc8d0d1e020fb472a82cb167e3442062cbb7178a0a4412383ed1795003601880fd00620b4c0b48c99007a11ec0068ca128261474266923922fa230ca51935b0936329a006c065007a0f940d3800d125a43f4188868d0961003619e8065204205544278851001a223446980c5231e1b6436a828c818b0cf4032902102aa214400180c5107a234c03f9075231e08e418f812b10ba218c48d8e83110e182415c825d0d1e3de21c3d13b08e10b4e0128d50833300e403080c107ca078c4158d21105a0cf4245829126f10096169802508f60f940cc8cd908f60f94695837d1a42228c6ab419999b241b40b182a70a2634ac80785f50332133447284ab0e02534c368867f0f3a11921bec1911d390666289890121b619fc0cc42d385a63362177c1e3008a11ec030825920f249b4101829106e23482169c37d071a11ec1f2851305a60e1c1778d0e870f02cc02280c10a260e1a1c9c7090e0e35b21c3c47b07ca0e041778bc885a70e341be83870166015406082d3176e00e41c98371241634821c9c06108f621b4437883d11a623a403f8e950c6612aa169c055018211ec1b88d21072612ac16988e4872701541b88d2105aa011406081e324160a441c98870870f0e34060837d004a340c02280b31a062eec1c0c25922110df61c6837d016633641c08387071702ac626438781820114289847b07ca2f046ab80611fa90e06684806508f60f94a128d5686fb0094233838d004a0dbc66c80550a26342402283711a420f945e0806109150dc60c8927886df02fc6984315808a43fa177d2f50dfd0666836900f0bea058c266900315f903f60558c3681d30dbc70f40bd993241946514025804a02f466d869f0942174463d837f08f603f402383f3006203a40a6d3f522f903a607e8d6100621c041f9819927ea31dc8e040e380ca11ec1f2814c804b02f434f847b07ca03a41c080bd01c607c401882ef08f600f478383e5070e1a7c25085d1194e328c61b8315004a1c0447e8ca106e231dc33f923907fa436c1cc42ef806205a60598baa81c71a7c23d83e501c603a6023901509aa22548be88e70e021c1470f80e902d1044685c8e0d231e47d41d9823d022206b4898887682d312842e88c4119c631dc66e40e989aa144c7ed81690d461a846c340e3806203a40718c8a81d31a7c25085d1186d038e1f28387006200946498ca706fa328205ec0bd1abe038c05e80e901fa02ac66d8c5b054e014c01e80c105de1c0403083e501c2356c1c58d6122764d6c8568f0b1072230c427812500fe48e41fe801309b244ba1c5c69318ee2882074d4df017b038c0f8803108f612841f280bd00c200f4138838b0ba2329480a88c3119a2254467883f11ce1a1474a91e700fe387c087812504720a8c625816901d10e2e23d803d03e209c403083e520da058c055838d202a135446188cd149a233c41f86851d2a479c03f810f024a08e40748c410547230c4678e95007a0184466883f00fe08e48f3847b0d0a043c44a88e71ece4d6c89940e9a02a2324717885b1186381426a8513018221a44568fdb1f661534074924f0f121d445a4423f806230da05ec0e3017a3384289823f008e405426a80c102d222b446188c91afe381442d8e2f03220a8c7d980e9247a153211fc03101662eb205ec03120da064405980bc81c70e2c67b80e3071608fc0558c5a8917059c06081e3067a209c4368f46847f122c11f8d0a891703f468580e1018201841f2834b253e4584380844f11864d6c6ad8c771ac1113e01e806107ca48e41fe90ff07310386060803d0462516c0d3923901c22df21ccc84f11a223949b5929e8717038c03b83f300621284207838b09da113c1c684d502d222b45a781911a410e360188c9c871700f403b83f308f60e0480a84d5118623348be88cf107e523466f80bf19c10e060188c8a86ef00c405f8ca2846301941c640e38166038a0cccd51193a0ddc2ca8d5281fb00c465d40e3806211ec5e48bb717862eac02480bd202a135405588c322fa2e9c9ad93e51795030e8ca8e1e806300c40618429085627a469540c38062030c76f80cd0a46066402881cb03a203f42af80e320f9030e0558c5919b214fc0618231073200c41c0838b032e34ba1c0c53f018608c41cc838b1a1a43ec1c04399806244741478199094216847808f3d096e1e74a3493ab1a690e0611880311a5e358c7d583810bb637142d692ee8717030c29f806105ff0f9416cc687125908c60558c59018614fc16c823119b10b66061853f0062447414788c709660b646a94231807a01841f2945b23e224b41fe8e090d4208c216cc5a1096e3562061c0c31aad09e67488e491796516c1be8bc4832f0bfc0ed8e3e818700c40cc906d032e030c1768d02818700c4061819705b202cc13c911d051e01844488259007611ec29c42d985da34c213cc2ed1775065e0618031033241b488e828f016602ac0cb803d1aaa14641108d08832f2f1c5db8ba70b9e078c1cc84a6820f0fb46a940c38062066488640bf806202ac05440bd975634844568bae8153316423d83e501522eec05e90ad05761a34427919321b622346818d2f19a63f7c0bd81b7051e27eca5840bd8ae634d2054c3e5015200f405e90ad0d1a213c8c9827911f902f634f8477253e387c38080bd192e)) (q (ReplayFast.packedGroup 6 0x405426a8047118645f438280a88223050c36981111c3e02a47dd88c3202a34ba088c8e5118a405418c8bba817f12840509149109e382446288e3202a387c05f9468806b02cc01a40ad81a6058201ac111008a00d42188025028610c4018837d015605ec8368d7f18c201947d88ca502ea2f246b680390332027e01c8065086211ec1f284ab227e02b49368b3311c6239c15c823d04b6048c704883d10ae027c43b81ad149a4bec1418dc6822302cc022837d022200d209ec03921e10446384843108f60dd46904035822246ac01a4111808a18947908429006903f60578c6a81c702ac28840c58a1a16547aa9256808b02cc25c8044806b02ac62c80c5008a00340bd8034818b003402280c501c60dfc3438be30aa603f2071c37d1a421e8c0ba800d02f63b9c1478053028611ec20781f30d0e154c054892511c623fc35a84a90b86164c20684cd0a9a142c0688ed31aa606dc2c58f2702b90316006807f8062031434385531f763282022c54f008a01fc37f88e51de6036c05980e281b71bfc006817b006211ec87d90d71926340c01c8ee7051e43c203fc07f008a036c6a881111ab20af45664111857e344206dc07f1aa21b4c0068d090646387c7dd8d5280ff0114006817b013a01fc0598ee7176e2f0c14780db00622eac00681430da604440f18207067d04462ca80fd9f762f12062c37f194d01fe022807f01662eda03fc07f0a8502fe7dd8d2e80ff02cc13c4045808a01fc05f913b1ada031402a8031194e0bbc68840c5801a05ec022807f017e01dc01880c5007204f40db94b1003227ec1b8828f1a4203f4383938f2542340a07ecd111c4234d205fc07f008a01940598fb1179501fe022800d02f602fc03f8ee7051e14546ac40a99c12233c088407f817e0114018847b00fe34cc6528d5f007a135480a917d28b60a8a03fc0a91ac234b468582cd007a00c464f806508f60f941a584ab26b620e403f81f9048d02a603b809d006211ec1b78377015200f426a9015056e35aa05fc045001a05ec04e80bf01663b9c14780db8a6a2f2a022c00d02f600c40b3804501fa0154773828f01b632946af8d0f0072290c0ccc31d1c3e3eec6b240db801a00c41f783711a42019423d83e50332342c6498d0d02ea00e42ca8e1f0a1a293490c88e5063a229406d913f0506004a0ccc06508f600ec9e882591486078c10140fd833234cc07e8d0e833301dc006803107de031401c813d88f604f46858d031a1a435c70f413d8442290c6968d2f063a387a022c19901662f24006817b1dce0a3c05980550da600c423d83e507de0dc45d58bb7178634845e2804503c60b540ba8e1f0a1a293447288e3114a135c268887b119e1a4409e93868333059c0cc80b31791066600683ef01662eec5db94c31789059e0b381991aae0154369800d02f600c41f78371051a357468e8d630646387a0b3c1990da600c423d81671a6632946af8477202a12ac70f82a282cf06643698065001a00c423d83e507de0b3c6ad8d2d1a16327c01e834b28b612a491c83fd02ce113a167c077013a00c41b780a908ee0c5a0ccc00d02f600c405f805501662f245e3869306e20662146c69303331c4c02a85e7279a10343b194e509dd02fe0598bc7178602fc5e4413d827a07fa0b4cf9f1f0217bca5e840c82cf23e406d8839242d00360068cd881c72edc3438295072900362a782d3001a038c0b381690332064c773828f1aa63c04118c79d1ab207ce38293aa833300340b3816905a611ec1ab8d5282d3019417f416785a6064c0718ee7051e0194059800d07ca059c5e58681159a24b44728bc51de605a20b3c0b300ca02241f28687125a04ac5e240e380ca0e34060800d08f612841f281990072038c0b394691a6a12ac936838711ca004c0f981f52741059e071838d0332003423d92d709663562071c199071a0304169847b01c649fc690835702ce08c46a940e383320e3400680390182038c6844199871a0304169840f016600345dd8279176e49fc690816706fe08c45e58bc51daa504a0b4d19d1e0104ae7a8941281c3313492f8c62818b32645d582cf192500361698193001a00d68368d56801b0b4c0068055006a34845c28d56806b02ac059803106a200d40b48c36806b0b4c062838c801b00d4006803505a602cc0958d2101c211942ab8193006211ec95090d70e0245842c987c507be207441090c72a5d03860958d21006a0384060806501c202cc1f281991776340c83c831510750666059804703322f241c08d0e83330b4c0599255094a230c466889528b6233c41f88e71ece2f12095c03501c202cc1a880ab025605a65d38199189904ae01a812b01c103f601e822081c300c40b48c9901fa324c14885cf09a500d61698193016600c40f8906d01562f246528d3318c200e407083111aca504c26682a323810036250800d1a4203f401a846705a6064c055910d18bd00d606082d3016600d45e48d0f1a66078c07089992966359201ac06501820b4c0c980b307ca1f345c29255055200d41468d2f1a1a078c7f59376851b019406083e52042213c14680e1062a340a07ec031193203f41698031194a348492a84a528b63282006c38b0019119e5958c60871704ac1a8846703320e2a233c0b308cb02ac5d3428da21a2f1a095c2d3018b064c059808906a203145e481991a1d) (ReplayFast.packedGroup 6 0x208c70690b9231e0ad411e81a1028a181416d8701225240140ad8e6d19c5004e02293711cd60194021842b00620f9446188e3246e397c8b085410732004c14b80dd1a42141c64f425b98b6409461b4203840634aa11fc04508f646dc39588e302d638249af8cd28407080c6ab819988560664022420384b634cc12d81871a62011401884311a6a34b41018c9906da3cd46978d21047e05dc14b901286730a5c3954203808a11ec0b9917f1a4a488c42085930b2a1c041018d2e84b7061c12d828d808a39ac21580311abe3e24812817719c20a0c652425b808a39ac2158031051a096c6b08f89204a05dc6718283194d0a360228e6b085600c46ae8f89204a05dc66f8ca30507348409c8f4084b7096c022804308560a0c9d191e506da0a3c14b8d5b051a3482141c0451cd6058c021842b00ca00c423d83e5236e44fca0c909122fa239413d82970b8613340098d2117ea037464f425b8062011473581771a420a94215902506da3cd412d828319410c8e2739096804b022c02d8024863b490c18a4319854a4d9a18bc49b08f10c5638a84b486233e7c02d840d2412440a17fc08b00490bbe2ca934685af14b481442d38a264c4a167c4dd201d0b3600c91fa85831a5c2a442bf8d2a4822018c031008908fe23d884f11a22394a2c40319a1200c41aa823e857b35ec61c8a55188508fe018823f030e2f0215cc7c10b5a4adc88386cc856f0a3c89c42a38e0e356214ec5ad26fd0a3612d8283a8b609e62e18e5e84b71c54914423f80ca1042118c5951df103f607e8bba840f49f451d4203893650aa0fcce071ce106b6215847b10822114467883d112a48cc9668ebf246e397c11c831f0b621d4c441403180620112088c3e5022100c60188d0882d33e6c6664031806205a40fc81ad052610ac8dc91e510822114421883d112a239472f8d5125da2f020fcc031030e0a4c9b841f388560ed20d6c42b03331f041d74187815e31620b4c031085625541f9800d0942119c5b3937082cf0c04459818f26fa06ec28241618b2611ec63d857b09361f847dd94d1188e181420b8413001213dc8cd81a10b15024e34983a88063003460580311ab234240b080931a5635540b38d570bce35440b480d703322f020b4c5e7097211ec0c39395178205a40cccef7051e0a74a3c8d2082d311ec1f2917f285e21046a98593119e4d6c91992a902d231620c3c4b908f61654a178c9c82d31b5427b808b093a06fc45089e32751059e95d83b708662f0a0b0cd0901260584695845f1aad05861db8d508127024c684415da6fe3482049c09309724aec695847b1aae355402093930bce1c04811813da20a0d92091c5671141024e6958d0900820a4c04988491aaa163c8329235209a355a088c8a1119e445a071c7af1031036e3b584ee806300c402280e31a5634240068d5502220bec6ab812301b62f02091d143108a20f442088cf109220b414f80410da611ec219806120721a1403e825704a6043c16041119aa24594020847b0866048c6ab910f051e0442091c47b0866010414f81119df200bc2ca86052666354a06dc04f0896036a071c03118b1036e24f808b080e102427185db297902fe3dd86c88153348c70f4039837e43ca018cd55007200c40228d2b20ca355c225804f080e48d47ad80a909ba103c6a9851d093616847ce87e71db253dc2c340a99a1232748a1829f150621244208cd9105a382485c81a106724afa01ccd511aaa011401880a91a5641946ab806508f634248a188411c12233c05090b9056a06846a9849b0e321f844a2846b0072181420c8590815301140188d2b0b2a143403290651a12355c0209143053e02a40fb8841108e460c64e8cd9090638bc35190270a8d02a62ca850d08f600fc0b9917f24b63fdca888840813f1a4c7994045801a302a01cc5251f3a48d2018c4a1001a027405d400d801a10cc29f400d801a153a012c49f06c205a422a400d804a00340c380310a464fca018c0b31aae00940068187013e014c04d828f094200e4018847b081e1bfc38488e51de6011405f92d7027a2eea022c18700a6026c1478044813f355c01c8025001a061c29184a1081e3bac37f8709034223940ad8ef30032026c14780db013e011631281870a4643242e186b70f3a227a01cc0450072009493f800d030e148c01885ad0aba157c3b1930520f901166ab8039013e01146ac84b31a55027e5db827917750116207800d004a02240228d5328b64b7c6954039813e355c012800d030e3b9c1478039178200940c385230b5a08c42af4039806232745e08039004a3e7c006818703e20154291847b1aaa17bc7c0821d081a12a426e85930e821ec42af409f804a00340c3852300ff3b9c83382ac808b47641e785a1036e04644f14035898e3212012cd51016600d404f80e3013e01fc01a8045094200940bd906d08cd027e01a90d900fe00d4022803108f600940bd906d1a66329480a84d5008e516c8be82a3179101fe01a847b0152009403f81430156027c11f92d718a5027e37f88e7107a2394384803108f60f940329149017e4b5c5dd8039027a01f404f827b0213036400940bf8e122eac9508c98815300d486c407f806a011401280ab00fe08fc0548c5318c60b5c5d340a98d3e128462994611f76042203fc0ab028607c423d806500fe02fc088952928c2))) (q (q (ReplayFast.packedGroup 6 0x8e418f810f04ba220448d88f309f21cc428781110c11004e01a8d8b006a01140098351006a011423d84a101ba10cc01b90e91f5a27cc4208843119e2394919860500721a7ca348d2d06260d54089933318a500e601a8d8b008a0374219847b1f5a210c47284a90b260184422883d1e26094442088cf2466181434284f713e61c0487480351c3e061c01c8d9b18e636649998d9e830f10cc23d88cf0d0a13dc0888c531a5e142c5014039801600c4250840f18d63dbc6cb80391b39037601a800b17a500d6009804501ba00d48208d2102ee316a01ac18701ba004c02284a1046200d40bb8d7e8463011401881f1046209bc38082f91a42316c0b8816b193e336c8149129051e0a7478b4231847a01120c3c0dd00260114005823d17b503762b8804522f2002c01881f101ba08fc5ed40dd8016061c5e040139a56004c34f800b008a128421585d10ada316c8128187054230da009c01304e20c64696800b008a00c4006847b02da0d5c219803706be03746cc8c1d04610d7e79a803086af015c5d48bb1011606cc81480cd1e8211a4746813302760fd403643199a5a01140b98c9884e3004c0b1800b008a00c4250842b008609c41508035054a4b9c466883f1e222f0a150c045008610ac0b1800b006211ec0b682a1051e4b9c4668895107e239c7888e1f176629545ee4271802600c42508271006a0a9418c826f0e0248a417cc42b008a00c42e185e91cbe230c46688cf107e52346ae426f80c20114021842b006207c423d83e5095645f4848814b2542238c9ce8753097a16c4467826f05f2485218cc00b001a2e8a138c42b008a128481282710ba230fa138c03103e20114005842b204a11ec1508bab04e20a3c1af8541246e0c641ab435f808a11ec8b090d71fe50d5e21588c3119a233c41f948d19450a868dc85411df5004e695800b21b212840228031001a27fc83884cd0b86004c0c68bf527dd0a7682d81ac8027002c0098bc3008a45e401881f1047f43a40d64187885601148bc8841108623944228895107a41c497689fe80270114215902522f2210442188e5108a225441e907113fe002c9768baa8017004c00591d3006103f614782a12606348205ec28f1961002e6aa80bd01fa061c005804508f610c4384902f053a3484150817702d608fc1af8d50847f08fc696429d81fa002c384804528c613dc37f88e514163bac23d902f017a058c04e8187027200c41f282e51e82040414e84e506c10a760d08cd327ee34d40b68f8b1a5903f60c380bd08f6011403b800b053a34840bb816b01fa0d5c1afcf3919b103f634f80fc853b061c09c800b0062011423d83e505ca06347a08101017a0d7c272829d0e121bfc47283619de6398485a80070a7a336a1afc69f00ee03f62508355205e03f21aacd310ba2317a1a8c1771add0b6e172818d2361061e018801323a6061c0058045193a00fc0b994bf02e2348416d833f8a46419a16dc04508f63574218870905070a6c95841998e6622620c3c0130062474c05ec00b017a011496888e4817b1bfc6aa40139a56004c005804508f640bc14d9370802734ac2b8800b9aae00c4009826d017a17a42838d21001641ec0cc8d2a802700c405e800b20f61284207801308623af2009c1871a4200c405e800b20f6004c022847b033234c43838fb100020a5c9584199808a0a5c1d54187806202f4005907b008a07cc695400b817a004c022803108f6002c81d90650852061c14e87071f62000495885f520760a5c69080850a0d061e1a8800b817a004c0058501006217a41368507008a061c0cc8d2d047b05dc6904199806217a413685070c4a01146908177052e02bc9b88c5a830f00c42f4826d0a0e01140c38d2d1a421a3414b855306be34bc52a8cd2830f011473581868017002c215823c801702f402280310332002c696816d02ee0a0c669400b817a00c4022800b053b35740b681770506337a005c0450086058c05e8013006211ec3838fb1208e45f400585c3099a0d545fa8f9b1a423f9c66d419980260cfc698833f008a39ac0578c5e817b0b6c0228199017a0d840b894bf053a34821b0c031207610a480785f5008a488c3809105203502f60188199207610a480785f507e60b6c009804508f602f43838fb1220a0004948904283330b6c0cc8d2a86af02bc62d42db85b6011464e81731aa10d5623d8431228223943838fb1000245f429d904885b70b6c1a8d0650026355419fc04508623ec48a080011f090b6e16d8d2a863317a4a3c42db808a10ac9fa89fe847b10c46c64013802608f46ab42bd8686446c94d423d830e356401885f5062a08f40228d21057a05dc6a842bd9aa21a4c018900f099a40ec2148045149a0af438094d3051e02542298840857b1a4c018903b0852011423d872b051e13ca146ccad02e6331211ec693006240ec214900f0bea0134152831929a63fbc38091b711c6382485c81a10422011400684ef0982130c11e816302b64a34647423d808a488c64e4211a01e13a427090590bea0842101c17718d205b415e41678d921b3c380828f0e55004e69580131aad051609c81668027066400940dd82e605b465a8a5519dd004e69584a1002617441468c6080270114021842b0062080c1368625009a07c423d83e50bd2061c0328e6b26e2058c147903d045a07840098e09119e) (ReplayFast.packedGroup 6 0x86621b8219204a4dd210cce69186a086461c427382ee4a3a138cfbb1aa212048b1806b04e234746e782930b2a143477d9453085232fca0e820c84e310dc8128c9d1f3613348dc82931a1109be11f8d2a84cf0a4c682425d85561b4211fd065047e08e4221806b092e291c78194cb1f0e5074a7c84dd20d6095492a93df0f6a1a4c15591470dce1e6c45f83471db24a0a11fc23f04710956729941f04e60c1c281424f8b2a14347ab9256847f3b6c523844300d63e1c2ef8497026212fca0e804f20ca180c09c941f04e60c1c1938503122e430c3f38d8129b508f60878da08473043c69c423791ca2404177421982ee0862118c17702da310a116c2f50ed617c48fb42198b9e4172108c7150f86531a034c04d02723e6c0bc8e35036a01a20b7c16f17ed08063ed881683e700fc99c41ad8b860c520c4c2ab2271061e0a48fbe82c306cc100414b838224f20a4c3d32235049626d845082473c9c86741118d261c54365410f80163512084d2670211042e29785bf099200ca084c73b0a5e1ce42ff40dd819e033429740c98e760ef203ec08d019a00ca030d40b0df5011604690a5077900e690d949b0d9100d65978b2d0c762cc2017c02f177d00c626480d4805f352c12c8d06804b0ffc1f84013a80e486a006c5f51c35002e0068013001600c4250840f273e0422006c0450222003401b8039004a00340188013005e17bc64e92f700f9009601880130212002c250840f004a3162017c00d019200bc96380dc805f0444030800d008a10cc01a8037006207c423d83e50da60374384829b1e2e40e40178ef91eda210411c8125119e097434288811112246c48786090b2e1a0c09140dd822200340228433006e11ec14140c9808a0444006829b20b632fa01cc0c92635003601a840f094200c4005801308f60444219804501ba032401c800d273e3c5c255828f0e0237342fa9057201d003623d81110866011406e80c91f5a00e425485931e2e0a3c0b180130062003408581490bde043c0b894bf1afe0d04291818901a208cc9a141498026042c0068045022210cc23d80dd019200e425485931f5a00c402d800b0942103c22a8409080e178c26e810f02e252fc6bf87b90311043e0068cc08217042c006c47b022210cc02280dd019200e478b84ab0e020a3c0098031201e534c88280310026403c088804501ba032478b828f0bea11ec219803909561c0436887631f5a003408784ef098651e47c140dd8026002c01884a1081e03749cf810b01ba00d4009803120f6354206ec0dd1aad042e01a8dcc81bb00c400980dd0bde403c09e8109806a354206ec0dd008a043c084814b02c2042c0b88149297d059e1c98d688217043c0854161806a09520a5c40f0222011401a89f3029605c4a5f826702930cfc6bf410f8026002c0a4803081bb043c0b080dc80fb0114088803700c210cc018801300b611ec1f28fed13e612ac958825111ca239c147822d107a078403e416180623e0401a87131aa2093c62c414989424e6a087c0310026002c250939b1aad03760188013006a016c00584a1081e354417f8c8081b31a4c15294d2806b0444219847b008a00dc1f280d901ba00d206cc01301b200c4022810f02ee34841088d5682130444665913b19910366022810f02ee05cc06c8111002600c46538ca51a4244ec2fa82a528f2328a06cc0d90222011401a83e508f610cc01b80dd85361a1c98d8ef90a6e210206cc111008a00c401a817701b2348479a8d5681b30114088843301b2032401c8e1f22fe0444219847b019200e4254859309561c0418b8ca081b303640228013006203747c0810f02da05dc0848d7f057a3382084c031002617bc0848d2081bb036420780450026002c01884a11e5605240b68c811e560374670414981b2103c25080310016004c795810b822201148748dd481b30444219847b008a042c0a4817322fe0c6ca178841108e38144678e2f2466181406c8c812666374206cc111008a00c400985ef086611ec298900f099a03640b041498216043c01880130bde01140bb8ca5021232a2087c0350221042e08787010215043e2078111008a004c00580310942043ca32842c821f00c402280130222043c298843308f632948078693099a534c14782a51e2e416c423828d187a38bc06c410f881e10cc23d85f5194a0c6ca328ddf191212740df89410fc211cc744410b808a044401b84330062004c02d847b1fda27cc958825102e605b41478c8b194a30dc04685f5201e1a4c1f8849f0a560862084c2a51ffd037681482d7211a13047de8a7681b31a4c1f8905502cd01f6084807c819301140308433006207c423d8841108a210c467883d11ca48cc78984ab0c663e5201cc0451e2e3eb401b8061086611ec1f288e511c6239c70488cf107a383485c86851e2601f411b810b07660c7c13f827b114a208c25d814901b20322009cd2b008a0444219803103e211ec009902f01ba15c4009c03900260444022810f10860b9c8f2410f8866011401881f108f620ec46888e5259a3afc7b386852466043c18f82391a4206b412e91ef2aa22222009c045002607cc25084668223002c5e040dda6e23e545c983ac8027004c01cc09d001600349e94035808a00dc0308433006207c423d90e91f5a27cc42088451086233c41e88e50d0a48cc789807d1c3e)) (q (ReplayFast.packedGroup 6 0x14ac296818b00a2125c0d492b903963f04961403981264f9401c42a18852245a11bc2371c3d00e608780391a7101ce38a80728073062401c8bc08493022483584970d263e9c3898248853b0224835852b0a5a1a4c3898ebb05fd06a679383cd0691042e044906b0a5614b434987131d7644a4364808920d6026438a869305f100e638a803882130cf45b8407580a215f201cc2b70072024c039c4970d260224835852509b6027c3f086f729aa185c163874107761eec40c875b0d9100e638a809303520adc039805502161a4c044906b092e00e42f89415021201d4030841d03035264891410b892e1a4c0499415011241ac0d4873b056e061c2f8849700aa1cec044810900ea018420e912322361e4c1e980e48213125c085879307a65354072c6fd058e0c0c1dd877f103101ce38a82b70352024c044906b092e1a4c15082d7092e1a4c15b81a901260224835818904ea0424364912907a6395429787bb098a130417a8c9100c20c4c085809900e6107454a829d062e060421e8b7716e62dbc5ba8b710b9a03949e04317863610e45934313802a0bee22b8f8685af0adc0d48093011241ac24b869300a2062c15e86c90542042215ec3d30a5e03743dd84c11c490a867d382498c260a0c1248060853b514412c8cdf00f20c640fa8c5e8217125c0854283892e184ca6884270f2616020d4c715035107b60bd8ee68353024c05f8693011241ac295852d0a52050c0c4828303da170c75d8275056e0a843b087690ece1b347ae828f03520c6414e843d1a5a115c5bc854516e90a8615b8093011241ac0f690310b6a02248358529092e1a4c2958061061a140c64841ed812602fc1418693011241ac36481ed05f50a766b88d9302ea32ca0f6c69301261b240b1808905ae41aa0c0cd5d1a4205d465140bf892e1a4c044906b0a560154022840d0d921d8c05f84ef03da060415e4283892e1a4c049808920d614ac29685290286142c0c482830d964adc2e18ebb0ec21e7481885b50df60ad4a5582a1053a06a47f88c5a85071a4c049808920d614ac294814303120a3c15b83130b860a0c7b583170c2e40c43b487671eba06a404c831b86322c8c69082d519310c6612c8d308353432c12c81a8862f125c030830d1f7232420d4d0cb03525142189c2b701261a4c044906b05ff1b2417dc1ed0f7640c20d4cc5f0352358a0f6c4970c2e17040f6806085f31b1c16bc7bb057b125c818894d0c2e170479686fb005a02940ac42b78156024a150c693008a14ac8188ebb0b6a1bec15a82a109020174050884f10a2240441e93d11b2e0da46c942a198da31c4637843d25ba0da214ec03b08720ff44648e2f0f3a0e441b484cd09aa0ca4663822118750a0e2f285d904e340c48354253851e1c820c3c1870d91024e0498d44835b01c481a410780ba07da05fc045017e40c2049c1070126300a0b5c03d26f5024e12981ad020e06245dc810704a60624049816b0175099e66691f1189905ae38a83f10a3e14840b590a31a0505ae349829c8127094c0838d1d087a1c5434985830126170c72f88cd10960adc8f241078312043c0838bd502d6041c138416b84a6062413381890176022c24b816b0852094c34992491e320fc46e293db2406062415082830d910a862f888ae82d7062405d8253020e06241f885210a3e05ac5dd828da1460c520b5c2530312041ca7c808b07da2f1423e8baf00821a4c5e385cf20e2444c0b587010b063482133c2fb0175041e6058253020e06b617d81890175041e083810f035a10f46d541ad820e094c0878d3f04ce06b2083c189020e02ea13fc693077a475418a4107892e022c129869305f6041c13f842924924f6c901843d08720fc428f852105060a3481542838dd20ec47ac427f88fa0a0c1508293035b09640d6827e85430a4c1f8851f0a420bec01d869325621c04146829d8d921f34049428da14634c2141c29308fa4acc1d38efa820f094c045810684ff21f481c426f9a46306a129cd091aa2062405d8189178209bc286859508fa08e4605804104fe094c6aa427f88fa01c424b861324ca534421384290fa213dc2ba84a884df354c0df826f128109ee0fa81a884e306245d2426f84220aac8624253887a4a520fac1a70b2a43f20d4c43907c600ec02e85951c3e43f447288e7069606a40d588c5107a48e41fe91b5099e095c12981f521e909869e8843d04c108fe3e4839e831302bc0c441b180124202024c049036108c6025807c843300a42df41b1886e3bf4226418981660622085c10b0a5e131464841899a8a08e40d8916300d608fc0c487cd032a4954a7c83150e2a16b41ef91cb103a20842ff8e3b0fc646a41e881de831306240d842038eb61dfa0d8c203181608e411f81b104dd06d60b6922122f506c68b181b11aa2355468484370b9e41c40b68cd88363458c0d881b51b9610dc9fa8b7f237106d66aa8437204a32720d8c17d009604e471a936f1f36033483081b503620b7c8428c91061d080e6058239047e080c10c827122c631fc118843718a2312463485cf02d60e6a118c23122c631fc21b86eb189d09c611f8239181631ac10cd1631a56086494991e5108a22546e58043089a342a10cc4811aaa342421b82930b9e4eba101c239181609bc138916318f631fc21b821901ae3e6c2669237112a239c4ff8e1f0405) (ReplayFast.packedGroup 6 0x81696581ff892e07e634987bb0f5e40c40d4935882bf02ec07d808b092e0f4c3498f1d005e4b2c0af819d8f76115c714900e82bf022c24b83d30d263c74017807125963e1c262901c82ab05546904123892e056c0af86f51d82048a0c3c4970442099209acf27079a0d1a07dc715225903d601883f0817f2d2c5a08b4706b22d0a04cc0991af9027e6748d50813310dc6b740938a4e4baa00ec715005e024c24b8693013e01ac75a809900ae4b2c09c80bf05d603bc07d819d0d92021c20d8063003a44a481f9368817f024c0358693005e406407a80851f0e02fc049806b01ea02147c38099013e075c1ed8139005e015c08189df0fd6456a07ac099012601ac3498497013e075c18183db027200bc75a8057010e47f48aa8928813f024c035802f01321a4c02b809f05c203bc07a819d010e02bc0e4813502df01ac24b8061083607e209ac0630de9027e0b7802f012602bc0c3813525a6015c11781e9058e027a0c3c09903ae07540178057092e024c057813900d64b2c0c38263010a0b1c7c390cf13be4b4c3d684fd01fd061e04c802f00ae024c0578179027201ac80c8163010e08ac8fe8429051e038e2668d4501c602544ff88411a5e334c7918c5281c730a45268c0c8127125c3498217005e02640c380e305d60b840779083092e00bc96580bb0116402c049801d213213f49b486d081c700bc0c384970d26015c085820503fe271c07191fc83ff00bc04c818703fd081618281e903ca08ba0ffc497017607540eb807120164a14379881e8313535416386fc82df072404c40ff90421f6c80e40e3938e421c0b54099892e1a4c01792cb03fe0bac1028099019e1d043f486fd077608ec0714099805e07fc24b8693047a01ac80c8205044209941758057259606240ce823b0272021c07f8429099a13ac260809904822ff41ed816f08fa08840ef859309521f8c40c88e511c61bf43ce88c51c120ad411b824918da418c6764249a46e3032120c035048230944ff8d88848309044ff8d97149a364a120cc31149a30ba11ec2050d26125c10bc22104ca02ea102c02f03fe0b8417584970d264b2c10280cb019e0c3c3a08c9129aa1f9c4ef420583fe00bc02b84970d260b840c38205033a04e48d28429210601a411d82eb01fe13348428c91084e07e47d181bb039e074404b879d042e2ff40b782371aa1085e01a8d4b1b9e29346e5416f82de35da0cec2170d95061e24b86932596403c0c386c909c2067422c86fc840b07fc01782e10176019e24b8693005e019c065830f2132186437d40678116015c37a89e500cd0796abf81e504ed07fe24b8693005e015c10281ff044208f409c91b1005a08bc0428139020201ac3498f87017f02fc364423d86060c2413b90871579026624b82210fd60262110c3c9078a1bf20ffc02f03fe081624b869300ae4b2c8078edb030e1b24270802929b6067411794d5066107fe01784970d26015c08591b10202008401680cb045e4b4c0b581ff092e0424728809283ff0f8454a81e59bee09020cec7631ce905be67a816f1845042e5ac810a831340c40ad41818262024a0b5d095012503960f289c88073039401c8437179903a60748a4d19ca1354646415586e62cf459a8b36821750747c841098fc2169c40f40e580722f4205fc763210900d601a80bf0c921b8205fcb610c7e2d7a04cc4970dee106c2c8406780ae1bd418790831f8a108403384568127115c210407380e62e1c5c78b9d06b62e7a03acc6918ca30e478f8be680e70f2ca148b86807749848418f86807310e421e8d70805f00e411e80930112125c01d827f012600ec044906b0a421a4c84e802f14620aa40ce87cd26ce01cc1a7807306060ee473983a480e70e8c1d083251ce500be017809300760224146906a805f00e40c4809300761a4c84e808920d60dac6bb802f04ea115c560810919ad00ee04993e50126042c0c4803917b2024c9f280391a0e01cc049815500aa0adc05f8039031200bc13a808920d60dac04c84db0a4a0a84049803b007235dc124828f00ea46d441d887b0076078c07281fe8133024c044906b017e06240aa82b700e600e401780990b8617c40b58429030105ae01d8d7718ae46d441d887b03c60814072c2d519350266a528f75243501d604c816a80e70adc03a8073012501d6049808920d602fc0c482b700ea055401c802f04ea125c34982210852507489184f50ece130436386c30a5e1e4c072422181260224835807506d6125c1478055007235dc0c582bd02d6078c70985c3237d05ae63c8b25188905560c480391aee00bc69482211a96173c148905e817f055405f809282ab00e415b8189005e05540b58d29044310ec6a5416b9a5200ec62b91b5107623146a3803b202a088465c41558126022483586930e2a0b5a05fc715017d00e611c8093011200e424b906b0a3e05541f5831482ab024c9f28189053a2edc04980890d2600e484e82b7053a34741f68d211a1a3134666847d04ce017419e816b02aa340c06082ed19250a760c48bc101264f9415b8d55012602243498039213a0fb417c843d04b200ec690829d05e90be6049808920d600e4146c51f0a420a3217acc5327ee12045c4429d84b2173c14890ca85071e641a44249a1460442085c10b053a0922085c08920d601c40858282807300e468442d7819a)))) (q (q (q (ReplayFast.packedGroup 6 0x147c1c240938a3a2d32017c485005d021e24a8d82810b1a6c0494081811a082203ac5e1057d019e23e856880c317245c940478d3e2d9a017c3e511ad008e2208022803b043c00e8d38805b0b3407980da803b00bc00e802d0e26125c34986131d6a53442f48fa725961fcc3f787f5263a03fc135823309fa5372016c01d0e261a4c01785e90d9100960ea953a803b00743e0801d004a00bc18a85c3005a11d480c85ad27e6156c0b184cd011234ac7fc8c0a805b00bc00e8693063a3c72012c01d005a00941f64035a6c20622016c035003a00b4017830b00ce0a9c030873900e900d6017802d00ce0a9c00e92cb006a55fc023851f1b8a01d62818f9f08ae480c05d4047805e0a9c0234035805e00b4033801d0d260a9c24b80610f8e3e7c364845700ea420c01a80bb28ba108a03ac739060e0b8c28190870841018601782a7003a4b2c0304067805e007434992cb092e1b3c78c802581160092030cdc5008f0fc405d402d805e17cc00e92cb1b8a00b201dc06b283a381c0434031807a011c0218ba0803b00bc00e82a527c500b63498f1d07e2009604480ba803b0074059802f0d260074044906d02f600942f985f501564b2c0928d4518b22f0466c8d2b1aa207d46a94025803a00bc1538110803b1c54018802f003a17cca27802f003a17d4016802500621a4c24b936103b2077427685f31d3202bc0e7806116b607540f883e10076098c17e8039135227344dc812712e500ee2fa806b009a1a4c043842900ea00ec8ed806702dd00ee10986c7040200ea03ac0e5042d00ee035804d00660d8c8354031805a0094035802f003a17cc965803b05e20c1c0408063044e00c483540618be64b2c040403b8e2a0094017801d0be600ec71d808303b6507440f87e31c0d00ee016802f003a17cc9658099004a02bc016806b005e00742fa80ad00c200ec0428e4f043e3e1c08489de80c313b40468b5b27ea26e201dc02f23b617d4276849700d601342f985c325961a4c0438067045201842148029083600ec3d7846f03fe0d345ad835d00e900ee24b8693256e048c2658135007502b6016802500d600bc026801d0be617d42e192cb092e1a4c10d86c7010e02047db842916b604d405f80759aee35ec03a80e91af100e6035804d010e3e1c107811d25a500b60168025005e00740568715092e088c3499361228e02bc01c40ad805a0094017801d0be617d40ec81d5009a4c82016c715005e0074012806b005a013410a80ad0f5e49740678063006502b61119146805b1c540128139005e038c24b801d005a1ebc92e806b009a17cc2fa80cf0206130484283fb084200a40428228805b00b40eb817901c620746f980ac81c700b40b1802500d600bc026801d051e086c10986c70d8604e405781d7010e10a403e802f0bea3edc40e87db24ba033c0718102805b0074012802f009a17cc2fa81392641009638a802d03aa007401792cb004a17cc01680998102067a012c0bb00e2022c016801d005e00940778226804b1a4c24b80bb005a05e409a802500e2022c0e9801d013202b60398d20813300bc02b84970d2617cc2fa92cb07f611bc1e980dd0302040a012c02d03aa00b401792cb003a17cc040819f0d8e089410980bb03ae022c03883f1004a00cc06e87931039019e00c92c4807752ec92e402d813200bc00e85f50176022c0388067005a00ec05682268077019c017801d013202ec0168b5b0d26125c09a807101164b2c0aa83fb07a649740ce84c5084100b604584970d2617cc965903103664ad41fd80d102b63c9c01d8019005a03d48288e99103103d61148333065a2062033c6930176061c017801d0be617d402b806702160b849904099805e4b2c00e85f30bea020411282130176022c0388033013202b651a82fa813302ec3498497003a0fc4017821301160894038803309924b2c2f985f501020094297879329aa061c111821b00ce042c1fc816b07c20cda040c08d04e100ee0d48795068a535418740398fea062201ad41d0075007601a801d005e4b2c24b81d900721eec3d7894b013201340358081010608bc9388f870e8200a40a3409980721ebc3dd84970d261c5401792cb0176076c0e5808b00e23d643a08e3b103e3c7437984c5084d00e638a809900d6020ca0e8f87022a076c01c4099892e02ec0ed81cb00e23d6440e88210de60cd42134039903a20843f18f3e806b007401a819f039203ec01787150f761ebc96584970d2640c43a081a9015900d638a803501f6007401792cb092e1a4c3dd87af007201ac134808504c63ac49388f8703fe2d6c51a80f501321fbc40388050dfa3b040ef40998d26125c3d7802f035201ac7c3826320321eec96581f10d3e1b4c0f2820b0e8213f454a835d1aee02640af41e5850a26a44e4863d136a26b44b989cd1cb618c44a78353126a26c4385880d137d03d613481870e8213f46fb403981f6125c3498035003a00bc96580bb10f255fc0388f2d03f22d6c07a94d303ca0c9c196835d1aee00e4199845702bf2d145a98b3b16a2538c5aa40f5811603d410540358e2a0074017815f203201ac0268087085203ec1028b5b03d2414401a41e9805e057c24b869301f61eec0268205003a01ac0438429203208bc0f482210fde1dfc37e8303015e0b1a110cb5b006b00d410bccfb197e372c6be88ad1b19) (ReplayFast.packedGroup 6 0x3c8c66c409f9a56274400e809f13a211f40fe409f83fa120464340699a8a04a40348d531a5600746a88d5918b214342ca822328a63274025813903f2524468440699aa635140948d2b003a010c23e89d11aaa35446ac870724be16548128d09251e32740348f35013d04861cf83a1054a0bca029cbc91a9a165423e84671a6609ec0fa843923fe00f46878ce111ca486402988c50242405491c9337194904a601a8d5680c34e140ce824e806b01846a98d45006a061c055853f031235442d681931dce0a3c6ac8c5902a2071c6908cd906fa069c0948d0882a311f46ac8c590e0a071c0a88fab03d627a20e3c70503263b9c14788df0a4641a426e80d10f3a140c97889250b1e38244758893248e15bc2b58adf233d0626111853f0112125c6a885ad041e0f7c3e2914b031241a440e84e3038e52f2107c1931dce34841568e3f013302640a8cc59193a054466c41879aa601846a28035047214fc2ca8187088213d489185c3099a053c10787a31a420644773828f270a3562107c59505de38bc6ac88e9248d080662f8d6b1f9234720f4ce1f11ca3bcc48085950a1a152c11b8163099a3b9c90d828f1f19061e6a2816b1c3e02ac0c38d54833b0a3ca1d41878e1223947798c59148634241be8f691a4105ae21e8d54806b354c03081871a56351411c819d1782351421c803d0ba211f40448f0703d212a456685931ab235446aa816b07be1f140c49067171641a440e851f038e00d20f4c47d007a3c1c21c83e311ca23147159239099a07a42d6820083d3087462d416b87c6354462c805d02d6067e16c8cd8833b34ac5e0843907c6143423e9314830f02cc030415f8b2a342491d8d54824b34246aa870925c1046e1688d2a820b3f3435a406180c2302a03ec799073d019e0388499011640d40668e8d00fa0ad477f81e1008e0a1a030c239020a019c03080bb0ba234ac0af8125033d018611c81051a8a354c0308d510176165423e81871c464eec6ac811b1a11061e14d819c8237491c691914280c335442848d2b0b2a11f40218bc118b210e407a8061249904166a98d4500ce302c08281830b5a0f7c3e2881d02ae06248a58223015e01ac3ae84cd032a046c478842126da10a411d83a5051e46e4695411b809604e40ef83c9030e250c08d936c830f08ec3bf936f1e09060e8a581890eba0f7c3e281950b5a53148349289299904160f48105044635440c3916325ee165423e8182830f07ec0c3803921aa07c62ca847d24ae496c47280071915061e2ca847d258e060e92d8c9c8073023403584431f0e50744ef8e8d1c0e00e476d4105815e0f7c09c818d0446507c082941722c6061c0f88183041e35842c98c5b1a160a7c0208212841f165462c8cd91ab2494c9e24183827206341ef81f103a201ac1188183214211a4781410580d6110c02781fb05ca098c0828f87084a38dc72c41e983d234ac6a8850d0b2a514c64e41e9844634ac09c804b08fa40bc0f48d5d041e07e46ff8d0a83d311f481783e30a1a1654a1a81dd9aaa458c6ac412d88824eec096415788d2419a033cd5300ce055c6a28d2b18160a6c11181dd2776110415980bb24ca4f6c3028bc11ab200dc38281e883bb0a6c23e819d9aaa4f1c5e041579a8a06746958c0b015e0a6c6908223148e3b6c26e815703ba085c62c41dd8b5a41a43d88f9c82af291c27184dd1db607ec0ee85e30e124b1c3a08157042907ee76d8443009e3b5c0fd846d0b6a3c0a111c00b1a710676605819d1a8908862188d38833b34840ce8d5084371c0c8ab40679aa63514605806727dd085e1028cd8842b317c1028cde80cf0a6c8f288490b1e11f4817804300160f8c69c8d5522c6111c6ac8dff00ce4b3c68486050b8609b433c42138e0a460a0cec29b0339083e6ae91631ac1067628685950339082e3d180c4838f452c3ae90670a420f7c3e285ad24fe064c3f1834f073e448419581df0efe071c8e8830d1d810136214860527b500ee02692d30075048ea94812284130abc1d04205a43a210479442018912457a0ffc2af1bea0e820fcc26d295905ae0c985ad0a46237c83487bd20fa033498241558b9220a207bc41f23660552078c06b01e203dc0b54099a13a1a6424b8523011249fc7cf90b1297a02620f8c81f201a0f240ef41eb83263b9c1478429080212ac493921b1f1e158a0f4ca4b00cd07960058c1e83bb16b40278443080e137472c85e31f3e427ca0b80af00d604941588fdd149200d471b934913be37940b541cf878215520d4c06b098612fc5f88032806b1d0424b8f3b0fb60f4c01a881c820b277c9848104833f0f7c0c487c5032a08ec986419d82ee38c412f41898b5a1f1413e418788960604a0f8a471ca64d2432892348303393c91a416f890240ba0b5c21f283d059e27384df07ed057e011906682ab277c481414f8882184c24b93fb0f49051e3018130826b140c183830b037201b6855806c824f002c69e41258f8a3e7c02d83df20ce452c2d685210a3e37144108fbd03d608ec720822e82470b2c5c0411d8f9e392c2fb840c822b04e416d410fa4624ab2085c023272212649f64103a86e48ac9c840ff8bea49a207dc03d0872444a07ac4391df503ce0a78f1681df017415d91e2806300c48be40e9a8fe00cc490879a81cb0a0c1a380e3811a0ef206dd2c702cd02b61498c928133)) (q (ReplayFast.packedGroup 6 0x24e025906522c6024a014c04b0472000c0148727030e013e76d85df0272507c093810e8053000c025823901661c0400e804f01e200a401d80e9012a302a074c44300d63e1c4ef941d01d2507c09f8e5303a6423472b40f188865074059806b1a421c04106802900e602546068c13181e33a410540959a42025462d8d5f19b608146ad409581ce348467480951092210c2c788e524ae3da46b2404f803a012c11c84430166348402780030e02351c6a68c090f460a6c0bb80f1193600fc0f98a8b1092211c231858f1c5e1adc205854c81e3348402582390166302400e8d4d18ae110ca0e806b041a335c1028d4900e600a2049c04b00061c9c049941f026e03c43278eda81e3110c0359349106a291a074c44300d63e1c4ef808d043e3b6a039c06b088604e47868f87283a169ca2084ff12822a5423a8edb148e03c40ef4029a2c607ea012c04b088601ac00194cb213e396452384e309ba00a407487270b5a40643e093f30d86177c116802503a601cc7868e6f0246206a074ca4709ba110c72c806b0126193ca0f9349026e2e0a014c04b148e137427194cb00d6013c0019163092e3c0c2d686e50c2e1b9c8588741004e00a43d8879b01d2275440d4127892a37a478140938cca3b6a01dc44300d63e1c24b84ff0126481401d404b815e34ac059812700961c7c00140a38a2605b48cb917a8097302c62c8d45024e088c8b18d591aae37fc684826d0096028a093c127029b02cc60541279a5605a40ab8d5502de10dc0a881271e6a096c0018f35024e010c3808481029905460ab81691aaa05bc00187010302054414d846682df000c3808c5702de00740938f351a9e351c64d848d2b023c7c8bf90250c563ed4424416f8086000c3808d4d0d0e0a6c719416982d2348402180030e0205bc21b8189003a0a5c88092b1033b11fc631418981ce060621b80432202255c233416f82d2348402180030e02317c14b851b220105a66a58c571a42000c3808297258247946a78849003a163c9878d4c82af000c3808d4502ae05a4690914b099a010c047816f086e46e48be8b6709020074070416f9a3a05bc149801d2b1220a20b4c0030e020a5c0218169086e44044ab80e1003a31820b4cd1d02de187c00e88491ad256242c7922e82af000c3808d450086023c0ab816f086e038488091c509022dfc472917d2226409442184cd0b9e324c8bd816882df317c68e94911ad5055e6a2801d13a235540a88c4d12aa119a0a8c16f1aad020e04181de824f1f0415290670a42147c92e92988097012c09c94ac824b4f0c62c4123809e049a08dc39702021d8c99040fd85463552034c36719b1000e0598d4500d2000c00e80fd0236088a07ecd450006007403480af044603f460589d10246495428e945527e634846298d351a62058c24087070671048e4e88d591aaa1c1c8a088e51086231462c812327ea48dc64c917f1a59048e52a89d1238a23944218d2b1aa245ec66c411b9db6125478181891e96061c09c941e81fb12542d3819c8007355c0018d4500d2302c0578c590446046c0c080fc823702bc62c80a3814603f64298d588147088c05786d318b232746958b7b03b9027e0db932a800701a404f8f3d1aa23514034809f0146355c09c85a707be06340ef81c10376068452a80af0362002c62a8cd5180e120414d80028147355c0348d45013e295467481391816002c69087a305360254424858f25e234e40a88d58813f01a42d381391a8a02bc0f2818d07be077c0dd81c10016048c04f8c131a6631846af8d41008612043e2914b02ae250c7db84cd13a2036c8be409f981602bc09c85a7031a0f7c0ef81c10376068404f84951286274407e8c531a5a34c43e287091f6e54a405140fd815e12544a189d10272255408d91ad189a4b4c07e409f8536027a091cd570a6204e42d3818d07be077c0e081bb009602bc11184950352250c410810913a21e743df92c726420b941cb8b67024a048a0f2cd5703ca01a46a28c0b015e0a6c62c809f1a56046e09c804b02de35540ee81f91bfe342204fc00b0236349c69d8043013e4cd46a141e59aae01a46a28a5519d202bc1118c0b1a421e8c14d80951092163c9788d2b03ba05bc62c41c787ba0f6418741b180d61254221941f128610842c2915a800705b40f3800303610676223936d033a49c20d4c495009604e40ef81bb128608ec080875d2641067627f84fb0c22185454a82350fc9060e7f1840c8303169c2218151283a04e47038093029505468b187e100d6169c221941f1f0e50748ad84ff152905161ef8a5505ca52d2093c18122b9027e025814480d302cc094801d00d2027c0878189030d027e04f81e5013e3082087c13902a1027e0348129013e16b43e08183021e0ae204fcd45025201a4832801d033a061c48881271aaa088469c83e51aa2027c64e850d0b2a05cc472803f226a210c89b419d825201a400e813902a208e20c4d4cb20ca16b43e093f3004a074c721941e821f043c88293cb2035061e02790650886291c76d806b0be213bc25f81a908da10820a8d0650886291c76d941f203201ac27085df1bd210945c1830d04a901a660580af00d1027e6aa8d511ab2165495540698252351403485ad0f8241a404f910d031e054469793f719a624bc64c4151a21a058c6a985ad0f8241a48bc884118b2) (ReplayFast.packedGroup 6 0x1e4038931f09421a7c393813f031a016404585a707be4d0409d81330076013c3df87b31c76116c40f80b501da03ac1ce82af1f7a25b2027c3df0b4e063440e87dd078e05140ff402d9a42302c6ac802d1aa900d6009849900e240d40148a551aaa02540278beb194e00b601b821a8053128434f87270251004e0098029182635b46b480f119c100a62988029005a00d403ccd551ab2525c472884300964a346458c1b17d500d6038849901160b0498f8f9708b61f0c0c683df0b4e0e7c07c9340805b348401680351aa900b66748071005205ac24c808b05824c7c2988059027e3e5c0a69089099a446c239850b007600b415586cb0d9e1c043ce854d120a38bc42588e91f5a490460a402d805a4c9a01dc8791e8500a6014853102d6027c6aa803b2156032428187390e7a116c3e1807902c6012c42188e51c3e525c6b3407980f20c141ef812080f342ac16481c70606048201dc5310052027c07e8d55093201c40458f592016029c92c81b9037a00ec2138079208a1cec30e830501660d3c29787390f860482059c7350f6e1e6409040798d2e4edc1a783050f8604841d0839f0ebe1aec410403b8a061cf425f834f201e09d43e183a116520a3c5ff803b00f1027e24c80710116027c02c818d093201c40458f59014e49640dc81cb037a05444f280af084e037c06780b3208a037439a87b7017d02ce34b9059069e0ba411f40af80b2277c7a28502805333a4690853102d602bc07e8028815f348424c8071011601640578f592016029c92c81cb19a205444f280b3208a0ec421380df01ba1cd41e980bf8f261dfc40d40b38d2e1a5405f911b01fe3efa057c49900e2022c04fd0ab013e411439d91712706109a04fc0590d2e1a54770911b084e403c4ef90bf0065004e250801318261c9c6b68d69292e23944218fad22fe05dc6528d21038604a2009c49900e240d40098a551aaa00d404acd2129e60efc0a080818b4e027a01ac04f194e1c1c01a404f82ea012c4218d5911ca525a01acbeb1986013a009c531006a03f40094035893201c481a81b302fa42ac01a808122e238e412583bf02b200641bc4081893201c4213806993be140c295815a80973eb46054013802610f424c8071206a3484014803582c2020412283be8053354c23e859500522fac01b8272802730446b58d63006e11fc2ca928f24b605dc0b58ca31a423be481487c3051e02ba007c00f18b24f4c0098095006a0a3c24080b321aa01a402580b280d30df40348d2081671284030c01d1aad00d604a8ee7032234840b181d5092e128400e8055011214c46ab803509b605ac059811d00c20644690848106e902ce773819103aa128400e80890a6202cc02580618e023eda025c16b049a342201ac7a30902128400e816f018a020c66e4013a7a602547dd84a1003a355c240816f00260df469080350096358a01acd210f4605ac0f44013894200746ab816f02d6004c1268d0c802712040b584a1003a057c6ab400f98b2055c9e98531001e004c09b8441277613d489185c30bb617ac2668035092a01841478d591aae4b3c08a892480c33b9c0eb81c90316180c27781310a4a162201ac4a100c2338c6b68d6723e2165470488e3095a1c0401a406180ba01840c08d6480c316540c38ce10e0a01820c3c4a123e2382409488e3241904de0ab812381b635640b581230955004e007805d27a614c40f68013007211049dd81371aca359c0c0c0931a1904de27a85c3051e35642ca805d270a091c687403989421c9c01c401382f62954731916f0f2e1a742db801280731284094400fa7a60154a0a83711a4204dc0c0800f00723562007c00f1ad50606671803919bd04de9e9805506e23484a0a81ed02f60a3c1538187087a060409b84950a5245bc90280e4826f04dc6b341818302387a0c3c1371ad5060602e88e511c62234704820104c203bc688416f89421c040944157890206720a8c05927aa0c14183815702a10106020829f1e9e10520b4c29b274d032624c80710116480c213844122e23b8406440bf86ba1afc05f415780b2277c28180330e7e13840f782e12425043e2f8810e82a3109c30e93b7019103961a4879701c905361608f97039a446a09fc4e1211d04e68188fca826f017401c83211a39049e02c8441080d048e47181159c1203ba087d059008903c6137949681d311f42ca857681670f4ca738e4d243502be8529298812f093468e4095888213d42ed912301121e940a784db0261003e289847f0d1a03bc427886b114a003c9054093852a091a041c29906cd01ce3408705153101ae3d18f7d09463c52027c297290d012e21e870906e900ee23e94868073401c4769496804b1c6409440038006024c11c4003829a3514012804b000601cc11140038006012c01d80390e4e35140c382228077012c00180390e4e3514027822280733514001804b004a1c0400e8095010608e403580af08863e1c01d89df007204540598c610902025a059cd5103e2354a04bcd5f194a52bc6b2408387be06543e2914b20ce25ec2398521015e13742d6906901050256025801d03f635140058d3f1a823414110915880e7532c833403b80e600ea041cfbd1a020c4404180971e0a4552012c0af004900a60ba913d005223942668843201e302c8f68d08805316541c740259a4208e404980250051))) (q (q (ReplayFast.packedGroup 6 0x11fc01493f5193e27fc018928d0e0246240408335104100a615a8f350052342a026c00927a61284025801d001e10e481292fd0446509c15a84a1003a0f8c6ac8c9d14aa3cd466c8d090a263f42004cd210aca4f4c04e84a1009600740078439009a302c812817722f227fc8388d59193a21044218753099e11fc52a8e0511ca336435793eb0d121a2c46c8837122a217443a804f0012017c8cd8ffd067606ba027c51322f2211444a883d1082381421c8f1323ce095c103404d9a424f4c005800f08720fcc6068d3b284e013452a93f5235e327a026c2b51a4200f40a98cda8097003c25093ee808f1f0421c81fd0b2647fca6080f4803f504c00f8ed48083014458040399c3e09ec10e403580ba01ba019c05d08721c14a47402f8a1a00ba016c16d19e100a6346829303c6383c8f2400f801e2f0200fc089079e1a640c985a1003e42a2007c00f1a55007e27d8300801f003c055801e80470964684400f8046007c0078223094200746ab8e23093e022c605802d1f3e00a40b5829b094200740b78f9f006e3c5c958884908ba163c35885c3006a11cc2908dc50c2e0c42016cc0b0942388c00e80471e2e2124421858f11ca00b40b7803302d612aa019c45d08fa1ac468685cb1ac500b6045851d284e0f54792402980e2127c04583cf284e50b437694a08047003c01180290942002c6038d43005a350487685f5027a403a016c037001600b49d98d3e805b00dc5478429273100a600f800f004600cc9dd8029005a00e2019c49900e23e7c02d808b20f6403c167910507ae4114993947b060e0c2c08b806c805b4eec24c80711f3e022c28e9427208a3b8421384fb20b2355a014c023277605ac60581691ab1008e007801f044600a4011802d1ab2355c24c808b08fe302c6aa8707290e4f3c47288431f5a058c01987cd1a4205c4056403384a64fb42b0402d8932008c04589e91f56355c0c790328053008c045810b1aad008e0058d39008200a4020812f0036008c7d48033056a35646058d09005a450a019c499035a3d640dc81d1039200cc2ae40418932022c28e9427208a01040b58ee104ea1a7c250872701b6011c15785fb16d62e5c5ca8bff0c5a00dc99a8d6a8083509c22093db0c2a0b241e38f24803f4f4c0078c590942010400e8d57001634e400f927f1a42010402581970132354a025c0890255007e0058d390942010400e801f08e6064c03f401f8942007c0b58481003a022484e93dd02de025c2558a4311c634347048266808331640058d390082012c026802900cd013602a8041009601340278d56809b05ac02e869f02de523c6ac404b80aa4f546ab93bb00ba35640498d088083012c020804d00cf52546ab404d80aa0134027c3711a42356402e83211a11013602e8d6d1ad2343c9e881151071010602a93d50081012e0ab869f0246010604484950a3a41142208fa909ea448c2ed869d032616843c68e8a803f23042208015003e101c7a8814e801f003c6a8403ba5b6028201ac03705364c6c78d88430f3a23942578f4c806701c404584dd01aa140c0198403240500b642488431212239498c804d1599004e390855e801f2f041118d2b001e02ac0098e2302d6128400e849900e2022c01d931f037e0ad401a8d550b4e3eec49f87e1005a013c23985250b16012c1ef8a351092210c41688e518160104380881d0dee185c7844041895611746ab804105360a1c68481e100b600ca01ac071263e0ad40df8e230942007424c8a55009e00d421386f30b4e162a027c16b1a4233a402788e518163eb4073884100ce43549988ce080cf3eb44238e2f006e12ac0358d56806b01c498f84ff21320b0c0e28f910932022c0c681c7268200d42bc86991e39013e4218ce9009500ee009803b0942007403488e51086302c01b917f2636329201dc0130942007424c8071011614c402c8073058a0b0c7c880a5009e01a4472803b031a019c06589df2132071c8d4803480cf016401982db0431013e2508fcb02c24dbc14182e516ce04a4380804f11ca210c4468f1700ce304a039c0130942007424c8071011606b47ac900b014e06e40e580af192246a44f28073006b0b7c08084e109d2446c85883d300f900b6298928d0705004e0098441240613dc9ed860500e214c40558035005a01e46ac8095263e0ad46058bef1aae3eb44989318812b3564298809f056a01a4475809512124a3498c8ca4813f3d640d0806911ca238c42188dd009603a4a408c0e80f3004c01680ab08824f6c30a9203093201c4045805900f2063404f931f09fe13ec0e38441277610247ce83d3077e082204fc059025901e601680350156110490193db0c2a184424c808b00e613fc03c85a7152a049c0a487e4812b2394475884312123eb460a9319182501e602c84410c9e1022039c03b11ca01a201dcce91a42210c4808fad181e2fcc609859505a500b601a8531015611049ed86150c22480c24c8071286e4e442f3903b0c0612fc277922b0ed600b409a931f09fe071c42c81d70e3e4ef201ac531015611049ed86152406126403881b3206a00ec0398d2102fa00d41df94f280e7356460580731aad01a60b7804fa4ae354a01dc4410366126403890350156480c9ea93910bce40ec00c84bf020600b40be8e7b006b42ac034402d8e3e0972009c0ab0a62004c01a8029005a) (ReplayFast.packedGroup 6 0x1ee42088c300f63c5a00bc09f010e0fbc059805d07c600740348093011e52fc8bc8841108a20f404c8429204a043483889ff04a2170c6e381e11aa2044434983cf24aa005c0318ea8810f327404f801d09261a4c0498087015a372426a81730156028c28580e319f102b60568d50810f02cc049809f003a124c34980871aa6380c66c4093813e024c60540b5a346031c14788c304f20442059c09f003a02be05c8bc0815b1434055c4d5204a02ac8cc40a3814627fc055c593085201aa053c1051cc1027e6958d57193a026c04f80330143355421d9076813f0284019809f0136029c054c5a527fd029e69c842f1dea02968128d508143026c019808f00ee4fba04fcc9d1aa600cc3528d51193a006c04d8033013e380c6a9409f8b56027c0509127099a355414d8154814352fc66f843b20e5027e31293ff160a336469c84290a4625548718f948137000c5e040998b4a3fd204bc7230501024e05b801c80ff0fb400e869309260ef42d280691fea08443f0810900fe53541f083db03aa076404983f92615003e00e84930b4a01a47fa869308ea1f8400740938ec653c2036c069003a3fd43f0807f0f76007424980690d261fbc3bf806d29aa4fe2003c48707ca017414d8f170d0e001c420905311a24be2012c5a50936023452a81b70a52462426d814b2702024c00c80250231025624383e5114219fc0634093892616ac033408ba1764eb2033c08d224e021c34c806680774ffc00ac1a5002a184c222849303b6075c07b400b8b56002c1a1803a80971e743d1804a811300dc3d18105153101ee72f828f00f5021e04685230779003e00786f68107014c7d584e50bbe37148774081803a1a4c3e085a91dda02f42b1407f803a124c34980690dee1b2440e88170ca60cbc101407d80b2123c21f940108121384087407b8b860442005c493001501266168eb9009101e62e5829521bd00ee291808d1ec63f5a002c05914a1000624682bb1bc60a6c0028001007501ce9b383230335009621f922d004a1022038cfbd1a010036006801c80df01a406c405180a25342036d49d003901ae44b801c80d31c5c00e406789c652f202fc179039d01562d78f5280a717c42748fbe800702e4001405189260072027c48f087e340402d807b245a178c25f8503061a18748d9404d8b521f2a024c59d10cd00260048cf2808f00246e040418012370a01ec0091a9100e60048d168067006c018c0b7181500a69399276804b501c0a3401f801236ea00dcd45001300242508002801f106c2c3400b8a4606141e14009978212840078031001200f421c83f30b5a00e40c9801f005204a4380917d01f613342e1914b22be44942b187bd1b8a006c01295890016185c90493451a1d002e0058d411e0e34fa00dc4a100661c9c30880410b82006c04d40418bba0ab200fc193011216b425085d1007a10e41f9851d282625ec78084cd003e1ef43d88157006645f424a870101b648141de8041221613c2020c0890a3a12541de911d02ce16ec2db82ad0596021c1198e5d11b500e6250800f00624fba019c4a10ba2002c6a08c550066350a01acdb522f100c601880390942003c004801d006a01243e084a1003a00f421c81930b5a41b42b184cd247245f44658701105a4434a08828f04021c1c28b80e0807302ac018c0350012003c01c80470942007402485ad0f8241a40208c0f17d62f940188bf2808301040b1804c808f063c250801d0092010460540398072088a020c03d087216b43e080470ac61c049124039806a002400780390932022c020404d8872011c90f9178808316b43e0906909420074024803d08720fcc1f18041099a48e48be88c30e020134023867f181e4a945f9404d877a147c27887370ece40aa020c4a1003a01248a58d21193a302c21c8047243e47ba01cc4a1003a00d40248009001e00f421c818f0932022c1f984a10b5a1f049f9910d265211cc94284cd02ce45f42da8701203500d601a80090a3a064c9f94035894200746ac8009001e00d492a8d21024a302a01ac0090016003c21c83f309423e64792803528aa301a01ac51d093a022c1de869505820074a1384fb078e41647a182c9244e092c3ae8131250a1c7c33b4031807a10e48f880c1034e213ca53933b109900266a880350012003c01e843907e6128401885d10052013c0b78f07095603ec47288e70baa231441e8039043a013201cc4390ab201740208038809f003c1f984a100a6359201cc04f07e600a401e843919c233747838038809f01741f98029087207d46b2816f0345013662e80c3186d00d6004800f0062013401a8222809b12842e8848118b1012e1218fb6806b00d425085d1007a0fcc62c8d571e0e3554309804b27ea48e44618e091f2606847e7404b807a3c1c6aa8a5519b2020c690818b00a2184c1f983df0e323f3c7db81cb0236026a01ac4a10ba2356462c80331aad00c600484a1003a003c055815718b2128400e8d5907c600d4077868d1a12213c86d906d02f63362014c4a1090211f408940098096003c00484a1003a0124605802900623542024c47f08fa359a018c439204a00f46a98c9d0b2a493479a80f50b863424147947900923552014cd21087235440bb91790152354a004cc0b009600243e183df0b4e4f4c24e800b09420074007843907e6013469d8d61284e)) (q (ReplayFast.packedGroup 6 0x5400280310da60b74552804f000237346ea802f1b59001600b803f011e02740048d2b000a02ea004c0171a5600540048013007200dc02e848d000e0074214843f003e347468a802793ee118446a883f10aa39fa00fce010029007600a803f13d2002400e80151c0200dc02e80331a31007602c84090bbe27a400980530da601f409c81a10092213c7008d191a2a14348244009807e014c02c907b2076007401e800908aa023406686f500be40c4a378074803b40ec00a8d55085200a401d4017802a354c00b801d1aa1002601b801f1cce002200ec48d0d1a021c80340198002374200bcd53002e06840d3803f1dbe336200bc007193a00543698049109e03cc00b8d21118a0a3c00d8ef10b564c8c26680730b86047a00bd3c3002b2f046ac8037000e003c00c8493006a01a400a8017197a33e400e8dc91ec2144c42080970032124c0078429087e02546d44017800e327400a80350d260064249800f006e00ac822802700c647a400b8e671aa1005e67b803700ba005a015c035001e006400280150d2601a4249803700ba010429881f701161cec022943d19e21e4c21a802b1eea09648078032808b124c21f8096808300d4007801d1aa100560078019006a01a43498493011a0ef4295852d007e0054a1c811108520a3c049803a807f001c64e401d803a16ac04140399c02346a01ac0111aad001e003801a8063000402340218082006600880608027380401c40078026354404d917f108238240039409200e3562009c007013616ac01a8021006200fc00c81a10092213c4218045002633f2022c09b0042001c01a8031007e00640d08049109e210c2d5804526fe0bdc69040458062355a01fc5ab0926003c035806719f900660188021006a001c00c8cd8802752fc59c828f007e45e46738ceb032a1f34009403fa3de53ec675903b199d00662d580d720d205fc89392bf231a1d8c80487910032034c4ef84f1081200fc8518dd0807f1e4458e8171007e4dfc1c48b6500e20b7201fd0a31afd00c601085ab000e026c01f80d70022011483491270ec64c6c4208e09009206848c680d309e2463400c840901a616ac83492bf0f22449c3b180770e82176c01840499f26224c2468dd2808b00d466c4021806a001c06b8cd9092216ac28e808d20d205fc893918923b20124068876309ba3b4c00c802107ee16e42044035807e0594048809b1082382480380570136001c70188411c12401c0a185ab006a37440358050806b46ec6ac80691aad001e0228007089200d46ea80110002375a003c007006a003c6c780011b2101160038035013601346ab8011007e35446ac81730089014602a8dd2809b0144a5f8171009a3482028c03500a2355c02bc0111ab101567018cfe80a300d4214809b00a210fc6f380011b5901460038035009700046c740458122210446789f71a5600ee21f8d38800f00d4214809b07e6001c01d85ab008a1b8c83b8d6c808b0fcc0038d590076355421484451aae34e44aa8f95238e142c871403b8852029201ac0350076003c6ac403b806a10a421f84490136355401d8d3900463564021c06909261a4c015403b9a72356403484930d2601bc00680c7051e210459c81711a4100d62148035087e11246aa80291a7100d621480430c4a026c69590251aa216ac01d8e010069010e04d8d2b0dc6355201dd4bf02e20572019cd1b03ee333a00bcd5303ee3362008c03b001e1a7c0088033011e2d9c00d80b90926005c424887f178201e402a8d54807700446844017a2864cfa008c0330076000c007801b154a00445e0805d05363c5c422883d1092163c01b8d551aa2005c38e804a80232f046aa868705363c5c424882d00ba00dc422883d0b1e005c4208d530022354201dc00f0006016c019869f05361a1c00d8493154a16ac018877b0a3a2f0402e80371e2e2124422858f107a060c26e8d55002e1e74780819501ca02147a88fbd051100c66aa8bc1006e017414d8f1710922104422858f1c1220f400b879d20d20282008c0890f3e1e84704803700ba4d2c0fb889300220fa41f381ab03320a2a00bc687014d00563498044801f34ac003c0990062005c003801514aa0194034803b00c201442d2806b08520274036800f1aaa354466c816d021a41c41bd8643161e01fa007c00f07d90056003803b00c2005c05c80650102005401880570086022c04f843b00f63824050cd5323e2336204fcbdd176606d45ed408b97be373c67d81071b95015e00b800700ca05e4018808b013240dc02b8d08813300ec05780608117005c003803b00c2019400a8d54806300ec018806080af0234835852b0a5a0334034869300ae4b2c92e90310d921d94a9b4015802a1012040c007092e0194034803b00c2005c05b818f1d9210a40408c0a80a3184c02840658076355a028c71b00a100ee003801b002e02e40198bc1014202a401d400b8926031c2148ff4800f34ac69c8003000e00cc5e08d57085e0262003cd3900ca000c019800b0036124c66c809f1782354c21785a5000d002e69c8d2b0066002c00d8d57011602660348098801734e40058d2a811710bc057400b8066002c021848707ca005c52a8d531aa21434045400b802e006c249800a810f2154043409f87c6067a04cc01d09261a4c05a40939c163c5a043c3e31f8d005e69580171939) (q (ReplayFast.packedGroup 3 0x401c4278843007e000c7b08d508007000c0028a5519b1000604d8009109e210c00180050002001c01f920705ce4b0459c8163185a13946954009a00e001a000cd570002001e0018bc10012354400180051ab2003c0038f3d193900266ac80111aae00dc6ac80210006001400780250b4a0024034869300d610a421f8013001a36ac67d800b27d100366ac869300d2003c001800500421244011800d1a720a3c04940139ab200840868043005900262d29404800b2f0400290e10029001600280150032005400b8005006200fc01b805d091a001c004804b27fa27a4a018429000237540138dac8013001400a80170096) (ReplayFast.packedGroup 0 0x80b10035000662c8001016e006a000cc0b0036026c01b8001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31197 : (runProg 6 (evenMask 217) (s31197,get4 s31197 0) p31197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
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
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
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
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h44 h72 h80 h85 h88 h102 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6465 u24 24) u44 44) u88 88) u108 108)
  have u89 := (R (R (R (R Z6466 u24 24) u44 44) u88 88) u108 108)
  have u59 := (R (R (R (R Z6467 u24 24) u44 44) u88 88) u108 108)
  have u123 := (R (R (R (R Z6468 u24 24) u44 44) u88 88) u108 108)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s31197 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3300 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z905,Z4244,Z905,Z905⟩,⟨Z1752,Z6948,Z1752,Z1752⟩,Z2592⟩,⟨⟨(R u72 Z184 72),Z3508,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u21 Z1047 21),Z4464,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u37 Z1962 37),(R (R Z7155 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u37 Z2703 37)⟩,⟨⟨Z508,Z3743,Z508,Z508⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4686,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R (R Z2217 u108 108) u123 123),Z7383,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,Z2859⟩,⟨⟨Z702,Z4072,Z702,Z702⟩,⟨Z1531,Z5427,Z1531,Z1531⟩,⟨Z2420,(R (R Z7716 u44 44) u108 108),Z2420,Z2420⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u128 Z3316 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,Z4290,Z926,Z926⟩,⟨Z1813,(R (R Z7009 u44 44) u108 108),Z1813,Z1813⟩,(R Z2645 u123 123)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3574,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1115,Z4524,Z1115,Z1115⟩,⟨Z2011,(R (R Z7233 u24 24) u88 88),Z2011,Z2011⟩,Z2754⟩,⟨⟨Z565,Z3789,Z565,Z565⟩,⟨(R u27 Z1403 27),Z5072,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2310 101),(R (R (R (R Z7636 u24 24) u44 44) u88 88) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z2897⟩,⟨⟨Z724,Z4130,Z724,Z724⟩,⟨Z1550,Z6714,Z1550,Z1550⟩,⟨(R u80 Z2465 80),(R (R Z7769 u44 44) u108 108),(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3175⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3372,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z967 91),Z4344,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1847,(R (R Z7056 u24 24) u88 88),Z1847,Z1847⟩,Z2661⟩,⟨⟨(R u1 Z411 1),Z3620,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1173 u24 24),Z4578,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u121 Z2096 121),(R (R Z7275 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2790⟩,⟨⟨(R Z615 u108 108),Z3840,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1476,Z5115,Z1476,Z1476⟩,⟨Z2342,(R (R Z7657 u24 24) u88 88),Z2342,Z2342⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u80 Z760 80),Z4164,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1591 91),(R (R (R (R Z6822 u24 24) u44 44) u88 88) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2537,(R (R Z7800 u44 44) u108 108),Z2537,Z2537⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3434,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1015 u24 24),Z4396,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u37 Z1883 37),(R (R Z7115 u24 24) u88 88),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2684⟩,⟨⟨Z472,Z3670,Z472,Z472⟩,⟨Z1347,Z4636,Z1347,Z1347⟩,⟨Z2152,(R (R Z7340 u24 24) u88 88),Z2152,Z2152⟩,Z2827⟩,⟨⟨Z670,Z3879,Z670,Z670⟩,⟨Z1508,Z5187,Z1508,Z1508⟩,⟨(R Z2380 u102 102),(R (R Z7676 u24 24) u88 88),(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u121 Z2977 121)⟩,⟨⟨Z830,Z4200,Z830,Z830⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z6866 u44 44) u108 108),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨Z2574,Z7849,Z2574,Z2574⟩,(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3304 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z909,Z4252,Z909,Z909⟩,⟨(R Z1761 u102 102),(R (R Z6974 u24 24) u88 88),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R Z2616 u59 59)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3514,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4480,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1972 37),Z7167,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u37 Z2712 37)⟩,⟨⟨Z512,Z3756,Z512,Z512⟩,⟨(R u91 Z1387 91),Z4696,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2222 u123 123),(R (R (R (R Z7505 u24 24) u44 44) u88 88) u108 108),(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z2871⟩,⟨⟨Z707,Z4088,Z707,Z707⟩,⟨Z1535,Z5443,Z1535,Z1535⟩,⟨Z2430,Z7744,Z2430,Z2430⟩,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3322,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z930,Z4304,Z930,Z930⟩,⟨Z1818,(R (R Z7017 u44 44) u108 108),Z1818,Z1818⟩,Z2649⟩,⟨⟨(R u72 Z380 72),Z3589,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1141,Z4536,Z1141,Z1141⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7241 u44 44) u108 108),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z2766⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3813,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1423 91),Z5079,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2317 101),(R (R Z7644 u24 24) u88 88),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z2915 57)⟩,⟨⟨Z742,Z4138,Z742,Z742⟩,⟨(R u27 Z1558 27),Z6738,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u128 Z2475 128),(R (R Z7777 u44 44) u108 108),(R u128 Z2475 128),(R u128 Z2475 128)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3378,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z979 91),Z4354,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1856,Z7062,Z1856,Z1856⟩,Z2665⟩,⟨⟨(R Z429 u25 25),Z3637,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4592,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u121 Z2109 121),Z7287,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z2800 u102 102)⟩,⟨⟨Z622,Z3859,Z622,Z622⟩,⟨(R (R Z1495 u85 85) u89 89),Z5127,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R Z2351 u38 38),(R (R Z7662 u24 24) u88 88),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4174,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u91 Z1598 91),(R (R Z6826 u24 24) u88 88),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2553,(R (R Z7818 u44 44) u108 108),Z2553,Z2553⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3441,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1029,Z4412,Z1029,Z1029⟩,⟨(R u101 Z1895 101),Z7122,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2688⟩,⟨⟨Z484,Z3692,Z484,Z484⟩,⟨Z1352,Z4650,Z1352,Z1352⟩,⟨Z2163,Z7347,Z2163,Z2163⟩,Z2839⟩,⟨⟨Z678,Z3883,Z678,Z678⟩,⟨Z1512,Z5221,Z1512,Z1512⟩,⟨Z2385,(R (R Z7682 u24 24) u88 88),Z2385,Z2385⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z859 65),Z4210,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6901,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2580,Z3252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3308 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z914,Z4260,Z914,Z914⟩,⟨Z1773,(R (R Z6978 u24 24) u88 88),Z1773,Z1773⟩,Z2623⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3524,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1100 21),Z4492,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1986 101),Z7182,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u27 Z531 27),Z3763,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1394,Z4712,Z1394,Z1394⟩,⟨(R u37 Z2284 37),(R (R Z7510 u24 24) u88 88),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R (R Z2885 u24 24) u64 64)⟩,⟨⟨(R u80 Z711 80),Z4108,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1539,Z5487,Z1539,Z1539⟩,⟨Z2434,(R (R Z7752 u44 44) u108 108),Z2434,Z2434⟩,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3331,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z934,Z4322,Z934,Z934⟩,⟨Z1824,Z7027,Z1824,Z1824⟩,Z2653⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3602,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4552,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u72 Z2055 72),(R (R Z7250 u44 44) u108 108),(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R Z2776 u38 38)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3825,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1428 91),Z5085,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2329,(R (R Z7648 u24 24) u88 88),Z2329,Z2329⟩,(R u57 Z2926 57)⟩,⟨⟨(R u80 Z751 80),Z4146,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u27 Z1565 27),Z6769,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2490 57),Z7784,(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R u128 Z3187 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3385,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z989,Z4362,Z989,Z989⟩,⟨Z1867,Z7089,Z1867,Z1867⟩,Z2675⟩,⟨⟨(R u65 Z443 65),Z3644,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1200 u85 85),Z4604,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2124,(R (R Z7332 u24 24) u88 88),Z2124,Z2124⟩,(R Z2805 u102 102)⟩,⟨⟨(R Z640 u5 5),Z3863,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1500,Z5151,Z1500,Z1500⟩,⟨Z2362,(R (R (R (R Z7667 u24 24) u44 44) u88 88) u108 108),Z2362,Z2362⟩,(R u57 Z2953 57)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4182,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6835,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2558,(R (R Z7824 u44 44) u108 108),Z2558,Z2558⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3447,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1036 u88 88),Z4432,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1899 101),Z7133,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2692⟩,⟨⟨Z492,Z3713,Z492,Z492⟩,⟨(R Z1356 u89 89),Z4664,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R Z2167 u108 108),(R (R Z7363 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,Z2849⟩,⟨⟨Z688,Z3915,Z688,Z688⟩,⟨Z1516,Z5353,Z1516,Z1516⟩,⟨Z2392,Z7693,Z2392,Z2392⟩,(R (R Z3074 u59 59) u64 64)⟩,⟨⟨Z883,Z4224,Z883,Z883⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6911,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2584,(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3312 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,Z4272,Z921,Z921⟩,⟨Z1791,(R (R Z6985 u44 44) u108 108),Z1791,Z1791⟩,Z2639⟩,⟨⟨(R u72 Z287 72),Z3566,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u21 Z1104 21),Z4506,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1997 101),(R (R Z7228 u24 24) u88 88),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u101 Z2738 101)⟩,⟨⟨(R u91 Z554 91),Z3783,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1399 27),Z4732,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2294 37),(R (R Z7546 u44 44) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u128 Z2890 128)⟩,⟨⟨Z715,Z4122,Z715,Z715⟩,⟨Z1545,Z5587,Z1545,Z1545⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z7760,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z945 27),Z4332,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1831,Z7042,Z1831,Z1831⟩,Z2657⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3616,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u21 Z1162 21),Z4568,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u57 Z2067 57),Z7268,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2781⟩,⟨⟨(R u80 Z602 80),Z3832,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1447,Z5091,Z1447,Z1447⟩,⟨Z2335,(R (R (R (R Z7653 u24 24) u44 44) u88 88) u108 108),Z2335,Z2335⟩,(R u121 Z2933 121)⟩,⟨⟨(R u80 Z755 80),Z4154,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1580 91),(R (R Z6799 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2523 121),Z7794,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3194⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3415,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1005,Z4376,Z1005,Z1005⟩,⟨(R u37 Z1878 37),(R (R (R (R Z7111 u24 24) u44 44) u88 88) u108 108),(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z2680⟩,⟨⟨Z460,Z3663,Z460,Z460⟩,⟨(R Z1330 u25 25),Z4620,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2137,(R (R (R (R Z7336 u24 24) u44 44) u88 88) u108 108),Z2137,Z2137⟩,Z2813⟩,⟨⟨Z665,Z3873,Z665,Z665⟩,⟨Z1504,Z5171,Z1504,Z1504⟩,⟨Z2374,(R (R (R (R Z7671 u24 24) u44 44) u88 88) u108 108),Z2374,Z2374⟩,(R u121 Z2973 121)⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4190,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u80 Z1635 80),(R (R Z6856 u44 44) u108 108),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2568,(R (R Z7830 u44 44) u108 108),Z2568,Z2568⟩,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z161,Z3465,Z161,Z161⟩,⟨(R Z1041 u88 88),Z4448,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R u101 Z1904 101) u102 102),Z7146,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,Z2696⟩,⟨⟨Z501,Z3721,Z501,Z501⟩,⟨(R u27 Z1365 27),Z4678,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7378 u44 44) u108 108),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,Z2854⟩,⟨⟨(R u80 Z698 80),Z4060,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1520,Z5380,Z1520,Z1520⟩,⟨Z2409,(R (R Z7712 u44 44) u108 108),Z2409,Z2409⟩,(R u128 Z3089 128)⟩,⟨⟨Z896,Z4232,Z896,Z896⟩,⟨(R Z1733 u38 38),(R (R Z6925 u44 44) u108 108),(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2588,(R u128 Z3296 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3301 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z906,Z4246,Z906,Z906⟩,⟨Z1753,(R (R Z6952 u44 44) u108 108),Z1753,Z1753⟩,Z2593⟩,⟨⟨(R u72 Z185 72),Z3509,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u21 Z1055 21),Z4470,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u37 Z1969 37),Z7159,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u37 Z2706 37)⟩,⟨⟨Z509,Z3746,Z509,Z509⟩,⟨(R u91 Z1379 91),Z4688,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7502 u24 24) u88 88),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z2860⟩,⟨⟨Z703,Z4076,Z703,Z703⟩,⟨Z1532,Z5431,Z1532,Z1532⟩,⟨Z2421,Z7719,Z2421,Z2421⟩,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3317,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z927,Z4292,Z927,Z927⟩,⟨Z1814,Z7010,Z1814,Z1814⟩,(R Z2646 u123 123)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3575,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1138,Z4528,Z1138,Z1138⟩,⟨Z2019,(R (R Z7234 u24 24) u88 88),Z2019,Z2019⟩,Z2755⟩,⟨⟨Z567,Z3792,Z567,Z567⟩,⟨(R u27 Z1404 27),Z5075,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2311 101),(R (R Z7637 u24 24) u88 88),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u128 Z2899 128)⟩,⟨⟨Z735,Z4132,Z735,Z735⟩,⟨Z1551,(R (R Z6719 u24 24) u88 88),Z1551,Z1551⟩,⟨(R u128 Z2469 128),Z7771,(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3178⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3373,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z971 91),Z4346,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1848,Z7057,Z1848,Z1848⟩,Z2662⟩,⟨⟨(R u1 Z415 1),Z3632,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1193,Z4580,Z1193,Z1193⟩,⟨(R u121 Z2100 121),(R (R Z7276 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2792⟩,⟨⟨Z618,Z3841,Z618,Z618⟩,⟨Z1483,Z5116,Z1483,Z1483⟩,⟨Z2345,(R (R Z7658 u24 24) u88 88),Z2345,Z2345⟩,Z2946⟩,⟨⟨Z765,Z4166,Z765,Z765⟩,⟨(R u91 Z1592 91),(R (R Z6823 u24 24) u88 88),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2541,(R (R Z7801 u44 44) u108 108),Z2541,Z2541⟩,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3436,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1018,Z4398,Z1018,Z1018⟩,⟨(R u37 Z1885 37),(R (R Z7116 u24 24) u88 88),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2685⟩,⟨⟨Z475,Z3689,Z475,Z475⟩,⟨Z1348,Z4640,Z1348,Z1348⟩,⟨Z2160,(R (R Z7341 u24 24) u88 88),Z2160,Z2160⟩,Z2829⟩,⟨⟨Z671,Z3880,Z671,Z671⟩,⟨Z1509,Z5190,Z1509,Z1509⟩,⟨(R Z2381 u102 102),(R (R Z7678 u24 24) u88 88),(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4202,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6867 u44 44) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2577,(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u128 Z3305 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z910,Z4254,Z910,Z910⟩,⟨Z1762,(R (R (R (R Z6975 u24 24) u44 44) u88 88) u108 108),Z1762,Z1762⟩,(R Z2618 u59 59)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3517,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4486,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1973 37),(R (R Z7176 u24 24) u88 88),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u37 Z2714 37)⟩,⟨⟨(R u27 Z518 27),Z3758,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1388 91),Z4700,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2276,(R (R Z7506 u24 24) u88 88),Z2276,Z2276⟩,(R Z2880 u64 64)⟩,⟨⟨(R u80 Z708 80),Z4096,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1536,Z5452,Z1536,Z1536⟩,⟨Z2431,(R (R Z7748 u44 44) u108 108),Z2431,Z2431⟩,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3325,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z931,Z4308,Z931,Z931⟩,⟨Z1819,(R (R Z7018 u44 44) u108 108),Z1819,Z1819⟩,Z2650⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3591,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4540,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R (R Z2034 u8 8) u38 38),Z7242,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,Z2768⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3816,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1424 91),Z5081,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2320 101),(R (R (R (R Z7645 u24 24) u44 44) u88 88) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z2917 57)⟩,⟨⟨Z744,Z4140,Z744,Z744⟩,⟨(R u27 Z1559 27),(R (R Z6752 u24 24) u88 88),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u80 Z2476 80),(R (R Z7778 u44 44) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3380,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z980 91),Z4355,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1860,Z7065,Z1860,Z1860⟩,Z2666⟩,⟨⟨(R u65 Z434 65),Z3639,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4596,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2112,Z7290,Z2112,Z2112⟩,(R Z2802 u102 102)⟩,⟨⟨Z628,Z3860,Z628,Z628⟩,⟨(R Z1496 u89 89),Z5136,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R Z2353 u38 38),(R (R Z7663 u24 24) u88 88),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4176,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1606,(R (R Z6827 u24 24) u88 88),Z1606,Z1606⟩,⟨Z2554,(R (R Z7819 u44 44) u108 108),Z2554,Z2554⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3443,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1030,Z4416,Z1030,Z1030⟩,⟨(R u101 Z1896 101),(R (R Z7130 u44 44) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2689⟩,⟨⟨Z488,Z3694,Z488,Z488⟩,⟨Z1353,Z4652,Z1353,Z1353⟩,⟨(R Z2164 u108 108),(R (R Z7355 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z2841⟩,⟨⟨Z679,Z3884,Z679,Z679⟩,⟨Z1513,Z5323,Z1513,Z1513⟩,⟨Z2386,(R (R Z7683 u24 24) u88 88),Z2386,Z2386⟩,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z866 65),Z4212,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6905 u24 24) u88 88),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2581,Z3257⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z3309 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z916,Z4264,Z916,Z916⟩,⟨Z1786,(R (R Z6979 u24 24) u88 88),Z1786,Z1786⟩,Z2626⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3525,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1101 21),Z4496,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1987 101),(R (R Z7203 u24 24) u88 88),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u101 Z2729 101)⟩,⟨⟨(R u91 Z544 91),Z3775,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1395 27),Z4716,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2285 37),(R (R Z7515 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z2886⟩,⟨⟨(R u80 Z712 80),Z4112,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1540,Z5493,Z1540,Z1540⟩,⟨Z2435,Z7755,Z2435,Z2435⟩,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3337,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,Z4324,Z935,Z935⟩,⟨Z1825,Z7034,Z1825,Z1825⟩,Z2654⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3613,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1147 u88 88),Z4556,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u72 Z2056 72),Z7253,(R u72 Z2056 72),(R u72 Z2056 72)⟩,(R Z2777 u38 38)⟩,⟨⟨(R u80 Z592 80),Z3828,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1429 91),Z5086,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2330,(R (R Z7649 u24 24) u88 88),Z2330,Z2330⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u80 Z752 80),Z4148,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u27 Z1570 27),(R (R Z6772 u44 44) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2499 57),Z7787,(R u57 Z2499 57),(R u57 Z2499 57)⟩,(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3388,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z992,Z4364,Z992,Z992⟩,⟨(R Z1868 u108 108),(R (R Z7108 u24 24) u88 88),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2676⟩,⟨⟨(R u65 Z450 65),Z3645,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1307,Z4608,Z1307,Z1307⟩,⟨Z2134,(R (R Z7333 u24 24) u88 88),Z2134,Z2134⟩,Z2806⟩,⟨⟨(R Z643 u5 5),Z3864,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1501,Z5153,Z1501,Z1501⟩,⟨Z2367,(R (R (R (R Z7668 u24 24) u44 44) u88 88) u108 108),Z2367,Z2367⟩,(R u57 Z2954 57)⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4184,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6841 u44 44) u108 108),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2559,(R (R Z7825 u44 44) u108 108),Z2559,Z2559⟩,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3449,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1037 u88 88),Z4436,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1901 101),Z7134,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2693⟩,⟨⟨Z495,Z3716,Z495,Z495⟩,⟨(R Z1357 u89 89),Z4668,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2168,(R (R Z7370 u44 44) u108 108),Z2168,Z2168⟩,Z2850⟩,⟨⟨Z689,Z4050,Z689,Z689⟩,⟨Z1517,Z5363,Z1517,Z1517⟩,⟨Z2401,(R (R Z7698 u44 44) u108 108),Z2401,Z2401⟩,(R (R (R Z3075 u44 44) u59 59) u64 64)⟩,⟨⟨Z884,Z4226,Z884,Z884⟩,⟨Z1712,(R (R Z6920 u24 24) u88 88),Z1712,Z1712⟩,Z2585,(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3313 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,Z4276,Z922,Z922⟩,⟨Z1799,Z6986,Z1799,Z1799⟩,(R Z2641 u123 123)⟩,⟨⟨(R Z298 u102 102),Z3569,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u21 Z1105 21),Z4508,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1998 101),(R (R Z7230 u24 24) u88 88),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u101 Z2740 101)⟩,⟨⟨(R u91 Z557 91),Z3784,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1400 27),Z4988,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2296 37),(R (R Z7547 u44 44) u108 108),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z2891⟩,⟨⟨Z716,Z4124,Z716,Z716⟩,⟨Z1546,Z5596,Z1546,Z1546⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z7763,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3155⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z947 27),Z4334,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1834,Z7048,Z1834,Z1834⟩,Z2658⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3617,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u21 Z1164 21),Z4572,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u57 Z2076 57),(R (R Z7272 u44 44) u108 108),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z2783⟩,⟨⟨(R u80 Z603 80),Z3833,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1450,Z5092,Z1450,Z1450⟩,⟨Z2336,(R (R Z7654 u24 24) u88 88),Z2336,Z2336⟩,(R u121 Z2939 121)⟩,⟨⟨(R u80 Z757 80),Z4156,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1584 91),(R (R Z6819 u24 24) u88 88),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2525 121),(R (R Z7797 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3417,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1009,Z4380,Z1009,Z1009⟩,⟨(R u37 Z1879 37),(R (R Z7112 u24 24) u88 88),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2681⟩,⟨⟨Z463,Z3665,Z463,Z463⟩,⟨(R Z1331 u25 25),Z4624,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R Z2140 u44 44),(R (R Z7337 u24 24) u88 88),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z2815⟩,⟨⟨Z666,Z3874,Z666,Z666⟩,⟨Z1505,Z5177,Z1505,Z1505⟩,⟨(R Z2376 u102 102),(R (R Z7673 u24 24) u88 88),(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4192,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z6863 u44 44) u108 108),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨Z2570,Z7837,Z2570,Z2570⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3489,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1043 21),Z4452,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u37 Z1959 37),(R (R Z7152 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2698⟩,⟨⟨Z504,Z3722,Z504,Z504⟩,⟨(R u27 Z1371 27),Z4680,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2207,(R (R Z7379 u44 44) u108 108),Z2207,Z2207⟩,Z2855⟩,⟨⟨(R u80 Z699 80),Z4062,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1525,Z5383,Z1525,Z1525⟩,⟨Z2414,(R (R Z7713 u44 44) u108 108),Z2414,Z2414⟩,Z3093⟩,⟨⟨Z898,Z4238,Z898,Z898⟩,⟨(R Z1734 u38 38),Z6926,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2589,(R u128 Z3297 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z3302 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z907,Z4248,Z907,Z907⟩,⟨(R Z1759 u102 102),(R (R Z6971 u24 24) u88 88),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2594⟩,⟨⟨(R u72 Z186 72),Z3510,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4472,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1970 37),Z7160,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u37 Z2708 37)⟩,⟨⟨Z510,Z3749,Z510,Z510⟩,⟨(R u91 Z1380 91),Z4690,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7503 u24 24) u88 88),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z2862⟩,⟨⟨Z704,Z4080,Z704,Z704⟩,⟨Z1533,Z5432,Z1533,Z1533⟩,⟨Z2427,(R (R Z7734 u44 44) u108 108),Z2427,Z2427⟩,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3319,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z928,Z4296,Z928,Z928⟩,⟨Z1815,Z7012,Z1815,Z1815⟩,Z2647⟩,⟨⟨(R u72 Z334 72),Z3577,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1139,Z4530,Z1139,Z1139⟩,⟨Z2028,(R (R Z7235 u24 24) u88 88),Z2028,Z2028⟩,Z2758⟩,⟨⟨Z579,Z3810,Z579,Z579⟩,⟨(R u91 Z1421 91),Z5076,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2313 101),(R (R Z7638 u24 24) u88 88),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u128 Z2902 128)⟩,⟨⟨Z738,Z4134,Z738,Z738⟩,⟨Z1552,(R (R Z6724 u44 44) u108 108),Z1552,Z1552⟩,⟨(R u80 Z2470 80),Z7774,(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3375,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z973 91),Z4348,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1850,Z7060,Z1850,Z1850⟩,Z2663⟩,⟨⟨(R u1 Z417 1),Z3633,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1194,Z4584,Z1194,Z1194⟩,⟨(R u121 Z2102 121),Z7279,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2794⟩,⟨⟨Z619,Z3854,Z619,Z619⟩,⟨Z1489,Z5117,Z1489,Z1489⟩,⟨Z2348,(R (R (R (R Z7660 u24 24) u44 44) u88 88) u108 108),Z2348,Z2348⟩,(R u57 Z2947 57)⟩,⟨⟨Z770,Z4168,Z770,Z770⟩,⟨(R u91 Z1596 91),(R (R Z6824 u24 24) u88 88),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2547,Z7810,Z2547,Z2547⟩,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3437,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1019,Z4400,Z1019,Z1019⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7118,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2686⟩,⟨⟨Z478,Z3690,Z478,Z478⟩,⟨Z1350,Z4644,Z1350,Z1350⟩,⟨Z2161,Z7343,Z2161,Z2161⟩,Z2833⟩,⟨⟨Z676,Z3881,Z676,Z676⟩,⟨Z1510,Z5214,Z1510,Z1510⟩,⟨Z2382,(R (R Z7679 u24 24) u88 88),Z2382,Z2382⟩,(R u121 Z2979 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4206,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6889 u24 24) u88 88),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2578,(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3306 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z911,Z4256,Z911,Z911⟩,⟨(R Z1763 u102 102),(R (R Z6976 u24 24) u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R Z2619 u59 59)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3519,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4488,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1974 37),Z7177,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u27 Z520 27),Z3760,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u91 Z1390 91),Z4704,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2278 37),(R (R Z7507 u24 24) u88 88),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R (R Z2881 u24 24) u64 64)⟩,⟨⟨(R u80 Z709 80),Z4098,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1537,Z5462,Z1537,Z1537⟩,⟨Z2432,(R (R Z7750 u44 44) u108 108),Z2432,Z2432⟩,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3326,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,Z4312,Z932,Z932⟩,⟨Z1821,Z7022,Z1821,Z1821⟩,Z2651⟩,⟨⟨(R u72 Z383 72),Z3595,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4544,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R (R Z2035 u8 8) u38 38),Z7244,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z2771⟩,⟨⟨(R Z589 u44 44),Z3823,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1425 91),Z5082,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2322 101),(R (R Z7646 u24 24) u88 88),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z2923 57)⟩,⟨⟨(R Z747 u16 16),Z4142,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1560 27),Z6761,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z7779 u44 44) u108 108),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3382,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z982 91),Z4358,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1865 u108 108),(R (R Z7083 u24 24) u88 88),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2667⟩,⟨⟨(R u65 Z437 65),Z3641,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4598,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2117,(R (R Z7308 u24 24) u88 88),Z2117,Z2117⟩,(R Z2803 u102 102)⟩,⟨⟨Z634,Z3861,Z634,Z634⟩,⟨(R (R Z1498 u85 85) u89 89),Z5146,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R Z2354 u38 38),(R (R Z7664 u24 24) u88 88),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u80 Z810 80),Z4178,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6829,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2556,(R (R Z7820 u44 44) u108 108),Z2556,Z2556⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3445,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1031,Z4424,Z1031,Z1031⟩,⟨(R u101 Z1897 101),Z7131,(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2690⟩,⟨⟨Z489,Z3696,Z489,Z489⟩,⟨(R Z1354 u89 89),Z4656,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R Z2165 u108 108),Z7356,(R Z2165 u108 108),(R Z2165 u108 108)⟩,Z2845⟩,⟨⟨Z680,Z3885,Z680,Z680⟩,⟨Z1514,Z5341,Z1514,Z1514⟩,⟨Z2388,(R (R Z7685 u24 24) u88 88),Z2388,Z2388⟩,Z3052⟩,⟨⟨(R u65 Z872 65),Z4216,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6906,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2582,(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3310 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z918,Z4268,Z918,Z918⟩,⟨Z1787,(R (R Z6980 u24 24) u88 88),Z1787,Z1787⟩,Z2630⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3539,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1102 21),Z4502,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1995 101),Z7204,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u101 Z2732 101)⟩,⟨⟨(R u91 Z548 91),Z3776,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1397 27),Z4724,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2290 37),(R (R Z7532 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u128 Z2887 128)⟩,⟨⟨(R u80 Z713 80),Z4116,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1543,Z5495,Z1543,Z1543⟩,⟨Z2437,Z7756,Z2437,Z2437⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z35,Z3339,Z35,Z35⟩,⟨Z936,Z4326,Z936,Z936⟩,⟨Z1828,Z7039,Z1828,Z1828⟩,Z2655⟩,⟨⟨(R u72 Z392 72),Z3614,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1148,Z4560,Z1148,Z1148⟩,⟨(R u72 Z2057 72),Z7254,(R u72 Z2057 72),(R u72 Z2057 72)⟩,(R Z2778 u38 38)⟩,⟨⟨Z593,Z3829,Z593,Z593⟩,⟨(R u91 Z1430 91),Z5089,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2332,(R (R Z7650 u24 24) u88 88),Z2332,Z2332⟩,(R u121 Z2931 121)⟩,⟨⟨(R u80 Z753 80),Z4150,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u27 Z1571 27),Z6774,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2516 121),Z7789,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3192⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3390,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,Z4366,Z999,Z999⟩,⟨(R Z1869 u108 108),(R (R Z7109 u24 24) u88 88),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2677⟩,⟨⟨(R Z455 u89 89),Z3651,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1324,Z4612,Z1324,Z1324⟩,⟨Z2135,(R (R Z7334 u24 24) u88 88),Z2135,Z2135⟩,Z2807⟩,⟨⟨(R Z644 u5 5),Z3866,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1502,Z5154,Z1502,Z1502⟩,⟨Z2368,(R (R (R (R Z7669 u24 24) u44 44) u88 88) u108 108),Z2368,Z2368⟩,(R u57 Z2955 57)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4186,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z6849 u44 44) u108 108),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2560,(R (R Z7827 u44 44) u108 108),Z2560,Z2560⟩,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3462,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1038 u88 88),Z4444,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u101 Z1902 101),(R (R Z7138 u44 44) u108 108),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2694⟩,⟨⟨Z497,Z3718,Z497,Z497⟩,⟨(R Z1358 u89 89),Z4672,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R Z2169 u108 108),Z7371,(R Z2169 u108 108),(R Z2169 u108 108)⟩,Z2852⟩,⟨⟨Z690,Z4052,Z690,Z690⟩,⟨Z1518,Z5373,Z1518,Z1518⟩,⟨Z2403,Z7703,Z2403,Z2403⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨Z887,Z4228,Z887,Z887⟩,⟨Z1726,Z6921,Z1726,Z1726⟩,Z2586,(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3314 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,Z4280,Z924,Z924⟩,⟨Z1801,(R (R Z6994 u44 44) u108 108),Z1801,Z1801⟩,(R Z2642 u123 123)⟩,⟨⟨Z300,Z3570,Z300,Z300⟩,⟨Z1112,Z4516,Z1112,Z1112⟩,⟨(R u101 Z1999 101),(R (R (R (R Z7231 u24 24) u44 44) u88 88) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R Z2748 u85 85)⟩,⟨⟨(R u91 Z558 91),Z3786,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1401 27),Z5065,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2304 101),(R (R Z7548 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u128 Z2893 128)⟩,⟨⟨Z717,Z4126,Z717,Z717⟩,⟨Z1547,Z5606,Z1547,Z1547⟩,⟨Z2463,Z7764,Z2463,Z2463⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3353,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z954 27),Z4336,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1837,Z7049,Z1837,Z1837⟩,Z2659⟩,⟨⟨Z406,Z3618,Z406,Z406⟩,⟨Z1167,Z4574,Z1167,Z1167⟩,⟨(R u57 Z2083 57),(R (R Z7273 u44 44) u108 108),(R u57 Z2083 57),(R u57 Z2083 57)⟩,Z2784⟩,⟨⟨Z605,Z3835,Z605,Z605⟩,⟨(R u21 Z1455 21),Z5100,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2339,(R (R Z7655 u24 24) u88 88),Z2339,Z2339⟩,(R u121 Z2940 121)⟩,⟨⟨(R u80 Z758 80),Z4160,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1586 91),(R (R Z6820 u24 24) u88 88),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2529 121),(R (R Z7798 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3432,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1011 u24 24),Z4384,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u37 Z1880 37),(R (R Z7113 u24 24) u88 88),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2682⟩,⟨⟨Z466,Z3666,Z466,Z466⟩,⟨Z1344,Z4628,Z1344,Z1344⟩,⟨Z2148,(R (R Z7338 u24 24) u88 88),Z2148,Z2148⟩,Z2819⟩,⟨⟨Z668,Z3875,Z668,Z668⟩,⟨Z1506,Z5179,Z1506,Z1506⟩,⟨(R Z2377 u102 102),(R (R Z7674 u24 24) u88 88),(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4194,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u80 Z1644 80),(R (R Z6864 u44 44) u108 108),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2571,Z7840,Z2571,Z2571⟩,(R u128 Z3240 128)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3491,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 Z1044 21),Z4456,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1960 37),(R (R Z7153 u44 44) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2699⟩,⟨⟨Z506,Z3724,Z506,Z506⟩,⟨(R u27 Z1372 27),Z4682,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2211,(R (R Z7380 u44 44) u108 108),Z2211,Z2211⟩,Z2856⟩,⟨⟨(R u80 Z700 80),Z4064,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1527,Z5388,Z1527,Z1527⟩,⟨Z2415,(R (R Z7714 u44 44) u108 108),Z2415,Z2415⟩,(R u128 Z3096 128)⟩,⟨⟨Z901,Z4240,Z901,Z901⟩,⟨(R Z1735 u38 38),Z6927,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2590,(R u128 Z3298 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 Z3303 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z908,Z4250,Z908,Z908⟩,⟨(R Z1760 u102 102),(R (R Z6973 u24 24) u88 88),(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2600⟩,⟨⟨Z191,Z3512,Z191,Z191⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4476,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1971 37),Z7165,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z511,Z3750,Z511,Z511⟩,⟨(R u91 Z1381 91),Z4692,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7504 u24 24) u88 88),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,Z2865⟩,⟨⟨Z706,Z4084,Z706,Z706⟩,⟨Z1534,Z5441,Z1534,Z1534⟩,⟨Z2429,(R (R Z7741 u44 44) u108 108),Z2429,Z2429⟩,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3321,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z929,Z4300,Z929,Z929⟩,⟨Z1817,(R (R Z7016 u44 44) u108 108),Z1817,Z1817⟩,Z2648⟩,⟨⟨Z352,Z3579,Z352,Z352⟩,⟨Z1140,Z4532,Z1140,Z1140⟩,⟨(R Z2032 u38 38),(R (R Z7236 u24 24) u88 88),(R Z2032 u38 38),(R Z2032 u38 38)⟩,Z2764⟩,⟨⟨(R Z586 u16 16),Z3811,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1422 91),Z5078,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2316 101),(R (R Z7643 u24 24) u88 88),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z2908 u88 88)⟩,⟨⟨Z739,Z4136,Z739,Z739⟩,⟨(R u27 Z1554 27),(R (R Z6736 u24 24) u88 88),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R (R Z7776 u44 44) u108 108),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3376,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z977 91),Z4350,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1854,(R (R Z7061 u44 44) u108 108),Z1854,Z1854⟩,Z2664⟩,⟨⟨(R u1 Z424 1),Z3635,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4588,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u121 Z2106 121),Z7283,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2797⟩,⟨⟨Z621,Z3858,Z621,Z621⟩,⟨(R (R Z1494 u85 85) u89 89),Z5125,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R Z2350 u38 38),(R (R Z7661 u24 24) u88 88),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u57 Z2948 57)⟩,⟨⟨Z776,Z4170,Z776,Z776⟩,⟨(R u91 Z1597 91),(R (R Z6825 u24 24) u88 88),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2548,Z7813,Z2548,Z2548⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3439,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1025,Z4408,Z1025,Z1025⟩,⟨(R u101 Z1894 101),(R (R Z7121 u44 44) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2687⟩,⟨⟨Z480,Z3691,Z480,Z480⟩,⟨Z1351,Z4648,Z1351,Z1351⟩,⟨Z2162,(R (R Z7346 u44 44) u108 108),Z2162,Z2162⟩,Z2837⟩,⟨⟨Z677,Z3882,Z677,Z677⟩,⟨Z1511,Z5215,Z1511,Z1511⟩,⟨Z2383,(R (R Z7680 u24 24) u88 88),Z2383,Z2383⟩,(R u121 Z2980 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4208,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6890,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2579,Z3251⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3307 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z913,Z4258,Z913,Z913⟩,⟨Z1765,(R (R Z6977 u24 24) u88 88),Z1765,Z1765⟩,Z2621⟩,⟨⟨Z247,Z3521,Z247,Z247⟩,⟨Z1095,Z4490,Z1095,Z1095⟩,⟨(R u101 Z1985 101),(R (R Z7181 u44 44) u108 108),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u27 Z522 27),Z3762,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4710,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u37 Z2281 37),(R (R Z7509 u24 24) u88 88),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R (R Z2884 u24 24) u64 64)⟩,⟨⟨(R u80 Z710 80),Z4100,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1538,Z5481,Z1538,Z1538⟩,⟨Z2433,(R (R Z7751 u44 44) u108 108),Z2433,Z2433⟩,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3327,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z933,Z4320,Z933,Z933⟩,⟨Z1822,Z7023,Z1822,Z1822⟩,Z2652⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3596,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4548,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R (R Z2037 u8 8) u38 38),Z7246,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R Z2774 u38 38)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3824,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1427 91),Z5084,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2325,(R (R Z7647 u24 24) u88 88),Z2325,Z2325⟩,(R u57 Z2924 57)⟩,⟨⟨(R Z749 u16 16),Z4144,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u27 Z1564 27),(R (R Z6767 u24 24) u88 88),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R Z7780 u44 44) u108 108),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3384,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z985,Z4360,Z985,Z985⟩,⟨(R Z1866 u108 108),(R (R Z7088 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2674⟩,⟨⟨(R u65 Z441 65),Z3642,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1199 u88 88),Z4600,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2122,(R (R Z7313 u44 44) u108 108),Z2122,Z2122⟩,(R Z2804 u102 102)⟩,⟨⟨Z637,Z3862,Z637,Z637⟩,⟨(R (R Z1499 u85 85) u89 89),Z5148,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2356,(R (R Z7665 u24 24) u88 88),Z2356,Z2356⟩,(R u57 Z2952 57)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4180,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6832 u44 44) u108 108),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2557,(R (R Z7823 u44 44) u108 108),Z2557,Z2557⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3446,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1035,Z4428,Z1035,Z1035⟩,⟨(R u101 Z1898 101),Z7132,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2691⟩,⟨⟨Z491,Z3708,Z491,Z491⟩,⟨(R Z1355 u89 89),Z4660,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2166 u108 108),Z7359,(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z2847⟩,⟨⟨Z681,Z3886,Z681,Z681⟩,⟨Z1515,Z5342,Z1515,Z1515⟩,⟨Z2389,(R (R Z7690 u44 44) u108 108),Z2389,Z2389⟩,(R (R (R Z3073 u44 44) u59 59) u64 64)⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4220,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6910 u44 44) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2583,(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3311 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z920,Z4270,Z920,Z920⟩,⟨Z1788,Z6983,Z1788,Z1788⟩,Z2632⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3564,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1103 21),Z4504,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1996 101),(R (R Z7208 u44 44) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u101 Z2734 101)⟩,⟨⟨(R u91 Z550 91),Z3780,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1398 27),Z4728,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2291 37),(R (R Z7539 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z2888⟩,⟨⟨Z714,Z4120,Z714,Z714⟩,⟨Z1544,Z5499,Z1544,Z1544⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z7759,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3341,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z941 27),Z4328,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1830,(R (R Z7041 u24 24) u88 88),Z1830,Z1830⟩,Z2656⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3615,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u21 Z1160 21),Z4564,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2058 u102 102),(R (R Z7265 u44 44) u108 108),(R Z2058 u102 102),(R Z2058 u102 102)⟩,(R Z2779 u38 38)⟩,⟨⟨(R u80 Z596 80),Z3830,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1446,Z5090,Z1446,Z1446⟩,⟨Z2333,(R (R Z7652 u24 24) u88 88),Z2333,Z2333⟩,(R u121 Z2932 121)⟩,⟨⟨(R u80 Z754 80),Z4152,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u27 Z1572 27),(R (R Z6794 u24 24) u88 88),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2519 121),Z7792,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3193⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3403,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1003,Z4372,Z1003,Z1003⟩,⟨(R Z1870 u108 108),(R (R Z7110 u24 24) u88 88),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2679⟩,⟨⟨Z459,Z3661,Z459,Z459⟩,⟨(R Z1329 u25 25),Z4616,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2136,(R (R Z7335 u24 24) u88 88),Z2136,Z2136⟩,Z2811⟩,⟨⟨Z647,Z3868,Z647,Z647⟩,⟨Z1503,Z5165,Z1503,Z1503⟩,⟨Z2371,(R (R (R (R Z7670 u24 24) u44 44) u88 88) u108 108),Z2371,Z2371⟩,(R u57 Z2956 57)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4188,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6850,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2563,(R (R Z7828 u44 44) u108 108),Z2563,Z2563⟩,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨Z141,Z3463,Z141,Z141⟩,⟨(R Z1040 u88 88),Z4446,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1903 101),(R (R Z7145 u44 44) u108 108),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2695⟩,⟨⟨Z498,Z3719,Z498,Z498⟩,⟨(R u27 Z1363 27),Z4676,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2170,(R (R Z7377 u44 44) u108 108),Z2170,Z2170⟩,Z2853⟩,⟨⟨Z691,Z4058,Z691,Z691⟩,⟨Z1519,Z5376,Z1519,Z1519⟩,⟨Z2404,(R (R Z7705 u44 44) u108 108),Z2404,Z2404⟩,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨Z894,Z4230,Z894,Z894⟩,⟨Z1732,Z6924,Z1732,Z1732⟩,Z2587,(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 Z3315 128),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z925,Z4284,Z925,Z925⟩,⟨Z1812,(R (R Z7002 u44 44) u108 108),Z1812,Z1812⟩,(R Z2644 u123 123)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3572,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1114,Z4520,Z1114,Z1114⟩,⟨(R u101 Z2000 101),(R (R Z7232 u24 24) u88 88),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2753⟩,⟨⟨Z560,Z3787,Z560,Z560⟩,⟨(R u27 Z1402 27),Z5066,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2307 101),(R (R Z7549 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u128 Z2896 128)⟩,⟨⟨Z722,Z4128,Z722,Z722⟩,⟨Z1549,Z5661,Z1549,Z1549⟩,⟨(R u128 Z2464 128),Z7766,(R u128 Z2464 128),(R u128 Z2464 128)⟩,Z3166⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3359,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z964 91),Z4342,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1845,Z7050,Z1845,Z1845⟩,Z2660⟩,⟨⟨(R u1 Z408 1),Z3619,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1168,Z4576,Z1168,Z1168⟩,⟨(R u121 Z2093 121),(R (R Z7274 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2788⟩,⟨⟨(R u80 Z608 80),Z3839,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1470 u25 25),Z5103,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2341,(R (R Z7656 u24 24) u88 88),Z2341,Z2341⟩,(R u121 Z2942 121)⟩,⟨⟨(R u80 Z759 80),Z4162,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1590 91),(R (R Z6821 u24 24) u88 88),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2532 121),(R (R Z7799 u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3433,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1014 u24 24),Z4388,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u37 Z1882 37),(R (R Z7114 u24 24) u88 88),(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2683⟩,⟨⟨Z471,Z3668,Z471,Z471⟩,⟨Z1345,Z4635,Z1345,Z1345⟩,⟨Z2150,(R (R Z7339 u24 24) u88 88),Z2150,Z2150⟩,Z2824⟩,⟨⟨Z669,Z3876,Z669,Z669⟩,⟨Z1507,Z5180,Z1507,Z1507⟩,⟨(R Z2379 u102 102),(R (R Z7675 u24 24) u88 88),(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u80 Z826 80),Z4198,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z6865 u44 44) u108 108),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨Z2573,Z7843,Z2573,Z2573⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3495,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 Z1046 21),Z4460,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z1961 37),(R (R Z7154 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2700⟩,⟨⟨Z507,Z3742,Z507,Z507⟩,⟨(R u27 Z1374 27),Z4684,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2214,(R (R Z7381 u44 44) u108 108),Z2214,Z2214⟩,Z2857⟩,⟨⟨(R u80 Z701 80),Z4068,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1529,Z5401,Z1529,Z1529⟩,⟨Z2418,(R (R Z7715 u44 44) u108 108),Z2418,Z2418⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z904,Z4242,Z904,Z904⟩,⟨(R Z1737 u38 38),(R (R Z6947 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2591,(R u128 Z3299 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31197 ok31197)
