import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s18668 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7231862342004387381256) (lf 57349) (lf 57349)) (node (lf 101716705222821) (lf 8707863110767084290118) (lf 101716705222821) (lf 101716705222821)) (lf 131956429430984) (lf 3162383)) (node (node (lf 147337511141389) (lf 81373390077966) (lf 147337511141389) (lf 147337511141389)) (lf 855780697969049742) (lf 15101206689) (lf 3342673)) (node (node (lf 10805780631) (lf 130851816718356) (lf 10805780631) (lf 10805780631)) (lf 12953526453) (lf 13503584177088541573166) (lf 92369446043676)) (node (node (lf 10625756950164884652056) (lf 8191237171017337569328) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 141300197728417) (lf 17114816699) (lf 131955757547606))) (node (node (node (lf 2483101701) (lf 130851011411976) (lf 2483101701) (lf 2483101701)) (node (lf 3288702989) (lf 129757271130206) (lf 3288702989) (lf 3288702989)) (lf 14295916741) (lf 3440927)) (node (node (lf 1543675923) (lf 7674728318260832927758) (lf 1543675923) (lf 1543675923)) (lf 97318524526761) (lf 59930162274341) (lf 3457381)) (node (node (lf 12483543196) (lf 108862389141536) (lf 12483543196) (lf 12483543196)) (lf 35738222026797) (lf 141303419363565) (lf 139648580960286)) (node (node (lf 1335331) (lf 8781650074967428808752) (lf 1335331) (lf 1335331)) (lf 11953868501719538221060) (lf 1153061709118554302) (lf 8412490009113151242280))) (node (node (node (lf 13221666949) (lf 96766418878476) (lf 13221666949) (lf 13221666949)) (lf 103915728511141) (lf 15101239497) (lf 3326251)) (node (node (lf 99516071190675) (lf 1163278) (lf 99516071190675) (lf 99516071190675)) (lf 31339638464533) (lf 61029808365639) (lf 3309935)) (node (node (lf 103914654638221) (lf 103365099356196) (lf 103914654638221) (lf 103914654638221)) (lf 9298023808194401632412) (lf 2007267) (lf 138550008840236)) (node (node (lf 88255274414894044026257412) (lf 130854501072956) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 44535120453641) (lf 70926621089889) (lf 7084360467899201519662))) (node (node (node (lf 40134926082057) (lf 114358605185036) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 53332690034719) (lf 3195205)) (node (node (lf 14429642899) (lf 96766955749396) (lf 14429642899) (lf 14429642899)) (lf 1396149973103722518) (lf 13429734148749317144620) (lf 3219847)) (node (node (lf 122606352326799) (lf 8781587017975575740452) (lf 122606352326799) (lf 122606352326799)) (lf 1581121) (lf 16980549813) (lf 131953878499386)) (node (node (lf 11745435815) (lf 140750642741316) (lf 11745435815) (lf 11745435815)) (lf 1958097) (lf 3252619) (lf 9371810782835944980538)))) (node (node (node (node (lf 548871) (lf 8191147077034557440008) (lf 548871) (lf 548871)) (node (lf 828759099802173604) (lf 140750776959046) (lf 828759099802173604) (lf 828759099802173604)) (lf 5704933395) (lf 3293455)) (node (node (lf 11543879812) (lf 7231862345302922264590) (lf 11543879812) (lf 11543879812)) (lf 1071961176664227982) (lf 6913040483) (lf 3359063)) (node (node (lf 10805780629) (lf 129752305074196) (lf 10805780629) (lf 10805780629)) (lf 12953526441) (lf 1974385) (lf 109961632350236)) (node (node (lf 123705863954589) (lf 8191246178216592326704) (lf 123705863954589) (lf 123705863954589)) (lf 141300197630113) (lf 114852675792889672658419772) (lf 136354475212896))) (node (node (node (lf 4630618117) (lf 140746616209416) (lf 4630618117) (lf 4630618117)) (node (lf 7315234853) (lf 1949806) (lf 7315234853) (lf 7315234853)) (lf 1098995421161226388) (lf 3178789)) (node (node (lf 14161191059) (lf 8707745986390446866446) (lf 14161191059) (lf 14161191059)) (lf 132503030849705) (lf 130307497681093) (lf 3424615)) (node (node (lf 18143888187405) (lf 1310752) (lf 18143888187405) (lf 18143888187405)) (lf 68723570860085) (lf 132507191877809) (lf 109962437656616)) (node (node (lf 11208532131) (lf 7305793462074738245692) (lf 11208532131) (lf 11208532131)) (lf 125357748953220) (lf 2105473) (lf 9297969755648862617644))) (node (node (node (lf 1543577607) (lf 7305757406889440149516) (lf 1543577607) (lf 1543577607)) (lf 130304812916909) (lf 15101141145) (lf 3309873)) (node (node (lf 6641530511650192507012) (lf 129751902421006) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363716799950966136852) (lf 130857387704518) (lf 3359091)) (node (node (lf 18144022421519) (lf 107763145932836) (lf 18144022421519) (lf 18144022421519)) (lf 8523358271) (lf 137455329886418) (lf 123156980039726)) (node (node (lf 125906229469349) (lf 108864805060676) (lf 125906229469349) (lf 125906229469349)) (lf 110514274869385) (lf 141304359002305) (lf 9372026949020989390894))) (node (node (node (lf 9740205152083657170950) (lf 8781587004781436207116) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 61026184060943) (lf 52232909938719) (lf 3162439)) (node (node (lf 1253401) (lf 107762072190996) (lf 1253401) (lf 1253401)) (lf 1564839) (lf 139104127590573) (lf 3539325)) (node (node (lf 14966579343) (lf 130852890460196) (lf 14966579343) (lf 14966579343)) (lf 70922862567473) (lf 1693423836756607032) (lf 131954281152576)) (node (node (lf 8486285992611741450374) (lf 129755526299716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1630351) (lf 3547567) (lf 8412724209487914467392)))) (node (node (node (node (lf 1335429) (lf 107761266884616) (lf 1335429) (lf 1335429)) (node (lf 3154485283) (lf 130855843250256) (lf 3154485283) (lf 3154485283)) (lf 14430150867) (lf 3522835)) (node (node (lf 1215997190170861574) (lf 7231916388498450808846) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 35737416622121) (lf 15504007331) (lf 3490135)) (node (node (lf 10805780617) (lf 90170691190816) (lf 10805780617) (lf 10805780617)) (lf 16711622825) (lf 70926084202577) (lf 136349911810076)) (node (node (lf 123708011454621) (lf 8191291214212866113584) (lf 123708011454621) (lf 123708011454621)) (lf 9445602264933595480224) (lf 1153060609606975676) (lf 131956831289446))) (node (node (node (lf 9463472261) (lf 6493992581253686394892) (lf 9463472261) (lf 9463472261)) (node (lf 33538393350181) (lf 140753461313646) (lf 33538393350181) (lf 33538393350181)) (lf 1540282755446259734) (lf 3375401)) (node (node (lf 46731190509587) (lf 108861181181966) (lf 46731190509587) (lf 46731190509587)) (lf 132504104607913) (lf 134706081079461) (lf 3178861)) (node (node (lf 10805813397) (lf 140748226822176) (lf 10805813397) (lf 10805813397)) (lf 139101174472891) (lf 141303419117745) (lf 95669054717996)) (node (node (lf 24741763391523) (lf 108864268189756) (lf 24741763391523) (lf 24741763391523)) (lf 56630687899719) (lf 70927023808625) (lf 8412580083304722071596))) (node (node (node (lf 4764852231) (lf 107761535320076) (lf 4764852231) (lf 4764852231)) (lf 130303739076749) (lf 1117015867253129368) (lf 3408183)) (node (node (lf 7822230220957683957892) (lf 87970862596116) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101716973625493) (lf 893035) (lf 3539315)) (node (node (lf 52231030431759) (lf 108862657576996) (lf 52231030431759) (lf 52231030431759)) (lf 12953575583) (lf 8389566517) (lf 105565196386356)) (node (node (lf 8412490009117514285188) (lf 114362363281476) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14027399365) (lf 141303956250817) (lf 8264979113515059462196))) (node (node (node (lf 900803497552822404) (lf 130851279847436) (lf 900803497552822404) (lf 900803497552822404)) (lf 7449600047) (lf 70925010329681) (lf 3457353)) (node (node (lf 31338296188937) (lf 8781541973183208931348) (lf 31338296188937) (lf 31338296188937)) (lf 4362543157) (lf 138554573168812) (lf 11677491246)) (node (node (lf 53328528793629) (lf 130852890460196) (lf 53328528793629) (lf 53328528793629)) (lf 96718788228421268288241712) (lf 140754200461496) (lf 123158724870216)) (node (node (lf 26940786647049) (lf 114362497499206) (lf 26940786647049) (lf 26940786647049)) (lf 1071978771065127054) (lf 3227913) (lf 9298240002412830916708)))) (node (node (node (node (lf 89070240841860) (lf 114358336749576) (lf 89070240841860) (lf 89070240841860)) (node (lf 1342130966965370914) (lf 129756331606096) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 64327135043605) (lf 3408153)) (node (node (lf 1215997190170861574) (lf 96766553096206) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 62126769446953) (lf 59930162520101) (lf 3514795)) (node (node (lf 12550660253) (lf 8781442900588476366880) (lf 12550660253) (lf 12550660253)) (lf 12819341499) (lf 70926084186161) (lf 117658348077086)) (node (node (lf 8265006124671624773784) (lf 1441840) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 680003) (lf 14093889002893577273406) (lf 138555109113976))) (node (node (node (lf 10000375941) (lf 90169349013516) (lf 10000375941) (lf 10000375941)) (node (lf 59927477755949) (lf 8781713150650979549278) (lf 59927477755949) (lf 59927477755949)) (lf 14430150809) (lf 3162411)) (node (node (lf 46732801155093) (lf 8191291195521168441358) (lf 46732801155093) (lf 46732801155093)) (lf 1080969475564880044) (lf 1062975421309026468) (lf 3309933)) (node (node (lf 12684861589) (lf 8191147092427720228900) (lf 12684861589) (lf 12684861589)) (lf 139101174472885) (lf 958547) (lf 109962706092076)) (node (node (lf 55528894308389) (lf 129754989428796) (lf 55528894308389) (lf 55528894308389)) (lf 1035945575462789254) (lf 70927023743041) (lf 9371846803936382615596))) (node (node (node (lf 13355786375) (lf 8781532961585907662860) (lf 13355786375) (lf 13355786375)) (lf 1062946280693858444) (lf 1558312547588464722) (lf 3350935)) (node (node (lf 5838675991) (lf 90169885884436) (lf 5838675991) (lf 5838675991)) (lf 1098981675520925860) (lf 1007723) (lf 3449251)) (node (node (lf 12819112095) (lf 114360215797796) (lf 12819112095) (lf 12819112095)) (lf 17114325179) (lf 16712114405) (lf 131953475846196)) (node (node (lf 3154452519) (lf 122058944790596) (lf 3154452519) (lf 3154452519)) (lf 936859236700815496) (lf 9482770504547611443392) (lf 9371810779537410097204))) (node (node (node (lf 900812294652502148) (lf 130851279847436) (lf 900812294652502148) (lf 900812294652502148)) (lf 131403519221927) (lf 15101321425) (lf 3178833)) (node (node (lf 10330428900450345598984) (lf 8781587009179482718228) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 8120705081) (lf 69826572574823) (lf 123155503644696)) (node (node (lf 35736342732825) (lf 8707709976285125509168) (lf 35736342732825) (lf 35736342732825)) (lf 141300197744817) (lf 8523833435) (lf 139651399532616)) (node (node (lf 10920724719606218145800) (lf 1622086) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 184725470322760) (lf 3244301) (lf 81372987424776))))) (node (node (node (node (node (lf 286725) (lf 90169080578056) (lf 286725) (lf 286725)) (node (lf 97318121808009) (lf 8781650087062056714310) (lf 97318121808009) (lf 97318121808009)) (lf 1728595) (lf 3211535)) (node (node (lf 1206988891270258692) (lf 7231844330904412749838) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 1071953480082833550) (lf 17248821409) (lf 3391829)) (node (node (lf 10268893321) (lf 140747421515796) (lf 10268893321) (lf 10268893321)) (lf 12416622761) (lf 13503584177088541540398) (lf 95667980976156)) (node (node (lf 10625756967207516225564) (lf 107763951239216) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 106115288670369) (lf 139654890217658) (lf 139652339056726))) (node (node (node (lf 4630585349) (lf 140746616209416) (lf 4630585349) (lf 4630585349)) (node (lf 7315267629) (lf 130856782774366) (lf 7315267629) (lf 7315267629)) (lf 14295916693) (lf 3211553)) (node (node (lf 5570207763) (lf 107761669537806) (lf 5570207763) (lf 5570207763)) (lf 106114751783085) (lf 64328208785445) (lf 3506533)) (node (node (lf 12483526802) (lf 8781541979780278698016) (lf 12483526802) (lf 12483526802)) (lf 68723839311931) (lf 132507192107185) (lf 94569274638376)) (node (node (lf 303139) (lf 129754184122416) (lf 303139) (lf 303139)) (lf 11953940559313576148996) (lf 1153061709118423230) (lf 7379481350381815316524))) (node (node (node (lf 13221798021) (lf 8191147079233580695564) (lf 13221798021) (lf 13221798021)) (lf 97318390243469) (lf 16711950549) (lf 3178801)) (node (node (lf 99516339658901) (lf 129751902421006) (lf 99516339658901) (lf 99516339658901)) (lf 33538661720085) (lf 61029808136231) (lf 3342703)) (node (node (lf 103914386137229) (lf 8707709969688055742500) (lf 103914386137229) (lf 103914386137229)) (lf 9298023808193998979228) (lf 2007251) (lf 105564793733166)) (node (node (lf 88255274414894044227608580) (lf 140750105870396) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 44535120437257) (lf 70926621089857) (lf 7084387489496965791790))) (node (node (node (lf 9740061028098481635332) (lf 8191291194421656813580) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 4228259887) (lf 69825498701911) (lf 3227973)) (node (node (lf 10671546503) (lf 103364025614356) (lf 10671546503) (lf 10671546503)) (lf 1564857) (lf 13429788193594314407980) (lf 3375485)) (node (node (lf 122608365609119) (lf 122056797306916) (lf 122608365609119) (lf 122608365609119)) (lf 35738356260897) (lf 16443547861) (lf 138550948364346)) (node (node (lf 11342766215) (lf 122058944790596) (lf 11342766215) (lf 11342766215)) (lf 1712271) (lf 3318163) (lf 9298059835337991585850)))) (node (node (node (node (lf 9518817198302440767492) (lf 96766150443016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 792726454291169416) (lf 9445804931310846591046) (lf 792726454291169416) (lf 792726454291169416)) (lf 6107619411) (lf 3326223)) (node (node (lf 11544002701) (lf 7674584203072756809742) (lf 11544002701) (lf 11544002701)) (lf 1450033) (lf 7181492323) (lf 3408215)) (node (node (lf 101715094446217) (lf 130851816718356) (lf 101715094446217) (lf 101715094446217)) (lf 12953526425) (lf 70926084202605) (lf 116558702215196)) (node (node (lf 106113677910169) (lf 108863462883376) (lf 106113677910169) (lf 106113677910169)) (lf 7121298999747529801888) (lf 14020102025499227619388) (lf 138553498501216))) (node (node (node (lf 2483200005) (lf 7305550241306580729868) (lf 2483200005) (lf 2483200005)) (node (lf 4094009357) (lf 2097280) (lf 4094009357) (lf 4094009357)) (lf 52232641372183) (lf 3195173)) (node (node (lf 1220629) (lf 8781532962685419290638) (lf 1220629) (lf 1220629)) (lf 132504104607919) (lf 130307497681061) (lf 3457383)) (node (node (lf 33537319477269) (lf 130852622024736) (lf 33537319477269) (lf 33537319477269)) (lf 35738221977645) (lf 141303419347153) (lf 116559507521576)) (node (node (lf 15235063971) (lf 107764756545596) (lf 15235063971) (lf 15235063971)) (lf 1026937276696404100) (lf 70927023841401) (lf 7084387488397454164012))) (node (node (node (lf 4764803079) (lf 103363488743436) (lf 4764803079) (lf 4764803079)) (lf 130304007577741) (lf 16711753881) (lf 3391797)) (node (node (lf 7822122132367603810436) (lf 130851414065166) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11363716797751741415444) (lf 130857387704486) (lf 3391859)) (node (node (lf 34636831121423) (lf 8191237164420267802660) (lf 34636831121423) (lf 34636831121423)) (lf 4228243487) (lf 8121131093) (lf 125356003328046)) (node (node (lf 125906229502117) (lf 8707755023276515573828) (lf 125906229502117) (lf 125906229502117)) (lf 14027399367) (lf 141304358969585) (lf 7084387492795500675124))) (node (node (node (lf 9740205152083657170948) (lf 122055186694156) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 3154436111) (lf 69825364418591) (lf 3211591)) (node (node (lf 18143619768329) (lf 107762072190996) (lf 18143619768329) (lf 18143619768329)) (lf 1564823) (lf 138554573168868) (lf 3383707)) (node (node (lf 8191210140627843072142) (lf 140748495257636) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 70922862567457) (lf 206716307144760) (lf 136352327729216)) (node (node (lf 1384489) (lf 130855037943876) (lf 1384489) (lf 1384489)) (lf 1958111) (lf 3383707) (lf 9298194946625347829824)))) (node (node (node (node (lf 1204359) (lf 107761266884616) (lf 1204359) (lf 1204359)) (node (lf 1342130966160048162) (lf 140751448047696) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 14430134419) (lf 3195157)) (node (node (lf 148436083138566) (lf 7674638246268285353998) (lf 148436083138566) (lf 148436083138566)) (lf 62125695688745) (lf 126459139874978) (lf 3539287)) (node (node (lf 12416458905) (lf 8707601881097975398432) (lf 12416458905) (lf 12416458905)) (lf 16711622809) (lf 70926084202545) (lf 138548935098396)) (node (node (lf 123708011454617) (lf 114361021104176) (lf 123708011454617) (lf 123708011454617)) (lf 9445602263833815416992) (lf 1153060609606910140) (lf 136355548954736))) (node (node (node (lf 10000343173) (lf 6936714439023520940044) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 129757271130206) (lf 26941055082509) (lf 26941055082509)) (lf 14967038151) (lf 3408169)) (node (node (lf 46732801122323) (lf 8781541969884674048014) (lf 46732801122323) (lf 46732801122323)) (lf 864788446912544936) (lf 130307497435301) (lf 3195245)) (node (node (lf 10805813389) (lf 7305703376888051138596) (lf 10805813389) (lf 10805813389)) (lf 139100906021045) (lf 1153054011731837136) (lf 98967589650476)) (node (node (lf 55528088969251) (lf 114361826410556) (lf 55528088969251) (lf 55528088969251)) (lf 12027736550504451858498) (lf 70927023808609) (lf 9298023798844391161900))) (node (node (node (lf 9597689991) (lf 8191237151226128269324) (lf 9597689991) (lf 9597689991)) (lf 130304812884109) (lf 1117015867118911640) (lf 3473719)) (node (node (lf 7822230220957885309060) (lf 8707583860102396117012) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103915996881045) (lf 7449960547) (lf 3252619)) (node (node (lf 10551960982613844549654) (lf 108862657576996) (lf 10551960982613844549654) (lf 10551960982613844549654)) (lf 17114341567) (lf 7852564565) (lf 109963242962996)) (node (node (lf 8412526037914533249156) (lf 8191291225207982391364) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 114912455598217) (lf 9482770506747171700960) (lf 8486340042399976734772))) (node (node (node (lf 900812293645844612) (lf 140746884644876) (lf 900812293645844612) (lf 900812293645844612)) (lf 7449468943) (lf 53332689952801) (lf 3162443)) (node (node (lf 10330320810210796666888) (lf 114359142055956) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3825639465) (lf 138554371768492) (lf 16107044931)) (node (node (lf 35736342749209) (lf 140748495257636) (lf 35736342749209) (lf 35736342749209)) (lf 96718788228421268019740704) (lf 8523849851) (lf 126457259802696)) (node (node (lf 31338833158153) (lf 8707800060372300988486) (lf 31338833158153) (lf 31338833158153)) (lf 1712209) (lf 3326217) (lf 9372026978707803340900)))) (node (node (node (node (lf 1089541) (lf 122054918258696) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 130855843250256) (lf 1417261) (lf 1417261)) (lf 1531270608053633044) (lf 3473689)) (node (node (lf 11745353871) (lf 7231970431693979353102) (lf 11745353871) (lf 11745353871)) (lf 11216124826914795126824) (lf 55531981545509) (lf 3309923)) (node (node (lf 12550660243) (lf 103364830920736) (lf 12550660243) (lf 12550660243)) (lf 137451705696443) (lf 62129722499121) (lf 123155906297886)) (node (node (lf 1008911880453079196) (lf 129754184122416) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 811075) (lf 141304358985951) (lf 139654620758136))) (node (node (node (lf 11074117765) (lf 8191093036038052151308) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416781) (lf 130857722298476) (lf 59926672416781) (lf 59926672416781)) (lf 15101255881) (lf 3195179)) (node (node (lf 83417800140907063963435012) (lf 114358739402766) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1080969475564880040) (lf 1099004218327990436) (lf 3342701)) (node (node (lf 12684861581) (lf 8707655926492527198244) (lf 12684861581) (lf 12684861581)) (lf 7084401006900703232156) (lf 811091) (lf 123156845821996)) (node (node (lf 88253503491431971867082756) (lf 130854501072956) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1646665) (lf 70926889590897) (lf 8486529189186280128556))) (node (node (node (lf 11208351879) (lf 108861046964236) (lf 11208351879) (lf 11208351879)) (lf 1062952877965025420) (lf 1826911) (lf 3440961)) (node (node (lf 5838659603) (lf 90169885884436) (lf 5838659603) (lf 5838659603)) (lf 1098981675520925844) (lf 1941613) (lf 3473785)) (node (node (lf 14966595743) (lf 8191291207615796346916) (lf 14966595743) (lf 14966595743)) (lf 12819226783) (lf 16712114389) (lf 138550545711156)) (node (node (lf 6912548903) (lf 1605700) (lf 6912548903) (lf 6912548903)) (lf 181426532859970) (lf 9482761497348356702400) (lf 7896071256936496496698))) (node (node (node (lf 1155085) (lf 140746884644876) (lf 1155085) (lf 1155085)) (lf 105015240155279) (lf 17248821471) (lf 3211601)) (node (node (lf 10330428900450345582600) (lf 122055723565076) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3825541145) (lf 62129856897071) (lf 125354526933016)) (node (node (lf 53328528777241) (lf 7305793455477668479024) (lf 53328528777241) (lf 53328528777241)) (lf 141300197744801) (lf 8255135803) (lf 131955623329876)) (node (node (lf 97318121824421) (lf 129755660517446) (lf 97318121824421) (lf 97318121824421)) (lf 184725470445649) (lf 3260685) (lf 81372987424776))))) (node (node (node (node (node (lf 155655) (lf 90169080578056) (lf 155655) (lf 155655)) (node (lf 101716168319113) (lf 129755660517446) (lf 101716168319113) (lf 101716168319113)) (lf 5839167571) (lf 3244303)) (node (node (lf 94568470126724) (lf 87970459942926) (lf 94568470126724) (lf 94568470126724)) (lf 1071961176731410574) (lf 141302345375905) (lf 3490133)) (node (node (lf 88520954912905) (lf 122055723565076) (lf 88520954912905) (lf 88520954912905)) (lf 12416622745) (lf 17114718383) (lf 98966515908636)) (node (node (lf 10625756967207516225560) (lf 8781532981377116962864) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 141300197695665) (lf 2072701) (lf 125359358771296))) (node (node (node (lf 1409392645) (lf 129751499767816) (lf 1409392645) (lf 1409392645)) (node (lf 4094009381) (lf 140752387571806) (lf 4094009381) (lf 4094009381)) (lf 16443416773) (lf 3277089)) (node (node (lf 1234031379352813587) (lf 8191237152325639897102) (lf 1234031379352813587) (lf 1234031379352813587)) (lf 132503030849709) (lf 13134604257418382426180) (lf 3359079)) (node (node (lf 12483543186) (lf 114359947362336) (lf 12483543186) (lf 12483543186)) (lf 33539064504365) (lf 141303419363537) (lf 95668786282536)) (node (node (lf 319523) (lf 130853695766576) (lf 319523) (lf 319523)) (lf 11953940565910645915652) (lf 1153061708313116862) (lf 6862999537914772619308))) (node (node (node (lf 1105927) (lf 96766418878476) (lf 1105927) (lf 1105927)) (lf 130304007577765) (lf 16711852185) (lf 3211569)) (node (node (lf 99516071190661) (lf 140747018862606) (lf 99516071190661) (lf 99516071190661)) (lf 64324987297813) (lf 1612349146651181094) (lf 3457393)) (node (node (lf 846764701413179532) (lf 7305793448880598712356) (lf 846764701413179532) (lf 846764701413179532)) (lf 4362592315) (lf 2056419) (lf 109962840309806)) (node (node (lf 99517413531813) (lf 108864805060676) (lf 99517413531813) (lf 99517413531813)) (lf 12101424440460528091144) (lf 70926084087873) (lf 8855301942174068244526))) (node (node (node (lf 9740205143286557491204) (lf 114358605185036) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 3288719375) (lf 53332690001951) (lf 3293509)) (node (node (lf 14429708439) (lf 103364025614356) (lf 14429708439) (lf 14429708439)) (lf 1515687) (lf 13429788191944845590572) (lf 3416479)) (node (node (lf 10671546511) (lf 1343524) (lf 10671546511) (lf 10671546511)) (lf 35738356162593) (lf 16443547829) (lf 109964048269376)) (node (node (lf 15503532199) (lf 8707863109667572662340) (lf 15503532199) (lf 15503532199)) (lf 1827015) (lf 3326211) (lf 9298122885732774887482)))) (node (node (node (node (lf 1106053) (lf 103363220307976) (lf 1106053) (lf 1106053)) (node (lf 828755251310133384) (lf 1704016) (lf 828755251310133384) (lf 828755251310133384)) (lf 5839151123) (lf 3358995)) (node (node (lf 94568470126724) (lf 90169483231246) (lf 94568470126724) (lf 94568470126724)) (lf 26941189365801) (lf 106993846205060452603936802) (lf 3424599)) (node (node (lf 10268876937) (lf 140747421515796) (lf 10268876937) (lf 10268876937)) (lf 16711688377) (lf 62129856946257) (lf 126454307012636)) (node (node (lf 123708011454623) (lf 8781541988576371720240) (lf 123708011454623) (lf 123708011454623)) (lf 9445602264933595545776) (lf 141304224768237) (lf 139653010145376))) (node (node (node (lf 4630683653) (lf 78074720927756) (lf 4630683653) (lf 4630683653)) (node (lf 7315365933) (lf 130857722298476) (lf 7315365933) (lf 7315365933)) (lf 1540282755446358038) (lf 3227941)) (node (node (lf 15944596496403) (lf 7674737325460087685134) (lf 15944596496403) (lf 15944596496403)) (lf 106114751766697) (lf 125909316706469) (lf 3506535)) (node (node (lf 33537319477261) (lf 129753110380576) (lf 33537319477261) (lf 33537319477261)) (lf 68723839311925) (lf 141303419347121) (lf 125355600674856)) (node (node (lf 124255955353763) (lf 107764756545596) (lf 124255955353763) (lf 124255955353763)) (lf 125358554259588) (lf 70927023841377) (lf 9297996777246626889772))) (node (node (node (lf 1543626759) (lf 7305793435686459179020) (lf 1543626759) (lf 1543626759)) (lf 103915460010125) (lf 1008923978503880856) (lf 3522869)) (node (node (lf 7822230220957885309074) (lf 140747018862606) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 103916265447589) (lf 130857387475110) (lf 3473779)) (node (node (lf 52229017165839) (lf 107763145932836) (lf 52229017165839) (lf 52229017165839)) (lf 12953575611) (lf 8121131061) (lf 131953073193006)) (node (node (lf 6641602578041397330052) (lf 8781541999571487998020) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 114912455614601) (lf 141304224751857) (lf 7379535397975390371892))) (node (node (node (lf 110512261243017) (lf 1146892) (lf 110512261243017) (lf 110512261243017)) (lf 7449468967) (lf 1144037465621446814) (lf 3227975)) (node (node (lf 18143619751945) (lf 108861583835156) (lf 18143619751945) (lf 18143619751945)) (lf 1368215) (lf 1135039063399366828) (lf 3506559)) (node (node (lf 1318945) (lf 122056797306916) (lf 1318945) (lf 1318945)) (lf 35737953509409) (lf 17249018101) (lf 138551351017536)) (node (node (lf 22542605918217) (lf 140750642741316) (lf 22542605918217) (lf 22542605918217)) (lf 1826959) (lf 3178761) (lf 9372026958916594040896)))) (node (node (node (node (lf 1335431) (lf 108860778528776) (lf 1335431) (lf 1335431)) (node (lf 1342130966965370924) (lf 122059750096976) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 1744981) (lf 3227925)) (node (node (lf 148437156880390) (lf 96766553096206) (lf 148437156880390) (lf 148437156880390)) (lf 62126769446959) (lf 1876069) (lf 3490139)) (node (node (lf 12416393353) (lf 96767761055776) (lf 12416393353) (lf 12416393353)) (lf 1531963) (lf 62129856716849) (lf 139648446742556)) (node (node (lf 864779649745649816) (lf 8781587024572645507120) (lf 864779649745649816) (lf 864779649745649816)) (lf 565315) (lf 1153060609204256956) (lf 138554572243056))) (node (node (node (lf 11074084997) (lf 7305649320498383061004) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 130856782774366) (lf 59926672416805) (lf 59926672416805)) (lf 999917328870719638) (lf 3424553)) (node (node (lf 29139004497941) (lf 9445624756539425865742) (lf 29139004497941) (lf 29139004497941)) (lf 8855301943827497320616) (lf 134705543946405) (lf 3244397)) (node (node (lf 12684894365) (lf 7674638258362913259556) (lf 12684894365) (lf 12684894365)) (lf 139100906021037) (lf 1085498367919390896) (lf 102266124582956)) (node (node (lf 55528357404707) (lf 122058407919676) (lf 55528357404707) (lf 55528357404707)) (lf 12027664485213765386246) (lf 70927023808577) (lf 8486403088396713525292))) (node (node (node (lf 10134560903) (lf 107761535320076) (lf 10134560903) (lf 10134560903)) (lf 846773498580074636) (lf 6376087635) (lf 3506487)) (node (node (lf 1677910035) (lf 6936714443421567451156) (lf 1677910035) (lf 1677910035)) (lf 134702322458773) (lf 8255299691) (lf 3375481)) (node (node (lf 10805829783) (lf 8707755005684329529380) (lf 10805829783) (lf 10805829783)) (lf 12819325103) (lf 7852433461) (lf 123157382692916)) (node (node (lf 8412526040113556504708) (lf 114362363281476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13490495625) (lf 9482770506747171700928) (lf 9371783757939645825076))) (node (node (node (lf 7379454317793297612932) (lf 122055186694156) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 61026049777679) (lf 70925010329633) (lf 3195211)) (node (node (lf 10330428900450345598996) (lf 114359142055956) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3825639449) (lf 1957999) (lf 85772107743256)) (node (node (lf 53328528793625) (lf 9445804912619148918820) (lf 53328528793625) (lf 53328528793625)) (lf 106115691421873) (lf 8389615707) (lf 131954818023496)) (node (node (lf 31339370061833) (lf 8781587036667273412678) (lf 31339370061833) (lf 31339370061833)) (lf 62128917192777) (lf 3178765) (lf 5460866824533992112136)))) (node (node (node (node (lf 872488965) (lf 1114120) (lf 872488965) (lf 872488965)) (node (lf 3288703013) (lf 140751448047696) (lf 3288703013) (lf 3288703013)) (lf 1531287650685304852) (lf 3490073)) (node (node (lf 95668115988614) (lf 103363622961166) (lf 95668115988614) (lf 95668115988614)) (lf 11216124835161333678124) (lf 64328745918533) (lf 3375461)) (node (node (lf 102265185861778) (lf 107762877497376) (lf 102265185861778) (lf 102265185861778)) (lf 1548349) (lf 70926083956785) (lf 131951999451166)) (node (node (lf 1008911880453079192) (lf 130853695766576) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1613893) (lf 141304358887647) (lf 6862999526919656341528))) (node (node (node (lf 13221601413) (lf 8707601870102859120652) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 140753461313646) (lf 59926403915789) (lf 59926403915789)) (lf 15101255833) (lf 3244331)) (node (node (lf 83418980732527781374738436) (lf 8781587005880947834894) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1080969475564863656) (lf 1099008066820014244) (lf 3211631)) (node (node (lf 88521223348365) (lf 7305757420083579682852) (lf 88521223348365) (lf 88521223348365)) (lf 9298023808194401697964) (lf 1666398940121808978) (lf 125355869110316)) (node (node (lf 88255274378863047984037892) (lf 122058407919676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 44535120453701) (lf 70926889590849) (lf 8855464070661142249516))) (node (node (node (lf 13356032135) (lf 108861046964236) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488437388) (lf 53332690034775) (lf 3547567)) (node (node (lf 5838725143) (lf 96766955749396) (lf 5838725143) (lf 5838725143)) (lf 1098979476296204436) (lf 68727060930661) (lf 3506553)) (node (node (lf 88521357582479) (lf 114360215797796) (lf 88521357582479) (lf 88521357582479)) (lf 17114325167) (lf 16712114357) (lf 105565599039546)) (node (node (lf 6912598055) (lf 129755526299716) (lf 6912598055) (lf 6912598055)) (lf 1712327) (lf 3162371) (lf 8265006138411358617658))) (node (node (node (lf 147336437276676) (lf 7231790287708884205582) (lf 147336437276676) (lf 147336437276676)) (lf 131404458762415) (lf 141302345490593) (lf 3244369)) (node (node (lf 88520954929301) (lf 1212436) (lf 88520954929301) (lf 88520954929301)) (lf 8120639529) (lf 69826438291503) (lf 131951596797976)) (node (node (lf 53330676293657) (lf 7674728336952530599984) (lf 53330676293657) (lf 53330676293657)) (lf 106115557105825) (lf 17114833147) (lf 138552693194836)) (node (node (lf 92919941079177) (lf 130855172161606) (lf 92919941079177) (lf 92919941079177)) (lf 1513271053890756680) (lf 3293453) (lf 87970057289736))))) (node (node (node (node (node (lf 286727) (lf 96766150443016) (lf 286727) (lf 286727)) (node (lf 101716705222793) (lf 130855172161606) (lf 101716705222793) (lf 101716705222793)) (lf 6107603027) (lf 3260687)) (node (node (lf 10470137988) (lf 6936714440123032567822) (lf 10470137988) (lf 10470137988)) (lf 8781505959783715618958) (lf 1153045214564843680) (lf 3539285)) (node (node (lf 101715631349909) (lf 8707863083279293595668) (lf 101715631349909) (lf 101715631349909)) (lf 16711622837) (lf 1144046262788341934) (lf 105563585773596)) (node (node (lf 106113677910173) (lf 108863462883376) (lf 106113677910173) (lf 106113677910173)) (lf 141300197695649) (lf 70926889492541) (lf 131956428636256))) (node (node (node (lf 2483134469) (lf 130851011411976) (lf 2483134469) (lf 2483134469)) (node (lf 3020201997) (lf 1933420) (lf 3020201997) (lf 3020201997)) (lf 14295802005) (lf 3326241)) (node (node (lf 1220755) (lf 107761669537806) (lf 1220755) (lf 1220755)) (lf 106114751783081) (lf 13134604257418382426148) (lf 3408231)) (node (node (lf 1286173) (lf 114359947362336) (lf 1286173) (lf 1286173)) (lf 33539064504349) (lf 141303419363505) (lf 105564391079976)) (node (node (lf 811043) (lf 140749300564016) (lf 811043) (lf 811043)) (lf 116561655931012) (lf 1148555359906676926) (lf 7084360466799689891884))) (node (node (node (lf 1006706695) (lf 8707655913298387664908) (lf 1006706695) (lf 1006706695)) (lf 103915728511117) (lf 16711950537) (lf 3244337)) (node (node (lf 117110136316053) (lf 122055320911886) (lf 117110136316053) (lf 117110136316053)) (lf 11363716799950966136868) (lf 1612345298024710182) (lf 3482023)) (node (node (lf 1302559) (lf 7674728330355460833316) (lf 1302559) (lf 1302559)) (lf 4362592303) (lf 2056403) (lf 116559910174766)) (node (node (lf 125905692598437) (lf 8191246189211708604484) (lf 125905692598437) (lf 125905692598437)) (lf 13490512069) (lf 116061638510497148122693696) (lf 9298023799943902789678))) (node (node (node (lf 9740205152082650513412) (lf 8707800028486463782924) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 7449485359) (lf 69825498701855) (lf 3342661)) (node (node (lf 14429642887) (lf 7305793440084505690132) (lf 14429642887) (lf 14429642887)) (lf 1515671) (lf 139104396091621) (lf 3441021)) (node (node (lf 12819095695) (lf 129753378816036) (lf 12819095695) (lf 12819095695)) (lf 35738221944865) (lf 16443416757) (lf 123158187999296)) (node (node (lf 15503515811) (lf 8781650085962545086532) (lf 15503515811) (lf 15503515811)) (lf 1958087) (lf 3514795) (lf 9298194943326812946490)))) (node (node (node (node (lf 1204357) (lf 103363220307976) (lf 1204357) (lf 1204357)) (node (lf 828759099802157192) (lf 129756331606096) (lf 828759099802157192) (lf 828759099802157192)) (lf 6107586579) (lf 3391763)) (node (node (lf 1171471) (lf 8191093037137563779086) (lf 1171471) (lf 1171471)) (lf 62125695688749) (lf 15504023779) (lf 3473751)) (node (node (lf 101715631349897) (lf 90170691190816) (lf 101715631349897) (lf 101715631349897)) (lf 12416524441) (lf 62129856946225) (lf 131951865233436)) (node (node (lf 106113677893785) (lf 114361021104176) (lf 106113677893785) (lf 106113677893785)) (lf 9445602264933595545760) (lf 141304224653501) (lf 131956697071716))) (node (node (node (lf 4630814725) (lf 7674512144379207122956) (lf 4630814725) (lf 4630814725)) (node (lf 7315234829) (lf 140753327095916) (lf 7315234829) (lf 7315234829)) (lf 1540278906820018198) (lf 3309861)) (node (node (lf 46730922074131) (lf 108861181181966) (lf 46730922074131) (lf 46730922074131)) (lf 132503030833321) (lf 134706081079493) (lf 3539303)) (node (node (lf 33537050976269) (lf 130852622024736) (lf 33537050976269) (lf 33537050976269)) (lf 106115557187765) (lf 132507057660081) (lf 131952670539816)) (node (node (lf 1351717) (lf 108864268189756) (lf 1351717) (lf 1351717)) (lf 1630279) (lf 70927023841345) (lf 7379562415175108132908))) (node (node (node (lf 2617368583) (lf 7674728317161321299980) (lf 2617368583) (lf 2617368583)) (lf 130304812884133) (lf 1117015867253227672) (lf 3359031)) (node (node (lf 7822230218758660702340) (lf 6936696429023057936404) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 103916265447573) (lf 7449976939) (lf 3506547)) (node (node (lf 52231030448159) (lf 8707745998485074772004) (lf 52231030448159) (lf 52231030448159)) (lf 12953575599) (lf 8389566565) (lf 102266661453876)) (node (node (lf 8412526040113757855906) (lf 9445624786226239815748) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 13490512009) (lf 141304224751809) (lf 7896044232040197341236))) (node (node (node (lf 756688309476966532) (lf 129751768203276) (lf 756688309476966532) (lf 756688309476966532)) (lf 4228243471) (lf 1843297) (lf 3342663)) (node (node (lf 31337759285257) (lf 108861583835156) (lf 31337759285257) (lf 31337759285257)) (lf 104465954029718) (lf 131957302001836) (lf 3277185)) (node (node (lf 18144022470681) (lf 129753378816036) (lf 18144022470681) (lf 18144022470681)) (lf 70922862469153) (lf 17249018041) (lf 139650862661696)) (node (node (lf 26940786663433) (lf 114362497499206) (lf 26940786663433) (lf 26940786663433)) (lf 1958031) (lf 3211529) (lf 9372081002112122585152)))) (node (node (node (node (lf 1335443) (lf 108860778528776) (lf 1335443) (lf 1335443)) (node (lf 1342130966965354530) (lf 8781650092559614853200) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 46734814781461) (lf 3375385)) (node (node (lf 148437157003279) (lf 8191147080333092323342) (lf 148437157003279) (lf 148437157003279)) (lf 62125695672361) (lf 59930162520133) (lf 3318163)) (node (node (lf 6789122479188201341064) (lf 96767761055776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4228358203) (lf 70926084186193) (lf 95668115193886)) (node (node (lf 1008894837821505688) (lf 122057602613296) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 581699) (lf 70927023726687) (lf 139654083887216))) (node (node (node (lf 13221568645) (lf 7674584201973245181964) (lf 13221568645) (lf 13221568645)) (node (lf 33538393350157) (lf 140752387571806) (lf 33538393350157) (lf 33538393350157)) (lf 16711868629) (lf 3457321)) (node (node (lf 46731190542357) (lf 114358739402766) (lf 46731190542357) (lf 46731190542357)) (lf 1080961229026328744) (lf 1099008066820260036) (lf 3260781)) (node (node (lf 10537312397) (lf 96768029491236) (lf 10537312397) (lf 10537312397)) (lf 106115557138589) (lf 1153054011731607728) (lf 105564659515436)) (node (node (lf 55528357437477) (lf 1540156) (lf 55528357437477) (lf 55528357437477)) (lf 12027736542807803314182) (lf 70927023743073) (lf 8855337969871575646252))) (node (node (node (lf 11208302727) (lf 8707745985290935238668) (lf 11208302727) (lf 11208302727)) (lf 1062952877965025444) (lf 8255168603) (lf 3522871)) (node (node (lf 2080579607) (lf 7231862348601457147924) (lf 2080579607) (lf 2080579607)) (lf 846777897163456660) (lf 909419) (lf 3424633)) (node (node (lf 10805829775) (lf 9445624768634053771300) (lf 10805829775) (lf 10805829775)) (lf 12819325087) (lf 16980582645) (lf 125356405981236)) (node (node (lf 8412526040113757855876) (lf 8781587035567761784900) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 14027399305) (lf 9482770506746634698944) (lf 8486367063997741006900))) (node (node (node (lf 900812294652502150) (lf 129751768203276) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524477583) (lf 70925010214945) (lf 3342667)) (node (node (lf 10330428896601853558792) (lf 8707800032884510294036) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 4362543145) (lf 62129856929895) (lf 109961363914776)) (node (node (lf 53330676293663) (lf 103365904662576) (lf 53330676293663) (lf 53330676293663)) (lf 106115691323553) (lf 8389615675) (lf 138551887888456)) (node (node (lf 10920724719606218145828) (lf 122059079008326) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 184724396580936) (lf 3195149) (lf 78074452492296)))) (node (node (node (node (lf 1409359877) (lf 129751499767816) (lf 1409359877) (lf 1409359877)) (node (lf 4094042157) (lf 1818718) (lf 4094042157) (lf 4094042157)) (lf 1531287650685190164) (lf 3522841)) (node (node (lf 1204243) (lf 7305793436785970806798) (lf 1204243) (lf 1204243)) (lf 11216124835161333661736) (lf 64328745918501) (lf 3391845)) (node (node (lf 10604478610) (lf 8781532972581023940640) (lf 10604478610) (lf 10604478610)) (lf 35738222026805) (lf 13577380161132323242032) (lf 138549069316126)) (node (node (lf 1008911880453062808) (lf 122057602613296) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 55531042054213) (lf 1153061709118554334) (lf 9297996766251510611992))) (node (node (node (lf 11074183301) (lf 7674638245168773726220) (lf 11074183301) (lf 11074183301)) (lf 59927477723149) (lf 14430052505) (lf 3309867)) (node (node (lf 83418980840616371656237060) (lf 122055320911886) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 1482805) (lf 1892455) (lf 3285391)) (node (node (lf 103914654638229) (lf 103365099356196) (lf 103914654638229) (lf 103914654638229)) (lf 9298023808194401697948) (lf 2056437) (lf 131952938975276)) (node (node (lf 88255274414891845003001860) (lf 129754989428796) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 40136939708425) (lf 70926889525313) (lf 9371972904725949218860))) (node (node (node (lf 1122313) (lf 9445624755439914237964) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 69825498701915) (lf 3178821)) (node (node (lf 10671562903) (lf 8191147083631627206676) (lf 10671562903) (lf 10671562903)) (lf 466967) (lf 62129722662957) (lf 3187075)) (node (node (lf 105014166282383) (lf 8707800041680603316260) (lf 105014166282383) (lf 105014166282383)) (lf 17114325151) (lf 16980549861) (lf 123157785346106)) (node (node (lf 11342766243) (lf 130855037943876) (lf 11342766243) (lf 11342766243)) (lf 1827025) (lf 3195139) (lf 8486367067296275890234))) (node (node (node (lf 147337511018500) (lf 7305577264003856629774) (lf 147337511018500) (lf 147337511018500)) (lf 131403519221903) (lf 17248821457) (lf 3293521)) (node (node (lf 88520954929289) (lf 129752305074196) (lf 88520954929289) (lf 88520954929289)) (lf 8120639513) (lf 13503521126143666995246) (lf 138548666662936)) (node (node (lf 10625612834976808796184) (lf 107763951239216) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 141300197728433) (lf 16980598971) (lf 123159664394326)) (node (node (lf 97318121824393) (lf 122059079008326) (lf 97318121824393) (lf 97318121824393)) (lf 132506252353737) (lf 3326221) (lf 87970057289736))))))
set_option maxRecDepth 524288 in
private def p18668 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeb2596c52309dd2cae1ca804b077e179433383a0965300d40298203149f04440374425884210942a4410f821e293a593c029077e2984592c1b707452c6601b8427163102f6074841501792c8e01d824301092c861e4805900e12c7e5288092813302645268212963b004c0384b1b8346084a58cc3d5074d2c5e58283a2962b044403b4b138906066a588caf700dd2c1e0238a6896030e240ce46a78d2a1a9a57ec13115011bbe13982128dd706a400c46e58712149c15d46c7882a032a25ac1310d8d12b625684b50a911b8607f869e8dbf00fc58346d3806e01641e480728da300d4101806e8d9f0ddc58046cd803a01f2083c047012503f607e810705dd1b1636286108d97011c04a46c7814e032a35fc26914a91a8600b80c88d3f07fc10382ee8d37011c2fa869994a2025232ec095000e084a326c01d0c99178601485e08cb30e5457e43a1872a0e821d2c39507490e8e1ca83a287670e5c1d943b7872e0eda1dac3970769183e32e860e8c3f197430f45e58cb21792320c6590c81182e32c860a87b71b841ed400b8dc2002a315c6e10c55116634c84588d231a6434846858d321a1234bc6c70d4119c636386708d2b1b9436545df8dca177a33ac6e50d3d029637580a4891b1a5c24646738d7e1bba336c6d30cd9194636f86508bbb1b7c2ee453d8da214f232ac6cf0a79194e366853c891b1a6c24644598d2a11621edc67507b5194633983da85c3195417046118ca60b82306c65105c1029630680a48c1f184405245df8c1e0292005c5df001517962f2800a8bbb17740054b0f806e0ea2586c5cd15192c2e02c810500662c261e78070960f0bbc08382d101912c1633085ee8973081c0ff84b8897b09dc25e46c18d2e1b02581c5970a012bd60828af496030e0c57b4aff80a20e5c2f786030cd601940338093012a0ed406c834b03b2193257ec029047a12842f04afb8bde180c032809301d2051c0cb4af780aa2bda57cc37704fa0aea57bc05705dd2bd657a80ca8c9b2b0403282fb0c992bd6009806e8b27164c0fb4af394fa1382578c3bd00522bb657683f895df007457745f38cb217ca577cae915db19ec575c5f700f92ba61e083f880f311c41fd407780ee003403c4a6180962b020ebc2e10a7a298432841cf83ae00440e74ae782ca0bba32bc2e10cba195a572c5ef0bef1b842fb4ae380860ea256cc36f138518e656c863895c3014c019806e95bf18940bf4add86ce0a7236cc11103391aa636c86a88d971b2c29e46b3802a0742309c6b30dc219ea035c6e10c2501a6035800100d11856369861495b70094016884c95b31b7c32f468d8db21a3256bc053006201ca313c6590c4d2b561b3818295a700dc1ea83a895a303a40654acf8afe0c6a566c031010d2aee55d819c959704cc0434ac9820a01c22ffc6590bfd189635f8624958f18e436f8642958b007403f4ac38c9219fa560c01d00cd2afe21380ca957b109c053804101952aee1bd838705dd292e52584e28c931a5c3244a9380522a4a55cc025025201f255bc15d02be0bba55ac1db147d2ace52584e08d731a5c35c43ab80860eaa558c03707aa0eaa557c0c3155b0c1416d4a4983462922555c0650c03180436f85ec8cef19dc1ed4aa98cc219ea553c029154b01fc551c3f7154317fc32c86808be31b4c2f84a9f8c062a7637086b2953709cc4d245cb88a211342e58a998ab6297254bca9100fd2a5630186618dc21982549c07d07422a462ff86590ccd243608680708c9702e448642c99326262c1de8982816b02d432582c8951f04440384a8d86222a1252ec3110ae119360fb82e114ba18c22f4c5e90c991b6e2be859e8d071b94341433986720c042b082da8daf0bf436d465b8cb61b6436b46db83f218de2b586370d8e1b6a2f3c4050bce1a1420e4623830217dc370862295171a3c355c6c70d551b262ae83070ae1192e30c80f48bd717ac364853c8c331864372864a8c9f17ac32782e09513196c31ac6d90c691a9637586a4950f03d41708a5d0c2d2a162ab85708d8b1b1c362493b822201d230ec5e70c3920c608680748d13089c11488468b4324ec11788308b2b06dc0fb45938d4a1bac3184541845e134427144cb8dd61a22142c57d0b410a0e14182e9050912f60d481e8897305640aa82ee8923165429f859283cf079c24884ca872712e42a084bc87230e4c17183909507056c540c0a7023d158e01e8086896f158c25b45a386a6168a09ec13d070b00e40434379870a0de41774a7f84a200ec0444a7d8d6a198e369866294f70ba41c64a79807a0ea253bc03d01110c26184830f0339083e121808883cb0794266420b84160b941074a75804e08cc03f829b0bee1b843224a738dbe18e22f0c07f0bf2178433183a294e30e5425083a28c7f0e54250802f0745178e2f1863e94df00bc1ca83a3038229b6332862f8d2e18ba535c3e107c60a2231dc6e10c7529a613480948c5329443144a67812a2936526863a9493009c524807e94cb012c0334a6389ae099c1094a618dca1b2a334c6df0cd1297e26884e094bb1bac3274a5b84be142415b4a59840601ca52bc6390dbe17d252ac0510129294e2fa8a518dbe1802527c0ff05dd2936370860294971ae434b85fc949306f42fc862d8da618b2523c405085929160f282ee948707942654a418912129a51fc4890989) (ReplayFast.packedGroup 6 0x2ce2486c3cb08010b36019890c839b00d41668205039931ce0188c4a98e30a6c17b829c98df068c5314b61804e2d82636c147012131ae09b838498cf2c1c1348c669833294460c4c6996ca319e321829a98cb099414d4c63807609340444c5980960f0462c8ae898c30c1416b4149809a05240494bd9821a01da361cbd900c91ace2148452801b003435946418c821b0a62fc48f09913176240819e98b7011c1fc8c59979a019a62bc3c115d22f345304c5580620222629c159032931462208076989f178c10b4c4d86060b5a625c1410109312616981cc988f07f40d481cc988b080c15e44ab896212ac2a44c43829a1eaa0a5c14b020d310628683fa8db3120436c4c3f844201fa61ec4cf09aa194a61dc253011530e609680828c27184c2704c3780460f0c1d04c3580520e82619c04717e606dc5604c3197c228fa080c27b04ee040455b819c97c7012c1db4539847601fa23fc47f0801107e2c784ec8837107c29c841a85bf0bd45f140fb81ba291a079c0fb05be03ca576c02515d930be1ee83df086930b650c8c2b877a2812614c3c3008e17d42fc8a510be202540498067183a035c1a581d905f62a1a5eecbdd00c9309e02583bf00c91076202841c95472a8c03e438f86160e3a612c3c307ed308e28a83f8907b00fc06781d3802e074a190c3210ea11bd637a870501721c2a3d9c12f00f915a62a585688e771cec1fa87388f5b1d643b4831f0ec11eae0238bd900cd1ea6117822b137d1e9e3d287a70456089441e47a7845a1e963d287b30f520c7c3d647a58f4a1eac19487a68f4b0c8c19687a49843008c58b8c1c983f2aa41fb4c1d8786008c0324c1b805201fa555c0471556025260cc67907f1305e2fb867b07f1305629084f096d300a45b44c138cc60e8a070c0e100310246023809083f30d1c14881d903f1304655483f8981f00b41d04833847608d411c88328dd317a43744a9780522a5c1d04c0d808e019a605c03f019117861ca85e0952b2a5452a4c0994a22952603c4cf0ca1301628d83fa963f011c58f85f4980700c40384c0180a20eda5ffc22f00fd038e07180df00e12ff60188b989497292c0414bfb80a20ed25fcc4d716052fde2418381033d2fd655083fa97e7007402386cb01262b04032834b01ae0a340ec864c859f042c16780c897e317f4304807f0002024a5f7c4d1042d2fb602583b497d72aa41d04be9805201f25f3c07100e6037c34f41f985ee07e2544c1db03f10dce0f0820883f307e45448372972b01045ca4be5877a0fda1b8c54b0b6a0dc25f1c0b901e929c61fc860b0129164e2fc85f70cc629c42c983a297b7009c11e807e8dcf2f1457446358c6a1b9a354c13317b5083e01d820e8d1b1aa434684c50a7610b25f0c1a503ba084a5efc1a31737069c0d286328b27012c2f7866b00ca019c1db82fb0b252b462f88ad08d4f1a9c55a467597362a02319c1f70c66129a32dc04b168a008c1ca85ef0cd619ec03283b507ee03ac239817b00fa2a4c2fc86830cc6154c1d146338cea18ca1b8c5690cb60dc25b3c01f16cd2f765e683f68203044c08082ee97b7056c0cb4bd9963e17b2541c13115052f5e5298b3297ab068c0054bd387120af25e8c1370ac5182e3058680979f04cc2b14bcd8be61a022efc5df0c19235611388d49493089c5244bcb80962d1600e8b4497932b3c0924bc78966091427741bd834606f25e2c66d0cf92f0e550807e978308bc4254bbf8536025c321ca510c852ef60a680969777001c5d14bb9805e18e45384bb7802601d25dac023077e041c5d9ca95074505a60b48a809763125453c4ae1821a2b82536ca6d03792ebe0f582b6975b19841d14bab805e12841d24ba980a2024a568c0230742019420a8ad0974f13441ed4b95884e2e525d2c269012d2e8e268822304252e86268821296db048c5b6811e973f09cc52a46358c6a07e25cec36105752e6e1ab81229733092c0444b978dde293452a4b95878e0e9a5c9c4151723198c1d04b8f828e2a02081c11502060bba5c6c27b01390afe5ac8082813f005c04f81d3057e02ea5c5c10d1713014c3684b87806a014c52c4b858bde17dc3664b8383520bba5a2c129168a2d9a5c0c4d704252b9e0b38ae696ff1074345c6850ca9164e0ed859315691a0e202842d083a1a0c3454b7d884e0e9a5bdca4d012d2de65b9818116ef18943034831806620c25bac03500e12dce0a6809296e3024c529807c96df133c27d84e096db0d5c5674b4389662d0a5b5c04700c92da65ac807c96cf03b40324b6584ca0252128c251007602325b1c24b01152d86119807e96bf2d5c52a4b5d82221b425adc07f16b32a441d14b578c0617dc03f40cb8192032c2b382d896ab056c08f4b53844e1bbe26b81a30ddd19de11084d7158a17fc33b4b5189ae0f6a55fc041157d1806583860100c52b8e00b81d081a712cc57140cd81a6003c0664b4f958a2b945604b4d8226067a5a5c15715f92d2601f81d1002e032a5a3c355159d2d16572807c968709145964b27964e2b125a0c5f514a22cd2590c03716412cfe1ea80708cbb17f42fa85e314a2197259ec00701292cee01b811116412ce659a86030bee020259bc24b14ed0eb602184b3075916062ed85d90afa169a1acc3590b02169a329c4a70d2e194a59ac26514a92cce13986ca9663295c1094b2f884e)) (q (ReplayFast.packedGroup 6 0x135422b865094fb0ef41e1881680930fa4024445981461162024cbc313320124513851b0052305c29c430186020bba520c0290f011b1e08686c68f2311cc553478199920fe2126c03b04991b7601a8a8e800f001c5d04049809221b436acacb001e055c099811e8d5b134457946a589062aea342c3930f1d09361268c4a86cb10741b28ab489a7134c61e404980922832340c3a314fa139232aca63158e1102313c4cf07b503ee34880fa887b0d4c2d240f780ca019c07481eb1079012607b843d0091187628684cf094233c222cc4590ca9105e12f8506809301244cc4345948e2a2c6184049809224a2130c1a3058606ea024c81d144e01241308c231451098628d802309a2088c5798497093a19ec33f867d0c921b042f88345145107d60d584928093289c40e8049190201a61f58a1e8093146c33d8a9d0c3a134401186610746125c61b8553072a01241ed8575080e2dfa024c51b0cf62a7430e8223004619841d18497186e154c33e85f10c7603b45b3841700d2001c02481f517462fbc13085770d291876268822309c515ae1b38440880b10142b4c68b083911a626784e28883099c10f829c8877034400b81d486df02bc2ee436d8a3630421a2c4cf0cc230dc31d8a9d0a360e5411182671746085423483db09c631c414e8be1000e15dc1a28407183a1a54075860c86cb1a1435642ff8aa60b465208a3f0d4a1a7207bc0f7141907f65dc8cf28217042c16840f7887a0fa443681fd01ed0a7e2508370840b099c3a641fd9252266428d81fd040a01b43ba83ef0a69081628d81fd03d6014c018807107f219fc32483ef011214d40f2821b0dfa1e4414d829f02fa07741b6836506de1e1c220844708761dec3c987810ad2036432786d483fb2b5c029803100de11241f6851b07de14d43c3814f88e6287a07bc86d07d210f449680f70cc619f41f68143990228ca07bc0f7125a00c4044821b00a6027412f83ef07da050c0f589a319da0fe4561829a828714d401889a319da33e207bc92d140a0fbc4d185350062017c1ce8ced19a21dd4340862707da33e40f2806d0f221bf40a183930f1e25bc5198a3b005e128c23984c307421e1c223843b0f261e0417f856b08561b5436e864f0c3a053c07b4143840a07f457340858286021267cc77500a601bc2248787030b11cc519414f86ca053c0c180b70309098e10281fd05dd098613082630c1933de09c812299eb037c17742d185a2302a56ec23915b933ce2688229163533c61148af29823304431f4cef899e2bca676c515147511a626b846894bf088c52f4ceb877a2172674c2670a01095e09d82569883029c09c8c0a88d3099c27f443d87d20fb41f78a0d0a6a0eec1ce839507860ef449082c9102e217450289ff140e146c0298031159a11cc62080710f0e049c33c868101d210f46038627030211a43c04ce793e20efc40c4ce587862072671c1cf06720af2571c00f15c52496096892499c325641008a10936b0b4c09f834386fa0d0a0b4c127025a04a44da816911c5337e1f78cdd87d2281a548c08315220e8266dc22712a5336613d815f0139335e2888a2a97870ef44fc4b81805229165e183f892430ef4490420183462e020f3c1e703a208045224cb7996e3202488c22712213356113895c960b0f0c01f81cf03aa07ac00b8c0b01a203a420a8069160a30da669c47308ee2892668c3bd07f1333e0538139007e0b4c0684ccd88e60fea554c3a115520ff2665c1d5002e04246054cc9954230fa663cbf500f933160ab809c9987159416c44bb8a7e151425d4cc18b2e1e5a61cc029077a32f2536c2d3039d0dc60178a6c85f30be41b84b2b80462caa5bdc27316f530861e18c208f6700b43d9448d803a30e2167c033059d0e6e1cd848c871f0d441c74c47806a311a2ccc3490b312bce57983a28ab3156452e4cbf89ae085a65eccb707f132ee1be82bc99731b3c0cf43cd80b20f3452c4cb795520e8a65ac0df02d50a1e1a782869967105463e4cb182620564375834d0331314e0198ac9020a04c437086cf18a531f601981050969290e01a8c7c891f123c5214caf879e20c2624c03f189132b61dd83f8995703f46054ca9807a0232653c3c9161d32961e98b0e9947012c60e4ca187822f8a18cc1350632056408e46e1994201c437080729943015c02a810f193f1a7c03b4c9d84a60222564c0331591326e08286d094b300d452c4c9984d229d2547c053151d325e02c8b08992b095c53b4c9380aa30bc2284c91877a18fa5ddc67914a219ec31d826517762d92316c62d0c792bee0238afa991f035c32646e3818200622f5c04716e5162e2f586e30b15323609b81688c27184c574464784ce06f414d862d0c8d322e28683f8975f097c5d74b2f80822cba644c03707920e9a643c65f0cce198c52885f30cfa0254033829307f129b653683a2990b07c40238021190731fc0334c8188e60fda219c3bf17f50f2e1e58433089931fe2f68a5116c92de62408400968f05345bc438f83160e3a19ac335168d1bae053811c80bb01743754aad8aee162a2b3c46501f5031e2b380c7155915a617f85688ac3158416c4c7d840607421aec35d0b4916662d785730b312c7e58f86cc96f72dec3774b85803a011c5c28066860f0c1c16d4c7b860e157416c4c7984be0aea63bc52d18eb163c2784b398442) (ReplayFast.packedGroup 6 0x25923f9c63912e51e3e11786fb14190ffe28683fe8e7b17840148ba309a904061c4848302011bee2868b808c7318fc31c82008dbf0e2429882b88d6b0f5c5c346ad83f20e8c33285e319e625c213ec07907c609f2325c13119f915060fc86ac84fb28342d4807909b60e7428b854107760ef431e805307da0fbc1f48b8719be336429989ff0726332413e463d87860ef41f488168a8308bc2a0458587da28d22a0c517170111a62c384688a4f12843404315982e25820e1c829077e2822048c4a112e501e604883bb0386310403c8481080214a41178a29118230c440e41c381220eec11780790902100429485090052070c0888b150562067c09380830bfa1ae45148965099e128427041c381220eec1178079090210042948509103a28a40e1896483f312844b841c3958a133c18a4079941a02441e180790776310440e4079941a08bc04883bb03f2136c1ce83bd07860e4c03c8cc9102e282408885170e7a01dc157878e80f308bc014807f0bee19ec2fc86630bfa18bc26d839d072602441e183bb03f201e42508bab103a0444585873d00ee1bec15781eb0f1e070c28b864a80f325cc1f2851700f225b21ffc50b14390c562508ab2842f005410b427d8b2e16943f94217802201c20e6c05916b9026602c83b8812302441178217051600a413e809909ea14a447e89b7025e020c240890d080227e41eb85931039026613e8091045e085c58b81af03f20a2c0148099039a28f45d9882904060f5c58a41cd91fa07342858a28839b00a418a81cd13810c5601484cf149626da13ec22f03f228ac0148cab141907362688a4a8133233444088cb19f62272048cb17048208bc0fc84db005223040e68091024e020c2fc86630746125404c881d04f3080c0068b5c813316145c2852903d6149a048c1cd11822c5c120837d045e07e426d80290122080c1e68c45056614a412f89f9145228ac02884cf19de1254521800d0342296404c83ff18950246014822f06fa2c5c12088c1012220720e6c8c1162e08bc0d781f9051600a42a08cf104820df410182b304f209f418a81cc8b0b020c2fa8a5104820df46728b850e7203a40f5852705660ffc5f04091958a17d42fc8a510be202422a0c24106fa06bc14584db0a66311464788191766286a1a1c415024e2a4a18ac10f002a1b420e6c0350406073210bcb1703f208bc4608a2b042e16140988029062a00fc1a1881d0406326c57a801300ae015420a83a10cca1ae42a0850915f21b7a18ac21700520c5467c8a3c862b0c542c2c587136d0c56098802919560c542c2882719361b3c62e4585807e0d0e0148ce5152e03a45ad4315807e00a423483150d6a080c5c98af4862b11a435d85ff158a207210bc02906fa090409f82d306860cec2c28315007e1344340849503aa005c0d080d1042e10545c8863c9a1f136c3d44bf3843606bc01483f90cf619e433e866114a217c41d18bf3092a290c4074d0d825e26da685c12f11e9342625089648123011c5b58ac101d207ac0ca809105651b0e02386c298bb209c50d810518b90ffe1ff85329a0f005c00880d09a0b17bc3018bf29a070fe430580969a0304bc4814cff8b0e1e5267ec0a70dbd33ee28584cf149532ae28b8a44982f128431f86650c5e178c6798c170379292e2c3812f149511a6285846886ab0d546554cef8a1633ba672cac515ca2daa5d9cc1d158929b61208a6c96b7105425a452786fa2eca25cc49516b507e629381f902220eec03b848309722c02664c4a109aa31b61de89529883080c58a45278a4e07e41eb87e88a4f149c284822f005230f65228a0c839b073462045278a4e2c5e32c89648a4f07e41c48203188a0aec10d88c104be00a459e41f9918207e458b8531103214c4293822f143630c65eb8ac4983b011c2fa85f914a217c404980951862019258bc8c103f208bc58b83bb0fd2283258bc389141a121440e8029158a011c2fa85f914a217c4032806701d207ac61e47e98a6231b20fcc389118233940fc823d100a0f0c58b41f999ca00a4460828b00fe17f435c81f90fd20f0c4138cc910091fa60148659191d07e601484db073a0e4c1c485a902da30741e188050942120c03f85fd0c5e1ae42688b3d037a13840fc83f50fd13076293802900fe17dc1c48659183a2012672c22f19c92c5e58b850907f219e433e8a510be22fca672c8c119ca06bc014828b191e0f0c4138cf984e62cf2647c07f0bf217c42fa8a511746323c4134ce5845e3392678c02900fe17e42f885f514a22074647c0470d96024c032826b04de323a672c52707123394014807f0bee307440e4ced899e14342714cc98942133c28684e098f309cc32ec65d00fd31b62428400967b01fc2fe85f50bc6294459e8ba097d72fac1fc4c4b828e066a620c10f16212ece12082bc962f011c10d80291766097c15a81eb18b6019c26f8b169767011c0148a710d96137c5d94c3d833a0aec048c14704be0242618c0d7069609d613a864c8b2700a42c94c1d808e17bc3018ac10d96305e0f58c7897c3097c636819c87370b4c62041a7834e0e6a5dcc50d19dd2e8e2868a4496b3020c24a8b5896ff0e0409a819895970d341988ace95770efc530436f86de0192351c4890aa6179e25385e70d45027e014849511ea04a404f4ab58356006226ac4a112b901260248a0c88af))) (q (q (ReplayFast.packedGroup 6 0xe82199c09f144d034605383a30742125420a84ed02460ccc0684355821a0e6a0f4c22712a9032625f81e880df23040548029072a03244d9891b00de049c5498b6900fa17d42fb8a510cd219ec58583f707f226c40fdc3cb0acd01be037820303f501be082803300de0d5465c40c98192249c09f810506fa067c1aa820319a90d56082803318a22bd2064c355027203241018910819300cc10d891105a6312400b810d01910d5610d813f020a0df41aa8195033e080c0a3846f07ee19e45288ba91616336a1e6c22712250d56082837d197606541598509028e097c68140a981522304506821b079a0d5440e43cd805201f42fa85f90bee29442f8867b07f214241e6881c86ab00a40ae80fd18490cee113895e81fb05c40bd86c28153086c01480a91366203c48d889d03f606bc68285f70cc201f4093833b0a1203f40f58b8f0f5503f61d18495007e18f40e881a901f90cee01481af1a0a17dc03e81270cc200fc02383f917e619f400b8ad083f7089c4a040fd81fa0ddc15e40a9843600a420e81af05a602a444289270ffe34142fb866100fa0e8c0938495160902a6169821b013e04fc4da837d06761324345857f0fee22ec58284e709560af415c80a903f60d52345c13f05a600a4345849507460a9633385f3103a00a415281eb18191a2e01f8cca899306bc10d8029104a28644648b05092a2eb46824479844e201220ec22712c90f366068baf0d950d160238c0d07f202540f58a5a835714441fc409f868a06ac23c809f0d5a00a437d812d010617e4331863f0d6a25921a2c09f035601e41f9868a83571ab423c809f035600a420e84c9079a26dc09680830bfa17d42fc85e30cc60e8c1d088c113f219a452883448e83080c25b44c9883a1ab40d58029099204b404185f90cc618fc4b244d5829a2ea2264c6591281027e0d5847900f200a4356874107de014c3c789b3124e04b404185f90c2a198c1d184d5006a080c5c38b8915c203a404f8ab5079e045426484bd02062b9c5c6478f8e820fbc3568029083a01fc5d185f70cf6161664085848e83283420e86ad005201fc2f08a97174617d42fb8a510cd219ec640844b11820fdc2b389f88e7b016465746fb835626da356c1ab1a1d105e25f84168acf30045fd8ba914aa077451f8a8b0acd0d1626883448c7b0e8c1d08495082a2d222a0c27704f6040a0d5c1ab08f22c5c2a083ff970e0f5c50641ab89b611e458b8241045e080c0d580290bc218f41ff468b87c6249a31ec509148915061178479162e080c120863d1182178424a800d0d161504014807f0bea19a452885fd0bc6178454b84d10b260d1450d83e713e11a2e58b847904060904117863d118200a403f85f70cf632045228cab17461424345837f056a097c59e468b946e0fac51e41ab848200a41ce81ab14da049c5ac463d962e090423c8203045e01e42f08495001a18f42a089268c7b01e41178479162e00d410185e1092a00a403f85fd0bc609040e881a11742097c5228cab0a120584498463982722a022c9c02918f115061eb8a5889bb14c423f44b787ae2f6223cc16f10390f2e52a84fb18010d160288c0117f62e7c0a48b73068909d6096880c838711e4200416f83860f8c014822f00fe17e42f885f514a219640e1828b02de10741e584b7008e33945a280eb11de09d42c944b791022f2c45843cb805201fc2fa8a51152e1054460804719ca2dcc5a280e9120a11e41e54275808e052c13a809482df00a4117807f03860a2c05584b702de0f8426e416f805201fc2fc85f10bea29442f08497093a2a5c5998669005205bc45844dd8b26281a25bc22f083a00a403f85f514a223040238b7308970f9450f441d80f224a21ffc4950e7e338c26e874082df012c0b78bed01b201921a4c0d90d050bde09488d882df19a41ca8c0717da05bc203841d08ae1a2a155c46f08010a960148a6d05a6312424a80170746302c33380e90be62daa0e1ca0d103a08bc0e1828b0df600a403f859304fb0fa44fc41c3845e00a40e181071181070e32c8079051633c4442410780fe17dc33d85f514a23394083817507ed06ae01f82d314da312400b81ab096e03420b7c6690d062fb20b0c37f0569057633d86790cfa17dc52885f10d9a041c0b78b6a81230dfc15c407980f205841dd80910386014c66c809d02ba1a7c58a409182c20eec13e807902da136c1ce827704fe09ec0e1805f07da2e1c1f48393099a0ffc3f48091045e16945bc828b054a0aa415587b10f7e1eec3d082f706922a221ffc07903860ffc088848301362c021ffc4db073a01e40b083bb03862e1c1c9827f04fa02441178533147a0ffc3de82a11629070e03c8161077609f422587e907d2070a225c63d07d2339a18ac4a119e618b40de416180f2112c0298cc500f2112c594807904be112c0298cd907de09f43c783890a8208bc0b086ad0629058631c8160862b08bc03c83ef00521cf418a46ad80f208bc1f7825f00520fcc39e86ac8a8309f403c83ef04be1e3c01485090a6208bc39e85408f1f00a404883a30cca178c40c822f0fe5121609a8194889701e41f7878e82c301e413e802903f20e8c33286670bc617fc041812710320e2424287e90a62066c0cf81610896160240cccf312e91e3e117878f00f20a2c014882700fe164c66e478f80f20f8c3c746398c72) (ReplayFast.packedGroup 6 0x2e2401a80df0616053c25e82ee829f317c0f3414384920ae427880a7066233da048c2490a5a024208ac20703fe2b9a080c92901de0fb4506814f154d00460088b8708390326092811f026a0c6a008c01100a603bc04f8cc5162a0a8415387af07d20fbc0f287b505521edc0298cd907da032413784830b4a1ee427c85b9147903261f483ef162a079415087b505521edc103805319b2286c50c84f909e2040414287b8802303bc5c380110192045448882a704f609dc0148cd502061bdc3b2817902fa2a8a08ac01104f609dc22540c9802209ec13b80ef08960a8439c40bb844e236c0948ab916d217dc24a867b09de14241fc4011802207fc103805301532b9c04e401181520fb45c380ef0022086c15b852d090e244466a8cd30ee1004602982cd07da03bc494801111ea2a9c2398904802324a40298073002201dc08a80e9059a02740a383ed07d22e1c077802907de04a404185fb0c4a02ec522817f0a122e7205dc0291436135c4ae89f1057a2854138826d0176032457340a980a60b341f683e9170e03bc04f83ef015207940a181b1079a1d143b98909147604a427d8aec8287065449680290252020c2fb867b143206040c28be481532e1c02982cd01de027c1f78143043602a415b82b306fe14ca0a1c3ed005206544968129010617dc33d81431431065647b88d30f22241a0c0c9f31902280205dc029072a020c2fa85f90cd2115c32886150cc60ecc1db845507460e8421580050aa6126c05d869505821832077c3e301de0eec5c3805307de0b340c0825f07d200a415e83bd032a24844778a0712a60abe1578ab8857b23d4493895d143633540948083055f295c10041818776014c16680ef07d202741f68147141a0ef449088ef13fe04a455c84730bf618940c080e902ce059464f426f8e761cfa0f4c22f03d106c6117833a81f72fd403f40a9845e02a2077c3e301f601e407783bb162a07fc1038a8f001e014c66c8ab7013a0aa41508bc909e103ee1f183bb170e0fa407d819599aa0ef466d40fb86fa0f8c1dd805300f22e1c01480ef0492044458a81eb040e07fc55b809d032a0aa409384ef010612542fe862f037a2592077c3e9185902c616980b081a31c3c38385b90e2902c601f80b0815308ac05440b187460e8424a8415087501be037833309562304058809f00f60a2c068892911fa06c4094881d05c228341eb87390e1209240a240d1952e027c14588fd036220740688111054a27e402c83cf0da22c5437b8739040e02e412482d70ea502c646084ab066601bc05840d186ea2832058c0d1043623f450680b1103a0dd44948129057902c604f828b016103461ca88fd045626dc068892902522ae45b48a930bea17dc52886690cf60abc13783f881a323f4145809f0162207410d837d188a1072058c029072a011c06880ef074202c405b8b6b01f62aaa255c333005214242978c3d00de0ccc29788c10a1212ac506802907f219ec33c85f714a201f425c8593925214a609488fc897300a42fb807d024e19841d088fd0f6602dc4db837d0222065437b8147079e2ea44fc44ab9182283401483f90cf619e433e866114a217c41d18c33103911e61f28a048897040c03b4433845626ca0d8c029072a01fc54b85f90362304a204c22b11a906c62a9807f0bf217c40d885f481a300a41ca80d085130ad4108c2e5051106c66728047181a0bec5ef836e81a32da4549807d0bf217c42fa8553008e2e145b5836f036e034207dc5ef0422002a077c04700520e5433386610be634145b58c0d036202b42f240d181de2e6a052c0b7074101be014806f014a230406884b901f614bc0198a97082a043425b83d70406081c1668739002609242758561019d0dd624083d7080103ee07d8a0d05c300a403f85f70cf60a94157c92913f2320422542ad94ba114a07dccb3152d0346460806f015603ec40e802919ca2b142fa85f9152e294433485f101a20f744fc40fb903a02ac03788c106ea2832068c029181a0bec023843317c62ea452a80d903b60d2c06882e116e603ea144c2e30511034617d80470d96024c0ec80d082e7231c1f288b081ab092420f40a580de027c01480a500660354086840914320f5c25b8071008a0abc496807f0dee1ce42fa82ad14a21d940b98092855f12042008529055e0aa451d82730f45102604f82a5192e2812152c02900fe17e433183a30bee19ec2fa866914a22a5c522826f83f60fda07ac4d70b25035604f88c8814b01bc04f8029072a0a2c05281af119220946728ac5008e17d42fc8a970be2198c60683a305f6154c5cd85dd0d360354135826f0c99029603780ab013e00a41ca88c912de20946728ac5008e17d42fc8a9714a217c43318c0d07460bec0f681b30bba102406a80a5054a03d2052c409014a185a1bacac50052041c61442a58296177a068c0d706962a1a037c22b136e0ccc03782a501a10af65b4849509dd0a9610d852f083a080c16982b7057a311c1ba8a6a81a301bc10d8029072a0a2c199852f118203445498b6900fa105424a8b2d199e11e40148b85036e30744b840d1843600a4093841d007e0a9406840a9844e250a037c0a9118201bc4db8a0d027212ac101841c895712ac5b4849514da1072255c0290956197c3318a510cfa32041fb8a1f02e22ea4264c3e513f112ae05380330d8e)) (q (ReplayFast.packedGroup 6 0x7fc07781be84df02ac41c826d07da21aa136c1a309ae008c1df804b072e32dc64084a3093619ec33c866107b6002c3348457186e101c5f6853d0856183a078c86101e225620b7c16f10da06fc10cc22b136d05be0d783bf00d602ac1cb809b136621940b7892515262fa45b485f50aa619a45f18bed0982179a050c229014107e611680a0837f008c1df807f0bee196a050c023077e0e5c5dc8c8b093a125c33d8679153a1984313866919da30dc5f68575080e15a2035c92904de28340fc809b014206b44b281bf00d6242459b88ea837f0f041d7839d07b206fc484824b01161ce4112826c837f00841e0804b01da2d9c61085ef0bda17c4251849b0cd219f46508cd1190213ec27b8218817f091c53b40a181362834137881d0a1a133c1cb804b07822ba413b867b0cf219f446d863b16a219a42f88021034608a45f78ca117da019400586130af6130420580eb0c1e127c29e406b8782012c1cb80ed003e2d9c2f785ed0be201ac31586690cfa32845f684c3098209ec26b81a3050a002c27d8271014602841fe8473085a1a3c34986970cae0b040f981bb037e086c2528553017e022a142c63b0346084c10d822514ee26ac4ee813b187509ee4a48b3712cd086631d839703462d4410c85dd0af6116213bc04b15d22f345b3426f841e07e2136c13b11c9081e1b5858708d2171c33986b683f307e4506417f82fe17e205bc67b0cfa17dc33085f10d9a30dc05b8ca283f321b404d892903f220720ffc3bd005e0e5c0258bcb0cb617dc330807f164e30dc1d185ed0be2128c0da86690cfa17745f68c8101b7036c34141f987822f2c47e40bf824e02fa0fbc4770a220ff20f3c3c11795075e1e089d483630efc5e540f180960efc017839709ea335426b81a3152e01fc2fe85f50bf2178c33486510bba17c43318ce103622f8c5f6840701b601941d1827104da15ec26080f10946075a0d6c09b1039059617e81f68137026c5c4811101362e1c1ea816501360044107885482cb026c5c383d502ca00440b3c3ed13c505960b280111239059604d820315c2059404d8b870776320433d85f715720044474416587fe026a081c03707aa2a3a04dc167013600441f789ea81530f54166409b81522b840ff82070066014c0538ae7013a026c13d8019150206b409c8545063502a602980a919b2059401b83d50dc102a6081816514ee014c1ea8ad7040e07fc15080a882cb00444ed410387c60594008805310aa00dc08181f90139040e008810310a906e623b83fa82cb2594113816502cf040c02981668207014c13b827b006e0f540814167813a00dc0fc416580222154137801103ce014c04e814707da0044475891d0372278c0948ab90a1211cc2fd862502ce05940c1869f173909be00889d483f3059c1ea8be68207040c03841e784be2154475894d055e24720dcc85511d624744f18ab908e62fd20d8c1a3197d05e616181c08287009c01288d6802300445c583ef02f206c40a18968810b091c0424143805e05e40d8814307de06e40f58a3b03f218fc332862f045206f20bcc01100a605e20dccae1002106c60dc8965032a0f8c506417987760b3208acc6d12b900460088115041e2592008c01110d904561f7811502f20fa40d383e31435069e1de8a0682f306e408a817900620fbc044821b048e242c25081a314de0b0c4e0411587c605e40188053034e0eec03983e903d6050c616811504be06c208ac1a702f200c402983bb022a01ca0d3c3e3037206541f688f5034e28520dcc143144d05e61f7801102f221e20d8c02f04520c520bcc3e302f20fb40a180110362218c4178867034f18fc33285e30d72197c26784a1005e0e540d181fd0452115c3288bef16de29bc677868108aa0ca40d382c50b1506c60a1801110ee0656017861c830308944244115822a02720bcc3e902f105fe33183a482f300440a7cceb10c9050e00880df97fa21b205dcc6100ed00461f180110222037c05d801102222e24080c22701df08ac4a040bb8176283206fc37d02ae121205dc3ef145203bc008802902ae02ec66b8a44817704442418b008023004407783328023037c0808cd501de02ec13d892902020604019810d073a004457082070552050c153802907de0fb40a7848719a61d9c0bc83f68287086c219814302fe12542768acf072a029c0918343019d06060808cd5030202ec1f78011020224a413d80ef07da0e740ca852d06fe053a0cac02919a60fdc33d82270bee0bdc03e4181817609dc1f78011079e1334080892901de01ec1ca805f051610cc204814502fe04a45498181082a081c03682d70de90616094812d11c506062a987010e1a076c36b89650e2206e463d8704829f163c06a84bb0b4e175c22385d48287330c2b084ec81bf2e242a080ba8137026c09240bb81de0ccc08080df04063354077801107da040406f8203029e02ec0368029030202440a18cd3090e142415883fb0ece05e637c867b02f22baa0c0c14f01de0fb408080df0406081c10d802907de0a2c0bf849509e613bc58685610a120ac42968cd3090e1b6c3a487670f122aa43aa878d06560d1c17c417f80522da465b8168829f037c10189110201037e080821b00a602741f480ef07de0acc1a88ae1029e037c05dccd5043602ea0a7c3e90202086c029809d05660d441f7891101bf) (ReplayFast.packedGroup 6 0x97c34c4165803a29120a2c75b063e1d8a08ec26504ee2cd208dc4d109420ef457941178786008c02384df07f229c41ff8c5b0cf2076417d8a510792024c318834b01ae193a07ec0471841006629784f0801b00340c58018818f0a5c4cc40998b0612b2036c2230131006619b832f0241003600c800d060a01b417482d50715030e029809c81831c4c38a85ab0e21022610f884680db0c041a881e30032046c0c780c300da318401a80c101fa022408e843f08da045c50f40c1801a030408d806d0186063c6308aaf0aca031c5588035089203f40a2808913b61cb4395839f0e5102260e28088828b07ac56b89db1332051413288c0828b1d2c3a2839f0e8d04761ba812482370c041a880190241045e0eb81170e42118c38c411788ca119c3c140c1869e0c02006c00d0352030c1078c6080db0c1408d400d8032090c1778145060a0bbc006811700da031c16d85650aba31840608019023a06bc14582a302c90bbe00c82d58316063c09040c1803203040c58127024106a6591838518c1030609380c118c22c8c08340c1824e03020b2c7010e161c0c38881d902ca0bf42a58636823b06a4571811c81830304177400d801a318400c82438182030c091400d8636159416a830500320034121818b0241090e006811704060dd4091400d831e045c1018a59001a090c0a241d78f1a1dfc235871a80b7115402d81d713910c6e18282db01822abc177c0190245078e1a9830083530e3c0c58379035214f208dc18f0186045a07ec0c302890066182834d0032150416c40c580de229a02dc455102500661a683050aaa0e2c2ac8545063614fc177811b05b6031402e81e315ee016c00c83df16462834436881d1252230407e89f88ac3143451441e3860a0d3418d853f05b62e0c0f145598a822aba2aac18b031e15165408305069a0b6c2a0c53f063514f618282db022e15945214019869a2e0c0c5816b02360e2c02d809b003200fc08b41e3818a1b8a0efc1e303bd021e01d80868a6704441ea80768a4f01640888b0889f7044402c83cf180513e60a686c289ef294c5b944f380522d5c5b944cd89ee2f8a261cbbb180913060a68ba4897b197c3318a510cd219f45d48bfb08ca0fda0efc1df003112e62688c4e80c7008403144b592ca26640f8881c895712844ed447f87ae11fa252c4fd1475127e017852685830084160443987a610e465243b380960eca24ec2290ddd10e601b83a708421204088807706fe156464943c983b20a342ca40998d121682039c059079200dc59080730872123c04c449b9902182c5b9449796e612363058ccc890f00840f88a64890b00dc1e4805900e911a60f8896488b334244d6441d89061072206c22b081907de19481f680d705b4035445594fa339a225c21d18dd10ee05386748173155405c41438052050a06ac52d01a910ce10e864685832cd431482c0808301040848427096910ae52886690acd0b361e782cc883b0e1c5a64419872e301a206c22f044225e2152c3bd0549102601483bd14890b0616081f1043a0eec5d881bc87ff0fe45e68b6a879b008c2f88663164a30321d9c3c117b90dbe020836e874b2b7c303437f806e2cfa1bec00f16390dd6007801300e50a0608883d7090201dc14082e70622114c22882a9882230ba0bfc02902fe020a140c11107ae01dc2408401055207841be83750dba0a021bec34f06b61b621bac2a906e50dbe1e88b7c86db04a43118ab8868f007c1b74343803a2ffa19dc27f0dc90cce11d826516790cc6324829c862f099404b431597760fe2129c2530b1e3052165c51507f502e617a80b905950c2e24486a683ab00fc16981d485f308bc07a4107925214a443640fd803a0f0407e821b020d0a563978727052a1c9217bc6e719410b060f882c085c3308c28a867b148a18ec16bc00314c50046008806e858b04cc5b142c1808e320a15ec14118750ae611080f4856f106416842af81360122153c13315990a86563829a850b0ef41b6427b8062327213bca4d19e509c63a8875d06521db2137c64315b908061948bee82bb0ef403740fd803a0f040ae820107ee03f43664179834600ac0bc426d84e6135c115865c842b08ac07a4201803a17d42fc85f714a217c433d834483ff0f0c03741f98bee19842f98b2683ef1544556416f8ebe1d5418f876681e3094c04640a188e6278a042c92900d706b403580a117a20212050c04b00d602ac50683c1010a21b400e80f1014226dc124816f0cf619f42fb85f10d9a019409380e9157905be0fb83f91456142463a40a187820a2c05040f1878200745138c8b0a1a2e8c0b7867d15de086c11f89650be2049c07889b682df08f45d14085810a276a09bc4b3165d03de2138cce81e30074169803f0096298403281eb01d203be3508c48814308ac24685f90be217d433485fd0bc60074025839701422fb41db8a6100ca068c10084c303e603ac2ee8271081a177a050c4d700960074115848d0bfa17d42fc85e30cd217c45f18065098603ac3268271062e0852042c06b014203bc01c808481df02840358a0d01de21b40ff896481df090443683bf0096196c33082d300460e8c1d080b1092a105409380f715ca2fa2050c06b015603bc01c8b99141a03c409b89b9014224fa09bc0ab03f2259c1368c8d144103c609b8b2281df01ac0b780f104de)))) (q (q (q (ReplayFast.packedGroup 6 0xad602583c10cf219f41ab85f107d614142be806703d60ad42e485a286af012c5288669012a105c6504351878232f45f58cd105ee316424485530cfa076c2f8863305f60bb21a6c3c1003a1e0217fc45708090b4665e82ff17d507be0f782d085eb0e8c156865e81b30f046688cbd17d60bdc33c867d0aa6122433485f1094e2fb4176869d01b20bd2100c4d103462a74315863b09ca08040e04093808e008462d83ff07f229c40f681f30cf619e454e863b14a2024c06b834b0c1a068c11484d117de138c27085770a9e126434a83990016103c5d3433d84e6299c37742a184ce07c410e82a0864f182c26042d98ec21c3c1938758850f0b6414343338782121a194c56f15ed0b1e19682c6847f04b411f80808143028448e431197ca2f141db430f81d2328a163c551058e1ba42c4430984d200a45af42fd93660ef44d842f58996291a15fc029057d0bc6133827311250bbe1df865a85db008c6134249849231da175c029074503962ab80e485d30f4c22442e5803a2bfa0d3c1a714350b7e01380fa85b7035c16f425b84b609cc133889085b30b9453d42c785e20b1a16ac97b04422132169c22701f50ac6110802904ca2d7a156ca510cd20f2a154c05109e50a6600e8aaa851f14546684281877a00a41d08a9717d6197c1478c0883cb145451e413f94a62b1204bc273012d047e28d846918b103be028814d01262ddc56a403b807e0b4c127813f01dd006e01d886d003600d440e401b850212cc24a801b07762da44ed401b85020eec01f80350076006c00784b3092a049c08389db0746197c08f8a5103ca055c5148b3311810a06140846f006a006c25984950532276c40e83c3183e0e8a14cc281007e00d401d84b310da283440e89db11fa0f744fc81b1090224a2140c4e7050210045064281807e00d401d801b001e12cc24a8281103a276c43683c316d2049c5aa8106850320744ed886d11fa287c1e183a316d2198c097867d136e0fdc2c784711455096e4c28265115503160628898843f1cfc39182930e6107961f383e107b1061e27b8ab882ff0c3c17e416386a2061c1c540f986c2142414c829481cb173c18040b585ea153405a40e3896613ba064c24718a902661b4821f0ca9022611d8265066613440018001042629345b2406d822212041eb807700da0c241568af706fe0f5c088807700da0ab41eb811109020df4200806d033a065c03b830905622bdc564813501920e342a3853f0ba21aca036c48107ae1004088807707c603941ee844d062211441ab84150ab617342e8852b0fd2067c09380e30132022407c820905d2015c601813502320974036825b1096115422c817e81f303941eb811100ee120418883570fd2038c0ac826281330f5c088848100ee10041ab87e908a217342e58311089a0df401b8ca506fe10840ef8af704120d3404c408987ae044403b848101ca0c44200845106ae1fa407183dd0a4a079429585d10b9a11342ad821702c626fc07c825b09260d341c981c703921e94206808881c70bb421f80e282c712041eb8401022201dc07283570852114207cc48107ae1004088807701ca0f741ab852503ca1fa429584510ba21734226855b0b960c44140816d07e6017c4df825b069a058c2c1854908460b6c154875b05aa0c7c17887e50fce1f8c3cf80f90762036417742d58f8e1fbc25287ea85530aa416a83230fae1f6425287c085ab1f3c3e687cb0fa21e743ea87d30762036416a42a986520cb43f087dd0fbe1f0c3ed84fd08c628e212dc19f00ee098c57b82d91806097408c87a681cb039412d8543185d096e24083d7080204441f182eb0a561fa415484370b9a17440cf8127085e10c403d83dd0232096c20689f908721e9419e8b3911391156093813105b61e9419e889b167226a2224c037074d10fe01a8208887331f40734431885e12041eb840105d614ac07287e9055215bc21b85cd0ba210c2044c21b18aa0222218cc7d022212040cf83d700ee0b6c08c81590266098c12d87a7109510be088848105d60f5c20082a90853174409a819e85530f5c24080e502220aa422942eb81ca12041eb811100ee10e452e845308220bac0ad843485d72c2c21442ad89020ba417586a506ae30bc2a1841105590d5e2268a9908a10d361a683570db1100e037852f07762de217ec1e105f90f26014853883ab0b4c68381d4878b2fd45b0439f88e20e3e29c8aa118090e16047806e86f3099453a43758a4613c20b5c2e705c605aa188c30f0622114219ec33d0f4a25da1adc4d1045213820eac24f03a90c5628d831486a7089c5bd434f86d208c414e43458cc619f433385f30cbe29441a2433784e608a45cb432f899e08bc139865d000600045338ba0860f08d40f883068637011c01183c3190d0c361e880d285a3308c1688ca085430a8422543078a1e319a182c059079e296216bc22105ae30fa180c30d0ae10b56231859905aa10c217ec35b19e90b1e2a8832d058d0b7e05c861905bd0bbe30b861b099619c421783c508060e7421440f981b203e216ac6910dd9039e2ae830681c3039c07042a38db613c2116c22d03461284268863f093e29bc3328329097103d611380f4848709cc01382270cb9070e1eb81c283c72d4c5268b3283b309a463441d794be2a7c5b241c58c762c6a0d4c2030a65063e0a085628317) (ReplayFast.packedGroup 6 0x158c09e896500ce023464883eb097a206c064822c811b04cc2b189da810b324432f84bd0145019e0288397004223f403381b319220fdc330825680cf0084042809304be145c4f083890dca07ac3d58147162500f64cc8315007a04cc033808d1952086c4d283d312c9028e528866901b9023602883471451019e046803d014626744bf8937038a008c09e88dd00a20e5c0d983f9055a17b403381b70679028e046805f01460a3c0ee40a381d6023604682a71015023601e8051054e0d1c413403d834a023407889a3007a017c05140f1834a023407882c112cd069604684f501d6023427a8051027a0e5c1f5899712fe24dc46e8023036612f41fb8c37074602bc16840eb81d632144a440eb856a0a14028839701d5023604682a7103e03c6153803d014703c40de408d854e202c1cc82a7103e259428e808d04a620a2046c08d001e142415381dd103e04cc051811d96da13c2046c2a703ba04cc046881f01e22594051c21b035a13d4016880d034a2cd408e81a30586028c301860509b20dc4315866d09460c2c0dd40af885602bc2f682ec81d706cc07541a5872e01440d28b3504ee200215bca7707aa14cc0e38a7881e3050407842778c0600ae0158bd483bb023c13b8812831f063c64a41ad827a1fea0a9c1ad118103765d48a5518022fec1a581dd01ba054c346862083f70e5c025813d11fe259c0d98be5004607ec1a282b683f70e5c025813d11fe06cc5f280230436091c4df81a305862cac00581fb14dd0b46011804b072e0ade61b83a317aa07ea15ac13d11f907ee301866b0cf607ec668429f97fa289a0d2c02d051e01441cb8b350c061814330800b0cda303c1d181a3034a0adc600428580460c6c59a8c370746181452885530be219b433c81ef181909de4b28c85114d03ae0758be484df266418a88c081d7008c18d80ea827b0ebc03d813d0071095e2378afa81fb22241cd889a807300e407e886d03fa08c4028827704de0eec53c849504ae146c0eb426f83fa08c4107826e84ef083c4ed83bd04df0c544cc423187de2302100c04913b903f601c8201046221b449488c11452143463189b701fa095e1078998846300e40fe886c840300e41f6820110d9087601183c118b2076c168420183fa083c51489990a1a24a450f8ccd0cfe318c324856b136d07f653f8a26823b047459a40d9804603620f9c357137d07b61c58602838b00bc1de82f5077a00bc65e40ef81de269c1b5897683071904581417d8042012c1e083b306222f94076867b0cf219f411886610cd217c465b8c3717da019c251836482970a844f5414980960f040118be506220ecc33d867901da19843348c3707461a8c1da408584ee295201cc039010a21b208ec21d04ca07143014085810a24a40a48965144e052c4ed811d133229dc10d8247066e26dc5148bd111fa00ac1ea8b0f07d6125450f82010c0613520a5c3bd050a06540a58a290a12145c11481a300a20ef40fe83eb045a126c14f825f132e289412381eb02c1052e1de8c108293021446083f3055e276c53b8acd0136095a042c9651252289c40e83c10096021446081490936322c08fca1f07d628a2042c81d144e2594010811f13320fcc04283ef145105261e080510936008433c867d14a219a42f88a550292052c6508bed181a07740f986570d5e1a4c216853b08161064262417581da13e207ec6bf04d209ba075cc3707460ccc21585ec80d3003c5db403980d2037c034886d0516136c494824b007213d42918375165a12541f780fd12ca276c40e88c1004232a41f583c1017e0ad40938a1f136e11cc62185eb09f205341fe81f303da181c075862503060dac1b186c50a3d03f61de881d1182108c5da80fd02ea2f9201cc24b07e600e40be896513b628a440e88c1009602fc1ab89b688472074025867d0be22d9c1a4cc6b11f905f60428a7713bd00e6125892907e60e741de803911822594514881d07b2014424d802f046233445f2850919ae0ab423785ed0cbe30346518c37074606dc074817d082a12543d784530b9e13b2118c02300960ef433d86790cfa198433485f1186e0e8c5f68ca316ce128c1a44039877a0e5c1f9808512d220845cc804b007224040d9858481df0d9c56c406980d2108c4368929046209ec4ed8b19133226dc47e83ef07d604ac4608a1f08e603ba118c9db007a32744ed81bd92ca207425a8999136e00841998231034617bc31581bd037612541618b2f11f9108e034842310da25944ed8a2913320f5458c8b0f0a2a23f424a802b089610cc2f181eb0c122b5c35f88c08847259440e8a2913320a8628a82a080d324a421183bd07de2304028849b00d1108e4b28a29077a108c6118998884719ec31d844b1331036e06d85dc882f1454514440f87aa00dc213810d156201dc1be81c9019d10361ea80d2880b146c52244018cc20baa1ffc2250ddd02ee62680ba87a7014419e43b7877a0042131c26316210d1e28a83b6845b0ef464883eb045a0d1a185c30b18010f2e5cf860b19150ede1348a70869f11c41a78ac307f50ec624a8a5e874314341398a708733306459a4371877a00bc1b88cbd07460a4c54a428f8d7e182c147438d8cf60e2e31d844a868f12f44de41f98cd607e433741b3804219ec33c867d0cc217c41d183a100ce06cc1a34357844a0cf20bcc22502f1)) (q (ReplayFast.packedGroup 6 0xb9201ec03d00ce276c034828f00fd01a601c808f00d205741e0806b035e266c15282e5022e100203fc3c100a200e4049831b0502028c15282eb17ca0a5c21585ed157501a61e0808f007201bc01c84db01b2031c28482a5043613ba033c03d011e019c01c881102ba00e403382b1100d00f64ed803d00720ef404f8a27007a0ef401c808d00de01ac122828b077a00e404f8069024e00a40d783510a120fcc03383af00fe24a41f783d90e7202c45f2846f145208ac66b89b707122f4c048819b02fe067a058c03900520ef4035867b016e198447e80b1043101fe14583bd0072027c034812700d6079c1778661186a0bac20a849500fe2f94640847702d2075406a890280ff01ac0d7867d0be205240bd8ca280d300e403581af00fe2fa201ec9db011a01a401e8039018a25dc44a812f025a23745a58928818b00e403581af044206da034c039077a031401c8be900ce01ac0d7881d00d2047a046c067103900f60338039007a02344bf80f11021023601e84db00720fcc1de80290092023444a403d93b601ac1f9803d049e036c06c8509018e13b42c781059332147451540c780960ef401c849505d6199c2ff85f3158a031c56040d9809600e401483bd00d606bc1cb83f917d630e417b8679016e154c10e84890cd2036417f83b481b701ac12783bd00ce00e4403822103b610242f08821020a125406d416182120e6a08fc1b700fd0416403851d104501a601c8be90bf217c457883bd00d606bc0258ac1052e01fa033c06b00d2103c034806b00ce080c0e981050a5200e2082c069020a01ac0d48066820b24a408281610022136c01c87a9010217d452884d5065e047a0b0c929020a00e4008822f010217d45288a5504be17dc33d8147065e01ac0338241040606d42848161145504160df806680d30714033c06900d6103c0334069820a01a40b38982820b01a400884db07e603364c18049113101a60338195020a033409380390022146c11d840900d601a44ed419580ce033403580390022146c11d8409125204b409ec127021a01a41aa89aa819b019c01c80110a3608ec204823b0102146c2fe86b913b6109c1d88ab080d30f542138abf019a2ac40e4806880cf266401c801100ce0654044813c832b06542c98038832b26640dd8194836b01444948497023d06560338011007204f411d80810bee19ec28d8929199a23041f68a1e80cf06544c1801100720224033419580ce059e0088039045e0a92033c01100d600d401c8195077a019c4c188eb114e24a4012838f08e6059a0cac039018a260c0ca88ea818b136c1f9802900920234062406787760ef403341ab88420e9a008ca2700d600441dd80d303b90046035840d035600444ed41ab836a06ac0eec3bd13b506ae0d589988023004401c41ab835600e40edc22105c1074e2998928835706ac513806b081a071601c83b713b506fe04d88c0837b294c61f41bb967200e2066c427021a03320d5c1ab144e06d6206806a8367343447e41ab8366276c01c82a5044226620bec00f03a5037626b8ce881b7148420f40af82220dfa035c06b007101fe1de85f50bf219a42f8866317c62aec6518c3505d6076c17d84890aa618ca035c965015e01fc1de806f00520fcc1cb80dd00d606ac02581bf03f20bbc0be81e7076a17dc3308473186a0bac59384a3036a036c2f641ab80fe03740d580af00fe0ef403780110bee19ec64083ed1035037649480af01ba01fa0d5c227183503761de806f011e06aa03fc965044e009c03f85f514a2276c0dd80dd09aa014450f83eb067a28a20ddc02701ba02bc0dcc07f0bee19ec2fa866907e6054c46083c107f22f8c0358aa51902142425f8a2908ee287c13f85070b3a28aa06ec0af044e24a40d5802700fe17f431780dd103a0f54088837d006e1b840dc8319136d06e61ea8b1518a607ac13088fc8357009c0a988c107da287c113804b078201fc5528b4f148a17d423881eb0cd228ac5f6833b08ba06ac51440dd8782009c03f8aa5148a17d41568a510cd22ea45fd846501b906ae1cb81aa815f26640578038836f306c2fb867b0bf217c42fa8669077a2a5c2f08553005202340f78aba836708c451441ad846625920d5c6510cd21332057c96516c217f42f1844b015e28a20d2c5f70c760b5a0cac0250119051e28b81b8815f02bc118413d82062302078c3c1003a0232057c039133202bc4b24039807221b2075c38104a902be5a08b60815b163421240a38cf619f42fb85f1158a0a5c5604093803a0f0462b8ae9148a19e41468c08811b08ec20240858c120994198403d8402230a01cc085011a00f403d83af007204cc1288a26810b00f403d83af077a00e404282b713b5023601e807b075e023403d83af00721b54137408d964604cc01c400b815a002a01ec07b075e00f401c83c1054e2072042c3c11039019e54788a6807b00f403d83af00721b54460403d80f60ebc01c8133007a2d8c2b18051027a019c0428a2d13ba23fc4b38093011a207a049c051072e06cc0d583f907ee28bc156846f071217b4187819e811b03240f9408580ce04cc01e8b63010a0a7c40f4085826600f45b180670ac6277409e88ff005a259c27a8051072e07ec0d983f708de2bec3308c37015e0e8a033c06702da25940468195010902361e581330ac627aa033c133007a) (ReplayFast.packedGroup 6 0xf0c02383cd0679031606280910b52003406d80e5057a144423883fb0cf619fc31d864901ce0da422040e78896221a072c51108e209a415e83fb0cf2294458380e5069e0a9c40640e5854e200a06dc03f01b62252071c4d704e6060c1ff40db807e16a40068091018a24dc288847107f619ec31d82bd01b30ffc4bb40c5812216a4006803f011a232c4ce851d12d20af406289ba812316a4006803f011a03640488a2301b622fc07182b910d5038e017851102f60b4c42140db927220ec15c888e8123036c06c803f0b520034048851108e2038c1c683fa81c7036c06c802f007e16a400680910a2211c4169884081b716a4006888d007e16a400680d901221444238893704d20fec33f86c117f102460468969011a21e401784710122267206cc5a9001a00fc04680d913be14441fd867b0bee036c4c0885316c2252a06dc0d9011a277c28883fb0cfe1b0401f808d04b62fe201fc2c5007d035e0f08211041903460468a1a807f00fc50640c789ae09cc5a980b78c82140201fc08d016e00fc43a80b510f102de2d4800d011a00fc05b8a3513b2258c07a88be816f28a405ac511198100fe2d4843d0b3e1b6c1ae853f025e297415d403d83fe21b200dc03f0036264a01dc4b50e5d003653f800d006a023429383f08037144c50d400d801a00f400d803b049e13a404682830db6034405a811f0aae2a3454286c90b22031c089857f024625da01dc01b001a0234141803d0db6034401d80b581ca2b2c0ae8191031a1baa01dc11f151a2a14364816905c600ec4bb8acf016d006e006808d007a006c12784e905061b6c06880d701ca0ce456580b51419035e08f8557151a1644063857f01ce25da00dc0e3001a023401e86db0036125406b80d1023e057456580f881a30a0c4d380d11439035e2ab817e80370a0c36d8a0d0036039419c8acb01b602d60b6815d007e06440c6819305b21e4c3ac870f0e3a1bf406b80b480370a0c00d80db81a2269a00dc2830db6047c01f8a8d150a1d3439781690226096c37e8181197a0184405400d978e03c4122803d020a003413c80da801b091400d80db06ee0e0c0064105848a311406d40f1807a03c40728acb011a1b6c0ae80f983220482078c08d007a1b6c12280f1023d00ee084803a81e32a341448a8481b311c44ec40d19462079410240c193ea03044eb40c7852a031c07c816e818f1da4148874c818321a415888bc801b080c0068b108163002c504403d807a019201fc51d0a22269201eca7f02aa02340be803f018e13c410d8245087a0d8405889a7143a28f446688290a2a011c01e40b182ba02c4060818d15fa0522063c301096213aa01fc15509d600fc0978a2a807f13c40e584b109661254122817d035e023426d857106260b9c17185a5007e031c0a280f101b1031e063811702920342063c16d033a110c223810f032e031c0c48119020a264a0c4c769065a1d62058c191016105f612784f082bb05f40ae87930b661e5a0bec78d0f1216c43c3400f801e067a04cc513013105be149874282471eb441e844302dd039e073817d0f5a048c092818902df05bc2e285b70edd067e20980e0832f1ddc3a987790eca15cc2d782c680b70eec069805a81c3038421a419590ba01bc4e4410f8e3e1d6c37f82db0ef903fe02c83cf1275003607f800d188e043a097c12f032a16fc2e18798832b1dac2dd876c81b7036c5094181804600b401487f482ff1b2452e81ce82430634090417b932e11c44c74169852a087c14682970e99059e48a8473132d02c6058815d0f2e16b43ca415d8b8216dc3cd40b181621e2a0aac0350a4d047e08f81550b8616e43cd410b821626ca0aac7930b6a1e5a097c7950f2616f43b440f181e2270a08cc51d1419045e08c8117136d02de09780b6829306cc43640c7818e26ca0a2ca0d13da0f0c414413780522a4202ec471143d00fe01f80a700ba192a097c12f064a0c82097c74f06561d7208fc7690ed616c43b7411784e20514191832d0e9d042e6858860818f031c40740f19a0221ca06dc87b105207fc4f640d993c22da443940d588e61ff2063c3c313590316132834e816f1ccc39a831f0e6d02c63c385bb0f1102b602c82cc814705341b64093812620d4115893c8127089c0c040918466147407d408d87ce019603289f8810b00dc1ea81aa80ff029c0858035032e32c40aa826280d7077c104406987762c52033cb41187d01960058a0c809705045b1403d810a2d9201cc8bb001700e4046800b00ce0194562400b807a002c01c808d003a0f042b08065148900f601e800b0072023400e804b078201945a78a45037207ac28b892914560cec460406580ca002a01ec039011a002c07889988017289c034807f144e00f403584b311fa002c2848bc7133101fe01c808d00fe0f0447e809103b628ea048c03d00d612cc20b800b8072023400e804b078201ac01e8043072e315c57783f9148a07ac33d867d043607442f881a1001501fe03f803d00d6289c5a1899880ff00e4046801d078200f4035807f136e08dc5628a450bea142428e866917c612fc51384b3075a07d451580ad09d501fe035803d0122142403f8a26812300e41a6808c80ff093c0714069807a04dc0354065845e00e2005c00b00c9019e01c804b078201ac0d785f50bf217dc52885f10cf6295456083f90526))) (q (q (ReplayFast.packedGroup 6 0x2834005805d00a60c74004851d011201d40d7807f07ca0f3c36e88a5073e009407e887c80ff16a444f83ed07de271c0488cc1139901d600589c907ca0fa444488a5004e0e7a02ec05d055e2834004807507ca21d423880f880eb01741578a0d029e002c18a882a80bb2834157800900520e7c06a83e5018d014e506805300ba00d429380b480bb0024506851d022d014e02982391781014e0048a0d10da1474014800b01f627e41f2805c802334241c987f0801300240088a0d09f602c2004c00908fa014c008406981b600ea008ca0d001201a40468011134e01fc01b800b07da04441f2840d07aa217c45a8a0b00ea255a03fc3ed07ca002c0468a0b134e217c4e782b911690046506800b002202140044011801201a400883d5006e0ea425483a708fa0444212859b0b1a174c2eb856f06f62bdc1bf401180120f945068011020901d6134851516c229d42fa81eb14a201d40228a6880232834005808d0012004403f80c10016032c56d811108fa29140ad8b7f046e26ba065c00b11e20fb443f82b911cd030628a8a0680ff0024506800b011a0fb403f8001116101a60608a0d001201a400483e5141a002c42e8a0d001600241f283ed017103060048a0d013b002c042c3e5131501fe0d389cc80d3002c23c405382221aa2026c08d0181005e5078017131d00465418009854e0022000c26909ae08840d2865d0c060002004c00702220024081840d009a269c43d808d143a002c504848503d628f4008896a809b040c046804d07aa04442418037074e2b4c25784a9010a10342428059091e0ee421b85490b1a13c407585da809b02341f840118a2a326446240098022002443d89a707d202344f68a3d05722332008c86d1332001c0048483011a00440048a0d07d200244ed808d161628a450f8029075e14540a4807d198e17f42fa86490d8229444db88c114d22e9411b8269009e01340a8846718e2140c280861109161aac26340118702163c2ed85d70ada15bc1ac8b0b00a5002600380110011014e09a80528023136c00889f88013001c0048a1c801f08cc184400980fe120c088808d001e0e0409a858f0012175c2b6856f06b2014e19f8341049e0b72007c07f13a2120c088808d0196055c029819d013a0e1c0348993021626cc4328237026e0afc20a849509d613bc2e78335089e003c0924069877601a436e83728197042c432899313e22fa42fa8a51116e1afc508407f814e04c40198483022201fc5fb841d0195051644c89a50dde2592097c0491305048e11e82de8243002c4c54007800e266208fc0e9023311cc05140f788e603da08bc25d10661cfa089c43b196a0e6a087c16b02c500e601c88ac82132c1c30582ca800f001c51340f7864e0b2a000c00114d1010e27d803a800f001c4ed8a0d143e012407b88c10086130a07bc049141a0424087881d01ee2302087c00b09f627e2070c45308a210440704109941a01844368109009202244604109800e214400383e90112228a07bc3c3062900ee0058a04801317642c0835f0331001e5138a0d00c2002450683e9078e29e424a851b0446297c3588a731182075c1328006801321b40048a0d0a36287c00580f7007624a423983c512a100ee039803a81ef2834005823b001200ec28d8a1f01ee24a42398ccd071e19ec01285f7010208fc1ce813d11d903de11d8a0d0076146c369873f038e329a004ca1f141a00ec00480f7020b002c42d400981ee00241f480f9898620b2004c51b04460fa4416803701fe07ac1f38871099e0764134800905362efc322846107b503de59d80f38206035600580b9811222ba01dc86d143e283401d851b01e602e406a83c5100503ce11d80b901aa30141c7867b004a17dc04087fd0ff203dc13a40b9803a0e3c021c473125100ee5158a1f141a010c105851b0075010e0218061801627e2021c3e9078e06bc0b6851b073a1dd446080430156042421386fd07561dec20d86870bd2187c05c80f30eb201840e4872e8087010c28d84830f0e03e4379881d10da23f40a4804704762b140128b710bea118460383e7145103e61e38483070204d45fb819b02b20f9c1d384450b0103c61108c64802f005c43040739912329c1f3807281cf01440c34017811222da007c017001d039611a823b106d036e6848684818f022446340c584b21cfa061cca700e6322205bc023078632f204cc08d1349003604c8a15001a026400583e913ed026650680b7007e144400685a9011a026436d809107d2030c00588148187008c1e18cbd092a13aa05bc00d07d202d600589c4813302d401f40918b4a0d740af80c2807f0234514400d807e024405b80c5132216a4006895b137a023450b81a30131031604880b7018a0af443140c5812202dc0468a17007e264445c82b913a502de048803f016e031406385130b2e0bc42d4808d057a26cc1b480db06ba0a1c3f640db8f9210f43e240c7812200fc4c740b7812200fc062859701b6144c06380e505e2135c05b844a81cb16a4072800d1115039600682b9106d031e06280db0a26165c04885a9109e228400680c7128d036e01f80910b52003449a883f1126031407a897c818b0344048c0c5117e0244046803f018a288c288826905061d32048c08d007e16a40068091018a288c288817b130224e444b800b07f6262433e84fb1012) (ReplayFast.packedGroup 6 0x1e4003805f1a1225945ed85f70cf624a40a38bdb0bfa178c31786b9047a00a4268807304d6020202ac3e5009f048402780070122080c02a8095013e01e402d89290776002c00389ff029a11cc279804510622dd447780e906d9016e117809080ab0244005809505f20fac503404f8122002c01c83f3009e24cc4bd82c90cb1013e0038091001600e402f81e900b602d449480550a2e27244ff89650052342460d84f309a217f402786b90c5e178c040405b8122002c01c839303d2023c03d80b51252016c28b89c9032a282468483f508f61e1202dc00b07e6016c034809f1a120d6c08a40698072272202ac00b07e601a4014809f022a01544ff4069801600e44a28069138d015611e8054816b002c01c8079139102ae0a680968123001c1f980b1055e2304048807f016221b40558a1f08e6130c4cc4091816221b41f98007012202ae0558007060a0182055c0ab000e03244db40ab80720e4c1a4831d12ca342400380ab058601843ab83cf017502c601c89da815f0b3c0354095807202d2048c0091251020627281a314922fbc0e082f30c6a07da02dc6bb0d7217fc33f8bf1010205c41fd405588e603ea01cc3f3011a00e2024c04907fd00e6005803913f101263168178808717f42f18043136100e60618006804700ec4b1401b80762592003c81d00c20f9c03083e907e6008c26d801b00720a2c29a83e5000e28a400d8039143e230423881088047002c01188170016008c502800b00460fcc0468a07009229fc02a404987e602340058023140e012402d80d30776006c01c800b0046076c42e405b87e602340058023140e015600d803905422592024c023003600e400583f3109a01244a2808d139a1454145805b05aa0592024c3f3011a002c15089cc80472074513801b00720a2c1f483f3011a0a0c01183c701a611a41058725002f099400b40238046006c4f44023804629fc1f9801b00720a2c1f4808d0506096c378804907ca215428a81a5000219dc33d86bd114a0fec22f80dc80930a2c12d88ab10b2011c04a801d0379008e00d803907e602340a589648037207400d80490786008c18a8a268093006c01183f3051601244604023903a008c01f403d87e600f2011c01b00460f0c26d83950a2a308c05b8beb0cf619fc360863b0896154c26b8055080e0f6a02ac26700a900fe1f9803e80ab134c1ed850109fe15e424486528037006c4cc404b8a22282201ec08d10f1006e02b8055118201fc01e80390786011c00d89290936287a00dc04b003501fe00584c8809728a402383c30741006e5138a7f0096006a01ec057007901ce11381a31662306a01ec03d0073266401c881c80d311cc091403980c200e44ed83e9179e23044948b9507ca02fc47e8a1f01da011c2398b47025626da02bc00b04f900e601c805587ce018201cc9db00c20fa402a8105001627f44578039065e27ea01cc105001622bc4fe81e312a22f1c284803880ab015c02a40658252331a02bc8c110da08bc032405580ae0154513824919ae28a2032cac50bea2944365805d84e628a202bca2710da230401c8a2880ab01544df8a2d10de230c00e826c80ab0f1c069801b936e230400d8a28809b0fcc2848517000d010e1ff8964804f009c169403b89ae090a01ccb33005e29440698679195900be0f189648037011c1ab8964801b044c31c4009801e00dc293800f001200341ea8111090600dc057821700ae0154352815b02b20ca4070400f801e266200bc267119500460468a06801f003c27d8064801f003c1f48064801f003c42888a3011a00044ef400f90da023446082b914510036046853680130024039800e8013003c008800907ca0032007c00f0242264c007c0170206003a00bc02f011a002400d8016805f00bc0078103117500be008800f081a0a9c43280d113e21afc30185f716c22562007c011011a002400683ed001e147400bc00b05061d3413282671165003e0088009001a0fb445d8011001e29fc004800d10ca29fc1f680010099003e1538011001200341f6808d10ca00e44ea89f112ca003c50d401180222cec0178017007500be5078017802200bc15b8017002200dc02185270241010e4c98017802e004401b81030a4e002c05c8104802f00440818016805f00440c780111676010c01781208087264c017c86d002200bc00480431676014e00589508087040c0888519004e0e7c079848507ca07ac1bc88be805f002428c80e50189004602189a30086260c50680090086014c2d48011049a12440048517049a33fc4bb4011941a002428b804300a613ec0088c73043624dc4c3802f0235004628b85a912ee12442c3801080870174506804300a50176029800900ba093450684fb00d101760048a0d00a601744ed4069801614742d484910f2a161c4d7405d89f61474034405380a6268c029897f00a6211450680290012002c28b898b07ca267c238822f01f5014e0298a0d0012147403f803500ba215c00589cb07ca0f3c07f89e50dba07ac23888a907f619fc32480f080bb014c43b8053141a002404883e50a3a088402e40918a3a30ac520407f80a62834004851d00fe215c4a7800b13960f9404889e480ff014c03f8876812311c41e2407f941a014c004803b07ca14740d6805d805203ec2388a3280a7014c02e885480eb00941c740538222)) (q (ReplayFast.packedGroup 6 0x15c0028013007e2c6401d401380ae0014009805700060f7c4f3401386de242a001c003000a00f4001804b001b0434019840f01520f54213801300ee01ac0674003801a01b4001802300da0dbc00080368007116c005804100ae0dbc4ef836f029a09a426086030bee18ec26b83530442084c0018083025a04f44a4400d803a0dbc4bf400b813e0cbc513800b001a00561b78040801b003400a8998803b0014470400d8062002c0478403001614bc018881d008e003400e84f3029a086c58f8127005e0614053811c805f00bc020c00511f900be40e809f011e0174017401d903a027c047801d004601740f1890e80470014468401d8062027c002801d042a233a00ec00b103a027c5eb80a70a5e0074562807d0436049c08e400d8082027c002808f120a003401140418062027c10a89bc8063207404f8c31000a023c018804111d601760b0800c8083207404f81e3129100c611589aa802b000404f400b8062207404f8005007a002c020804b00ca001401e816100e5002e002803d103a027c0478015029a023400381e3001a002a002c0910009011602b8922806f015c48f4005800a01bc494402587ae1372002c04d07be01e44fb814d009a01741e88129004a2ae40c38b1f0bf2011400288150c2a0ba401b80bd00e101e604f80e700f20cbc510407981ce014404f805d009a0c3403c896280bb276c03f8ab90bea294452a805700b901fe03f805713f60cbc4fe407f80fe2ae42fa8a51173e021402683df13ed021603f8ab90bea2944055407f957217d45288057010a053403f4085810a2ae42fa8a5100ae013451a809b012e263454d8a548137015c0d88a06812f14bc0e18820810b099415c8ab90bea294452a8057140d01e61398a6716a5013e197804e80df01bc026407383c6002a037c06f013a027a037c09f01362ccc037809b0c0617dc039899900be025c5138079010901ce037809b00e6025c1978a2680e701cc06981e3126d027e02b8a28813b026c1108047027e29a2037c09f01360eec050809d04d2015c047806f153502861e889da813f0f4402b83bb013e0e144f5409f87a2015c4f580570776026c4d2808f002e027601286cb0532180c2fb8661014a2fa204dc04d013301b440e40978a5e2de204ac13b159902461ee804c8113029c0198088811b04b458f400980da0022044c139073602ba042c343102101ae181806a805700ac4b24035856200d2040c06d125100ae0d18229094200b41ca862b0cc200ac0e080b3175501fe5d489fc80eb20844b4804703e231fc0314073865e266a034c0f513b5019610a800680c30504123808a80b711a4392400d8272003202bc3e101190156010804703e21802003c0071365014e0038994809f001c507404d800e2832025c00713a900fe00388f8807b001c479403b800e275a01cc007142100d600389928063001c50a4015800e249a008c00713e9003e00389ee80172564003c057118200fc005803d133200c40268011048a001c101808f07e602c403783bb001e1cf441880151892085417e400f8162023c018806f009a001c5fe800b02da041c5f485f514a22f0c1f28097029a287a005c929009a00e41f98007001e00441228203004e002c01a8c410a4e0eec527804b07f20114367867903160aca013c52d17a5004601f804f004e004428a803b126d009e01380110a2a013c02a804d000e24dc4cb8841029a2dec112827b12ed013e00d8031800e037c02640278036004428a800b009a001c1f2810517fa0212008c05500620044029802707f619e452883f3011a013c511405387e602342398a22809f053418b40278062009c1f98098802300c41f280108063009c02a8039000e00c403083e5015a050c029804f01ee258a029c16d02ce019446e403180aa00c401ec0f700fe287a018c00700aa009c01e809d02da059c1fd8841006219ec31d804d193a036201ec055007a03dc02983e512c500f6013800b12660f9401e404f878a2d8411985fd0bea1924528804e807b009c02a8939091a01540558938804f00f402d805512ca01a41f283f3011a009c51a406980b6004201ec05b000e01345fe803c80b7006c003804d17fa015403483fb0cf2294402d83e500aa02ac43a405b80b6001a034c007009a2ff4239810507ca21d2013c473004d01561f98055011a006c514401180160fcc008405b809a2ff408240559252001c026803907e6037c007404d944e01a428d805b012201541e485f70cf63334005800707e60abc026817280d3001c1f9804d0072017c0a980cc80b7001c048805500b60fcc157804d1109016e01c800707e601e4007405581220154026805b07d2025202dc00b07e6001c14580090072227c44183e5015a229443e847300e9015601c800707e6015404d812e80ab00e4453804d81220224026404f84d22e940bb829c809b024400383f3009e016402680550012245c1f283cf015a267c5ba811f11c1015602783e7000e0134101804f0e7a0244003804f009a015403c809f0776016c02c8b7501d20cbc48583e5023228d202dc32f07ce24ba02ac007009a080c027809100b6015439e800700b200e41e78b7501d223ac0b680390142028c4f1405b809a013c01c891d039a001a026c04f00b60fcc00380090122259448b8bdb0bee0f9433d804d199a267a02dc0910162) (q (ReplayFast.packedGroup 5 0x2c004802510390026003804d001614c400088fd008e007c2f58009001a180a005c001000e23f4005804701da17ac301800d168e11d4515400d841e000c093812b0116158c123802b1355002e0008007013e207462a80c9043628ac00184750b2e142c10389b6800f266400680010006143c26082690c12192456e89b700160c1c003400d800223f402b899d001a015c4ce814d02da000447e845b137604ac1b3800f10422b3402b808f0506099438b810f0e85003e0a680ed074a17aa006cc6300ae025441080ed00e9002e00580010006201c26086030c76318c24e8802801702540004005860e2592001c04d000a0204001400582da015c5138001009a023c005852f0a560014001c0031039002e001881d02da015c5138001009a023c5fe847f000b09ec14180ef072200343a1400380ae000c009800f0042005c00283bb02ea23f2002c017002a000c0098a29000a289c000804d002200641ee800a8033003c0108a27000201345b1852f024e0022005c97f0016261a00bcc6b0001004622d88dd11d2092c29784dd07ba0a8c481801111d9005600180130bd6180c31d8a290896003a009c04d07be287a002c003009a003c002801300aa03b41b783df11f5004e0268001144e2cdc1ef8996800b003c0d7804d0002289c59b805f096a000c02385eb0c0a17c403180ed000a0dbc46e40058006003c0f685ea8007017c5138001009a003c0d7808f0006004c02b800505062674132820b00b5004e02b892a8007017c001892909ea289c000804d011e00144cc40038006003a008c597077e1de2007c96503fa0006000886c801700b41df81748013011c0ba80ed07760aac5a3400798c62592002c2bd14fe2cdc125852f09de00642af84bb0b22009c06b86de800707b45834001809a00041ef800a8003015c000803900360004002803d021a0e6c003804f042a10340254001813e0054000800511fa1d040348964800300240008003015a00d40074003821a12dc0448002801b023c00b8a9a800702b402b800d00a2281c00080ad000601ec00680510126010c60d400d815a000c0008057011e040460d85fd0bea178c528814514d2005c52a8a068007000c02c83cf001204345ba4003800600260008057000a242c15c88e080070034004800100220ae411080570562011400183df1405004600683550012000402b897700222464115800307be2682008c977042a0002006c3550002015c003800d042a014a006c02900ae0ae403380108007306c2fa8a5100ae0aa45de8265131900060028003001a004c1b7800107be237a009c98300030004009400d80960014006803c8027) (ReplayFast.packedGroup 2 0x300022302001c3e300990006009800118d600240038001009a027c0018087026624a2001c00b000600144cc400b813224a2004c0070002013447e800909ba0f44107800300ae25944948a290956018402489b68013001c4948001041e2594001805700c228ac51489b70a16038a003c04d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18668 : (runProg 6 (evenMask 217) (s18668,get4 s18668 0) p18668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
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
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h46 h52 h72 h77 h85 h103 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6657 u46 46) u52 52) u110 110) u116 116)
  have u89 := (R (R (R (R Z6658 u46 46) u52 52) u110 110) u116 116)
  have u59 := (R (R (R (R Z6659 u46 46) u52 52) u110 110) u116 116)
  have u123 := (R (R (R (R Z6660 u46 46) u52 52) u110 110) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s18668 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6796,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1026,Z7788,Z1026,Z1026⟩,(R (R Z2063 u72 72) u102 102),Z3382⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z7049 u52 52) u116 116),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,(R Z1195 u85 85),(R u108 Z2479 108),Z3696⟩,⟨⟨(R u108 Z598 108),(R (R Z7281 u46 46) u110 110),(R u108 Z598 108),(R u108 Z598 108)⟩,(R u91 Z1421 91),(R Z2830 u39 39),(R (R Z4752 u8 8) u72 72)⟩,⟨⟨(R Z799 u8 8),Z7647,(R Z799 u8 8),(R Z799 u8 8)⟩,Z1648,(R u121 Z3144 121),(R (R Z4879 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6872 u46 46) u110 110),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1098 21),(R (R Z7834 u46 46) u110 110),(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R u108 Z2145 108),Z3463⟩,⟨⟨(R u1 Z408 1),Z7129,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1228,Z2560,Z3780⟩,⟨⟨(R (R u77 (R Z668 u69 69) 77) u109 109),(R (R Z7457 u52 52) u116 116),(R (R u77 (R Z668 u69 69) 77) u109 109),(R (R u77 (R Z668 u69 69) 77) u109 109)⟩,Z1502,Z2887,(R (R Z4783 u8 8) u72 72)⟩,⟨⟨Z830,Z7680,Z830,Z830⟩,(R Z1734 u38 38),(R Z3259 u123 123),Z5321⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6976 u46 46) u110 110),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1132,(R u108 Z2260 108),Z3525⟩,⟨⟨Z488,(R (R (R (R Z7159 u46 46) u52 52) u110 110) u116 116),Z488,Z488⟩,Z1321,Z2606,Z3824⟩,⟨⟨Z711,(R (R Z7518 u52 52) u116 116),Z711,Z711⟩,Z1550,(R u121 Z2932 121),(R (R Z4811 u8 8) u72 72)⟩,⟨⟨Z908,(R (R Z7728 u52 52) u116 116),Z908,Z908⟩,Z1825,Z3281,Z5510⟩⟩,⟨⟨⟨Z161,(R (R Z7010 u46 46) u110 110),Z161,Z161⟩,(R u21 Z1149 21),Z2386,Z3633⟩,⟨⟨(R u91 Z554 91),(R (R Z7234 u52 52) u116 116),(R u91 Z554 91),(R u91 Z554 91)⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z2776 u38 38),Z3868⟩,⟨⟨Z759,Z7544,Z759,Z759⟩,Z1606,(R u121 Z2979 121),(R (R Z4845 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),(R (R Z7758 u46 46) u110 110),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u103 (R u101 Z1987 101) 103),Z3322,Z5662⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z6824,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1037 u116 116),(R (R Z7793 u52 52) u116 116),(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u57 Z2074 57),Z3388⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z7085,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,(R Z1200 u85 85),(R u57 Z2490 57),Z3716⟩,⟨⟨(R u108 Z604 108),(R (R Z7287 u52 52) u116 116),(R u108 Z604 108),(R u108 Z604 108)⟩,(R u91 Z1425 91),Z2859,(R (R Z4758 u8 8) u72 72)⟩,⟨⟨Z807,Z7655,Z807,Z807⟩,Z1652,Z3180,(R (R Z4886 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6880 u52 52) u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1102 21),(R (R (R (R Z7838 u46 46) u52 52) u110 110) u116 116),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R Z2168 u110 110),Z3488⟩,⟨⟨(R u65 Z441 65),Z7134,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1234,Z2573,Z3787⟩,⟨⟨Z682,(R (R (R (R Z7475 u46 46) u52 52) u110 110) u116 116),Z682,Z682⟩,Z1507,Z2895,(R (R Z4789 u8 8) u72 72)⟩,⟨⟨(R u65 Z859 65),Z7688,(R u65 Z859 65),(R u65 Z859 65)⟩,(R (R Z1761 u97 97) u102 102),Z3264,Z5441⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6983,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1136,(R u108 Z2267 108),Z3550⟩,⟨⟨Z506,(R (R Z7167 u52 52) u116 116),Z506,Z506⟩,(R Z1330 u25 25),(R (R Z2641 u116 116) u123 123),Z3833⟩,⟨⟨Z729,(R (R Z7525 u46 46) u110 110),Z729,Z729⟩,(R u27 Z1560 27),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4819 u8 8) u72 72)⟩,⟨⟨Z924,(R (R Z7737 u52 52) u116 116),Z924,Z924⟩,Z1848,Z3294,Z5583⟩⟩,⟨⟨⟨(R Z166 u8 8),Z7014,(R Z166 u8 8),(R Z166 u8 8)⟩,Z1158,Z2395,Z3642⟩,⟨⟨Z565,(R (R Z7251 u46 46) u110 110),Z565,Z565⟩,(R u91 Z1387 91),Z2797,Z3879⟩,⟨⟨(R u77 Z765 77),(R (R Z7555 u46 46) u110 110),(R u77 Z765 77),(R u77 Z765 77)⟩,Z1621,(R (R Z3074 u52 52) u59 59),(R (R Z4855 u8 8) u72 72)⟩,⟨⟨Z985,(R (R Z7763 u52 52) u116 116),Z985,Z985⟩,(R u103 (R u101 Z1997 101) 103),Z3339,Z5732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6842 u46 46) u110 110),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1043 21),(R (R Z7806 u46 46) u110 110),(R u21 Z1043 21),(R u21 Z1043 21)⟩,(R u121 Z2093 121),Z3410⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z7108,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,Z1206,(R u121 Z2529 121),Z3722⟩,⟨⟨(R u108 Z609 108),(R (R Z7407 u52 52) u116 116),(R u108 Z609 108),(R u108 Z609 108)⟩,(R u91 Z1429 91),Z2867,(R (R Z4765 u8 8) u72 72)⟩,⟨⟨Z819,Z7662,Z819,Z819⟩,Z1656,(R Z3207 u110 110),(R (R Z4894 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6947,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1106,(R (R Z7842 u46 46) u110 110),Z1106,Z1106⟩,(R (R Z2195 u44 44) u59 59),Z3508⟩,⟨⟨Z466,(R (R Z7141 u52 52) u116 116),Z466,Z466⟩,Z1245,Z2585,Z3810⟩,⟨⟨(R u77 Z698 77),(R (R Z7485 u52 52) u116 116),(R u77 Z698 77),(R u77 Z698 77)⟩,Z1530,Z2905,(R (R Z4799 u8 8) u72 72)⟩,⟨⟨Z884,(R (R Z7701 u52 52) u116 116),Z884,Z884⟩,Z1773,Z3269,Z5458⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6995 u46 46) u110 110),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1140,(R u108 Z2274 108),Z3574⟩,⟨⟨Z510,(R (R Z7198 u52 52) u116 116),Z510,Z510⟩,Z1347,(R u37 (R u21 Z2710 21) 37),Z3841⟩,⟨⟨Z744,(R (R Z7533 u46 46) u110 110),Z744,Z744⟩,(R u91 Z1585 91),(R u57 Z2953 57),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z932,(R (R Z7742 u46 46) u110 110),Z932,Z932⟩,(R u108 Z1855 108),Z3308,Z5591⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z7025 u46 46) u110 110),(R Z189 u72 72),(R Z189 u72 72)⟩,(R u21 Z1163 21),Z2443,Z3656⟩,⟨⟨Z582,Z7263,Z582,Z582⟩,(R u27 Z1395 27),(R (R Z2803 u102 102) u117 117),(R (R Z3995 u8 8) u72 72)⟩,⟨⟨Z781,(R (R Z7562 u52 52) u116 116),Z781,Z781⟩,Z1628,(R (R Z3100 u116 116) u123 123),(R (R Z4861 u8 8) u72 72)⟩,⟨⟨Z1001,(R (R Z7772 u52 52) u116 116),Z1001,Z1001⟩,(R u103 Z2009 103),Z3353,Z5858⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z6859 u52 52) u116 116),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z7812 u52 52) u116 116),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,Z2137,Z3433⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z7114 u52 52) u116 116),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,Z1219,Z2548,Z3763⟩,⟨⟨(R u77 Z647 77),Z7432,(R u77 Z647 77),(R u77 Z647 77)⟩,(R u77 Z1476 77),Z2874,(R (R Z4776 u8 8) u72 72)⟩,⟨⟨Z826,(R (R (R (R Z7674 u46 46) u52 52) u110 110) u116 116),Z826,Z826⟩,(R u37 (R u1 Z1677 1) 37),(R Z3234 u59 59),(R (R Z4901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6953 u46 46) u110 110),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1110,Z7846,Z1110,Z1110⟩,(R u108 Z2253 108),Z3517⟩,⟨⟨Z475,Z7147,Z475,Z475⟩,(R Z1251 u72 72),(R Z2590 u116 116),Z3816⟩,⟨⟨(R u77 Z703 77),Z7507,(R u77 Z703 77),(R u77 Z703 77)⟩,Z1539,(R u57 Z2917 57),(R (R Z4803 u8 8) u72 72)⟩,⟨⟨Z898,(R (R Z7720 u46 46) u110 110),Z898,Z898⟩,(R Z1815 u97 97),Z3273,Z5472⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6999,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1144 u85 85),(R (R Z2299 u13 13) u46 46),Z3613⟩,⟨⟨(R u27 Z522 27),(R (R Z7209 u46 46) u110 110),(R u27 Z522 27),(R u27 Z522 27)⟩,(R Z1355 u89 89),(R u37 (R u21 Z2720 21) 37),Z3861⟩,⟨⟨(R u77 Z753 77),(R (R Z7540 u46 46) u110 110),(R u77 Z753 77),(R u77 Z753 77)⟩,(R u91 Z1592 91),(R u121 Z2974 121),(R (R Z4834 u8 8) u72 72)⟩,⟨⟨(R u27 Z941 27),(R (R Z7754 u46 46) u110 110),(R u27 Z941 27),(R u27 Z941 27)⟩,(R Z1867 u116 116),Z3315,Z5607⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z7032 u52 52) u116 116),(R Z193 u72 72),(R Z193 u72 72)⟩,Z1181,(R u108 Z2466 108),Z3689⟩,⟨⟨(R Z590 u44 44),Z7270,(R Z590 u44 44),(R Z590 u44 44)⟩,(R u27 Z1401 27),Z2811,(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z789,Z7640,Z789,Z789⟩,Z1641,(R u57 Z3117 57),(R (R Z4867 u8 8) u72 72)⟩,⟨⟨(R Z1014 u52 52),(R (R (R (R Z7783 u46 46) u52 52) u110 110) u116 116),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R (R (R Z2034 u8 8) u38 38) u39 39),Z3375,(R (R Z6758 u46 46) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6800 u46 46) u110 110),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1027,Z7789,Z1027,Z1027⟩,Z2064,Z3384⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z7072,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,(R Z1197 u85 85),(R u108 Z2480 108),Z3708⟩,⟨⟨(R u108 Z600 108),(R (R Z7282 u46 46) u110 110),(R u108 Z600 108),(R u108 Z600 108)⟩,(R u91 Z1422 91),(R Z2831 u39 39),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨(R Z801 u8 8),(R (R Z7648 u52 52) u116 116),(R Z801 u8 8),(R Z801 u8 8)⟩,Z1649,(R (R Z3155 u109 109) u117 117),(R (R Z4882 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6873 u46 46) u110 110),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1099 21),(R (R Z7835 u46 46) u110 110),(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u108 Z2147 108),Z3470⟩,⟨⟨(R u1 Z415 1),(R (R Z7131 u46 46) u110 110),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1229,Z2561,Z3782⟩,⟨⟨(R (R u77 (R Z669 u69 69) 77) u109 109),Z7459,(R (R u77 (R Z669 u69 69) 77) u109 109),(R (R u77 (R Z669 u69 69) 77) u109 109)⟩,Z1504,Z2889,(R (R Z4784 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z7682 u52 52) u116 116),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1735 u38 38),(R Z3260 u123 123),Z5421⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6977,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1133,(R u108 Z2261 108),Z3545⟩,⟨⟨Z497,(R (R Z7160 u46 46) u110 110),Z497,Z497⟩,Z1324,Z2613,Z3825⟩,⟨⟨Z714,Z7519,Z714,Z714⟩,Z1552,(R u121 Z2933 121),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z909,(R (R Z7729 u52 52) u116 116),Z909,Z909⟩,Z1831,Z3282,Z5521⟩⟩,⟨⟨⟨(R Z162 u8 8),Z7011,(R Z162 u8 8),(R Z162 u8 8)⟩,(R u21 Z1150 21),Z2388,Z3635⟩,⟨⟨(R u91 Z555 91),(R (R Z7242 u46 46) u110 110),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1379 91),(R Z2777 u38 38),Z3873⟩,⟨⟨Z760,(R (R Z7552 u46 46) u110 110),Z760,Z760⟩,Z1609,(R u121 Z2980 121),(R (R Z4847 u8 8) u72 72)⟩,⟨⟨(R u91 Z970 91),(R (R Z7759 u52 52) u116 116),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u103 (R u101 Z1988 101) 103),Z3326,Z5670⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z6825 u52 52) u116 116),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1038 u116 116),Z7796,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u57 Z2076 57),Z3390⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z7087,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,Z1201,(R u57 Z2499 57),Z3718⟩,⟨⟨Z605,(R (R Z7288 u52 52) u116 116),Z605,Z605⟩,(R u91 Z1426 91),Z2861,(R (R Z4759 u8 8) u72 72)⟩,⟨⟨Z809,(R (R Z7656 u52 52) u116 116),Z809,Z809⟩,Z1653,(R Z3181 u46 46),(R (R Z4887 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6892,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1103 21),(R (R (R (R Z7839 u46 46) u52 52) u110 110) u116 116),(R u21 Z1103 21),(R u21 Z1103 21)⟩,Z2188,Z3489⟩,⟨⟨Z459,Z7135,Z459,Z459⟩,Z1236,Z2574,Z3789⟩,⟨⟨Z683,(R (R Z7477 u46 46) u110 110),Z683,Z683⟩,Z1511,Z2899,(R (R Z4790 u8 8) u72 72)⟩,⟨⟨(R u65 Z866 65),(R (R Z7691 u46 46) u110 110),(R u65 Z866 65),(R u65 Z866 65)⟩,(R Z1762 u97 97),Z3265,Z5443⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6988 u52 52) u116 116),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1137,(R u108 Z2269 108),Z3564⟩,⟨⟨Z507,(R (R Z7168 u52 52) u116 116),Z507,Z507⟩,(R Z1331 u25 25),(R (R Z2642 u116 116) u123 123),Z3835⟩,⟨⟨Z732,Z7526,Z732,Z732⟩,(R u27 Z1570 27),(R u57 Z2949 57),(R (R Z4820 u8 8) u72 72)⟩,⟨⟨Z927,Z7738,Z927,Z927⟩,(R u108 Z1849 108),Z3295,Z5587⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z7022 u46 46) u110 110),(R Z167 u8 8),(R Z167 u8 8)⟩,(R u21 Z1160 21),Z2401,Z3644⟩,⟨⟨Z570,(R (R Z7253 u52 52) u116 116),Z570,Z570⟩,(R u91 Z1388 91),(R (R Z2800 u102 102) u117 117),Z3881⟩,⟨⟨Z775,(R (R Z7556 u46 46) u110 110),Z775,Z775⟩,Z1622,(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨Z989,(R (R Z7764 u52 52) u116 116),Z989,Z989⟩,(R u103 (R u101 Z1998 101) 103),Z3341,Z5745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6844 u52 52) u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z7807 u46 46) u110 110),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u121 Z2106 121),Z3413⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z7110,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,Z1208,(R (R Z2537 u97 97) u117 117),Z3724⟩,⟨⟨(R u108 Z610 108),Z7408,(R u108 Z610 108),(R u108 Z610 108)⟩,(R u91 Z1430 91),Z2868,(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z822,(R (R Z7663 u52 52) u116 116),Z822,Z822⟩,Z1658,(R Z3208 u110 110),(R (R Z4898 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6948,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1107,(R (R Z7843 u52 52) u116 116),Z1107,Z1107⟩,(R u108 Z2201 108),Z3509⟩,⟨⟨Z469,Z7143,Z469,Z469⟩,(R Z1248 u72 72),Z2586,Z3811⟩,⟨⟨(R u77 Z699 77),Z7503,(R u77 Z699 77),(R u77 Z699 77)⟩,Z1533,(R Z2906 u116 116),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨Z887,(R (R Z7708 u52 52) u116 116),Z887,Z887⟩,(R Z1786 u39 39),Z3270,Z5462⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6996,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1141,(R u108 Z2275 108),Z3577⟩,⟨⟨Z511,Z7199,Z511,Z511⟩,Z1350,(R u37 Z2712 37),Z3854⟩,⟨⟨(R Z747 u13 13),(R (R Z7535 u52 52) u116 116),(R Z747 u13 13),(R Z747 u13 13)⟩,(R u91 Z1586 91),(R u57 Z2954 57),(R (R Z4828 u8 8) u72 72)⟩,⟨⟨Z933,Z7743,Z933,Z933⟩,Z1857,Z3311,Z5593⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z7026 u46 46) u110 110),(R Z190 u72 72),(R Z190 u72 72)⟩,(R u21 Z1164 21),Z2444,Z3661⟩,⟨⟨(R Z587 u44 44),(R (R Z7266 u46 46) u110 110),(R Z587 u44 44),(R Z587 u44 44)⟩,(R u27 Z1396 27),(R (R Z2804 u102 102) u117 117),(R (R Z4035 u8 8) u72 72)⟩,⟨⟨Z783,(R (R Z7563 u52 52) u116 116),Z783,Z783⟩,Z1631,(R u57 Z3106 57),(R (R Z4863 u8 8) u72 72)⟩,⟨⟨Z1003,Z7773,Z1003,Z1003⟩,Z2011,Z3359,Z5859⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6869 u46 46) u110 110),Z35,Z35⟩,⟨Z1095,(R (R Z7813 u52 52) u116 116),Z1095,Z1095⟩,(R (R Z2139 u44 44) u46 46),Z3436⟩,⟨⟨(R u103 Z346 103),Z7118,(R u103 Z346 103),(R u103 Z346 103)⟩,(R Z1224 u8 8),Z2551,Z3773⟩,⟨⟨(R u77 Z656 77),(R (R Z7440 u52 52) u116 116),(R u77 Z656 77),(R u77 Z656 77)⟩,(R (R Z1495 u85 85) u89 89),Z2875,(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R Z827 u72 72),(R (R Z7675 u46 46) u110 110),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u37 (R u1 Z1678 1) 37),Z3240,(R (R Z4902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6954,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1111,(R (R Z7849 u52 52) u116 116),Z1111,Z1111⟩,(R u108 Z2254 108),Z3519⟩,⟨⟨Z480,(R (R Z7148 u52 52) u116 116),Z480,Z480⟩,(R Z1252 u72 72),(R Z2591 u116 116),Z3817⟩,⟨⟨(R u77 Z705 77),Z7509,(R u77 Z705 77),(R u77 Z705 77)⟩,Z1547,(R u57 Z2926 57),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨Z904,(R (R Z7721 u46 46) u110 110),Z904,Z904⟩,Z1818,Z3275,Z5494⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7003 u46 46) u110 110),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1145 u85 85),Z2382,Z3616⟩,⟨⟨(R u27 Z528 27),(R (R Z7211 u52 52) u116 116),(R u27 Z528 27),(R u27 Z528 27)⟩,(R Z1356 u89 89),Z2753,Z3862⟩,⟨⟨(R u77 Z754 77),Z7541,(R u77 Z754 77),(R u77 Z754 77)⟩,(R u91 Z1596 91),(R u121 Z2975 121),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨(R u27 Z945 27),(R (R (R (R Z7755 u46 46) u52 52) u110 110) u116 116),(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z3316,Z5655⟩⟩,⟨⟨⟨Z247,(R (R Z7033 u52 52) u116 116),Z247,Z247⟩,Z1182,(R u108 Z2467 108),Z3690⟩,⟨⟨(R Z591 u44 44),(R (R Z7278 u46 46) u110 110),(R Z591 u44 44),(R Z591 u44 44)⟩,(R u27 Z1402 27),Z2813,(R (R Z4745 u8 8) u72 72)⟩,⟨⟨Z790,Z7643,Z790,Z790⟩,Z1642,(R u57 Z3124 57),(R (R Z4872 u8 8) u72 72)⟩,⟨⟨Z1016,(R (R Z7784 u46 46) u110 110),Z1016,Z1016⟩,(R (R (R Z2035 u8 8) u38 38) u39 39),Z3376,(R (R Z6760 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6802 u52 52) u116 116),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1029,(R (R Z7791 u52 52) u116 116),Z1029,Z1029⟩,(R u57 Z2067 57),Z3385⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z7078 u52 52) u116 116),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R Z1198 u85 85),Z2481,Z3713⟩,⟨⟨Z602,(R (R Z7283 u52 52) u116 116),Z602,Z602⟩,(R u91 Z1423 91),(R u103 Z2852 103),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨(R Z802 u8 8),Z7650,(R Z802 u8 8),(R Z802 u8 8)⟩,Z1650,Z3158,(R (R Z4883 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6878 u52 52) u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1100 21),(R (R Z7836 u46 46) u110 110),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u108 Z2157 108),Z3472⟩,⟨⟨(R (R Z429 u13 13) u25 25),Z7132,(R (R Z429 u13 13) u25 25),(R (R Z429 u13 13) u25 25)⟩,Z1231,(R Z2562 u52 52),Z3784⟩,⟨⟨(R (R u77 (R Z670 u69 69) 77) u109 109),(R (R Z7462 u46 46) u110 110),(R (R u77 (R Z670 u69 69) 77) u109 109),(R (R u77 (R Z670 u69 69) 77) u109 109)⟩,Z1505,Z2893,(R (R Z4785 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z7683 u52 52) u116 116),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1737 u38 38),(R Z3262 u123 123),Z5431⟩⟩,⟨⟨⟨Z88,(R (R Z6978 u52 52) u116 116),Z88,Z88⟩,Z1134,(R u108 Z2265 108),Z3546⟩,⟨⟨Z499,(R (R Z7162 u46 46) u110 110),Z499,Z499⟩,Z1327,(R (R Z2616 u52 52) u59 59),Z3829⟩,⟨⟨(R Z723 u110 110),Z7522,(R Z723 u110 110),(R Z723 u110 110)⟩,(R u27 Z1554 27),(R u121 Z2939 121),(R (R Z4816 u8 8) u72 72)⟩,⟨⟨Z920,(R (R Z7735 u46 46) u110 110),Z920,Z920⟩,(R Z1840 u44 44),Z3284,Z5538⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z7012 u52 52) u116 116),(R Z163 u8 8),(R Z163 u8 8)⟩,(R u21 Z1151 21),Z2389,Z3639⟩,⟨⟨(R u91 Z557 91),(R (R Z7244 u52 52) u116 116),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1380 91),(R Z2778 u38 38),Z3875⟩,⟨⟨(R u77 Z761 77),(R (R (R (R Z7553 u46 46) u52 52) u110 110) u116 116),(R u77 Z761 77),(R u77 Z761 77)⟩,Z1614,(R u121 Z2981 121),(R (R Z4849 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),Z7760,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u103 (R u101 Z1995 101) 103),Z3327,Z5685⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6833 u46 46) u110 110),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1039 u116 116),(R (R (R (R Z7804 u46 46) u52 52) u110 110) u116 116),(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u57 Z2080 57),Z3401⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z7089 u46 46) u110 110),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z1202,Z2511,Z3719⟩,⟨⟨(R u108 Z606 108),(R (R Z7289 u52 52) u116 116),(R u108 Z606 108),(R u108 Z606 108)⟩,(R u91 Z1427 91),Z2862,(R (R Z4763 u8 8) u72 72)⟩,⟨⟨Z813,Z7658,Z813,Z813⟩,Z1654,Z3186,(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6895 u46 46) u110 110),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1104 21),(R (R Z7840 u46 46) u110 110),(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R (R Z2193 u44 44) u59 59),Z3491⟩,⟨⟨Z460,Z7137,Z460,Z460⟩,Z1238,Z2577,Z3791⟩,⟨⟨Z685,(R (R Z7483 u52 52) u116 116),Z685,Z685⟩,Z1513,Z2900,(R (R Z4793 u8 8) u72 72)⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z7693 u52 52) u116 116),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,(R (R Z1763 u97 97) u102 102),Z3267,Z5452⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6992,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1138,(R u108 Z2271 108),Z3570⟩,⟨⟨Z508,(R (R Z7169 u52 52) u116 116),Z508,Z508⟩,Z1344,(R (R Z2645 u116 116) u123 123),Z3839⟩,⟨⟨Z733,(R (R Z7527 u52 52) u116 116),Z733,Z733⟩,(R u91 Z1580 91),(R u57 Z2950 57),(R (R Z4822 u8 8) u72 72)⟩,⟨⟨Z930,Z7739,Z930,Z930⟩,Z1851,Z3301,Z5588⟩⟩,⟨⟨⟨Z187,(R (R (R (R Z7023 u46 46) u52 52) u110 110) u116 116),Z187,Z187⟩,(R u21 Z1161 21),(R Z2431 u109 109),Z3645⟩,⟨⟨Z576,(R (R Z7259 u46 46) u110 110),Z576,Z576⟩,(R u91 Z1390 91),(R Z2801 u117 117),Z3885⟩,⟨⟨Z777,(R (R Z7557 u52 52) u116 116),Z777,Z777⟩,Z1623,(R u108 Z3090 108),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨Z992,(R (R Z7765 u52 52) u116 116),Z992,Z992⟩,(R u103 (R u101 Z1999 101) 103),Z3351,Z5749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6850 u46 46) u110 110),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z7808 u52 52) u116 116),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,Z2117,Z3415⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z7112 u46 46) u110 110),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,Z1210,Z2541,Z3739⟩,⟨⟨(R u108 Z611 108),(R (R Z7428 u46 46) u110 110),(R u108 Z611 108),(R u108 Z611 108)⟩,Z1447,Z2869,(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R Z824 u72 72),Z7665,(R Z824 u72 72),(R Z824 u72 72)⟩,(R u37 (R u1 Z1666 1) 37),(R Z3210 u110 110),(R (R Z4899 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6950,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R (R Z7844 u52 52) u116 116),Z1108,Z1108⟩,(R Z2222 u123 123),Z3510⟩,⟨⟨Z471,Z7144,Z471,Z471⟩,Z1249,Z2587,Z3813⟩,⟨⟨(R u77 Z700 77),Z7504,(R u77 Z700 77),(R u77 Z700 77)⟩,Z1535,(R Z2908 u116 116),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨Z890,(R (R Z7718 u46 46) u110 110),Z890,Z890⟩,(R Z1787 u39 39),Z3271,Z5468⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6997 u52 52) u116 116),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1142 u85 85),(R u37 Z2287 37),Z3578⟩,⟨⟨(R u27 Z515 27),Z7204,(R u27 Z515 27),(R u27 Z515 27)⟩,Z1353,(R u37 Z2714 37),Z3858⟩,⟨⟨(R u77 Z751 77),Z7536,(R u77 Z751 77),(R u77 Z751 77)⟩,(R u91 Z1590 91),(R u57 Z2956 57),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨Z934,(R (R Z7744 u52 52) u116 116),Z934,Z934⟩,(R u108 Z1859 108),Z3312,Z5597⟩⟩,⟨⟨⟨Z191,(R (R Z7027 u52 52) u116 116),Z191,Z191⟩,Z1167,Z2445,Z3663⟩,⟨⟨(R Z588 u44 44),(R (R Z7268 u52 52) u116 116),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u27 Z1397 27),Z2806,(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z784,Z7566,Z784,Z784⟩,Z1634,(R u57 Z3111 57),(R (R Z4864 u8 8) u72 72)⟩,⟨⟨Z1006,Z7774,Z1006,Z1006⟩,Z2028,Z3372,Z6714⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z6870 u46 46) u52 52) u110 110) u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1096 21),(R (R Z7814 u52 52) u116 116),(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R (R Z2140 u44 44) u46 46),Z3437⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z7124 u52 52) u116 116),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,(R Z1225 u8 8),Z2558,Z3775⟩,⟨⟨(R u77 (R Z665 u69 69) 77),(R (R Z7449 u52 52) u116 116),(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,Z1500,Z2879,(R (R Z4780 u8 8) u72 72)⟩,⟨⟨(R Z828 u72 72),(R (R Z7676 u46 46) u110 110),(R Z828 u72 72),(R Z828 u72 72)⟩,Z1712,Z3245,Z4979⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6956,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R (R Z7851 u52 52) u116 116),Z1114,Z1114⟩,(R u108 Z2256 108),Z3521⟩,⟨⟨Z481,Z7150,Z481,Z481⟩,(R Z1253 u72 72),(R Z2593 u116 116),Z3820⟩,⟨⟨Z708,Z7513,Z708,Z708⟩,Z1548,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z4807 u8 8) u72 72)⟩,⟨⟨Z906,(R (R Z7723 u52 52) u116 116),Z906,Z906⟩,Z1819,Z3277,Z5495⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7005 u52 52) u116 116),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1147,Z2383,Z3620⟩,⟨⟨(R u27 Z531 27),(R (R Z7232 u46 46) u110 110),(R u27 Z531 27),(R u27 Z531 27)⟩,(R Z1357 u89 89),Z2764,Z3863⟩,⟨⟨Z755,(R (R Z7542 u52 52) u116 116),Z755,Z755⟩,(R u91 Z1597 91),(R u121 Z2976 121),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u27 Z954 27),(R (R Z7756 u46 46) u110 110),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u103 (R u101 Z1985 101) 103),Z3317,Z5656⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z7043,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,Z1183,Z2471,Z3691⟩,⟨⟨Z592,(R (R (R (R Z7279 u46 46) u52 52) u110 110) u116 116),Z592,Z592⟩,(R u27 Z1403 27),Z2824,(R (R Z4747 u8 8) u72 72)⟩,⟨⟨Z796,Z7644,Z796,Z796⟩,Z1646,(R u121 Z3132 121),(R (R Z4874 u8 8) u72 72)⟩,⟨⟨Z1018,(R (R Z7785 u46 46) u110 110),Z1018,Z1018⟩,(R (R Z2037 u8 8) u38 38),Z3378,(R (R Z6787 u46 46) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6823 u46 46) u110 110),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1032,(R (R Z7792 u52 52) u116 116),Z1032,Z1032⟩,(R u57 Z2070 57),Z3386⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z7084,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,Z1199,(R Z2485 u110 110),Z3715⟩,⟨⟨Z603,Z7284,Z603,Z603⟩,(R u91 Z1424 91),(R Z2854 u117 117),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z806,(R (R Z7654 u46 46) u110 110),Z806,Z806⟩,Z1651,Z3173,(R (R Z4885 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6879 u52 52) u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1101 21),(R (R (R (R Z7837 u46 46) u52 52) u110 110) u116 116),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u108 Z2158 108),Z3475⟩,⟨⟨(R u77 (R u65 Z437 65) 77),(R (R Z7133 u52 52) u116 116),(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,Z1232,(R Z2563 u52 52),Z3786⟩,⟨⟨Z671,(R (R Z7464 u52 52) u116 116),Z671,Z671⟩,Z1506,Z2894,(R (R Z4788 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z7684 u52 52) u116 116),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R (R Z1760 u97 97) u102 102),(R Z3263 u123 123),Z5432⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6979,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1135,(R u108 Z2266 108),Z3547⟩,⟨⟨Z501,(R (R Z7163 u52 52) u116 116),Z501,Z501⟩,(R Z1329 u25 25),(R (R Z2618 u52 52) u59 59),Z3830⟩,⟨⟨Z724,Z7523,Z724,Z724⟩,(R u27 Z1558 27),(R u121 Z2940 121),(R (R Z4817 u8 8) u72 72)⟩,⟨⟨Z922,Z7736,Z922,Z922⟩,(R u108 Z1846 108),Z3288,Z5540⟩⟩,⟨⟨⟨(R Z164 u8 8),Z7013,(R Z164 u8 8),(R Z164 u8 8)⟩,(R u21 Z1152 21),Z2392,Z3641⟩,⟨⟨(R u91 Z558 91),Z7248,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1381 91),Z2790,Z3876⟩,⟨⟨(R u77 Z764 77),(R (R Z7554 u46 46) u110 110),(R u77 Z764 77),(R u77 Z764 77)⟩,Z1620,(R u121 Z2982 121),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),Z7761,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u103 (R u101 Z1996 101) 103),Z3337,Z5700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6835 u52 52) u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1041 u116 116),(R (R Z7805 u46 46) u110 110),(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u57 Z2083 57),Z3403⟩,⟨⟨Z300,Z7090,Z300,Z300⟩,Z1205,(R u121 Z2516 121),Z3721⟩,⟨⟨Z608,(R (R Z7405 u46 46) u110 110),Z608,Z608⟩,(R u91 Z1428 91),Z2863,(R (R Z4764 u8 8) u72 72)⟩,⟨⟨Z815,(R (R Z7661 u46 46) u110 110),Z815,Z815⟩,Z1655,Z3199,(R (R Z4890 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6909,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1105 21),(R (R Z7841 u46 46) u110 110),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R (R Z2194 u44 44) u59 59),Z3495⟩,⟨⟨Z463,(R (R Z7139 u46 46) u110 110),Z463,Z463⟩,Z1240,Z2584,Z3792⟩,⟨⟨Z688,(R (R Z7484 u52 52) u116 116),Z688,Z688⟩,Z1527,Z2901,(R (R Z4795 u8 8) u72 72)⟩,⟨⟨Z883,(R (R Z7699 u46 46) u110 110),Z883,Z883⟩,Z1765,Z3268,Z5454⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6993,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1139,(R u108 Z2272 108),Z3572⟩,⟨⟨Z509,Z7191,Z509,Z509⟩,Z1345,(R u37 Z2703 37),Z3840⟩,⟨⟨Z734,Z7528,Z734,Z734⟩,(R u91 Z1584 91),(R u57 Z2951 57),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨Z931,Z7740,Z931,Z931⟩,(R u108 Z1853 108),Z3303,Z5590⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z7024 u46 46) u110 110),(R Z188 u72 72),(R Z188 u72 72)⟩,(R u21 Z1162 21),Z2435,Z3651⟩,⟨⟨Z579,(R (R Z7261 u52 52) u116 116),Z579,Z579⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z2802 u102 102) u117 117),Z3890⟩,⟨⟨Z778,(R (R Z7561 u52 52) u116 116),Z778,Z778⟩,Z1626,(R u108 Z3097 108),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z995,(R (R Z7770 u46 46) u110 110),Z995,Z995⟩,(R u103 (R u101 Z2000 101) 103),Z3352,Z5752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6852 u52 52) u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z7810,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,Z2126,Z3432⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z7113,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,Z1214,Z2547,Z3756⟩,⟨⟨Z612,(R (R Z7430 u52 52) u116 116),Z612,Z612⟩,(R u21 Z1449 21),Z2873,(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R Z825 u72 72),(R (R Z7673 u46 46) u110 110),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u37 (R u1 Z1672 1) 37),Z3219,(R (R Z4900 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6951,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1109,(R (R Z7845 u52 52) u116 116),Z1109,Z1109⟩,(R u108 Z2252 108),Z3512⟩,⟨⟨Z472,(R (R Z7146 u46 46) u110 110),Z472,Z472⟩,(R Z1250 u72 72),(R Z2588 u116 116),Z3814⟩,⟨⟨(R u77 Z702 77),(R (R Z7506 u46 46) u110 110),(R u77 Z702 77),(R u77 Z702 77)⟩,Z1538,(R Z2910 u116 116),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z896,(R (R (R (R Z7719 u46 46) u52 52) u110 110) u116 116),Z896,Z896⟩,(R Z1788 u39 39),Z3272,Z5469⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6998,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1143 u85 85),(R u37 Z2290 37),Z3579⟩,⟨⟨(R u27 Z518 27),Z7205,(R u27 Z518 27),(R u27 Z518 27)⟩,(R Z1354 u89 89),(R u37 (R u21 Z2716 21) 37),Z3860⟩,⟨⟨(R u77 Z752 77),Z7538,(R u77 Z752 77),(R u77 Z752 77)⟩,(R u91 Z1591 91),(R u121 Z2973 121),(R (R Z4832 u8 8) u72 72)⟩,⟨⟨Z935,Z7746,Z935,Z935⟩,(R u108 Z1862 108),Z3314,Z5603⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z7031 u52 52) u116 116),(R Z192 u72 72),(R Z192 u72 72)⟩,Z1180,Z2455,Z3670⟩,⟨⟨(R Z589 u44 44),Z7269,(R Z589 u44 44),(R Z589 u44 44)⟩,(R u27 Z1399 27),Z2807,(R (R Z4741 u8 8) u72 72)⟩,⟨⟨Z787,(R (R Z7639 u52 52) u116 116),Z787,Z787⟩,Z1640,(R u57 Z3112 57),(R (R Z4866 u8 8) u72 72)⟩,⟨⟨(R Z1011 u52 52),(R (R Z7782 u46 46) u110 110),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R (R (R Z2033 u8 8) u38 38) u39 39),Z3373,(R (R Z6744 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6871 u46 46) u110 110),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1097 21),(R (R (R (R Z7833 u46 46) u52 52) u110 110) u116 116),(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R (R Z2143 u44 44) u46 46),Z3439⟩,⟨⟨Z406,Z7128,Z406,Z406⟩,(R Z1227 u8 8),Z2559,Z3776⟩,⟨⟨(R (R u77 (R Z666 u69 69) 77) u109 109),Z7451,(R (R u77 (R Z666 u69 69) 77) u109 109),(R (R u77 (R Z666 u69 69) 77) u109 109)⟩,Z1501,(R Z2881 u52 52),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨(R Z829 u72 72),(R (R Z7678 u52 52) u116 116),(R Z829 u72 72),(R Z829 u72 72)⟩,Z1726,(R Z3258 u123 123),Z5000⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6974,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1115,(R u108 Z2258 108),Z3524⟩,⟨⟨Z485,(R (R Z7158 u46 46) u110 110),Z485,Z485⟩,Z1307,Z2594,Z3823⟩,⟨⟨Z709,(R (R Z7516 u46 46) u110 110),Z709,Z709⟩,Z1549,(R u121 Z2931 121),(R (R Z4809 u8 8) u72 72)⟩,⟨⟨Z907,(R (R Z7727 u52 52) u116 116),Z907,Z907⟩,Z1822,Z3279,Z5498⟩⟩,⟨⟨⟨Z141,Z7008,Z141,Z141⟩,Z1148,Z2385,Z3632⟩,⟨⟨(R u91 Z544 91),Z7233,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u27 Z1365 27),Z2766,Z3866⟩,⟨⟨Z758,Z7543,Z758,Z758⟩,(R u91 Z1598 91),(R u121 Z2977 121),(R (R Z4842 u8 8) u72 72)⟩,⟨⟨(R u91 Z964 91),(R (R Z7757 u46 46) u110 110),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u103 (R u101 Z1986 101) 103),Z3319,Z5658⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z7044,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,Z1184,(R u108 Z2478 108),Z3694⟩,⟨⟨Z596,(R (R Z7280 u46 46) u110 110),Z596,Z596⟩,(R u27 Z1404 27),(R Z2829 u39 39),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨(R Z798 u8 8),(R (R Z7646 u46 46) u110 110),(R Z798 u8 8),(R Z798 u8 8)⟩,Z1647,(R u121 Z3138 121),(R (R Z4876 u8 8) u72 72)⟩,⟨⟨Z1021,(R (R Z7787 u52 52) u116 116),Z1021,Z1021⟩,Z2054,Z3380,(R (R Z6789 u52 52) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18668 ok18668)
