import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s23540 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144050654123114616) (lf 57349) (lf 57349)) (node (lf 1433773) (lf 12013207584) (lf 1433773) (lf 1433773)) (node (lf 9224371956933029675162) (lf 84668301180954) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70927023726687)) (node (node (lf 46732801155093) (lf 9150593950447406153752) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622809) (lf 738671705165299724) (lf 16711622809) (lf 16711622809)) (node (lf 15906676963) (lf 999920069864292384) (lf 15906676963) (lf 15906676963)) (lf 3195149)) (node (node (lf 51129237069837) (lf 7084387488397454164012) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523358271) (lf 140746079010828) (lf 8523358271) (lf 8523358271)) (node (lf 1135039063399366828) (lf 1062952873400926268) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3211615)) (node (node (lf 99517413531813) (lf 9150666049822886068324) (lf 99517413531813) (lf 99517413531813)) (node (lf 1974473) (lf 1071965570347876366) (lf 1974473) (lf 1974473)) (lf 16712114389) (lf 1116979578335592478))) (node (node (node (lf 1335443) (lf 9150296712871999160344) (lf 1335443) (lf 1335443)) (node (lf 483379) (lf 1112510066856788028) (lf 483379) (lf 483379)) (node (lf 1135030266232520860) (lf 8117414153830718210074) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 70927023841393)) (node (node (lf 1237015) (lf 6641602571436743295004) (lf 1237015) (lf 1237015)) (node (lf 9224218816401005428890) (lf 990876586591076364) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8121016421) (lf 9445498667844487168036) (lf 8121016421) (lf 8121016421)) (lf 3424537)) (node (node (lf 103364630364308) (lf 9297996781644673400884) (lf 103364630364308) (lf 103364630364308)) (node (lf 96718788228421268288241696) (lf 990873288056143886) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9372026984762366017710) (lf 8781641079862801956934) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3424633)) (node (node (lf 335909) (lf 98417699536908) (lf 335909) (lf 335909)) (node (lf 14832803989) (lf 693635708623208468) (lf 14832803989) (lf 14832803989)) (lf 113643749955258445950812216) (lf 1026915282369413164))) (node (node (node (lf 2617368583) (lf 9371720692151699734552) (lf 2617368583) (lf 2617368583)) (node (lf 9002857884217955877012) (lf 129750358917208) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 140202699612375) (lf 8781650062872800903194) (lf 140202699612375) (lf 140202699612375)) (lf 70926620958785)) (node (node (lf 5972959257) (lf 8855473069064303984668) (lf 5972959257) (lf 5972959257)) (node (lf 35738221912093) (lf 891802890870751244) (lf 35738221912093) (lf 35738221912093)) (node (lf 8121098281) (lf 8707854084876131860516) (lf 8121098281) (lf 8121098281)) (lf 3326251)) (node (node (lf 122058542669974) (lf 9298239982621621616704) (lf 122058542669974) (lf 122058542669974)) (node (lf 127008023060679) (lf 108856349032462) (lf 127008023060679) (lf 127008023060679)) (node (lf 17248952557) (lf 9445804943405474496604) (lf 17248952557) (lf 17248952557)) (lf 1008889888743620632)) (node (node (lf 8633913991695749628042) (lf 130853897093132) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48934106603593) (lf 1071938082556870676) (lf 48934106603593) (lf 48934106603593)) (lf 16846250171) (lf 1135009370007896122))) (node (node (node (lf 148437156880390) (lf 8265042148516679974936) (lf 148437156880390) (lf 148437156880390)) (node (lf 9076653869361316282518) (lf 1153051258992459884) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010280481) (lf 103359999082528) (lf 70925010280481) (lf 70925010280481)) (lf 9482770504547611443392)) (node (node (lf 102815008792731) (lf 8486529186987256873000) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557138605) (lf 103359999082508) (lf 106115557138605) (lf 106115557138605)) (node (lf 9224444023324234498218) (lf 999892582073565226) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3522881)) (node (node (lf 11476967587) (lf 8855473093253559795784) (lf 11476967587) (lf 11476967587)) (node (lf 1925259) (lf 891806189405683726) (lf 1925259) (lf 1925259)) (lf 2056439) (lf 1026906486276390940)) (node (node (lf 130304812884139) (lf 135799618404372) (lf 130304812884139) (lf 130304812884139)) (node (lf 53332287234073) (lf 8707754996888236507156) (lf 53332287234073) (lf 53332287234073)) (lf 141304224719069) (lf 1135024763170685014)))) (node (node (node (node (lf 286727) (lf 6420169582758764707864) (lf 286727) (lf 286727)) (node (lf 1581231) (lf 140749501890592) (lf 1581231) (lf 1581231)) (node (lf 68725987057693) (lf 1153006175592382490) (lf 68725987057693) (lf 68725987057693)) (lf 141304358887647)) (node (node (lf 83418980840616371454885892) (lf 9298275989428408090648) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 34638576050203) (lf 81369766199308) (lf 34638576050203) (lf 34638576050203)) (node (lf 16443547813) (lf 1071978764487606304) (lf 16443547813) (lf 16443547813)) (lf 3162383)) (node (node (lf 51129505521685) (lf 9298023798844391161900) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953575583) (lf 1153042459476590604) (lf 12953575583) (lf 12953575583)) (node (lf 69826572574767) (lf 8707854098070271393852) (lf 69826572574767) (lf 69826572574767)) (lf 3342687)) (node (node (lf 8412526040113757855906) (lf 9372063014101892137072) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14698586323) (lf 129749620555790) (lf 14698586323) (lf 14698586323)) (lf 16980549813) (lf 837761898996252712))) (node (node (node (lf 172037) (lf 8264898033328603856920) (lf 172037) (lf 172037)) (node (lf 1466531) (lf 1112518862949941308) (lf 1466531) (lf 1466531)) (node (lf 69825498701911) (lf 8191246166121964421146) (lf 69825498701911) (lf 69825498701911)) (lf 70927023808609)) (node (node (lf 10671562903) (lf 9297942725255005323292) (lf 10671562903) (lf 10671562903)) (node (lf 35738222026797) (lf 1153006175592333324) (lf 35738222026797) (lf 35738222026797)) (node (lf 7584145481) (lf 8707709969688055742500) (lf 7584145481) (lf 7584145481)) (lf 3277083)) (node (node (lf 120958896808084) (lf 9150593965840568942644) (lf 120958896808084) (lf 120958896808084)) (node (lf 15369674953) (lf 1153002877057400846) (lf 15369674953) (lf 15369674953)) (node (lf 9372022478413690945710) (lf 999920069864292440) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3391869)) (node (node (lf 1400875) (lf 108863664209932) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 8191048004439824875540) (lf 1761367) (lf 1761367)) (lf 136905708437688) (lf 1144008872681259052))) (node (node (node (lf 108862792450183) (lf 7822230218754297856024) (lf 108862792450183) (lf 108862792450183)) (node (lf 1515687) (lf 140749501890648) (lf 1515687) (lf 1515687)) (node (lf 9371954918371161194654) (lf 90165859352608) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304359002305)) (node (node (lf 101165338640532) (lf 9372062967922403770396) (lf 101165338640532) (lf 101165338640532)) (node (lf 68723570745373) (lf 1062939679260966924) (lf 68723570745373) (lf 68723570745373)) (node (lf 13282196221107966115880) (lf 9445795905419894161444) (lf 13282196221107966115880) (lf 13282196221107966115880)) (lf 3408183)) (node (node (lf 53328528793625) (lf 9372081002112122585152) (lf 53328528793625) (lf 53328528793625)) (node (lf 1035941177416278150) (lf 129749620097038) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1007733) (lf 1116976279800709144)) (node (node (lf 59926403964965) (lf 16576151566) (lf 59926403964965) (lf 59926403964965)) (node (lf 66526963769431) (lf 8117306064141126238228) (lf 66526963769431) (lf 66526963769431)) (lf 70926889492573) (lf 1080969473014235200))) (node (node (node (lf 1543675923) (lf 9298059816646293913624) (lf 1543675923) (lf 1543675923)) (node (lf 8120705081) (lf 90162369511436) (lf 8120705081) (lf 8120705081)) (node (lf 17248821471) (lf 1153024867290284064) (lf 17248821471) (lf 17248821471)) (lf 3227907)) (node (node (lf 8043618172539944263818) (lf 9150620980841263448104) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 103915996946589) (lf 1071960072789655564) (lf 103915996946589) (lf 103915996946589)) (node (lf 68727060930605) (lf 8191345254109859774506) (lf 68727060930605) (lf 68727060930605)) (lf 3260743)) (node (node (lf 8338730055520019054755) (lf 8265105231896812109908) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 892941) (lf 1071950177184858126) (lf 892941) (lf 892941)) (lf 2056403) (lf 1144000076588236828)) (node (node (lf 130304812884133) (lf 98416625713178) (lf 130304812884133) (lf 130304812884133)) (node (lf 103972048106303450790821912) (lf 1062930883168370708) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 141304224522429) (lf 1117015862219309152)))) (node (node (node (node (lf 1138821) (lf 8486204919017992585240) (lf 1138821) (lf 1138821)) (node (lf 1581229) (lf 90167940153380) (lf 1581229) (lf 1581229)) (node (lf 139103053766869) (lf 8707601877799440515098) (lf 139103053766869) (lf 139103053766869)) (lf 140203773386943)) (node (node (lf 117110136316053) (lf 8486213928416270598172) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916399583387) (lf 1071938082556772364) (lf 103916399583387) (lf 103916399583387)) (node (lf 131407143526599) (lf 1153052355081388064) (lf 131407143526599) (lf 131407143526599)) (lf 3293455)) (node (node (lf 33537050976269) (lf 9150539918246993887276) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325179) (lf 1153051255569743884) (lf 17114325179) (lf 17114325179)) (node (lf 1648386740367253550) (lf 9445732868219250393148) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3195245)) (node (node (lf 8412526040113757855876) (lf 16576004108) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1744981) (lf 1062970465587003406) (lf 1744981) (lf 1744981)) (lf 991351) (lf 1116985075893731368))) (node (node (node (lf 2483200005) (lf 6641602569237720039448) (lf 2483200005) (lf 2483200005)) (node (lf 93091568025198314593337380) (lf 1112510067527876678) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1576312652513853470) (lf 999883785980543002) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 70927023611969)) (node (node (lf 14429642899) (lf 8412616103305648078876) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504349) (lf 108856349032460) (lf 33539064504349) (lf 33539064504349)) (node (lf 6912811049) (lf 8117459195324550135844) (lf 6912811049) (lf 6912811049)) (lf 3211553)) (node (node (lf 52229017165839) (lf 8265096213702441074752) (lf 52229017165839) (lf 52229017165839)) (node (lf 15302557896) (lf 990876586591076366) (lf 15302557896) (lf 15302557896)) (node (lf 8657969261) (lf 1062971565098647640) (lf 8657969261) (lf 8657969261)) (lf 3539327)) (node (node (lf 1342104577880981547) (lf 7986675724) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 118211661586583) (lf 738671705165398036) (lf 118211661586583) (lf 118211661586583)) (lf 8523833403) (lf 1026916381881040942))) (node (node (node (lf 9740205152083657146372) (lf 9371756720948718764056) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 1466535) (lf 1112519964609069148) (lf 1466535) (lf 1466535)) (node (lf 1843297) (lf 1071946878649925664) (lf 1843297) (lf 1843297)) (lf 141304224751809)) (node (node (lf 1269787) (lf 8264916056523206393896) (lf 1269787) (lf 1269787)) (node (lf 106115557187765) (lf 891806189405683724) (lf 106115557187765) (lf 106115557187765)) (node (lf 15906726115) (lf 8707709972986590625834) (lf 15906726115) (lf 15906726115)) (lf 3178813)) (node (node (lf 53330676293657) (lf 9150548940839411433544) (lf 53330676293657) (lf 53330676293657)) (node (lf 598087) (lf 846766893925957646) (lf 598087) (lf 598087)) (lf 811091) (lf 774704907143184412)) (node (node (lf 33538124849165) (lf 16576610318) (lf 33538124849165) (lf 33538124849165)) (node (lf 66526426882073) (lf 8707628896098669903892) (lf 66526426882073) (lf 66526426882073)) (lf 114852675792889672658419772) (lf 1026930675532202056))) (node (node (node (lf 10403094675) (lf 8855392002071987912728) (lf 10403094675) (lf 10403094675)) (node (lf 12953526453) (lf 5905694732) (lf 12953526453) (lf 12953526453)) (node (lf 15772459235) (lf 1062958370958917664) (lf 15772459235) (lf 15772459235)) (lf 3383707)) (node (node (lf 18143888236565) (lf 7084333445201925619756) (lf 18143888236565) (lf 18143888236565)) (node (lf 7084401006900703232156) (lf 999907975236206604) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307900350637) (lf 8707863095373921501226) (lf 130307900350637) (lf 130307900350637)) (lf 3227993)) (node (node (lf 55528894308389) (lf 9150666041026793046100) (lf 55528894308389) (lf 55528894308389)) (node (lf 14966972615) (lf 999902477677985806) (lf 14966972615) (lf 14966972615)) (lf 1728691) (lf 864777999202385950)) (node (node (lf 34637770743823) (lf 84670382014490) (lf 34637770743823) (lf 34637770743823)) (node (lf 14832853203) (lf 8781641052375011262484) (lf 14832853203) (lf 14832853203)) (lf 139104127525053) (lf 1080989264223535204)))) (node (node (node (node (lf 1204359) (lf 6346391613663047041048) (lf 1204359) (lf 1204359)) (node (lf 1974441) (lf 1112511165160472618) (lf 1974441) (lf 1974441)) (node (lf 139103322218653) (lf 8191120065332397817882) (lf 139103322218653) (lf 139103322218653)) (lf 9445881518900173848766)) (node (node (lf 7822230220957885309074) (lf 8412471988117571960860) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 138001260044443) (lf 765696601867108364) (lf 138001260044443) (lf 138001260044443)) (node (lf 1108016365720846502) (lf 8117333094534983532580) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3227925)) (node (node (lf 103914386186389) (lf 9150620984139798331438) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581121) (lf 765693303332175886) (lf 1581121) (lf 1581121)) (node (lf 140203773485287) (lf 1062958370959065158) (lf 140203773485287) (lf 140203773485287)) (lf 3309935)) (node (node (lf 15503515811) (lf 135800021008396) (lf 15503515811) (lf 15503515811)) (node (lf 14832804051) (lf 1071978764487606286) (lf 14832804051) (lf 14832804051)) (lf 2023655) (lf 864785695783780396))) (node (node (node (lf 1105927) (lf 8412490000317058220056) (lf 1105927) (lf 1105927)) (node (lf 134702859460757) (lf 135804450734168) (lf 134702859460757) (lf 134702859460757)) (node (lf 140202833862871) (lf 8191345245313766752282) (lf 140202833862871) (lf 140202833862871)) (lf 70926889525313)) (node (node (lf 1253401) (lf 9298167905236374257692) (lf 1253401) (lf 1253401)) (node (lf 68723570860061) (lf 129749620097036) (lf 68723570860061) (lf 68723570860061)) (node (lf 8121000009) (lf 1062939679261392932) (lf 8121000009) (lf 8121000009)) (lf 3309861)) (node (node (lf 122608365592731) (lf 8855446067257749012544) (lf 122608365592731) (lf 122608365592731)) (node (lf 1630279) (lf 1153006175592333326) (lf 1630279) (lf 1630279)) (node (lf 17248952559) (lf 8707863122861712195676) (lf 17248952559) (lf 17248952559)) (lf 783709907374686232)) (node (node (lf 6862972516324592599178) (lf 122057803939852) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1108003719927611542) (lf 81369766297620) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16980598971) (lf 1008908580441292858))) (node (node (node (lf 1400971) (lf 8265006119719660945432) (lf 1400971) (lf 1400971)) (node (lf 2023615) (lf 1112519964743286878) (lf 2023615) (lf 2023615)) (node (lf 53332690018337) (lf 93464394285088) (lf 53332690018337) (lf 53332690018337)) (lf 141303419248833)) (node (node (lf 1270031589472165906) (lf 8412616109902717845544) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 103916399665309) (lf 1062942977795899404) (lf 103916399665309) (lf 103916399665309)) (node (lf 16846282987) (lf 8117459198623085019178) (lf 16846282987) (lf 16846282987)) (lf 3375425)) (node (node (lf 10625756967207516209176) (lf 9371954905720602493000) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1925327) (lf 1062939679260966926) (lf 1925327) (lf 1925327)) (lf 2056437) (lf 900805696709787676)) (node (node (lf 11611234469) (lf 129754385448974) (lf 11611234469) (lf 11611234469)) (node (lf 66526426865737) (lf 8191201126827155750932) (lf 66526426865737) (lf 66526426865737)) (lf 141304224768189) (lf 1026937272601968724))) (node (node (node (lf 7748434236364146507923) (lf 9150548914451132366872) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526425) (lf 130849265795084) (lf 12953526425) (lf 12953526425)) (node (lf 15772442787) (lf 122052099637280) (lf 15772442787) (lf 15772442787)) (lf 3260681)) (node (node (lf 15944730714125) (lf 7084360466799689891884) (lf 15944730714125) (lf 15944730714125)) (node (lf 9298010295745849426076) (lf 120952453791756) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1135039063399416036) (lf 8707755018878469062716) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3195229)) (node (node (lf 88255274378863047984037892) (lf 9372026976508780085344) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695945) (lf 108857557303310) (lf 1695945) (lf 1695945)) (lf 8389566549) (lf 1008893187278503966)) (node (node (lf 16040452267) (lf 135801094881312) (lf 16040452267) (lf 16040452267)) (node (lf 16846151899) (lf 738675003700281370) (lf 16846151899) (lf 16846151899)) (lf 9445872513899808129212) (lf 1117024658312331376))))) (node (node (node (node (node (lf 155653) (lf 1144052853146370172) (lf 155653) (lf 155653)) (node (lf 16174669997) (lf 7986675744) (lf 16174669997) (lf 16174669997)) (node (lf 1810525) (lf 990876586591125530) (lf 1810525) (lf 1810525)) (lf 115457138711704186634747966)) (node (node (lf 83417800140907063963435012) (lf 9298167903037351002136) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9150449853405299277976) (lf 765693303332175884) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15369789605) (lf 1062970465587003424) (lf 15369789605) (lf 15369789605)) (lf 3244301)) (node (node (lf 51131384569883) (lf 9297996777246626889772) (lf 51131384569883) (lf 51131384569883)) (node (lf 4228243487) (lf 999920069864292364) (lf 4228243487) (lf 4228243487)) (node (lf 1957999) (lf 1071960072789884988) (lf 1957999) (lf 1957999)) (lf 3244383)) (node (node (lf 125906229469349) (lf 9150666050922397696102) (lf 125906229469349) (lf 125906229469349)) (node (lf 1974497) (lf 1153030364848504846) (lf 1974497) (lf 1974497)) (lf 16712114357) (lf 1134993976845107230))) (node (node (node (lf 729663413244969092) (lf 6420223625954293252120) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 417827) (lf 999902483382517820) (lf 417827) (lf 417827)) (node (lf 1135028616763703452) (lf 8191201130125690634266) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70927023841377)) (node (node (lf 2080579607) (lf 6862963500321660567580) (lf 2080579607) (lf 2080579607)) (node (lf 9224227823600260169882) (lf 999883785980035084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6913040457) (lf 846766895805202468) (lf 6913040457) (lf 6913040457)) (lf 3162395)) (node (node (lf 120956816408724) (lf 8265006135112823734324) (lf 120956816408724) (lf 120956816408724)) (node (lf 11806492703664705568800) (lf 999880487445102606) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8855513644349823500462) (lf 8707863110767084290118) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3449251)) (node (node (lf 11342766245) (lf 135801094881292) (lf 11342766245) (lf 11342766245)) (node (lf 134705007206549) (lf 6936669407425293664276) (lf 134705007206549) (lf 134705007206549)) (lf 140754200477940) (lf 1080958477897957420))) (node (node (node (lf 4764852231) (lf 7379481339386699038744) (lf 4764852231) (lf 4764852231)) (node (lf 93696104730989123072213014) (lf 135805524607064) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202699579551) (lf 9445732849527552720922) (lf 140202699579551) (lf 140202699579551)) (lf 70926084087873)) (node (node (lf 84628054252200188107210772) (lf 9150620974244193681436) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723839311917) (lf 90165859352588) (lf 68723839311917) (lf 68723839311917)) (node (lf 7583899689) (lf 8781641061171104284708) (lf 7583899689) (lf 7583899689)) (lf 3391797)) (node (node (lf 999903581552459926) (lf 9372026958916594040896) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 127008023044231) (lf 5905842190) (lf 127008023044231) (lf 127008023044231)) (node (lf 1974509) (lf 8781713150650979549278) (lf 1974509) (lf 1974509)) (lf 1026904287253135384)) (node (node (lf 1417261) (lf 135805658841100) (lf 1417261) (lf 1417261)) (node (lf 66526426882133) (lf 1153002877057499156) (lf 66526426882133) (lf 66526426882133)) (lf 16846119099) (lf 1144016569262653498))) (node (node (node (lf 148437157003279) (lf 8412616101106624823320) (lf 148437157003279) (lf 148437157003279)) (node (lf 4362543157) (lf 81365202747404) (lf 4362543157) (lf 4362543157)) (node (lf 12987084341976450662432) (lf 990895278289027104) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 9482761497348356702400)) (node (node (lf 120409073885339) (lf 8855464068462118993960) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115557138589) (lf 990895278289027084) (lf 106115557138589) (lf 106115557138589)) (node (lf 1941613) (lf 1062942977796276266) (lf 1941613) (lf 1941613)) (lf 3162439)) (node (node (lf 15235063971) (lf 9150620998433449492552) (lf 15235063971) (lf 15235063971)) (node (lf 128657491869834) (lf 93464394285070) (lf 128657491869834) (lf 128657491869834)) (lf 2023651) (lf 1080949681804935196)) (node (node (lf 12684992677) (lf 846775146168942612) (lf 12684992677) (lf 12684992677)) (node (lf 66526963769369) (lf 8781541973183208931348) (lf 66526963769369) (lf 66526963769369)) (lf 141304224719037) (lf 1144031962425442390)))) (node (node (node (node (lf 286739) (lf 7379400274593406222360) (lf 286739) (lf 286739)) (node (lf 1974447) (lf 140754065293344) (lf 1974447) (lf 1974447)) (node (lf 12839492374438441811996) (lf 6272631660065350516762) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304358887615)) (node (node (lf 83418980840616371656237060) (lf 6198817663272125448220) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 94905178124558541550665770) (lf 990873288056143884) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1099008066820260004) (lf 1153043558988234784) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3211535)) (node (node (lf 33537319477261) (lf 7822320301741961707564) (lf 33537319477261) (lf 33537319477261)) (node (lf 17114341567) (lf 1062971565098647564) (lf 17114341567) (lf 17114341567)) (node (lf 69826438291503) (lf 9445723861019995635772) (lf 69826438291503) (lf 69826438291503)) (lf 3490145)) (node (node (lf 8412490009117514285188) (lf 9372081028500401651824) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698602707) (lf 130849266401294) (lf 14698602707) (lf 14698602707)) (lf 16443547861) (lf 954855489308098600))) (node (node (node (lf 303109) (lf 8412471985918548705304) (lf 303109) (lf 303109)) (node (lf 1466515) (lf 1153024870713393212) (lf 1466515) (lf 1466515)) (node (lf 53332690001951) (lf 8707755000186771390490) (lf 53332690001951) (lf 53332690001951)) (lf 70927023808577)) (node (node (lf 10268893319) (lf 6862999529118679597084) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026781) (lf 90162369658892) (lf 35738222026781) (lf 35738222026781)) (node (lf 7584145449) (lf 8781496945983028166692) (lf 7584145449) (lf 7584145449)) (lf 3293467)) (node (node (lf 1302559) (lf 9150666023434607001652) (lf 1302559) (lf 1302559)) (node (lf 14295834757) (lf 84664543035406) (lf 14295834757) (lf 14295834757)) (node (lf 1974385) (lf 1062970465587003480) (lf 1974385) (lf 1974385)) (lf 3416479)) (node (node (lf 32438747504683) (lf 135802974158860) (lf 32438747504683) (lf 32438747504683)) (node (lf 52232775721031) (lf 8707556838504631844884) (lf 52232775721031) (lf 52232775721031)) (lf 140754200477880) (lf 837765197531136046))) (node (node (node (lf 1188972293469028356) (lf 8264952076524132401176) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 1515671) (lf 999920075568562268) (lf 1515671) (lf 1515671)) (node (lf 9371954918371161129118) (lf 990882084149297184) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358969569)) (node (node (lf 101165338640532) (lf 9372080982320913285148) (lf 101165338640532) (lf 101165338640532)) (node (lf 95507501207548606221221916) (lf 1071946878649925644) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 13282196226605658472488) (lf 9445804912619148918820) (lf 13282196226605658472488) (lf 13282196226605658472488)) (lf 3424567)) (node (node (lf 53330676293663) (lf 8855392028460266979400) (lf 53330676293663) (lf 53330676293663)) (node (lf 1646665) (lf 130849265942542) (lf 1646665) (lf 1646665)) (lf 958515) (lf 1134990678310223896)) (node (node (lf 33538124898317) (lf 108863664209934) (lf 33538124898317) (lf 33538124898317)) (node (lf 53332287348761) (lf 8707601874500905631764) (lf 53332287348761) (lf 53332287348761)) (lf 70926889492541) (lf 1116998270033264704))) (node (node (node (lf 1812111379) (lf 9371846792941266337816) (lf 1812111379) (lf 1812111379)) (node (lf 3825541145) (lf 93461307047948) (lf 3825541145) (lf 3825541145)) (node (lf 17248821469) (lf 108857557303328) (lf 17248821469) (lf 17248821469)) (lf 3293443)) (node (node (lf 8043618171440365453450) (lf 9150666016837537234984) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100905971885) (lf 1153024867290284044) (lf 139100905971885) (lf 139100905971885)) (node (lf 13429788193594314358828) (lf 8707854088174666743850) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3293511)) (node (node (lf 1351717) (lf 9150548947436481200212) (lf 1351717) (lf 1351717)) (node (lf 1695943) (lf 891816085010481166) (lf 1695943) (lf 1695943)) (lf 2056371) (lf 774706006654812190)) (node (node (lf 1062952877763674276) (lf 135800021057562) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 103972048137830297584074776) (lf 1071938082557329428) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 139104664527069) (lf 1135030260728823904)))) (node (node (node (node (lf 1204357) (lf 8855139800492854706200) (lf 1204357) (lf 1204357)) (node (lf 1974445) (lf 990890335318802468) (lf 1974445) (lf 1974445)) (node (lf 139103053766813) (lf 9445471640749164757018) (lf 139103053766813) (lf 139103053766813)) (lf 9445881521099734106334)) (node (node (lf 117110136348821) (lf 8855148809891132719132) (lf 117110136348821) (lf 117110136348821)) (node (lf 138001394393259) (lf 1153002877057400844) (lf 138001394393259) (lf 138001394393259)) (node (lf 131407143526567) (lf 6936741473815424745508) (lf 131407143526567) (lf 131407143526567)) (lf 3326223)) (node (node (lf 51129237020685) (lf 8412724198492798189612) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819226783) (lf 1153052355081388044) (lf 12819226783) (lf 12819226783)) (node (lf 1648386740300070958) (lf 9445795918614033694780) (lf 1648386740300070958) (lf 1648386740300070958)) (lf 3342701)) (node (node (lf 1368103) (lf 98416222961676) (lf 1368103) (lf 1368103)) (node (lf 64327672078421) (lf 1071977664975962126) (lf 64327672078421) (lf 64327672078421)) (lf 1040503) (lf 783720902490964012))) (node (node (node (lf 11074183301) (lf 7379472332187444281368) (lf 11074183301) (lf 11074183301)) (node (lf 93091568025198314593337364) (lf 1112511167039520838) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1576329145255452702) (lf 1062934181703254042) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 70926889590897)) (node (node (lf 10671546503) (lf 8855337961075482624028) (lf 10671546503) (lf 10671546503)) (node (lf 68723570860085) (lf 5905842188) (lf 68723570860085) (lf 68723570860085)) (node (lf 8121098341) (lf 8707755005684329529380) (lf 8121098341) (lf 8121098341)) (lf 3244321)) (node (node (lf 17044242358287) (lf 9150539929242110165056) (lf 17044242358287) (lf 17044242358287)) (node (lf 14228717700) (lf 999883785980035086) (lf 14228717700) (lf 14228717700)) (node (lf 141303419363565) (lf 1071978764487606360) (lf 141303419363565) (lf 141303419363565)) (lf 702645114081869848)) (node (node (lf 1342104577746755618) (lf 16576610316) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 122609976533143) (lf 765693303332274196) (lf 122609976533143) (lf 122609976533143)) (lf 17114833147) (lf 1135002772938129454))) (node (node (node (lf 1188989886728962054) (lf 9150422813661565763608) (lf 1188989886728962054) (lf 1188989886728962054)) (node (lf 1466519) (lf 1153042462899437660) (lf 1466519) (lf 1466519)) (node (lf 53332690051161) (lf 1153011673150554144) (lf 53332690051161) (lf 53332690051161)) (lf 141304224686273)) (node (node (lf 32437673631771) (lf 9297942731852075089960) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115557187741) (lf 93464394285068) (lf 106115557187741) (lf 106115557187741)) (node (lf 16846266603) (lf 8781496949281563050026) (lf 16846266603) (lf 16846266603)) (lf 3277117)) (node (node (lf 10625612834976808796184) (lf 8486511190180933402696) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 729161) (lf 891802890870751246) (lf 729161) (lf 729161)) (lf 679987) (lf 783712106397941788)) (node (node (lf 59927477723173) (lf 120958292295694) (lf 59927477723173) (lf 59927477723173)) (node (lf 53332287332425) (lf 9445498659048394145812) (lf 53332287332425) (lf 53332287332425)) (lf 114852675792889672658288700) (lf 1035937874786959432))) (node (node (node (lf 14161191059) (lf 9150539907251877609496) (lf 14161191059) (lf 14161191059)) (node (lf 12416622761) (lf 120952453185548) (lf 12416622761) (lf 12416622761)) (node (lf 15369789603) (lf 1071965570347876384) (lf 15369789603) (lf 15369789603)) (lf 3178761)) (node (node (lf 18143888236557) (lf 9150368781461153497132) (lf 18143888236557) (lf 18143888236557)) (node (lf 9298023808194401697964) (lf 1062958370958917644) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 139104127639725) (lf 9445795908718429044778) (lf 139104127639725) (lf 139104127639725)) (lf 3277145)) (node (node (lf 55528894341157) (lf 9150593984532266614870) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040714439) (lf 1062952873400696846) (lf 16040714439) (lf 16040714439)) (lf 9224480056518695862450) (lf 900806796221415454)) (node (node (lf 61026049810447) (lf 990890334647713818) (lf 61026049810447) (lf 61026049810447)) (node (lf 16846135515) (lf 8707863083279293595668) (lf 16846135515) (lf 16846135515)) (lf 9445872513900345131228) (lf 1117018061242564708)))) (node (node (node (node (lf 1335431) (lf 7379409281792660979736) (lf 1335431) (lf 1335431)) (node (lf 1974465) (lf 103366106218556) (lf 1974465) (lf 1974465)) (node (lf 139103053717661) (lf 8707628899397204787226) (lf 139103053717661) (lf 139103053717661)) (lf 9408965512754617893054)) (node (node (lf 7822230218758660702340) (lf 8486258964412544385052) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7010609527555859234970) (lf 846761396367736844) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1108012517094375590) (lf 8191120070829955956772) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3326229)) (node (node (lf 121506572230805) (lf 9371981913024715604014) (lf 121506572230805) (lf 121506572230805)) (node (lf 70922862567457) (lf 846758097832804366) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407411994799) (lf 1071965570348023878) (lf 131407411994799) (lf 131407411994799)) (lf 3391859)) (node (node (lf 15503581351) (lf 12012748812) (lf 15503581351) (lf 15503581351)) (node (lf 121510330785941) (lf 1153043558988234766) (lf 121510330785941) (lf 121510330785941)) (lf 2023639) (lf 954857688331354156))) (node (node (node (lf 122887) (lf 8855211858086892765208) (lf 122887) (lf 122887)) (node (lf 9002857885867424759972) (lf 122057803939928) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123710025162911) (lf 8707854079378573721626) (lf 123710025162911) (lf 123710025162911)) (lf 70926889394241)) (node (node (lf 2214797333) (lf 9371954881531346681884) (lf 2214797333) (lf 2214797333)) (node (lf 35738221977645) (lf 130849265942540) (lf 35738221977645) (lf 35738221977645)) (node (lf 8120999977) (lf 1071946878650351652) (lf 8120999977) (lf 8120999977)) (lf 3162411)) (node (node (lf 104464276209814) (lf 9150593972437638709312) (lf 104464276209814) (lf 104464276209814)) (node (lf 1468229559387750471) (lf 90162369658894) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 17248952559) (lf 8781650099156684619868) (lf 17248952559) (lf 17248952559)) (lf 837753102903230488)) (node (node (lf 8633859947400709554314) (lf 135804584968204) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1108007568553853078) (lf 990873288056242196) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17114816747) (lf 1026922978950807610))) (node (node (node (lf 1206988891270258692) (lf 9150449835259330035736) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1368215) (lf 1153043562411065438) (lf 1368215) (lf 1368215)) (node (lf 70925010329633) (lf 990885382684229664) (lf 70925010329633) (lf 70925010329633)) (lf 9482770506747171700960)) (node (node (lf 1270046982769180699) (lf 8486403086197690269736) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 139100906021045) (lf 1071950177184858124) (lf 139100906021045) (lf 139100906021045)) (node (lf 16040943787) (lf 8191246174918057443370) (lf 16040943787) (lf 16040943787)) (lf 3408193)) (node (node (lf 1335331) (lf 8486529204579442917448) (lf 1335331) (lf 1335331)) (node (lf 1695883) (lf 1071946878649925646) (lf 1695883) (lf 1695883)) (lf 2007267) (lf 954848892238331932)) (node (node (lf 12684992683) (lf 130853897093134) (lf 12684992683) (lf 12684992683)) (node (lf 48933972287513) (lf 8707709960891962720276) (lf 48933972287513) (lf 48933972287513)) (lf 139105067180253) (lf 1135023663659057236))) (node (node (node (lf 1220629) (lf 8412724187497681911832) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 140746078404620) (lf 16711688377) (lf 16711688377)) (node (lf 1053968771944571042) (lf 129749620555808) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3293449)) (node (node (lf 33537051025429) (lf 7822230229749414133804) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362592315) (lf 122052099637260) (lf 4362592315) (lf 4362592315)) (node (lf 1080994218402152620) (lf 9445624781828193304636) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3244381)) (node (node (lf 88255274414894044026257412) (lf 9372063005305799114848) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1843407) (lf 990900775847247886) (lf 1843407) (lf 1843407)) (lf 8389566517) (lf 1026907585788018718)) (node (node (lf 16040583343) (lf 135802302988320) (lf 16040583343) (lf 16040583343)) (node (lf 14967070875) (lf 765696601867157530) (lf 14967070875) (lf 14967070875)) (lf 9335178535360133824700) (lf 1135039056821846128))))) (node (node (node (node (node (lf 286725) (lf 5829873772398985314328) (lf 286725) (lf 286725)) (node (lf 1433769) (lf 120958292295712) (lf 1433769) (lf 1433769)) (node (lf 68725987057749) (lf 1062934181702795290) (lf 68725987057749) (lf 68725987057749)) (lf 115457138711704186634616894)) (node (node (lf 83418980732527781374738436) (lf 9150666008041444212760) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 846758097832804364) (lf 1531963) (lf 1531963)) (node (lf 16443613413) (lf 1071977664975962144) (lf 16443613413) (lf 16443613413)) (lf 3260685)) (node (node (lf 18143888187405) (lf 7379562415175108132908) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523341871) (lf 1062970465587003404) (lf 8523341871) (lf 8523341871)) (node (lf 69826572574823) (lf 1153024867290513468) (lf 69826572574823) (lf 69826572574823)) (lf 3277151)) (node (node (lf 125906229502117) (lf 9372026979807314968678) (lf 125906229502117) (lf 125906229502117)) (node (lf 131956429406408) (lf 120952453791758) (lf 131956429406408) (lf 131956429406408)) (lf 16980549861) (lf 1144001176099864606))) (node (node (node (lf 1089541) (lf 7084306412609045069848) (lf 1089541) (lf 1089541)) (node (lf 1482931) (lf 1112511166368432188) (lf 1482931) (lf 1482931)) (node (lf 1135030266232471708) (lf 8707709964190497603610) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70927023841345)) (node (node (lf 5838675991) (lf 7084324429206577840156) (lf 5838675991) (lf 5838675991)) (node (lf 1548349) (lf 1062934181702746124) (lf 1548349) (lf 1548349)) (node (lf 6913040425) (lf 8117414159328276348964) (lf 6913040425) (lf 6913040425)) (lf 3195163)) (node (node (lf 120958896808090) (lf 9298023803242437673012) (lf 120958896808090) (lf 120958896808090)) (node (lf 17248559293) (lf 1062930883167813646) (lf 17248559293) (lf 17248559293)) (node (lf 9372026984762365821102) (lf 8781650087062056714310) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3187075)) (node (node (lf 12416524453) (lf 103366105989132) (lf 12416524453) (lf 12416524453)) (node (lf 16443416725) (lf 693635712381304852) (lf 16443416725) (lf 16443416725)) (lf 1153058410315284664) (lf 1116987274916986924))) (node (node (node (lf 13355901063) (lf 8264925054926368129048) (lf 13355901063) (lf 13355901063)) (node (lf 1515699) (lf 130853897093208) (lf 1515699) (lf 1515699)) (node (lf 9371954918371161194702) (lf 765702099425329184) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304359002361)) (node (node (lf 101165338640532) (lf 9150666010240467468316) (lf 101165338640532) (lf 101165338640532)) (node (lf 33538661785629) (lf 990882084149297164) (lf 33538661785629) (lf 33538661785629)) (node (lf 8120770601) (lf 8707863092075386617892) (lf 8120770601) (lf 8120770601)) (lf 3424565)) (node (node (lf 35736342749213) (lf 9298276011418640646208) (lf 35736342749213) (lf 35736342749213)) (node (lf 1035945575865450695) (lf 120952453333006) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 2105585) (lf 9445804952201567518828) (lf 2105585) (lf 2105585)) (lf 1035911486507892760)) (node (node (lf 33538124898341) (lf 140749501890572) (lf 33538124898341) (lf 33538124898341)) (node (lf 48934106603545) (lf 7305649324896429572116) (lf 48934106603545) (lf 48934106603545)) (lf 2072701) (lf 1008911878976176192))) (node (node (node (lf 1215997190170861574) (lf 8855337958876459368472) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 4362543145) (lf 84664140283916) (lf 4362543145) (lf 4362543145)) (node (lf 15101321437) (lf 999902477677985824) (lf 15101321437) (lf 15101321437)) (lf 3162371)) (node (node (lf 6862900449933387776138) (lf 9150611973642008690728) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139101174472885) (lf 999902477677985804) (lf 139101174472885) (lf 139101174472885)) (node (lf 68727060930661) (lf 1071950177185234986) (lf 68727060930661) (lf 68727060930661)) (lf 3211591)) (node (node (lf 11476983971) (lf 9150666034429723279432) (lf 11476983971) (lf 11476983971)) (node (lf 893021) (lf 990885382684229646) (lf 893021) (lf 893021)) (lf 2023603) (lf 1116978478823964700)) (node (node (lf 15906218149) (lf 98416223518740) (lf 15906218149) (lf 15906218149)) (node (lf 66526426767385) (lf 990873288056700948) (lf 66526426767385) (lf 66526426767385)) (lf 141304224653533) (lf 1026943869671735392)))) (node (node (node (node (lf 1161947396767268868) (lf 8264843990133075312664) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 1417385) (lf 90165859475492) (lf 1417385) (lf 1417385)) (node (lf 123709890978005) (lf 738675007189975066) (lf 123709890978005) (lf 123709890978005)) (lf 141304358756543)) (node (node (lf 99516339658901) (lf 6346391615862070296604) (lf 99516339658901) (lf 99516339658901)) (node (lf 94905178124558541550665754) (lf 999880487445102604) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892455) (lf 1071986461069115424) (lf 1892455) (lf 1892455)) (lf 3244303)) (node (node (lf 51129505521677) (lf 9150485875051465343020) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819325103) (lf 1071978764487606284) (lf 12819325103) (lf 12819325103)) (node (lf 1648386740367253606) (lf 8707863105269526151228) (lf 1648386740367253606) (lf 1648386740367253606)) (lf 3514795)) (node (node (lf 8412526037914533249156) (lf 9372081032898448162936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430134419) (lf 140746079010830) (lf 14430134419) (lf 14430134419)) (lf 16443547829) (lf 1008898684836642856))) (node (node (node (lf 1409392645) (lf 9150341748868272947224) (lf 1409392645) (lf 1409392645)) (node (lf 1482805) (lf 1153057306910392380) (lf 1482805) (lf 1482805)) (node (lf 69825498701855) (lf 8781541976481743814682) (lf 69825498701855) (lf 69825498701855)) (lf 70927023743073)) (node (node (lf 14429659287) (lf 7084360458003596869660) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311931) (lf 93461307195404) (lf 68723839311931) (lf 68723839311931)) (node (lf 8121016393) (lf 9445579732637779984420) (lf 8121016393) (lf 8121016393)) (lf 3326235)) (node (node (lf 18144022454287) (lf 9298023806540972556346) (lf 18144022454287) (lf 18144022454287)) (node (lf 15369576581) (lf 891797393312530446) (lf 15369576581) (lf 15369576581)) (node (lf 7584211053) (lf 1071977664975962200) (lf 7584211053) (lf 7584211053)) (lf 3359103)) (node (node (lf 10994520702001000833058) (lf 5905997836) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 122609976631495) (lf 8781343814799604269076) (lf 122609976631495) (lf 122609976631495)) (lf 8523849851) (lf 963865987097739310))) (node (node (node (lf 1188989885655072772) (lf 8855247886883911794712) (lf 1188989885655072772) (lf 1188989885655072772)) (node (lf 2023609) (lf 1062970470351863900) (lf 2023609) (lf 2023609)) (node (lf 9371954918370892693662) (lf 999889283538255904) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358772929)) (node (node (lf 12349284502) (lf 8855446048566051340318) (lf 12349284502) (lf 12349284502)) (node (lf 95509714816837451367415836) (lf 1153011673150554124) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 13282196226605524254760) (lf 846770194340085802) (lf 13282196226605524254760) (lf 13282196226605524254760)) (lf 3359035)) (node (node (lf 35736342732825) (lf 8265105225299742343240) (lf 35736342732825) (lf 35736342732825)) (node (lf 5973286983) (lf 140746078552078) (lf 5973286983) (lf 5973286983)) (lf 974931) (lf 711654512359882780)) (node (node (lf 59927477723179) (lf 135802974158862) (lf 59927477723179) (lf 59927477723179)) (node (lf 66526426882121) (lf 765693306419363860) (lf 66526426882121) (lf 66526426882121)) (lf 70926889361469) (lf 1135012668542779456))) (node (node (node (lf 1812127763) (lf 7896161310237346398232) (lf 1812127763) (lf 1812127763)) (node (lf 8120639529) (lf 103358119657484) (lf 8120639529) (lf 8120639529)) (node (lf 140752589668572) (lf 990900775847247904) (lf 140752589668572) (lf 140752589668572)) (lf 3318163)) (node (node (lf 8043618172539877081226) (lf 9298239969427482083368) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100905971869) (lf 108857557303308) (lf 139100905971869) (lf 139100905971869)) (node (lf 132507057873125) (lf 8781641064469639168042) (lf 132507057873125) (lf 132507057873125)) (lf 3342663)) (node (node (lf 29140078370853) (lf 8855446078252865290324) (lf 29140078370853) (lf 29140078370853)) (node (lf 1827023) (lf 103359999082510) (lf 1827023) (lf 1827023)) (lf 1859795) (lf 783713205909569566)) (node (node (lf 1433647) (lf 846775146571595802) (lf 1433647) (lf 1433647)) (node (lf 103972048137830297449857048) (lf 1153002877057957908) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 139104664527037) (lf 1144037459983581280)))) (node (node (node (node (lf 1335429) (lf 9150287705672744402968) (lf 1335429) (lf 1335429)) (node (lf 1581225) (lf 999897534573559844) (lf 1581225) (lf 1581225)) (node (lf 139103322218709) (lf 7305676349792728727578) (lf 139103322218709) (lf 139103322218709)) (lf 9445881521099734106302)) (node (node (lf 6641530511650192507012) (lf 9371657643955939688476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 138001394393243) (lf 84664543035404) (lf 138001394393243) (lf 138001394393243)) (node (lf 131407143297191) (lf 7305676355290286866468) (lf 131407143297191) (lf 131407143297191)) (lf 3178773)) (node (node (lf 51131384569877) (lf 9150593961442522431532) (lf 51131384569877) (lf 51131384569877)) (node (lf 17114325167) (lf 693635708220506126) (lf 17114325167) (lf 17114325167)) (node (lf 140203907735787) (lf 990900775847395398) (lf 140203907735787) (lf 140203907735787)) (lf 3211631)) (node (node (lf 3154452519) (lf 135799618306060) (lf 3154452519) (lf 3154452519)) (node (lf 51133264076821) (lf 1153042459476590606) (lf 51133264076821) (lf 51133264076821)) (lf 2040055) (lf 810742500255236140))) (node (node (node (lf 1220741) (lf 7822194189957278826520) (lf 1220741) (lf 1220741)) (node (lf 103915996881045) (lf 1112518863621029958) (lf 103915996881045) (lf 103915996881045)) (node (lf 123710025195735) (lf 1071941381092212762) (lf 123710025195735) (lf 123710025195735)) (lf 70926889590881)) (node (node (lf 14429708439) (lf 9150485866255372320796) (lf 14429708439) (lf 14429708439)) (node (lf 33539064438813) (lf 120952453333004) (lf 33539064438813) (lf 33539064438813)) (node (lf 7584129097) (lf 990882084149723172) (lf 7584129097) (lf 7584129097)) (lf 3277089)) (node (node (lf 34636696870927) (lf 9371909865326282195008) (lf 34636696870927) (lf 34636696870927)) (node (lf 15302459524) (lf 1062934181702746126) (lf 15302459524) (lf 15302459524)) (node (lf 16175194349) (lf 1071986461069115480) (lf 16175194349) (lf 16175194349)) (lf 711652313336627224)) (node (node (lf 1342104577880973346) (lf 120958292295692) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1108007568553951430) (lf 846758097832902676) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980599019) (lf 1026919680415924276))) (node (node (node (lf 1188989886728962052) (lf 7379562404179991855128) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 1564839) (lf 1062971569863491678) (lf 1564839) (lf 1564839)) (node (lf 53332690051105) (lf 846770192460890144) (lf 53332690051105) (lf 53332690051105)) (lf 141304224555201)) (node (node (lf 32437673615379) (lf 8265006128515753967656) (lf 32437673615379) (lf 32437673615379)) (node (lf 139101174472891) (lf 990885382684229644) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906726059) (lf 9445579735936314867754) (lf 15906726059) (lf 15906726059)) (lf 3309885)) (node (node (lf 10625756950164884652056) (lf 8855446071655795523656) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1646791) (lf 90165859352590) (lf 1646791) (lf 1646791)) (lf 111830139851395718072385586) (lf 837755301926486044)) (node (node (lf 59926403915789) (lf 135804450734094) (lf 59926403915789) (lf 59926403915789)) (node (lf 66526963769429) (lf 846758099712180244) (lf 66526963769429) (lf 66526963769429)) (lf 114852675792889672121417788) (lf 1080973871060746312))) (node (node (node (lf 14161207443) (lf 8265105198911463276568) (lf 14161207443) (lf 14161207443)) (node (lf 12416622745) (lf 122052099031052) (lf 12416622745) (lf 12416622745)) (node (lf 15772475619) (lf 1153030364848504864) (lf 15772475619) (lf 15772475619)) (lf 3211529)) (node (node (lf 33537319477275) (lf 9371729710346070769708) (lf 33537319477275) (lf 33537319477275)) (node (lf 9298023808194401697948) (lf 1071965570347876364) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 139104396091621) (lf 891816086218522684) (lf 139104396091621) (lf 139104396091621)) (lf 3342681)) (node (node (lf 88253503491431971867082756) (lf 9150666042126304673878) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16040845519) (lf 1071960072789655566) (lf 16040845519) (lf 16040845519)) (lf 8389599349) (lf 954849991749959710)) (node (node (lf 11745452199) (lf 1112510064575086618) (lf 11745452199) (lf 11745452199)) (node (lf 14832853147) (lf 8781650059574266019860) (lf 14832853147) (lf 14832853147)) (lf 9445872513900345131196) (lf 1135032459752079460)))) (node (node (node (node (lf 1204363) (lf 7822131139562495524888) (lf 1204363) (lf 1204363)) (node (lf 1080969475363537064) (lf 135802303217724) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 1135030266232520916) (lf 9445498662346929029146) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 2105473)) (node (node (lf 7822230220957683957892) (lf 8855193845887406506012) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9224227824150620029098) (lf 891797393312530444) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1108016365720617126) (lf 8707628904894762926116) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375385)) (node (node (lf 121508719730843) (lf 9298276001523035996206) (lf 121508719730843) (lf 121508719730843)) (node (lf 11806208975238779568160) (lf 891794094777597966) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 140203773485231) (lf 8191345269503022563398) (lf 140203773485231) (lf 140203773485231)) (lf 3252619)) (node (node (lf 15503515783) (lf 16576151564) (lf 15503515783) (lf 15503515783)) (node (lf 14295916693) (lf 1071986461069115406) (lf 14295916693) (lf 14295916693)) (lf 2039929) (lf 963864887586111532))) (node (node (node (lf 581639) (lf 9150359763266782461976) (lf 581639) (lf 581639)) (node (lf 9002857885867424759956) (lf 129749620555827) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 140202833862863) (lf 8781641055673546145818) (lf 140202833862863) (lf 140202833862863)) (lf 70926621089889)) (node (node (lf 48930482233365) (lf 8855464061865049227292) (lf 48930482233365) (lf 48930482233365)) (node (lf 35738221977629) (lf 140746078552076) (lf 35738221977629) (lf 35738221977629)) (node (lf 6778593321) (lf 1153011673150980132) (lf 6778593321) (lf 6778593321)) (lf 3195179)) (node (node (lf 122056462254230) (lf 9371954901322555981888) (lf 122056462254230) (lf 122056462254230)) (node (lf 1468220762355195910) (lf 93461307195406) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1974511) (lf 8781713149551467921500) (lf 1974511) (lf 1974511)) (lf 864774700667502616)) (node (node (lf 8633913991695816810634) (lf 129754385448972) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 9076798001593970114710) (lf 999880487445200916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114816731) (lf 1080966174479351866))) (node (node (node (lf 1215997190170861574) (lf 7822320290746845429784) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 2023591) (lf 1071986465699643500) (lf 2023591) (lf 2023591)) (node (lf 53332555800609) (lf 1062942977795899424) (lf 53332555800609) (lf 53332555800609)) (lf 9482770506747171700928)) (node (node (lf 1270046982634954770) (lf 8855337967672552390696) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 139100906021037) (lf 1153014971685486604) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772442795) (lf 8707755008982864412714) (lf 15772442795) (lf 15772442795)) (lf 3440961)) (node (node (lf 2885984291) (lf 8855464086054305038408) (lf 2885984291) (lf 2885984291)) (node (lf 1925339) (lf 1153011673150554126) (lf 1925339) (lf 1925339)) (lf 2007251) (lf 963856091493089308)) (node (node (lf 15906218155) (lf 135805658841102) (lf 15906218155) (lf 15906218155)) (node (lf 66526426865689) (lf 8781496937186935144468) (lf 66526426865689) (lf 66526426865689)) (lf 139105067180221) (lf 1008923973604081750))) (node (node (node (lf 29139004465171) (lf 8486511163792654336024) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416524441) (lf 693635708220506124) (lf 12416524441) (lf 12416524441)) (node (lf 1876069) (lf 130849266401312) (lf 1876069) (lf 1876069)) (lf 3326217)) (node (node (lf 51129237069845) (lf 9150395803058917769260) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362592303) (lf 129749620555788) (lf 4362592303) (lf 4362592303)) (node (lf 1135039063399415980) (lf 990895278289256508) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3342685)) (node (node (lf 88255274414894044227608580) (lf 8855473108646722584676) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 16175079625) (lf 999907975236206606) (lf 16175079625) (lf 16175079625)) (lf 16980582645) (lf 1035914785042776094)) (node (node (lf 1071961176664260774) (lf 135802974158880) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14698569883) (lf 846761396367786010) (lf 14698569883) (lf 14698569883)) (lf 9445872510601273245884) (lf 1144046256076603504))))) (node (node (node (node (node (lf 155655) (lf 6198808653873847435288) (lf 155655) (lf 155655)) (node (lf 16174669993) (lf 135804450734112) (lf 16174669993) (lf 16174669993)) (node (lf 53332555767837) (lf 1071941381091754010) (lf 53332555767837) (lf 53332555767837)) (lf 141304358985967)) (node (node (lf 83418980840616371656237074) (lf 9372026936926361485336) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 33539064422427) (lf 891794094777597964) (lf 33539064422427) (lf 33539064422427)) (node (lf 15906676901) (lf 1062971565098647584) (lf 15906676901) (lf 15906676901)) (lf 3293453)) (node (node (lf 33537319477269) (lf 8265006130714777223212) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953575611) (lf 1071977664975962124) (lf 12953575611) (lf 12953575611)) (node (lf 62129856897071) (lf 8191345264005464424508) (lf 62129856897071) (lf 62129856897071)) (lf 3318163)) (node (node (lf 6641602578041397330052) (lf 9298276037806919712880) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430150867) (lf 122052099637262) (lf 14430150867) (lf 14430150867)) (lf 16980549845) (lf 774711504212951080))) (node (node (node (lf 106501) (lf 7379454317788934766616) (lf 106501) (lf 106501)) (node (lf 1532083) (lf 1062952878165819452) (lf 1532083) (lf 1532083)) (node (lf 1826911) (lf 8117459189826991996954) (lf 1826911) (lf 1826911)) (lf 70927023808625)) (node (node (lf 10268893331) (lf 7379472334386467536924) (lf 10268893331) (lf 10268893331)) (node (lf 35738222026805) (lf 1071941381091704844) (lf 35738222026805) (lf 35738222026805)) (node (lf 8121098343) (lf 8191201135623248773156) (lf 8121098343) (lf 8121098343)) (lf 3244315)) (node (node (lf 990895282651873428) (lf 8265096207105371308084) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231151800) (lf 1071938082556772366) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9372026984762097385646) (lf 8781713137456840015942) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3219847)) (node (node (lf 101166412513444) (lf 135802302988300) (lf 101166412513444) (lf 101166412513444)) (node (lf 1098999269653364884) (lf 8117261028144852451348) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1153058410315284664) (lf 1135001673426501676))) (node (node (node (lf 13356032135) (lf 9150368770466037219352) (lf 13356032135) (lf 13356032135)) (node (lf 1564857) (lf 135805658841176) (lf 1564857) (lf 1564857)) (node (lf 8265145767599913156766) (lf 891802890870751264) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304359002337)) (node (node (lf 10268885140) (lf 9298275991627431346204) (lf 10268885140) (lf 10268885140)) (node (lf 68723570810925) (lf 999889283538255884) (lf 68723570810925) (lf 68723570810925)) (node (lf 13282160192310947151912) (lf 8781650068370359042084) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3359031)) (node (node (lf 35736342749209) (lf 9372062987713613070400) (lf 35736342749209) (lf 35736342749209)) (node (lf 963883583378350214) (lf 122052099178510) (lf 963883583378350214) (lf 963883583378350214)) (lf 974965) (lf 1080947482781679640)) (node (node (lf 24741897609229) (lf 135799618306062) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287348809) (lf 738671708655091732) (lf 53332287348809) (lf 53332287348809)) (lf 70926889558109) (lf 1026926277485690944))) (node (node (node (lf 1204243) (lf 9150485864056349065240) (lf 1204243) (lf 1204243)) (node (lf 4362543129) (lf 2147598348) (lf 4362543129) (lf 4362543129)) (node (lf 141302345490653) (lf 1062952873400696864) (lf 141302345490653) (lf 141302345490653)) (lf 3195139)) (node (node (lf 8043492070650799079562) (lf 8855473075661373751336) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472861) (lf 1062952873400696844) (lf 139101174472861) (lf 139101174472861)) (node (lf 62129722662957) (lf 1153014971685863466) (lf 62129722662957) (lf 62129722662957)) (lf 3227975)) (node (node (lf 15235113123) (lf 9372062992111659581512) (lf 15235113123) (lf 15235113123)) (node (lf 761869) (lf 1062942977795899406) (lf 761869) (lf 761869)) (lf 2056419) (lf 1134992877333479452)) (node (node (lf 15906349229) (lf 135799618863124) (lf 15906349229) (lf 15906349229)) (node (lf 103971162662587912732344344) (lf 999880487445659668) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 141304224653501) (lf 1080987065200279648)))) (node (node (node (node (lf 1106053) (lf 8412417942723020161048) (lf 1106053) (lf 1106053)) (node (lf 16174653609) (lf 98417297260580) (lf 16174653609) (lf 16174653609)) (node (lf 139103322218715) (lf 8117306067439661121562) (lf 139103322218715) (lf 139103322218715)) (lf 140204578824415)) (node (node (lf 117108525703317) (lf 8264852999531353325596) (lf 117108525703317) (lf 117108525703317)) (node (lf 105016045559979) (lf 1062930883167813644) (lf 105016045559979) (lf 105016045559979)) (node (lf 7449927751) (lf 1153051255569743904) (lf 7449927751) (lf 7449927751)) (lf 3260687)) (node (node (lf 51131384602653) (lf 8265096202707324796972) (lf 51131384602653) (lf 51131384602653)) (node (lf 12819325087) (lf 1071986461069115404) (lf 12819325087) (lf 12819325087)) (node (lf 1648379043718676526) (lf 8781650081564498575420) (lf 1648379043718676526) (lf 1648379043718676526)) (lf 3309929)) (node (node (lf 8412526040113556504708) (lf 12012601356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 981902380739747986) (lf 999920069864292366) (lf 981902380739747986) (lf 981902380739747986)) (lf 16443416757) (lf 1026913083346157608))) (node (node (node (lf 2483134469) (lf 9371702677753190219800) (lf 2483134469) (lf 2483134469)) (node (lf 33538661720085) (lf 108863664357446) (lf 33538661720085) (lf 33538661720085)) (node (lf 69825364418591) (lf 990876586591584282) (lf 69825364418591) (lf 69825364418591)) (lf 70927023743041)) (node (node (lf 10671546515) (lf 7084387479601361141788) (lf 10671546515) (lf 10671546515)) (node (lf 33539064504365) (lf 103358119804940) (lf 33539064504365) (lf 33539064504365)) (node (lf 8121016361) (lf 891802892078989348) (lf 8121016361) (lf 8121016361)) (lf 3178785)) (node (node (lf 52229017165851) (lf 9371846814931498893376) (lf 52229017165851) (lf 52229017165851)) (node (lf 15369674885) (lf 84668301131790) (lf 15369674885) (lf 15369674885)) (node (lf 8657969263) (lf 1153042459476590680) (lf 8657969263) (lf 8657969263)) (lf 3383707)) (node (node (lf 1342097980676988962) (lf 12013207564) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 122609976631447) (lf 9445426601454356086804) (lf 122609976631447) (lf 122609976631447)) (lf 8389615675) (lf 1008901983371526190))) (node (node (node (lf 1188989886728814596) (lf 9150395792063801491480) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 1564851) (lf 1071977669606621276) (lf 1564851) (lf 1564851)) (node (lf 9371950412022486253726) (lf 1062939679260966944) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304224751857)) (node (node (lf 12349284500) (lf 7379472340983537303592) (lf 12349284500) (lf 12349284500)) (node (lf 95509714830349899516968988) (lf 846770192460890124) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16040960235) (lf 8191201138921783656490) (lf 16040960235) (lf 16040960235)) (lf 3440955)) (node (node (lf 53330676293661) (lf 8855401035659521736776) (lf 53330676293661) (lf 53330676293661)) (node (lf 5973286983) (lf 765702099425329166) (lf 5973286983) (lf 5973286983)) (lf 1007699) (lf 756690508633669660)) (node (node (lf 59926403964941) (lf 12013207566) (lf 59926403964941) (lf 59926403964941)) (node (lf 48934106505241) (lf 8191120062033862934548) (lf 48934106505241) (lf 48934106505241)) (lf 68726792364093) (lf 1144019867797536832))) (node (node (node (lf 5570256915) (lf 8265096191712208519192) (lf 5570256915) (lf 5570256915)) (node (lf 8120639513) (lf 108856348885004) (lf 8120639513) (lf 8120639513)) (node (lf 15504023779) (lf 999907975236206624) (lf 15504023779) (lf 15504023779)) (lf 3547567)) (node (node (lf 1286173) (lf 9372026945722454507560) (lf 1286173) (lf 1286173)) (node (lf 139100905906333) (lf 990900775847247884) (lf 139100905906333) (lf 139100905906333)) (node (lf 139104127639781) (lf 9445723851124390985770) (lf 139104127639781) (lf 139104127639781)) (lf 3391829)) (node (node (lf 55528357437477) (lf 9150593983432754987092) (lf 55528357437477) (lf 55528357437477)) (node (lf 1958095) (lf 990895278289027086) (lf 1958095) (lf 1958095)) (lf 1859763) (lf 837756401438113822)) (node (node (lf 25841409253391) (lf 98416626171930) (lf 25841409253391) (lf 25841409253391)) (node (lf 14967087323) (lf 8707854076080038838292) (lf 14967087323) (lf 14967087323)) (lf 139104664395965) (lf 1035953267949748324)))) (node (node (node (node (lf 1138823) (lf 9371648634557661675544) (lf 1138823) (lf 1138823)) (node (lf 16174817449) (lf 98417699913770) (lf 16174817449) (lf 16174817449)) (node (lf 123709890928797) (lf 765696604954247194) (lf 123709890928797) (lf 123709890928797)) (lf 9445881521099733975230)) (node (node (lf 7822122132367603810436) (lf 7379454319987958022172) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015911211163) (lf 738675003700232204) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108016365720846534) (lf 765702102512386084) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3195157)) (node (node (lf 51131384569869) (lf 9372026947921477763116) (lf 51131384569869) (lf 51131384569869)) (node (lf 17114325151) (lf 81366008102926) (lf 17114325151) (lf 17114325151)) (node (lf 140203907735759) (lf 999907975236354118) (lf 140203907735759) (lf 140203907735759)) (lf 3285391)) (node (node (lf 15503532199) (lf 98416625664012) (lf 15503532199) (lf 15503532199)) (node (lf 102762974726248130400632852) (lf 1062971565098647566) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2089207) (lf 837764098019508268))) (node (node (node (lf 1351813) (lf 8264916047727113371672) (lf 1351813) (lf 1351813)) (node (lf 134702859460773) (lf 120958292295768) (lf 134702859460773) (lf 134702859460773)) (node (lf 140202833862875) (lf 1153006175592841242) (lf 140202833862875) (lf 140202833862875)) (lf 70926889590849)) (node (node (lf 14429642887) (lf 9150593952646429409308) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860077) (lf 122052099178508) (lf 68723570860077) (lf 68723570860077)) (node (lf 7584129065) (lf 999889283538681892) (lf 7584129065) (lf 7584129065)) (lf 3195173)) (node (node (lf 52228882915343) (lf 8412724209487914467392) (lf 52228882915343) (lf 52228882915343)) (node (lf 15302557828) (lf 1071941381091704846) (lf 15302557828) (lf 15302557828)) (node (lf 16175194349) (lf 1153051255569743960) (lf 16175194349) (lf 16175194349)) (lf 774702708119928856)) (node (node (lf 129205167022243) (lf 135804450734092) (lf 129205167022243) (lf 129205167022243)) (node (lf 1108007568553951382) (lf 891794094777696276) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980599003) (lf 864793392365174842))) (node (node (node (lf 1269899) (lf 7822284261949826400280) (lf 1269899) (lf 1269899)) (node (lf 1564823) (lf 1112518865231642718) (lf 1564823) (lf 1564823)) (node (lf 70925010329689) (lf 891806189405683744) (lf 70925010329689) (lf 70925010329689)) (lf 141303956119745)) (node (node (lf 10404224882845128286226) (lf 8265042157312772997160) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916399665325) (lf 999892582073188364) (lf 103916399665325) (lf 103916399665325)) (node (lf 16040943843) (lf 891806190613872682) (lf 16040943843) (lf 16040943843)) (lf 3350935)) (node (node (lf 10625756967207516225564) (lf 9150593976835685220424) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1794255) (lf 990882084149297166) (lf 1794255) (lf 1794255)) (lf 2023669) (lf 864776899690758172)) (node (node (lf 59927477723149) (lf 135804584968206) (lf 59927477723149) (lf 59927477723149)) (node (lf 53332287332377) (lf 8117414150532183326740) (lf 53332287332377) (lf 53332287332377)) (lf 141304224768237) (lf 1117002668079775816))) (node (node (node (lf 14161240211) (lf 8855401009271242670104) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 129749619949580) (lf 16711622837) (lf 16711622837)) (node (lf 15504007331) (lf 120952453791776) (lf 15504007331) (lf 15504007331)) (lf 3227913)) (node (node (lf 51129505521691) (lf 6862999537914772619308) (lf 51129505521691) (lf 51129505521691)) (node (lf 9298023808194401632412) (lf 1153030364848504844) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 139104127590573) (lf 8191246184813662093372) (lf 139104127590573) (lf 139104127590573)) (lf 3178845)) (node (node (lf 88255274414894044227608610) (lf 9150666047623862812768) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16174932169) (lf 1153024867290284046) (lf 16174932169) (lf 16174932169)) (lf 8121131061) (lf 963857191004717086)) (node (node (lf 12819226795) (lf 1112511164086730778) (lf 12819226795) (lf 12819226795)) (node (lf 14967070931) (lf 9445795896623801139220) (lf 14967070931) (lf 14967070931)) (lf 9445872513900345000124) (lf 1144039659006836836)))) (node (node (node (node (lf 1335435) (lf 8264852997332330070040) (lf 1335435) (lf 1335435)) (node (lf 434227) (lf 990895284127760444) (lf 434227) (lf 434227)) (node (lf 1008927827197329564) (lf 846761398247063578) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 70927023841401)) (node (node (lf 7822230220957885309060) (lf 9150341751067296202780) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9224227824150620029082) (lf 84668301131788) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7584145509) (lf 8781415881189735350308) (lf 7584145509) (lf 7584145509)) (lf 3408153)) (node (node (lf 121508719730837) (lf 7084387492795500675124) (lf 121508719730837) (lf 121508719730837)) (node (lf 11806492703664705601592) (lf 81369766199310) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9372026984762366017742) (lf 8707854103567829532742) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3408249)) (node (node (lf 1384489) (lf 135800692178956) (lf 1384489) (lf 1384489)) (node (lf 16443482325) (lf 1153051255569743886) (lf 16443482325) (lf 16443482325)) (lf 8658034777) (lf 1008900883859898412))) (node (node (node (lf 1543626759) (lf 9297933715856727310360) (lf 1543626759) (lf 1543626759)) (node (lf 9002839869819446395028) (lf 129754385449048) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140202833862815) (lf 8707863086577828479002) (lf 140202833862815) (lf 140202833862815)) (lf 70926621089857)) (node (node (lf 5972893717) (lf 9150611967044938924060) (lf 5972893717) (lf 5972893717)) (node (lf 68723839311925) (lf 765702099425329164) (lf 68723839311925) (lf 68723839311925)) (node (lf 8121098313) (lf 8191345250811324891172) (lf 8121098313) (lf 8121098313)) (lf 3309867)) (node (node (lf 122058542669978) (lf 9150666030031676768320) (lf 122058542669978) (lf 122058542669978)) (node (lf 1468229558448218118) (lf 103358119804942) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 17248952557) (lf 9445795936206219739228) (lf 17248952557) (lf 17248952557)) (lf 900803497686532120)) (node (node (lf 8633913990596238000266) (lf 135805524606988) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53332287348821) (lf 1062930883167911956) (lf 53332287348821) (lf 53332287348821)) (lf 17114816699) (lf 1116994971498381370))) (node (node (node (lf 148436083138566) (lf 7896107267041817853976) (lf 148436083138566) (lf 148436083138566)) (node (lf 2023575) (lf 1112519965682810988) (lf 2023575) (lf 2023575)) (node (lf 70925010313249) (lf 891816085010481184) (lf 70925010313249) (lf 70925010313249)) (lf 9482770506746634698944)) (node (node (lf 1270046982769172498) (lf 9150485872852442087464) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 139100906021021) (lf 891816085010481164) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846250155) (lf 990885382684606506) (lf 16846250155) (lf 16846250155)) (lf 3506497)) (node (node (lf 2886000675) (lf 9150611991234194735176) (lf 2886000675) (lf 2886000675)) (node (lf 1794187) (lf 846770192460890126) (lf 1794187) (lf 1794187)) (lf 2007219) (lf 1008892087766876188)) (node (node (lf 130303739125925) (lf 140749501890574) (lf 130303739125925) (lf 130303739125925)) (node (lf 66526963769417) (lf 9445579723841686962196) (lf 66526963769417) (lf 66526963769417)) (lf 139105067049149) (lf 1026938372113596502))) (node (node (node (lf 29139004497941) (lf 8855446045267516456984) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622825) (lf 81366008102924) (lf 16711622825) (lf 16711622825)) (node (lf 7315693605) (lf 140746079010848) (lf 7315693605) (lf 7315693605)) (lf 3178765)) (node (node (lf 33537051025421) (lf 9297969755648862617644) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362592287) (lf 130849266401292) (lf 4362592287) (lf 4362592287)) (node (lf 1135037413930598572) (lf 999902477678215228) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3162463)) (node (node (lf 125905692565667) (lf 9150621013826612281444) (lf 125905692565667) (lf 125905692565667)) (node (lf 1843401) (lf 1062958370958917646) (lf 1843401) (lf 1843401)) (lf 16712114405) (lf 1080950781316562974)) (node (node (lf 12953444525) (lf 5905997856) (lf 12953444525) (lf 12953444525)) (node (lf 16846119067) (lf 891797393312579610) (lf 16846119067) (lf 16846119067)) (lf 2089087) (lf 1135043454868357240))))))
set_option maxRecDepth 524288 in
private def p23540 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x300a6f7c59b1bdd0a7e113829e8773166c1dc46a38d46021439286949c930e1c2b94e478aba17d2722c4db0a49390e22881569c831c5c33c4e3f8182014a71ec4590182055234bc0850cea0156393869680a7015400080529c6f38dc20e4e3b873e0e647144e398152352271bc39f1c6b0e647154df18b3637c2719c4450b3602d41dc46998e3a1a62718c4dd06c538be26f84dd0ae5054e0a98e2d8d461c94357428185020982715c3631c53136426b85729b730fbc7098db90895389e02b83629c4b059c0e04e238c121492710c5b90539387e0b081869c3b0e8404b46d38e2e1b4a70dc7170d691be639386f89c33136c1b14e1787de112a709c3ef0c12384a70ac3ef1c27119c2254e1180ae01c42fe4e0f89b60702706c59b0b2e113a705c59b0b2e1112704c2510ade1262354c027009d178e38b86a88bb317642f185729c0f08ac11480229c0b00d41d08332889b13541b14449889a0d5c224451786b20d7422345158a2e14541b14e0381620eda363c59706221b1a30bc5970c2d380603880229b9716b42c986210a12180a6cdc225011a09d411e429b80ae0164113829a8ff31f0431b87be8f9f366c3fc87cd0c3e1f3a3fcc62b0c6e200a3e5cdcb0f961ffc31c87f89bff0e742b94df583de0c8a2d4c5950b51375e02f8d99809a1a2634487250ce504fe6fa813f1b321fa214dc30f053519de38e86769b0b375c3b242c98b2a361215cc2b90eaa0adc3a842b985720b243cb4dfd872210726f3c35f06b6112c3e284448e231c9c38847eb8fd61f326f2cdf91b7b02a406647c580ae0c2405a813a8e7b1cf43e28de50e811cf66de8de70e7936f60a88dbc8787007c008801706b602b41e14dfb8c3e18cc3fe4801900218843fc44ff890e13fa146c221051916ae2ca85aa9bf3015c1258247027537de2c1886e8e5f0bec180876f1b8a1e12396c72f0e5935e62ca8d789beb04fc3e54df3826e03626f8c0b51bdf0e1c1dc4ded80860cfc02f8deb8dce1c743464de980be001c06c46c58e461b12366c72f0d99379e0a587349bcb051c0a887788fd71fac0a8874a9bbf377c3d44de380ae2adc54a813714cd378602c805705b636426efc7990c561e926eec18309f5376e3b286270ed12eb654880f3175916962ca85a48b4f16542d34dd98ff2200431687e89b830c542914d9f9b3e1f9c3fc86410f91367e6cf8dc10c7a1f126e0c63f0c821f9a6ddc75f0eae19043b24d819b7636026dfcdbf0c7a18a43fe4dbb9b7637026ebc75f0c6a1d9a6eac6330f4537161888dc48467087c1194dcd8b2e16cc3094ba980ae37346ea8a8d01e62ea26eac057026204bc58a46ef8e561bba6e9c7570c7e1d8a6d4c4191b51374611282e504e2162411e4da980ae36a26e7c057003a004404b809b05da04926e6c057162e2ef409b8ba09b97372c31b86330f91372e3fd863f0f9937260a387831b8f015c21f813c9b8b016402b82270b7e0a8a6e1c7670c661d8a3f0c0a501461f8437087829b831f3c32087ec8e431b7439187209b7f1f9c31387ec9b7b05243b84241844a09026ddc6290c561f126d8c05900ae089c6d84db98b6617d26dbc22504e208f25d1c0f3174536d602b8a7f174203fc5da413f827e1fac31b87c4827f18d432087cc827b04f412b813e8f2b03f454a46e1862e1e52337c66f0dc136ce1a583328d431c8c3504db1860e0a6a3cac057016a1e526d7c5950b0609dc2d24dad88de126a361c72b0d851b1e2df86168ce319c436382429ab7030c1218d5b0d3936ae0868ba09b530b9c0924da78b6615ca6d2c58d047d368e09d84469b4316cc2f981e70bed367e3e586430fd1367608080f317751e56221814282df1e540b7816d0f691e563d081710f2908ee112823a847f089411f4d9b8ffe200431287ca9b3318ec3ff4d978b6618526cac0110669364e26a883d80b205840dd4835907a0f5441a44e7906e21fc273887a8bfb0fd407345f98bfa15642fc4d91844e16e41504d8f8b2a15fc4394d8d8ace122a6c5c22705351e362c385fa8f171e343c883d50f150c8e17e83230486356c36c486f8b2a21ba6c4c599033211dc24c40cf8ab215a41d340c7819e092c0634d87927a25e431f897a84fb09f4066825b034d261e1238255034d1c3e49f89870c4a2622336c66d0e1d361613d85aa9b07165413f85aa9b0320043f486310f9535ee6bd82570c3135fe13e80ad019935f630484690a4a0d742224d7b8b2e0edc2b4861290e709fc2d443c38152029c223835f00450efe1e1887310f20efc4404d798b02168a6bbc2810b5521be14085a8878721b443a83c310dd21b61e483d510d935d60cd846f093135ce2bf85a29abf0d446af46bb8e4a1aea6b8c1f90a4535be13883269adb010c02f4d6b8056068402746bf8cda1afa6b4c01f06de133c1b146b98e0e1ae26b3c535099e13ea35ec7270d79359601d80609ac701846a7cd4f0d7935861fd83629abf00f402745a78afa169a38dc72b0e351b8e39286e29abb1adc39386749ab71cbc3634d59817605526abc04300c1355639286889aa71c943514d518d4a353e393868a8e1b10142bc85d28e171c34385428b85f608840d582a90515353618885bf053d352e13e80ad0195352613c80cc893f127c4c184b711d1127e24f84a511d524ce0cb849890b7216c49983d71275351e13182a7063d) (q (ReplayFast.packedGroup 6 0xc1c14f4f6985c60c9a2d6c5ad0461366e2c485b9053e3644123830d03be08ea4adc5891b35129625288df11b6128446c44a5894a12ec257895a894b258c252895e85ff0bfc390c63704d2164439083209ecf133c27e4f658b66185a7b1c00f06913d861f78f5f86ea0d8a263c4c70cda1baa7aec5b9037d3c5e78b8d468e0f0c3c3834f5b86ba13ea7acc35d083d3d5e2338e769d7f00a475f4dff874a37fa7aac28507ea03aa73bc3751ced3d4e73986729d67140427d85b51d653d460ea8cd09e9f134c268839f1e9b0e642b94f4b82ba00327a4c0bf01093d1e2f2841c9ddb121c7764f4582ba05e27a1ce9f1c513ade75b85729e83119c2104f3f86e20d2279ec3fb02813bde77b83629e77133c2924f3986660d1c79bc399076d3cce0d08f329e6b16e414f4f33805611fc7638f319aba05e2718c34f1c613cbe23785729e5b0fe426f83629e570fe41fb8f0a9e530fe41b14f2788b204c402183ab08621c24792c6931da93bfe0608efe9e470dcc7154f2189b639ba78fc28503653c760f98d568bc704b4021806b0bc53c6e34586a501b13c66210841f0b0e16d42b945bf80d63bba188c5bf0622185278bc30f01d53c561c383a68d6b1ad40aa4f138262115476e4f1186c63c3e1ff8f0d87fa3c2e24084850ae53c2601e802906a2367473c8ebe9e0f1c643484f05805200ec75f86731aaa3b5a781c12d10013c0676c80629dff00ec76f4efd816a0eea37ec58509151a6e34d86fc9df70e6c75a438d871a0ee277cc11b00e203aa718c555007a0eac7184ef781d6170414e4ef587de10721d7c3af071d3bce03983ad071d3bc61f783629ddf04bc06c4eed83ca0622775ceb506c53ba60768ee7862216fc14e4e2d825a036471681549dcb04b42f1c5e301b13b8e7148e6e9da70e547694ee18256017a76fc13108b23b7676a8edb82aa3b6670d868e8e57046c3954ed7825a017a76ac13100bd3b4e05e80849da305840ec818a9d9f17ac1d184229d9b133c737c0571cdd0176096805c9d97015c1b883629d03121c7404ec9890e21b2763c1a11abd3b1613a80cc9d870304760c03b00993afe05d804c8cd71afc3354e65899e399275ec2770b490cee1d5833a9d7707d40dd4eb9826e018a75bc0950b1e025a19dc48f06753ad62698eb389a215ca758c095012e163c11d4eaf8b1a0902756c06b01f237ca755c33f03da12342914ea9838e3882753c05707ea0d8a752c3ab067938860ae8e209d4739042b984d306c53a8625c889e9d3f01cc1c74e9d890e394a04fc33f1bd6355a04cc09f0026026274dc4d503ba06ea277c4ef06c53a661fe85729d0b17ac7424e81899e07947404e97826e017a74ac5e509f13a4e139858f04793a4601b8e8f890e0cda746c6630cc216cc30d4e8b862216fc30d4e8988de1262743c1f31ac93a1672083629d070e1c1db4e818a6e13ea73fc30d053d39f621887050dd139ee1f78371089939e637186729cef18242224e7580d603f406c40b3815e02cc0114e739aaa017a2f1c5e30d1e017a738c06b01b139be1ba8d609cdb162c2454e6b87220cda03cc079004538c633986e3067938961c883329c4307cc0d74e13806a0cda6fdc483091215ca6dcc06b01b93676247833e9afb0cfc2878d7b8e321baa6a3c07101cd21b601a83a1066d200601d805e8e5701c404b4729826e37cc003805e8e4f00ec33f8d5500c11c961ba8db88e470dd46be444d80b2113238ecdfb1001181607c8d9c8c07165c6bd45a187c621b22c8c5910b41164e2c986048463164c301421f843e08c238bc2fb1a8d1c1e1138e208dff016471846d786ea384a121c72304851b0636b86c08d5b1b5c356469b8dae1a6a349c6d70d250036393800c8d6f1c9c35b46f38e561ca236ac7070da91bc638b86f28cd31c7433446e78e3a1bc2365c71d0dcd199639286648ccf1c9437f42438d96090a006c667001919ae335800c8cd319a400646658cca0032704c0570279372e1828dca9c070e347014d978b2e365a6d6c5991b5917f602b85fc9aef16546bb4d738b2a35ca439c59510e535d62cc8d7481d3015c07440e580ae0392075c05701d503b602b80ec837f01640df41b980b206e2309c5970c250a8e11382a28543089c150461b8b2e186a30ac5970c290a76113829c837b01640de41c180b207020ddc0590375039e02b80e68b4716542d146198b2e186203cc22b00f108f6112823c8937166424d44978b32125a499c599126512662cc8498893b166424e4169845205a21dac59b07690ef62cd83bc876f166c1db43bb8b360eea6c9c0591c4915962b28e088e5f0bfc39741df83be364a382c7170e0920f60ec883c9cd300dc1cf8e6789120cda732c37306c539061f98e408e331c1c38c4e638c021442707c0591c1d398601480bf009919f636b867c9cbf167c4ab4e5d8b0a17d272ac05909b607e40dd471b807a1aa2364c0c108ba05622aac03d1ca9064612185550e361b220c4c191002a062272dc389080139061f885728d4b1c9c35246b59c821ad2712c4dd1c4939666108aaf153603dc5714c219cb203cc0868c209cb3318c0808bfc9caf19d4340c7270d013956060834f0099394e01b83349a9b089c6a64e5187de107a70cc0591c31393e2de86169c9b03040264e4b9c96042c07a810f1541392e725811702062a52725cab501fe) (ReplayFast.packedGroup 6 0x4043af84051f3b37843aa828718c208d41758c491f37071c3a84f9986be107c7cc8a7115f204b407b874c9f330d7c20f835b01e61f6c3af874d170a052c22f8405085a1d5c7cc8b8c9f2f031c046809106be015c1ad8a9f18023e5c20f8c2f021a1d7c3a684550296117c2028c310eae30dc7ccc64908953e5e02b8b2f153e300402c8c17018e02347cb8c1f0396042c3a68751026230c42348c3704220c6c3ab4f9780ae2a7c7c3805900ae305c54f80c7046a30340e38c01165e0234048835f08ca108c61882eb02621daa7cac36719bd3e4e3aa87531f230c346c54f8786ce30ba63cc05918b22d8c3edc0f3025a1d323bbc05916c6073c2a18b88885b10b45a1812f170d10b609b812d18f110262f884fc880b101420384090fb510163ad84050ecd10a6214842d0eed3dee6f58d9c97ef2fdc2184f7987ea3de22f7c5ef0ae53d1e1f7836d1e8d3cfe1fa811d1e7d3c9605f8f2480db01b405180d89ea704647bd4f4788ca112a79fc29101d13c961a980529e0338a47b04ed99db220026acc1091ab139c60788e708a2314440304eab852e06e26ccc0431b39144634887190a21006e00d8d89069114361a8848f067e1bac38c850c995300ac763429f892e12742b38d930dfe09541fd829e991f11bc24b4bf78e121a4c02f49678c02167c4b34bcb9cf201424b9c1b9004203aa22dced508b61804098896f8d1e1c14219496d81da00840dc4963807a0d446af8e791b39254635f81b2926f04b47808156926308d40c3492b8262228a494c2910379249e0218d550dc63aac0304923831606240b182370ae5244e7c180431e4a1bb247ec34f007a0eac73e833c91a3042c02d48cf86aa0cc2440c6e31aaa010c7c0805f07523e1a19fc03d067d21d6230886090b705840dc485786aa0cca427c077071d2136234853f0709212e1a988ce9093161c1d346a98bce14020b9c3ef08ce3d1a0b8c3ef0899020604088d110921aa42c485eb0b0e16142f7857d058a0cc403d838118f634040638cb9017608bc42781710c7a2132040c8d100f6212435485890bd6161c2c285ef01020b1465480bf02e611846334173818e05c6425887b02e605c441b820d1051020646888490d5216242f585870b0a15f40408857058a2b24117859f1251215e2308ab8810301ec0408857042208540c4885b08c2313c11781d1018e21d242dc07b018e02fc42cc59f1101020603d885910b60aec47e896f0102031c44048fd8c7e23f41ee80c712c523f6487821312d9216e493892907ba031c42548598636190c32082c5189e08bc0e888fd042624aa42bc07b018e216c42b89231262020442c49078222041463348d587de0dc422248d18b0a17ac35488d112e611844368be890af0f8c1ea885691a317ac2c285ef12a215f42c285eb0d5221245fb88d10422083449d893709762352468c57d0b0a17ac2c486a910922fdc468886d151e07445e58189042a086449d8937096624e2468c907122a244c10a84bb11a12fde18d897390da2efa4b1c87f042620da4a8c86d17b521262c385851091242601d8e6090930dfc198427984f20c9a407c257048e0332403c03d1d491aa635485ef0bd617842c38585100e009419b48078172344c5cf803b121201341a583308d5317bc2f585e11a26323c2c38589109202645fb81070d5216142be80bb100e203c25d8814909317ac2f085ef0b12161c2c2857d083239a4664884910da2fda424cd13045e323c4a88849109e212c1ea8d3692a302f469b46a98bde17842c285870bd6344c0cf86a892070ea47c046a9858a21b419b8903066233245fb80250d0e1a0c1a5822f16221ae433b86a903a200240ba494d826e2002484c6750d02240e162886d066e33245fb80251622240608888ff83a2016a47dc11f013123e620a85870be523de1dc8f3f076d22961db83be914337ec162c037066d0b0616082c5056a247a159c2b311b6228415388a491b70acc15582b111f123664b188df094e236a451c03b1ea6013a15ec1cb03ae306a159c8a311ee0af448040ab8156242447f82a7120502ae0558901056623e2055c2ad057e23da053c0ab014e008a43cc03b1b320182394cd531aaa1ca243ac83107ae23ea41fc68100b520ee532806b14c514a6058802287c316642cb8528878f0f1c1f0883b10c20f24433483b87a20f2c4ab43e1878e253442f83e312a10f1e1e383e110ea0f7c43c43e187ca0f844b943c7878e0f341e788808647065419144b5896a236241cc83f1076139441c48c1895e23024b1c4c10956258a254c4a9097e130c4744f8f86ba0d5c7c6c5990b2e147a75cc03b009d37ce022834892d700cc04a496986be094c4afc0491c0d257603585a19d720f166a88df2877f0efc2d0895d07960f144b7495d92d60f5c4b945a187ba16841e88968896b25744af84c3096a23924afc95d11d612f44c0495d897e131425c88e291b323644af895d097625924afc4b70982257a46cc8dd11be12cc46c4f8b86de14e41c24f899ce619fa7c3c12b088d3e16021833e9f070eac7c0c04306793dfe26a81be9efb00f419e4695817603c403580850d2a35547814f7b80e23de614880ea9eef36bc0c345b587f603a2182c5b50b6e0d8a118c30504613dd6007801b031d3dce330865f0afa21ca7b8c4db10793dbe2d986470be53db62d8828c9ed7))) (q (ReplayFast.packedGroup 6 0x30021cbc127063b0da469b428980ae0a22093c0570c3a36bc18e8397024e1f2c6e9828985da0a221cbc31d0c3a36bc1c1813f1b0216242d98dbb05da150c2fa431d8c3a36bc138831d05c60b943b28d850706370a18ec61d064e086c185871d063a0e5c6d487ff0ff6189c40143979bb61d8a18ecdbf1bb10b3e10882130c3a36bc02b81270f960bac6e9828988320492111c2390e6e01743cc422186c2073c0e381cb043234046ee8ca283e3009c02e41ef8a6a0e120d6c2730b1a060c11f41918eae1d8c31f8daf0ec9061603687a482bf121c27d4041801200040204135804e20fa02ec0410202016c33f8d530016036409a805c824f367c036c5831f510176020805b0cfe04046a9800b01b204b4036805d01b901b602c815f18b10176080805b0cfe01b46a9804100160364096822300b9035630e863b0c821e9c3d285891d790176133805918b2280c12186dd050e0c72020c05b0d0619fc6aa810104723e8409387370ea2017474782e30e821e9c3cc82fb0b5e099c020803b0e82040406a866880d3325c11a8bcc80830884152810100ae016460b89f1051a30343678235174a00fc3348069048607bc030403f807e0104121405d824e1d4411c873700b604041168057030a048409280930f36064402e8c1f180206b418d814702a230dc3b5879f08ce04f20d6c05718021a1470d86870daa0404116835f059e171420e845102ae04c42328c3080bb016c33f806d00b90646135826f0f0e1e94037c58310e501b66a9806c80bb016c34386bf00de015c3a881250806048403d867f1aaa017478180c280df07c414481ac80bb1a7c377869d00b619fc6a98d550d0601bc2a3854b0af219c416681ef00820174630406f872e15442a6854f0aa601bc0c880410cd10616093875104721cdc02d810100b233340c287990b9e1e5c15687a700ae016462c812502a210643cf45cf80b2015c60b829b0ed604b462c418580b2333402b8c170d0a386c34386d5020208b41af83191f3a0b3c62c81250b8a04b4721841c824f049c0f381271f4201640c281e5192d06167d08127030a173c0f28ca2830b015c0f28c0c824f004402c8fa503d606040c282110402084c4a881271f560cda272ce090e79049e1ad83610202016c34386bf12a23eb436985251e3e08e41af8057024e3ec40908093083a371c39d8fa709ca37247d787cc89cb1d0c3a384e50e9537266e38dc9028e1dfc272877a8e771edc39d81470edd3ec67d98fb10f7a1e2425b87ba9f67015c6004fb1850e3182369c057036606bc0f98d03050e30d2093c05700221b4c0934faf8f8e1edc3e484e51f4d3eb602c8f9e9f57024c20d80cf0f193ea613b85a892a31d3c4a887609f4f015c02c8d0119c60a1c6194fa59f42016c33f81011d1e0b8417487570ece0d8402b835b00b2078c1008213181a325c3a987630e5207cc31c8cb71976388c65e4fa180b61a1c35f86b90cfe0404116836100ae0d6c0bd8fa11d1e3e9417082e90eae1d9c7d38fa903ce30cc69a820104261ca429287631a6218e43048d369f53016475481e719c53e9e27282130ec53e96116805b0d0e1ae40ba817b09761e94116805b0d0e1ae40ba817b0ea23e9423e816b002209dc369823e9f4b160c25d87a49f47048c20185d29f43016c11686870d7205ec7d0816b0ea211f40088fa30da609027d1c47d0022163c19b4fa182d60d8402c81eb00b61a1c35c822d02f611f410984f90b1209040ba80110da625420c8c03b0cd201b4037819092a312dc3b14777882a025a2e7c28700b62544343410180ae2cbc11c8011003a173c07780f902022c7c70e8b848b9f173c5aa802f00b22d8c0ae8777045a016c34386830d7205ec23e8fa1163e21b41b38b849f4311f434c8057165e08b4008806b1cd60222747c2ed05d61d423a0c2e905b21e5a369c093066d0b3607f828700b60b3436986848b9f009c3bb805916c6015c5978239045a3a3c58f823516da03fc143805b0d0e19fc35f86d51aa60b2c16685c516860c6c5c685451f422e240d985cf00162e1406b846b028e052c3a04fa186c2079427e4e8f804e015c59780f900d6016c341869901120e44747836917113a3e0088e8e8eef01645b18057165e08e41b081c30396073c0e38b6d17122d5411a8b1f01f21ddc5a184fd01760bb43994dd39ba61d927cfc36919c506061b0805904e606040f5823b041e16342c484f881ab035402f4f9d8b1e024c6db4f9b9f3630040808c769f3703cc0868c2e9f3303fc0858c0085a30b446d84f979f2e03cc07c8bb89f2f2e940828c008b8f0d84202c54105ff179c27e423984ea36f4063808d01220d7c02c8f9705fe08e45698a71025a1d3407a80f715c22be411a8423158617c41758afd03921daa11cc2ff1f2e1014063808d04ea31e407987db0e9a10b42328469170a2e342e387670b9a2db411c82350b4a2d543b281c70c6e3e722e3c0c7011a37843aa828716da08d41758f9b16a90bfe7cb8405018e0234048835f00b22acc62c82ff01fe04046308c77046a11942118c49085a0bac0e3876a85ff016462c8ab31f2e1014063808d04ea1d34216846508d231dc63f8f990ece17342e38c61047208d42d28c490eca071c17f8f9d8ea20b843ab4f9980b2316455980c7011a3e72202c0c7011a02441af8059083e3e645598c5918ee) (q (ReplayFast.packedGroup 6 0x1e943cb8ab304de15d42d780f70b22174c379871e824f03d45594101807e015c0208a9f00b22b4c30e8daf0f960b4408082e115c20a1c3de87bf0c661f02080c7a71baa1e9202ec05700822a7c1af842115f203dc559403f808200fc080803f0436017430e8daf070604fa080c5451601017601f804100b22b4c0808de105da01743aa81ab04161d4a02ec05d00822a2402b8149153d00fe020810100ba2a2402b8a9f007e2c046d781271ba20bb40a48dd2824f00fc6d780411602049c57e810100ba2a2402b8a9f0f960b8c0a48190807f010402e8a8900ae2a7c01f814981e22aca01fc1490202010402c8ad3024e2bf4192861d054a015c54f805d151201ac53889ad136208e40c882d903261d1c3e487bd04ce0bec0d5831f0dba1b6401f872d0b422bec2a787fd0c12144457f4193820201040938afd0292064416c805915a60c9430e82a500ae2a7c02e8a8900d629c44d689b1047213a43e6874b0f82099c17d81ab063e1ecc36e86d90e5a168457d854f1006182418a87e103fa064c12141918ec613a43b341498202010402c8ad3064a18741528057153e0174544806b14e208e46f082ed0bd22be407e87550eae1ccc17d81ab04ce0c7c36c86df0e5a1c2c2d0854f0ed2191c3af815108c5049e08081c30b8e150c6d780411602040402e8a890386015c54f836109fa374417685f11ba603f457c410180ba070c02b8041153e0164569836115c207341438afd020213f427d85891bc206b47d481270f79040602c804115a6015c54f8ae1050e2a2407d8a710a6e2bfc0f98f9300ae048202ec04100b22b4c0808afd0a86010402c8ad302022bf402e81c306c213f40a48ae10b8e0bb41728191160105261b081c300820164569810115fa13f46f0858909f6015c54f81c5050e2b0c3de81831f52049e3c484c10f7d04060e681c9158608d4570405d80822acc00e8011047203bc04b805700822a7c07b83a115f1010600e804101de004411c805700b901a62ba872080bb3e5c70e8f9a8083040411c8057024e0104399805d186e30040348131029230c4234875e80d3015c02e804104721ccc0938c3718021d347c38057027a0d7c233875f0842054415e875680bb010402c806900ba088414d875506ce33f41438cde844308e4020873300ba08843a881810e9e09ac093810100ae01643a68c790fb6028c4ff8a0318c20a1c3aa82d11b161d5c18683230ea5088602e80410202088463c87db03963182110c1c30082049c1b0805905361d5411182210ece0ae46668397039e13f46804221824e010414d8755044601640e18589057a1d5c1548ccd072e08843b18fa90e9e13043b242bd80ae04f41af835b0f8a19543248444844715e4682405d80d2049c02e836906ce34ac2e38d2e80bb01a411c80410e66070c170875700ba00b4111823d86ce2f92111c1c30472010439982e10eae01740178069046a07c61b38cb480d301040348751024e040411c835f00b207c411182bd0842108c2a6858f0e9a37e411e42238ea20d8402b805904461d3409e823719ce071c0e78cbd1a6e17c427f423786be17a47a0422386be015c111854d0bd210820f8c011003a3872034c1c304720104399821103e21d5a020c02700d2070c020805705d204940938101047208b402c805b0cfe355402f812b0446084411b84670aa21cf42e28c0118b20b34630423780ae10b46008ed51861088e63f812d186d01a6093836100b201a411182370a8a341467382ed038e073c65e84ff1a6d0e5e66681cf0a82340211bc1cb03ae339c2a08ce2844701a4093810100ae088c1528125046e0e5c3cb85470f320ab42c187a68a8f194c32c8550872f08e41ad8dc505a20a6c70a8546846f0a9402b8c7f186e15e4096879705361daa111c127020208dc2e785931a0a0b8c1cb82228b9f015c16c8c61183e0a6c096876a8b2708dc034859304460b8c2a845938cb20e5a11bc069024e0bb41448d050ca6088a034c1270472015c02c8069046e37841768125057a1cdc3cf87970b0634146308223029219243b58de70279160e02b81250af217941b48fa68af3015c02c8ce7050e30da15ec2bd0396075c67385e519c50af66828ccd0bca073c680423780d208e41b0805909fa15441718223057a1fac11b8ce309d21f243a381510fcd08de11c805906c213f415e873d1bf2049c0e381cf197234dc11b85a90cc5154e12d81fc857b0af462c42238472015c39b879f0f320544111455186be015c09081250126107215ec1cf18f501a6080823906c2015c14484fd057a0a9417182d9072e01a47048fad038e073c65c8c7b186634c411a873b17d206ac4ae4069824e015c02c8551039e07540348ce700f6119c0914551824e015c02c8ce31a6e071c2338cb9046a048a2a7c5b10b250e5e093823900ae1cdc3d387990f2e099c17d85af072e1dac09e8dc7084e1ea42c987310cde0c7a1cbc79904721cdc02b8147044730040138222857b0d8414484fd024e040402b8125072e09c4168854f057a1dac2a68c371802119c2a5c13118610af615e854d0a95153e02b813d0612119c193454d885a04b42338c7e8a971dfc3c1876f09d23e9a1cbc057024a0d8414484fd04720e5c2338e090a8e0af421687710efe1e0c16184e91a010af602b8059057a307a2a3c0570e6e1dac3cc842d028e) (ReplayFast.packedGroup 6 0x34c0a3877b08d23822064c101003e0044153806f031e1ed43d082cb0c3a016406480d30ef605143b08133029e05bc3c78d7f018e08141bf87df011e1ec43e887d903560f04569414f80ae06b2099c0570266053c0e78c11025a2d620a7c05700b22d3c0968c0a8267015c02c81d5038e2d9c0968c1a82031f9403787b5054e1e84165861d01a6052c0a8877b01921d0a069c7a100b206440a740c984c60aa417d80571c1237e421380a9019204ec03d83170e2e06c43fb406f854e1e8415482fb0596187402b803f026601bc3c78265063e1b6436d86cd0e5a1bcc08087e501a61dec70484270a9e1fdc37083170fbe04ec1e583c30e85034e3f2814b0552015c111822d0ec2034c54a8c0503aa2fe2116c7e505520c6430e82ed0fea16bc386828b0fb21ec42c78093041608fc13b866282030aa417d861d00ae099c080877b01a61d8414487f50b5e0a2c3d8820b0fe213a411684030ba2048c1c980930fb104066e38e0902021fda133cf6d055a0a32037c06f0fca0dfc6ca406f80de00fa099c2a7003e00440c58219054e004400f818b04ce1e8415482fb0c3a1fc418f86d90d9a1cb413482050f6204cc14582ad8fee16bc32387f484d300fc03787e484cf09a413387f31bee1d0a153c2a704261fc2153c2cb00b20a9c0f580d5055a01b43f942a7859a0a9c16786dd0d8a0b743fa85af0db61bcc18c82850c3a015c106878f04ca13043f9864b0fca1c343ec85811f521ed417a857b0466174c03d840302450b7632282d18fe60ab610684c10f1d0a9e15282ad054e0aac3fa87b50ec2191c322803f12b61f943f983e30e850b3e17d861d05ad0b3629582fb0c3a1fdc16787310cde0b343b082ab05ad0b3617d861d05a21f9416687f5055a0b5e106831f04ca1e3a166c2ef08320b32168c31905960164228865f05de07ac16680d5083600fc4ad87d907ae1d0a167c13304021ec2165c05700b20d8429f84f90bce36443dd85e505961f1c166c057024a1d841558e5885970d8429f821109f50af602b80591b160a8412385590b5109b613687b502de15dc10f427b8c4a18dc3fb87f30b4616ac2ac82470c2909be13885890475090e328827b0b4d053e00f8011031e2aac00f801100b21e840c7814e84731ed400f801100b21e840c781ab055e324c7a88ace846f1fd427482b719a108b627486390ba9088e02c8aaf18ce073c62a42218f760a943da80570fea0bd42bd85af1f4506c636e86d90d8a1cb4119854f0aee18742d587f2835b29a40968a96832306440ea8193838e31720c8c059155a06160e48ab88303073c5a7414f989e05360e78c44829315f42d1413f80ae2ce453d80f9165104ce284862f0b6208c2093c05700b23e42048c3150c3101be048806f0fe502461e483d507c61f7c3ec87430122352a081c30d0a4903ee00f80111b5e360c0c640d5803e00440c7820d0319028602b8aff186a02840798c7c81870da469a40a180b2339457f803f003e004405081c3038e073c65d8d35014b121c0c740a1971600ec57f802700ae30d463e812d1f12016a034c3671a59017602b805905ba3642020c36515f100fe02c804115a6015c54f8069050e017401f80a1160236bc05280c31b8a37843e740c38f2e1edc3df87f90c5619042c487c30f7210646d040a580b201045698057153e01a4143803f05a20292050c04100b22b4c02b8a9f00d20a1c152805d01de00fc538822d06c20d6c05082cb0da2030c0f681f315fe14ec2928dc50f6e1924326855081871aec0d840a18c3a010402c8ad300ae2a7c0348287054a00fc53889ad136208e405080c300d20a9402c804115a6015c54f828714e204b406a82010f560a6c3b640d580b201045698057153e01a41438a7106c20d6c0f681f315fe14ec2928dc50c1238243b740c380822aca050c05700b21cdc3cb82671b160a6c186876b01861e4a034c05d01de00fc0208ae105d23a3c17187410f4e1e6417d80a100d20612050c239007e01740208ae105d21cdc171879900ae2a7c538812d02a21dac3cf813d1b8e04fc081405d807e015c0208a9f14e2016456989ad136208e402e87510e6602843b380d515c20b843ab80fb025a05443a6875f027a0b3c081c469160103ee02e803f0ea201044d889ad00b22b4c5388057153e08e439980a10ece035457082e10eae0b5c3aa82fb00d201b43b240d580ae0164152828703021d543a78dc505a2362c14d826b0ed21d5c186874d0c4a1d4c061c12d026637d2050c05d007e015c0208a9f00b22b4c6f08e8f0eaa0a1c570405d807e015c0208a9f00b22b4c02e8de101420b945708287014b08443cb40a181f6017402b8041153e049c6f0803f00ae010454f823915c20bac39b879f0f321e5c133814f01aa034c17d8b0106421dac2f486dd0db22be4350872d01fa101c061879b014202943ce86e1070e1ea41db8101884e153a07dc05d007e010411c810101f62b841758ab30e6e05343cc40fb80ba015c0208a9f0472004400e80fb02062a243bb8af8827f18746d78dde8203017402b8041153e08e4008801d05ca374457080970206105457c405d82020e0c02e410180ba015c0208a9f02022c040938ae1027e015c0208a9f14e208e455980f7025a2be411b8e090ee2053439a413f8082015c54f8b01024e2b8401f823905a2195c17087a70e6e)))) (q (q (ReplayFast.packedGroup 6 0x12ec45e4551833612722a7c3f501d915360798eee89bf137c0dd45499f1e383207ec0f301f22efa042c0bf01fa02122a3cee70895149e3248d968a4317a43314153825e054c0d844ff8bc23c02150c5c105410bf607a828705f90b660b1847a81b70a1c06d40df8042019c06f428585b210820c6c225045206320dac285036913ee08c80ea89530eac1ef4479823e107a231c021030d10c611a88fa81bf037c1428e0e801302ec0d886ab0d4e1ae433b8008883708d4179440f87ea108a203c0bb036203c403586a287bf04bc21843c980e204644b542dd87f60b721e1c3f51df1055e22f831b02ad044e30283c3020a044c60143c38c0a36ac5d343c1844a08a40c74397821604145d143939c963082191c323022e044c5da432398c604445dd4321864232ac0e58c9e864307440e38cd2863f079c2f88500861b13540ee84fa8603079c20442fd825e036a17dc225044e0be2177c22b044e03aa176c4511bf90bae0388119006608d404e42e987fe3a62171c1bf1cfe06ea170c59f07d90b7603880ec8477163411d42d785460bc2168c59b016a0982167c6650ce50b3630089168597123c29786011309062611a8188859303dc77242c181ee38b215fc2c111b503ee6b980fa857b009c46842ad80521a52153c4a911b10a6e1288968851b09c47b4428b8a721c8a0dbc479036d088e0f0822285130db4426427f85b6366a13dc0ad1bdd09de2cd8e0284df0d6427e426d81520502134c5f10459099e0f681de836f17040db84e084cb07e449442639b82147a121c0591e5908fe2378932847300cc498423782363842119c66b036508c62358384845b0fd408e84228447135414781bc8443001c35880550109087e05e815483fb103c1b141d780763b520e7c6ff0ae506c607885be835b136c0de4179924e19ca004c04b001205e20c8c399081a38aa0a3c1471a260da4575414f88fa0cc20a3caeb06ce342c013814719f628b451581911a22053c376867d1d8e32b42438e69058a150c0f283991d65053e0a38cfb029e00f47528d0483230d9c6858027029e051c67d83ef06da119468281ad195a064476341ad87de053c0a38cfb007a121c4368bdf1cc20646339888116ed053e0a38cfb069e34120a3c147029e2baa0a3c19107422f7c682836b06aa150c1c28aeb08ca31a4688814716ed06464678191145a28ac24284811d6a39041b5885700220d8a0c8c56d07320fc47488cad03420dac1aa8857119e1134007801119aa0d24732836315d624cc27881c7109634120b7c35507090546098845517ed053e1b38d0a828f041477f4145870e0ed2099c3511b39049e0988edc8203149c1ac852081a701c407240c983f23dc203fc05700df392c72c405d86c2007c008835b00ba01bc3d0807f0fe603243c78215043208143e387f109f61ec431f80d30356049c3dd81331b8a063c3fb85251bc214243fa84e91a89034e03f87f301921e3c10a87c704321fc431f836100de13ec3d0805d00ae007c008805915ba307467981d709d2075466a87f50266063c11a82ed17a603e43b040c980de1e8402e836100b20324069810109f6049c56e81d519e5049e0e381c91621040603780d3020205ba069c0c900de004400f819f03161e8402e836100b204cc6508b5d1ace13ec665820b03e61ec2064c07f0fe603243f8821b01a61f1a064c0c900ff01bc3d0805d06c2007c0088daf031e01fc3f884fb024e1fd4121857d0b4e1f1c13f878f02de04cc31786430fee1f946e285b31ede17d420c82f0826701646648ca1039e2b32093c06f0f4201fc3f884e906c213ec00f801100ba36bc0c78d8305921e3c3e3816f0c72332203fc05d1b5e1ed403787a10432086c105878f0f8e1ec4132816f05760bf403f87f50af6087c36186db063e14f413d410180ba00fc6d787f307060e043f283df0fa1034e32083830fc9032626087f280df01bc3fa82130fe208343c784c10fe601fe02e814880df08443e382010f620bf4106878f04ca084c3f8805d06c201642e2863909f201bc18f86dd0db21b6c362872d0de613046e587f30fee36bc6e287b501aa15ec0f5823300f60882037c21304221f1c3f8805d057e1ed46d782d080bb187403787bb1b8a1fdc03f805d0fea084410082130f8e1ec43f8865d0602372c398866f05ae0a9415e407f80de1eec03f8db10f8e1e8409387b100ae01646c887f505860a6c3978dc50fee187406987b50192098c10c831f0fe21b643968dca81a701bc3dd805700b201fc15085591b16091c6d8801f0022034c0c5823a80ff01bc3dd8dc50fee187402c82a5064a1f1c180807f1bc21fd4069878f04ca0c7c36c872d0b5a140c080820b061a1fc40fe850503361fba080c07f064a034c2a2821c81a701bc3dd8de11b8a0864036865c80ff01bc3dd8dc50fee0c943e38301054a187402b80590f6a098c18f86dd0db21b1439680c9043208143f887b11b9614243fa82310b720b7c2a482a30ec208cc12b824700fe01ec065874281931f1c6e287f7060218743da8263063e1b74362805700b21e3c0b7826d043e1fcc2bd87f50b72193c151830d043901be03787c7064a0b2c03787c7019208443d0801f0022016410a821b0412062c3f887b104de06ac11b40c980de1f1c108806f0f8e0b2c192823904121ec2037c2cb054e01bc08080c90e86) (q (ReplayFast.packedGroup 6 0x341c1b38ae48fbf00ac01e80c10fb701446ae863a8fb315b42ad83a68fa335cc6bc8e128f9f0e84396c03510ad1c866328ae519fe2dc43908c23025a1cb4702834b0f93009c302472d8e42308c5b8812d17b233fc05e80f10e5a055422887c88e5b04b43968bd88f932f6467f80bd0e42308c5b8812d027a031c1568f0507a6207a3dfc3551d391c861fa80570f7e0d8c3908d0f099e34341b48ae48e432dc43908cf7007a33fc1a78c651b323c243768bd90d263b8411b47c588c216823dfccff0e4233dc1ac836f16e2343c1a68d990dda1a4c33e80431ad6355c78e8ca703da20f466744f589ea1bf2390c35500ae0fd41b58363144a288c3908347068a003c02384750f92136424c47218e42003c0228f3710ad1c8613b805707ea0dac1b1835515ca1c84076836b06921efc2e084cf089a0a7412a87228e4331943e28ae502362f641aa83f506d633fc05e80ef025602d41db8f39006e329c390845102aa1ac4340876f038e0754667844d1a191c861c388cf06d60e1420e84f50e411f3605a80ec8f8b2894511801980ae0fd41b5836306aa1f1423580190b821f24009800f0bfa0d1c1878ef7089a02d474183b71c8e108a3e4c355066a215c2c584711e9900661fa80e901d6004c00c80af1e711f1e1a28df31d051f161aa836b06c6108420f83850b0e0c147a785450be91f0e1b78e188f7f0da4686426583b609923dec94b10e20f944b847bb8f7218843d88947079a24d23dcc6210f6224ba3dbc3d110c91ed66f58f808d3f36646bd869e8f67114c09b86428f6318dc38786278c6e1eca310c6210e1e18dc3d846218c4e18bc31089448f6718e44c646378c7e18ac31b47b18c4e187c4a046378c6e262a3d5c2530ae20eda10fc459043d1ea60848f128f4304c42e3479d869e00f440387999cf239823cbc3f50236107a28dc51b03361c8a27dc3ff09f5196632c822c8f270fec765447988ca11e23c7c573073a0e3a3c4c00f008e3a2419a478389aa1374245477f9c763d823bdc4691f151dde23283ef0be2047c210476f804e016a23bc19908ee126a32cc11f00e219641e14643875639f47c0463d8b023c5215fc0ff02222c52159c2b3057e18f445582a9115918f615d82af115d18b631e862d127618bc4bd462d8c5a190c4a3463d8c7e18f4313893c88f7134423d46c187de39dc6f886d6887b10f421b83628d5b04bc71e40dd8d5a1b0406e476d8452089c0ec81b88ed70dd47114769899e3d823b0c367149902960f280a48e9f263c096874e8ebf089c086810501e6287c4f183c313d91d560f681b88a9f089c115854e8ea705740bdc03102f5187611482270c390bee08f82fa8e9f04ac113822b131e265c09880ed07f626e23a6c4cf1ebd0296114822501491d2e114822703ba3dfa3a1c0bb018227923a0c3a1146d0bee2f882fa85df04741774737882e0bba164c06b05910bbe1fa82ee8e63025c13a809c8d6b1ad4029472f8d5e055227dc071052a13ea20dc1e308351cb637786b08e4711d424c47218aba15b41c3871f89160cc238ec8450a0e21f234ac1db0d291c5e1a58e048e1b15043864521864a1482386c5e50a0104ce01e81328e172104417816d10a11c2615e8e571d7d1c1e01587038342258a263c48f0a5a0d440d0847f098e0cfa380c351007a06845e58d9c8d2b0fd408e86948de7073456f46ef8d4a39c2265c66d09950f7e1ef81b08dc311c4270855909150f7e1ef86ad0e110cee1a6833a8dbf12dc0ba46dd8ad217d236dc031020e08bc04140ad815a0eea0bdc22f02f5036622c80d88db307247a2469f891e14b428740d9875604bc1ef80f50e021c0c35286cb0d3e036206bc1cd01ad09864cc899704c11b564d189a104c102a60548eb08da7072c64b46d194ba297c13046cf81e604145d546cd820a04340858bd68b2717c42c945ef8bbe17ba362c1db03751a163428b4502162dba361c2a712ca258425788dc8af715ec612810b18091afe01d8ebe8d773cf407541a5920e2efc0858bda834706940d182608d57319c0e58c5c8d5307dc75546a38d46042c08b8c828d47319c0868d088d4304ac2e3469f800e3a92334c669039607445a7469d8426086c4824695852225ca2d9cf5d05c509ae1ee83d7122906561b684650b65028e135803b1aca017c0ca80a281bb037400581b28bdb079c28085ed1d651a160868117167d19c64e589cd0ae50c0e0f386a883830d7421140a381460c0c6ad416582ca0702337c543061919ae2328e508cd32d440e38b5e8ccb059c0548eb68cb30b6c04e465799d6071c660422383ee088a0c9c193189d19560f6819f0439194e082810b163515e611585788ca304646a3464f844a08a40c3464d89b635c2325c11d1ef119266ab85071f09174e0ed85d28c7706847a24625846e0f0c383840e8c3b07e470746198cfa3b02302c0c10b8d17560fc8e448ba73d4c1ae892881af0a1c0d9800b01ad1746192821c8b9f076c72a45c78076375a0c0c1d5030116fe010801501390bc6112822705e116ce1f788808313078c0c445b186820efa2d7c68d0d963e0a2d6c1fb0c1604022d5c1d90439169e2358f8a8b4321941c188608b270fd408e8420879308d41e4440f8236103a2c8c4651de912a622c84a88b070a441e1457b81fe03cc633416382c6008a2bcc225013515de09084248aeb) (ReplayFast.packedGroup 6 0xd241c28205034e1eac00b84350eda029421c83630202138206ac55f048a16a415d8253019a0174128824f0ae208941dc80491c0e015c09d832b034e085406a83c106ee0d6a1e0c37f06520efc39e8a0086ef0d4c1a88a2e86b71f543eb84a70fa50cae2af82450b520aec12980cd00ba127c0628329069615e41bf83bf139e28044f28f0513dd0aee02e8251048a00dc10181a7018909860d3848b093d085e10b820306aa26a41298571077226bc122834b04a2093c4c78049057626d414d8e0706b6015c13087b313720dfc6d1420384a2091401b832d034e080a15dc21706aa263c1298571077226bc2af82450b520d2c1bf899b019a0efc3a780c10742171c0148992842f0174128824f048a094c4c78217085638144dc8993133605040eb874f0a9e1a2c3778260842f085c3a7899a842f0cac199898f007600d44c9800f136a0174113822b13360aec08480bb042e0dac78986b1070a0d1c4dc86a5086a10ec73a80ed132d0cae4da805d0abe15c44c7899b0e9e0aec1b5838508a20e9c01d899b048a094c112822b006a26bc06680c1012a03bc0aa8e730d5d0aee4cd874f131e09441228253135201246b6868f1c36085c4c98035135e0334703834f01821cfa10bc03b00ba042405d8d591e26114416389b8841f18843d88948840701742b7855f04a209141aa85a90936127a02ec2450abe15142d2853d0aca150c02e81c30ade08641c0818d091612820c6c229044a00dc0c341439d52353c743405d8a86151402e80370286063423e82bb048a157c2d2824f0ad614f430a85650da209441148253044e263c4e282030c9e081c10b81b90daa07cc47888f50c5623ca101c6d1138a093c2b5853d0c2a14ac2af8251048a094c101820f03c607642fa86d5134a07cc2e58711123a12bc46942bb86d2050e122855f0a8a1694127856b0a7a18542a18a610702050c1a98a3e82871a740a186410c560e0c4ac41438426243202ec251048a069c2a1855f0ade122c2a285a5049e15ac29e86150aca1b4402e84a1006a09142b8825306fa0d5419583b901960efc51f8a0f098e28ba02ec55f0ade122c128824f04a60cd419b837d06ee0d546f7804905361114703805700ba050c15d8a5508fe28520c6c037031a083c1e046d18a7a093c1298251048a150c3cd86d08e23143c48d89190e2a187c388479b86d227020c6c03703190ef62218317016a185c2b483bc8f2b12143f647678ece227c45a84c311891d9e3b38897097e22723b3c4c5098222ca3a8c79b0f3e0f543d246c39b5a03120e0c1c108111aee59d81f318a118d61858616897b044c25e8aa1151603c455a462381ee1faa25ec4bd0f2a29fa25ec10901ee29f20c2c18515550d7e1af842289771d6401144b98c6a188c46444a3894612e425e8ea0897322fc26288988947128c45844ad8c52232a252c8b71172187c45d42b58ec61d441b082b509fa238c3b342a783b2216a0c5c49f0316359c6c440c5818a1b0c15384ad098a239a15cc2b9094a226c253889c894b130446042b9913e231425588c2856b0ae43d387c1056a1d9a062c6c3054e260c25888ea811b023406244a3912e12ec45a44a1894a128425184bd097223a2250c4a1095a12c447244a191c213144bf40e58d76039224fc4a1093e2604420897e91c713a400c4117822e26744db810f134d045e08b8a210216281a08bc10d022e27ea397c5b91ed50216014839501091ca62cf88de8a3b22043394517825a1ca4397421f9aa61abc10f431586ba113c28b851d062a11a430a48db89b20d8a110c1311dbe088410f41518076054246ccf810fe20ea41ae8e7691a3065433948bd86d20062457c4ab1abd22b61fa883e813f010c04f45a38b4635cc2be84f8835b07e40d648ab82b21ac437c840a90fb3bf413b83b5071603b2439c5bb0c25152e01b8161107a076426f84dd1bf622842b9858f031d10b62168c010a962cba438c4d5037905f6015804a82ef05f4002817690a3170c171484d83e61a7a3efc34d0fbd212e2ac8d8c82d311cc0b447df83421f7a31dc02b0c752116146809a908312ac47244a19082211447184a111cd211625d84af12f9210626084a70966238241fc36b06c51fb67958eea8fc70e741d28eb28fbb3cac7ad47118e2213aa051c0a300991ab607b86ac8f0b00d478583348e1f009c718442f9d5a35444a6442b88ca0b1e1b68384856f0b1c15b891e885318ac31788ea85770aec3f687dd085e1de215dc4290fc610ac3c242a985520b0c15d89208c6f18843878637128520be124825b01991ad606086b48997132c3754807821a04145eb46218bfe1882052c0370149101e0148406900701c478b475f82161d7a2a4c3f71de50c0e2a08302871b0dd42a4426589b60992058c0b107191ffe02b8ef68ffb063449147fb86ba3c623fcc5bb06c51fbe336867a8f8b0d3c4034701825a171a00ccd0118ce006467c8ae716e6009c1a78e310aaa1c8433981950fdd15ee015870080332b9c3f78d0118ce030400c835506d611947028385018e14ac2a2814706a61f1200ccc671a0228a4513872115ce2dcc77f80ef0af6006435147f781761e823fac6fd08391fce25780528fe3010c3048375013f149428f81ed091a027a3f7c3671a111fae096888e8fcf00ac7988eb88fcb15b424547e18a3e098c72747218e42))) (q (ReplayFast.packedGroup 6 0x2ab23a9c1c51c411b7e36f87528f7721440df418589aa06123dccd4d035910ee2f4843a8f271e4c7908d4c8f6719f465447b18c12066a3d3c3f10732213a3cfc3ef1ead1e6e24385008f330da4638479386ea17520cbc1971b591e262688362848f015c1ff8f228117162c72440878116000c04340a9848e02a40a0419d8c4a17c4207419983320674011461b84aa011c30d47619c9e1fe430b46c38d8612d23afc36d07f6073a3a7c05906da11941b186ff1c161fea3a1c36b06aa0d1c3c483448e8339b419a47378cd60db432c404f804e013a32bcc7b1a6204c45c446438cae2c12317cc7b01762fa2313c3211596071456d45279976123c6574307860e0a72202c1310c850b0e0f38404856f0b0c15b44798c5e189a1b9c3ef08f107be1b781ee808f0dcc023430b8616149a004c0290011189e29586268e37042476946c188ce1b020a9c0f102a5055e08781568e2b04dc0c547118b1216e416d85f485cb0b946b7470b862e365a06bc6a50d7a035a377c5ef045919266aa86e30c911b7601388788dab0af472b871a8da300ac2e346b583e62b7234ec00b02e91a3e1fc88da8197094c12280ca8cb30fbc1cf8399039d193e2ae86dc8657133c1b7832a8c330edc3c983b88b9704cc578422b8ae2125a08ac1150456042c0878107151515c61b7819b833636b428f449d887e0cd223ac59f08c2255a1f1c49b093a11d430883750a490f5e3e2834f0c321bb208ac323045629fc08a8ab4861f20d41eb83e3122108ae11588070ae22b8a115c323155d0386070830f045517261f784208b6f007400880948337147c0cd85248b4b255446b84ab12a515c6084810f1509073e12181ce8adf0e6c1d18e2a878309540a041c18be207021a1c86d078237ea0e0c409068607022b5cd731af20cda2b2c4d503c2102203cc04900f114a62cd85990689129e3cc81328943167c22b83ea81f3041407c818a893f14dc7b342d989220b6213ace411c69091e12582470281023613a808c892b00d41d08658887f3cac3a6443b87de119c360841c886f133c29a85a2810b01ac042442987f6039a182cb6d060a340c2148ae0860b2b84182854311790c1621d8ccd086e328c45e80590a06287450d866f09aa077427e870719ea0dac1aa801b107e0c1478685b2887710a46818b6d0286328c21bcae1086e0d5467a81330dda1a4c7438d65199a07b40ef88bc886f2b8474e88bc885310dc2148ca31d0222f221bc8bd06aa33d41a5802706de14f474084cf16da328c0d0804e885306840138b6d18c200ec21b872103ae24ac34683510cee33d41b3817d19fa1f3c21444378a7a10ac21b414f8722053a21bc36719f910a605d8bd4830b16cc27e414d829a061455643c5878a2532200c94d026e01ac78d430d861a3ae21e0c0730066047c11a839b01390dde1b683f706c50d6e1b38c4a86870d747678efa808f011c24a8348865714d4292430d8d120182178c363060a1002133c3250cb907562678537060106461cf81908317062c60283691529062e0c5836b17fe075460382670e0e2fe2133c18b06d62ffc59581d5180e099c6f58132857711f418f42679d0e35941338bfa8317062c1bf8b2b152a0754603854313d627a474e8bf902862fec02c84d503ba0c341b184fd090212142db85730e0e0e241c58bff10ae003c1a3418b952a009c0ea8c070a860e141aa8bff12c61c1c0cf8bf903ca3bb401b848700da062a0eace8117f2068401581d5099e0dbc2a182bb06aa2ffc595804f807a05e402742bb952a0754267853d0576300c70283010b4e2e840908bfd181230042d181110b3e22d215dc367152907561a98c00832700d419b85490f2905360c981d502990ace1ba85331c4502de05b852884570b7c79a422990e6373427e422783423122112c06b05810636234838481ab3b640aa40c5842e01742b7855f04a20914114857104a6089411580cd018a126c2b2836b06aa0e1422880d5002e004402b8361068e215c3d5842b08d210e41d38525012a07b4100820501de061c11340d580ba15bc12880c509360dac1aa83850aca157c12285a901aa0d1c70387ab086a00dc73281a7091612d206ac05d0ade0944062849b06d60d541c284510aca094c12280cd042e157c2b882250456003c42b833501aa122c73284cf081a0e9c04a80ef031a3b342348437024a14940f381ed044f0d9c1298245019a157c2d48a3704a209140d3805d044a274c50289f31426294c49b80c1034210a4385418d86ce0cac51b40d58ade0944062849b001e215c1a1803900ba0dac1aa838508a215942af82450b52085c05280d5031a078c10882bb1c0a10ac2d384150e6e089c4e78a0114763e5c3a18126844f15ac127861700ba1eec4ef8a0914b61d7c77f40d5814a15bc12880c50936003c42b834300ba0dac1aa83850aca085c2b5824f033e085410680d5044e185c23582ba844f01741c2855f048a16a4113822506b60aec20b82f105660d4c50d435b8576017411382250b4e105c20a82f105661ee40a3432b93a6281477f8a4a85770da43b040d5814a11441298245019a157c2d4805d0ad615c41138225045610ac23483a70be6025420d80ef024a0b74095843f01aa1eec1a986b51411035602e8a3f0e8229242e4820e818b157c12285a900ba15bc2b5825101aa0dac1aa80c5068a) (q (ReplayFast.packedGroup 6 0x140c3e7874306aa29fc06383a9003602fc73080290b8e19cc33c812b1aaa1bc403081ed03e62ab474d8ab90a5a21942a28213157a06e425083111e8e2ada2fdcd99094e1c1c3768a7f15561a4c6b68d571e3a04ac0f685fb155a08dc55c883d0eb614b41ac8ab70a1a11942ff8e16894f00f4253437186e23bc2305c7d90c151c2e3858444912f0db40b847ef8b3e133219dcd99067629d2266c1a108fe01443f784cc8f831f0442684c714d11f062638abe8bf707b40f987c0897302f42fd43e383f60f8c25c487794e62c1c577884d15a921c63718902820f2b7c0838a868aa7095c2a9428f872a23ea0d6c1db051e06b2435c02f120921463fc8a6e8ffb388455647f995be2b043a98ad08fcb362475d8e888d9b1b34045472f94ca07cc54c408f806a023c1994449889611241fb83f90e5d1a5e014869700a51dae304876b02020d741a08e768a77077c1fc82d889ff13fc06080bf178113fe5f580bb18f9119e1fa811b0ff10c261f7837510f2119c3cf86d70a7618241d983ad027613fc18445418bca150429b43098612197a310c1c90c4102061cf808108451f8e05d80c1178d1f8634781df05b1035e07a812d1dae035c34547cd825a3b6c78147bb818221423cdc6771d811e3605f857a8f1321ac421850910c91db613b87cd076d02be79f864b03ee02ba3aecb57038e2d92057c0af028116ce26a83a1047600842a585b28eb71c54400474f87421e5a398ca7712122a3a397cdef11411b6e6fd87fc85b322846fd83a505b237fa181c2c30606121475a453789aa14da366c371048518ce2948636847700d47098731047602721f2c5c107c918be3198ab88c5318bc06086288507083410882828c6f121431b42a1853a17041504549812e1cc46de41939192064c3c48dfe840f0e741db40cf819e13820efc39d0a91057e0ee84d5006e121c0ef815f040e3b4231bceb5113918ce0608afc8c633a4424387e28bbb077443843e58b860d8a041c22f0222020a1e7c5dd09f90a661f283cf053118b61a6869e81670d447be4033806608da02fc71500bd00ce1fa80570066046c40180b2860f0c1c470425184a609444af462b8696228a314c0bf177d054e05d81528c4f095c14e43cd8aba1f9214cc3cd110903ae14c80ea8c431af40ae889711ea06ca1f2c94f10ee0f944ba42d99c520b62309c3671a71182e067808a8bf705ec36d45f78bf61e3473345ad818a0794734848711963aca2a8c48509f108ee243823a864315441908ae886370c6c2e688aa8b3721cc30985bd06c507060f381c0861f0d9c64240919d160244438426b861e09aa157c62d055e166c32086311311166e157862d128618a449f458783ca1e6a150c9111c4e362a081c2a1020515d61ab87e08ab70fbc3a74551854a189a17dc0f30a2d070617d81c0856f165c15b408b8b36022a2a5c35d0f750c8e3668322897314ec2d6407587ee01d216ac2d50e5d0a7e2a8829e845711bc11541c1823e07021f1c25507c512de3b6854a862b0d6418a43af84aa012203ac075075d12b62ad85670bed12961318761033509ae41b826b121d11e655480f9175d118e3b2875b07ba1cca1e8c01308c50a0632f86630c160a02081cee70206362a174c4a5097212b446340eb80e20ba4075431380e2039a17cc7330eca0f443ae42f7862e0c4c29242b78b0e369a073c2e901cd0abe3168d8712ee18ac49c42a991320aa426085748553231425b88be81570aa405582b7124a0abc496420f8c42083c31b84790c66251a154c319055202aa138c2f905ee09c46d2491580760c32488c5c30539243605d803b0f51242e33b834b1cc1241e2428e40920b00b45e246af8d621abc3528d551bd123ee05e83e6844b117405e82248dbf0d9c68a4089845e0444044469d9b5a0402202c45d080900c60ae81c5045e00c436f42bf81f20afc58d40898d3a02222f5c3a10339163e120858f0bd6108a47ac0671ea91c5609887148b5f010c2d740fb81f61f5a479c0b7077516be2d78e9691e30d2c71248e9906624341ee890a91cf395c3b746078c1e181c23648e580ae3802471c6471ec9227e4bb837f12c9227602b8f109133227444c84b3113d098e12a8dad04c50bae2438d6683d3133c0f4815e82c7015c03880c5006e078c11a82eb02c6120c7ba48e19dce19822dfc3a10b7d16ce2d9842291af04340828bee8b7f078c2df410b8216235a46dc10d020a2fc2175c4fb1bfe0baa46bc10517b9234e05883be87470e8c77d45bf8472047c11a85be90830e847208f4306c514ce2998840813f183c04f48cb87323a42464c4d31e51230e1c583b4918313540f08928917b0ca420e47b58dae1e7c09583a90f6a35b245dc3f51c3122e65e48ca5197e22e46074807900e04a245cc3fb0ca102ce0598140916f08bc0888086893b00d424e48b58ce63982159c4cf05651ede3db8964916302ec44dc0290f41102626a84090309225e0188f4a8f630dd43d8468f86ea1a3a43cc25f04b204ec706485b81762a22428c0bb163d21062678e94906b19d402a8086900f076c148896c8ff702c4076417b801605ea3fcc07110061ffa3f6c3751f1e382a3f5cebf0fab1924339453783ba13f2149c53705251f4e02187d28ba3078c2e8429383ce17747b341bd852606f20c1c1830135065e0cb85228fa707cc6be47c183be) (ReplayFast.packedGroup 6 0x150c0c789b30b59063e28181830a860d4c28580291d9226542d64065800a150c1f7836d08ca382c2d64005800a019453a8a770a06063c0c18a6e831f14b4538835308b2030401e8d9d0a1a1ba4300870514f612a42a2846b14ca21fc3a780c680cb001453880c10a06063c03241af88c20b820c7ca7106a611941b680c106aa00dc2cd842b0036067c2a282131eee11d453d406594ee14b4232836d07de29c44c7850314de123c28685ff00463d1c22280b5077215a42b684e1092e0d8c6f28744800b00142818065030626cc4d7836b0a060d5401b87cf10ae10ac00d80c7151219642a2820b0432084c7bb80bb15a607cc4218823098a211a032c065000a140c0c1c36b06aa394c01b874310ae120c1c380e1876e023612d84991be50196002850306aa394c01b87cf0e86215c062842b0906031c366852b0a8a082c1a980c10b42210c23086b4800b00140328aed1e120c32032c00500760d4c0708183031e0d4c070803b0a06394c01b8e050666023464780c7028a01940d783c70a8a11646c785a48307001407081d9030506be25c8af08307058402c83531cd2394c01b8e050666031447980c70732060c1e3840d06f60d8c71789ab094e26520c1c06d1b1e387a070c42b0416017423283530a06381401180c7011a03044214005818a00dc1a5800513662bf4576852d1b32213434f8f090a1a1bb456981ed151217fc349805902c212dc41e83a103ae20041f88e9f06b22bec09580b708ca1122002c34b007600140708183031f11ac03281f315a2244c56b4183807602340c1806580ca14bc2968b1080cb0194247862d0fa62b620c1c03b0a8a018434686770d960cec5798af11d7e14b40988459150e23343a7813c81c300dc281805902c223cc1bf80e08157397410780ab028d038601b80e1030615ac102816103b2016401b8ed11c3e0ca41df80a71d89060e0fb81d90a8a08141048e1f00da3a32070c16103b239a4153883d09be3a2c1ae80e10306063c194841d083e0b7c2fa418f806e21b4162818f1d261c44142418383b200dc7688e1f06521c4420e40e18a8a038410a8f7281c305840ec84df054e00dc7348ed11c3e08742e883291b6e1e5c7b54005806e0d2c01d850308ca008c046800501c206bc1d480b11afe0c2c1d0818310d903862328545042a03847b9430b8076018434686770d963afc7c08a86835f11941b683ef088a111c38583170b2218541d085bb018e0d8c18580570aa604ea002c34b08ca02341b6803b00c21a2c34686bd0cee1b2c1e583a91f022bcc5688e4d1d7e001454381af0b7e1bca1e5c3ef088a03862ff80e086171eb43d783cb0e710386030868d0cee1a4438c85110a2603042558052811b07cc56884a711c22a0c376874f0d263c0c397402388ca0db41f78e0b006e39a402c81d902c2073c32c873700ea0b142c880e103ee07d40d180491c3e008c036808d11a503861b6824308ca0fbc70582a701c20b7c70b8e5d0c1a0c2c2a281a30b551fd609887f880cb2b445788af703e604c47318f0700c9052e0a585fa861b3814544414b861a052c5388a690f8229bc060854314e20d4c1b583550f9e0e14063846b10ca14bc53d47c1818215ea186c14b0a861fd456187c1005600ec0d0830d15f6075c34686770f9e216c025430d807639ec2158ad3069607cc18647fb8f42171c3fcc12d15451fd60a587f50a8619243fc80c106d6150c28183550f9e1d0c1c280c708d6180c0d083530f12081441347f98f9e1902324c3550855142e06085030f423b0c2e38af10ce604ac0968d550dc619245518d571e3a0cfc11b8ad70a16031c2a081dd0452221a3fac0c106a61fd410d802b0f4215ec57847f581820db42328171098e00ac76185c70cea19cc09686bd032a2a742c987f8898f2b044638abe8297052c5348a7714e203043fa8a7508b2131c1a9852d06aa1f3c06385a0898f131c53747f594e2030453884c703420d4c537859b88ca0d543e782c7018e086441345218e8e166c443414b829614845618afb0076068401581d712561a341a586771c0a216c0be45218a42052c06083550f9e031c320802b06a61e8458581a10a5a209c10c88648c8303045638a810b970d4c44d42318a8a08c2290c14b0a41086e45f821a8a4300ec3e0835304360304015804d0f4219cc37185ca843723d4560414b8a4211941aa87cf058e031c10d82190a8a052c5618afd15122c040d0847f017620ac41288291ae61904416414b818e1fd41a980c7018200ac43088550296171a3facacd06a6030443a45218a421f06561870715d9148610b846506da0fbc28185210f820d4c060802b1d86171c339812b025a220470b8447153a0c443fd47ef80561fba3e0c8bf0f81148610b803b08ca0db41f7854508560d2c3e085210056393433988810a5a2bca290c36d08ca085c2a2842b06961f0401d87f515e6030401585c71ad611fc266812d0cea167454e80550d6e14843a78adf03a62a1a3fac36d08ca10ac1a587c1007606543398d6a8f830fbc7058ac115923c243e08a810dfe19643fa886c91f711942e448f592262b1a470c34d1b31232e2a18564897318b458541d383a612e2463cd991bd63c72462c34f15e122fe1a78ac08e171c2c22348b5832a22d22fdc5fb156922661a98af88bf72acc1a98a67156617ec558836b0076))))) (q (q (q (ReplayFast.packedGroup 6 0x2b441f3c3ad0e8506d60f382010252202440981f30e5e142456b85b51dce205a005c005018211742d0803b152e2a0455f80290f5204240f98ac701aa01841fd812b0d16015435e871b00ce002c0da80ec875f150c10b80c100b213540ee866f0a6e17141d7802b0792265428b83530ae90f2622e80c100760e5408488ab08160c6437b86fb1aaa19dc030865502f90ebe4cf85170c810a7e0f9828d80c21a34121c67706a63b0a0ecc04900be057c74e8aad06960d544638ab08093001420183e707d218bc55c89bf137a11742d08aa500ae0d4c0ec81630032043c77f80d5161604ac1b683fb0092077c16e836306aa17040facdfb1ca507662818453151e3c2457941cf9afe08e20dbc1630792097c12680cc814f015c05388e4809301c402b80370a060db41fd8363009204e416e81b70542239412b83ae82730fec095813901aa03bc3ff41a387f6151c16e404987f60db403880370a0607640b086a9053e23940d1825f04ba01220d1c36d0dfe090c0ec84c5006e073c6ff80750092068c41781f51c3e157c2958097043a1c74234828c87cf001402f80c108ba16842b0850307d22b241a9870707ce2bca238ce2f0c310f9e1b580c1006a0d5442b8743066a0e441ce83a91cda0f9c23784710dea37cc33e86191d8600ac54b45a181ee1f322bac7a1151915b601d8af70fd62a4a2b0c0c7000a017c22e80c106a600ec295855f0ac20dac2968a8f06aa1ea42978385161611a458845618a5a2b243838af28abf14ac432837f10fd14ae29583810b411566094811510160dfc4064557954611a4554455383ca18c2121c36d0485145e1b683770f29114e22981828a270e54042869b0815144666e8c9d0f1a2f42286c0370bed03ae2b080ea81130744044429980523d22147c45d051d03fe1a5829881b703fc06d42478ad2091a153c355054d142e1ae8574898b157c26241e98a6a07a226fc36f1e7513361fe884e89972ea402b80f91bc603c4551813114c90226016808884eb0e7c13a42478ac2091a058c0b11dd113162ab855d0ab20e9445044b99af235cc16240a7814e0122257c6dd03e60da46754497877e02c404d4453806e0d543a188571ca60eb424483a687d30d94002405f87d2017c2298367092d12ae26a866f03ba1f9224bc44b06b600bc5028a071902125c0d0835300b2135438388a318da1c543378f0f107d129e1b583550e86215c19a83870c65114e1f480051556102455b8503005606841a9845315620dac1aa801b122a07b40f98e9b1559114e2a18453133626743e2848f0af623f437286eb02561c5437c86bd0cda129c7878f5b0cde070c3fe44a7817e29fc1a981a10a86351c32880ef155e1d4c556866f0a6e11f42e284c907ba102a24bc14318b5112e1b3844986d2320a204c36515710fa61f4805f06b60d9c5028a0702861c1c1b48c5b18da320c02c866f09aa3cac41f43e9800a2aac1a981a106ca2ae42a183e9157a14bc2cf840915620d5446e8d8312c91026470848f09950fa614483550e0e2ac2103c0b7040d0f4e24283a51c250f2e1a983cb005e050c3818cd8879732c44638c9887370d4c1cd83690e0e347a1cdcbc9094e32c2186c83500a10c2e01d83531ad50b2e335839b0ab5017e18584030bf60c343e785031c0a21b4647834b004e00ec16581431ad61c1c0d0867318ae228c6aa8897025631bc11b805e8597150c2818c47118e311444b81dd0a82313411482cb18a50c3620185fb0f9e0c343838798878f009c2e3417b817e0cec041890b0d05020e0e8833b0d0e1a0c35c8699116e053c0bd8082862f0774204430b862e0c2c1e380c5080617ec2a189e102861c1c5d98bb700b21354337853706d6120474243c786160c5c20185fb0a06150c01d814306a606843838d6b017e19d436e868103da0cec06383c70be2232c0f3830118ae09bc1aa859b046221cc3c443c798be31541b5835500363a6a19dc02f12010c2e19d8403061617ea19dc317080617ec19d802f0076050c1a981a10e0e35ac05f83690b8e19cc6388c5d025635542cd8f3f00be321a19dc02f00760d4c6b583690cea00640d2868111fd020e0178082862f100c2fd850317620d4c05f84a70dba311c0f686bb06aa0dac622801b1d360c361b48c4e86170da45df42e190260e0440542ad81823c1415683d30f9906ee22c8516829739e40994065869e129a002c00514e601940a5815f1d3a226456a8355118e2bba0a5c005160a019457c8a730bf6140c0a58b0303063c9c577414b800a14b40328a73136a2be42fd8503006e226401d80c102961d0c1aa88570752394c1c884830d9a2b540f980610d221a3438c86770dce143c02984af07d1052e0028af914e601942968899006e0db44db850315de21dc470862d094e14340ec81610dda07b454585ff0d2606ec25b880106ba0e74095833306fe112a032c005158a01940028a730bf60b84581814b15f10b861b6854315f2140c060857b113200ec6b58aef0cf20d543a186f105120e141d48b0908a2167c1f54065800a29cc03285fa854f0dac1a487c7001e215a142c91315dd086633b819f02f901965628af900ca2c0c0a5c131113203043684065960a14b45628af906da226401d80c1005615ec2668aef0b3e2c242a2846902dd00162fd814b00ca2644002818f8a8616b2032c065000a) (q (ReplayFast.packedGroup 6 0x30400580c50092008408980af016e232c0ed86cf021a0fbc232836d1c1619642c887370dfe0b7c37e8331066e0d2c00a87550db902de05780490042044c06380c500b200cc060800b02420e5c05b8eff06ae0fc41f78097027a19bc24084851d46201409689f6815f008406283f5016e047432580af00ee156a05bc0490042044c06380c5006603040058503016e07742a18541112e1134114835306f21b740f68788816f009c01d8019012e0db42328e0b0cb2164437f86fd0662233c1a580b70a3a3b0a089c0330182002c01385031c0a1f3c1a58ec30dba1e842e3867303da04ac09686e3046e044c26a81dd0a86150444b84fd0bba1f441888c431196176c2d984191ed60aba089c1331855043677f8bf3055a30fa057c0af0d29025e01d81a500323bfc5f9817b1989008601980c10016140c01080c7021a025c0898123029607dc26a85430956088c161821d1026204430a8505102d052e00581230226031c0df8032812f04340ed8021018a00cc060800b0a060a4404b81f7029623020fbc00b06ce0e6a04bc36b06aa006c04780971ec5043601080c70066030400581290646043400583230066030406381290a060d4c1b386dd05c20e6c28384ab102106fe060810d86aa038e1a9880a81ab0d9c61d40d381820f1c06a834f08ba347a05bcbe102f632ca010c0c500660304005802700f600d405b82a501a600841a5835506ce1e842e3812b025a22e42bd8c268043031401a80b701a6076c02c80330182002c2818333066a162c1ce87830fca038c0df8543043a008478580f3021a27d20dfc58b0f0639b423986c5029707b408bc3530db9038e02c836b0e86006c41f8df30d8a0edc21a820b058d02de02480c500b200cc060800b004e038c1c98eff016e0d2c1b385c7025a30ec4fa8c3909aa039628b866e816f140c01a804901c602dc005839300b2009c0198333066a162c3c180210032212c736847305c6070c15e867f0d06355433b8f030aaa30aa05bc0c500b20dac1aa874310ae14a400d8335016e0e1c2c58e2f076e20fc21a854b04260b1a071c049006a031402c80330182002c013850300e2023c072834b06ce3b0c36e867303da1b8c07584d50cde1774194823b06f2038c1b140eb8266347a072c503018a00d4024808f00b20ccc19a858b073a1e0c0728481004203bc08b80eb0f0900862a18035066a0314005802700663bfc01083671462145c68e40e58016009c01986a31dfe039408cc14b0aa9023e02c836b06aa1d0c42b852900360cd405b83870b1611c2010c0c1069e0084459808f10c903966918a350ebd034e0ed80711ea6174c27d811905220d741fe81f701ca034c0df825f0cc90a7e22e85a0837b076c0de418d8a8a0632146c42907f6201a13fc0590cde13bc29b426f820a178a12cc367001508760f383ce84330d541b5852906620cd47a7840d002220fa0f2c3671a3d06e619787d90c7a24cc25a4097837e146c0dc405f86aa215c30583348067017c0628097006607940af8e9d0a860d2c1aa863113f2231c4fe40338066112c0054033812e38141a587cf001600cc1b48c5d118e31c2019c0971c0a0d2c3e7805f018a140c0b080230066062c024816d98e216bc64340978016017c04b854302da07662c384871d2207942d6831f0e1a105412682590b2a165c5058327055d025e005805f012e05b61b3816c812f002c04b80c700be009c281835304322ecc0ec80bf06d60d540c185c71ca61cfc1b884650256120c27085bb1c2d08660f983690c521b720eccbb300ca315a0b6c50308a62eec0328c6c812f002c02f8027018a140c043802300920256643862907ae31c2043c03706d60d540c188570a521962024c369001500861a787d50aa9002e024821703b20304002845d0a86002c0f2815f1d3a161c1a58355004218c44d588c7134500860028403018e15642af85e70a5e15b2005c0490a8600140ec80c108ba168410b803b001600d4010808700560254146802b000a030422e85a103e61cbc4d1805706a61c1c3d08ad115ae0dac3ee8192812b01240ec8217000a030422e85a1001600d42818021010e150c20181e7012a0dac1aa874310ae0e14294833504020ea41c384f702a218dc092806f1536155c39785cd1151025601580c106a63b0c33a86bd0af62142043c503152e0d4c25384c6804300d41e98543018211742d082170076016426a866f0a6e1204043802b004209f404b80ef012a05b20dac36b113905b60ee85dd043a352471c82d504be0c4a04bc02b0a8614dc2e2845d018200ec10c85430a6e171433781dd09aa17740b6821d0722352416a833304be0de444e4021805619bc24085430a6e100c10b803b036a008404ac1ed0519008607780350bba3a6c2dc8021012a025c16d81171bfd06d601585430a6e171401a845d018200ec0da821983da0184345868d0df219dc20588f11d8506d62a185370b8a077401a85dd1d3600840b683910666026c04b837904fe038c226416d9156102c18c86fb04320872043c99f152e145c44e836b0435002e024800503b200ec1d7800b0056021c14f8a82810f031c0248543000a0764060845d0b42100c10b803b072a1ea408480d5025606d41e485c504de14041f481f300c21a2c34680550d7a19dc0438e2102da05f21f4c50315322b5c4d186370e0e) (ReplayFast.packedGroup 6 0xea40c486c30db60f4419483f7071d026e1b28039034a03040e788990296032456a84c5006a00ec4db853d06de085c0aa8ae303a62bbc04f80d70a1a2a8403883fb1dc604e41ce838f08a2118404d81a3161201b4221865a82ab00e40d283650182073c44c814b007626dc29e836f042e024c0b181e315de2a8404f81b71e060554230868d16121b2c46c414b936e085c56281f70056052c3808aa0839f0d9401c80c1151600a40e78b0311321e820e7c03906ca2a2c06380c1034a14f41b781cf158a226478286bf154219cc02b83fb0d1e077c228815503c615620efc2c711020d54577415588a211a40aa41cf951600a401d88991ad6068423f8f050cea2a8435b8f210db22b520dbc1e30a7a0dbc04f81550c1211a419287f10cc20d742ce84450752045a04fc4d9013d05562af803702aa0dfc2738837091213a42f9888282ab0b1c199883311f213a44344003825a03dc160815500061e6c359409386de0d540ef81f70a520b640db81e3046a024c3f0853b0c1e03bc00f85b71bca073c22741398a7a0dbc02b808f00e204e434784d7071a0b746ff8ee7053a384c12a81fb0d39074e0fb816100de024a0d7c1f7098a078c01a853d06de0d543968529070a0cd41ce846d09060b642ec83250c0e099c20d8d8f0b8608e400f8f228357030429e836f03ee086c1a9802b0f423b0c0d0847f15e219d433986b7124e1b6426d8ad6834b002c1b28b06826b11740058b0d0262054447e83a90e862bd2071c47f03a502c608280b0807300e4069c353012f04b43e440398072034c1b4835301c614f4062836f004e3b0c33a86730d02025c23283ef032a1f0c6158cdd02d21d3c0d28019021b072c3b74097804e3b0c33986e31aaa03043d08d2314ae30fc4938d6d1f02015c26c84d702560ea413a82370f4e2284377809681c7002c69380c1004e1e8476188d11a85034e069803881ab0fd402b856f0f2d034e1b58369018a1f3c1aa80c70c5208c429480d30a7a10ac1c282a70922038c02b8191066600dc06a809681c71b3c77f8c3e81ab015c1fa811d0322020438f40d3801635141a9802708c21e8443084651a8500e601c812d01e60da406980c506d2082c07980d106aa03540fb809306ce3bfc69c40938e5a0dbc29e835501260e1206ac0f301a2031c314812301c500e61b4820b06de031406a8213019200e41a9822103ca0fec0d780c711ae18a4013855506ce043436e81350cea19cc33c80190d02220470d876f08a211a40ac81ab0abe34fc25c86390c7e214c40a82df111106be10580c9036e00643518135804e15540868675039604d201cc03704160dbc1aa816110ae235c314805f07220d1c01c8edf004e0d4c76183670cf234e4378877b035e34fa109c369018a082c29e82290426235c1a982211e42009c76183670445084e10582130442029c0a583a50b32093412e85630b2a0982114c369041607dc31488d7018e082c1b7853d06aa0e1422883530ab209941b3822917dd07de1aa872d006a0e740fb8334845300b476182238c86239a110c1e51226184a109c34f03c9082e00583671a79024e3bd839d0192131401a852905b238a43038525040a08043f0801f030e08e404981030bf20ad20fbc58b06de14f41c280c50a5239b4714846f0a3e0a9c21c834483eb002c22c8913185a030417d41db801606fe1b38d3a82d3015c08e84650cd61fb43bf40af97ea02bc66340cf8fb2033a0b0c4c506de0d5439682470a520e7416c414b80ae029c737868f09ae37fa024c0350091029e709803500e23c8473784d70916163404d882f02d2029a024c3a1092a01243124117867a1ba437883ea8227125470c862481d7125423340e986ce102205bc38305d100061ca8109017a1ea400080b1817a0882054c05909aa20fa047c36d1ac101262c18237078601c408d8297059602a2019c403000900862a182ba8017002c01980c10226023c02480330182002c013802106a63b0c2e38673025a1b8c09980b1182a0d5474e8369183502c601385c702561e84062850300ae0fd41b480b108ca0db47068f47088e0d8c2dd80b7031e337205bc355075a07d2058c18319b5023e02480330182002c013802106a60d9c76186730dc604cc66c83551d3a12ba024c02102c2016401980c10016009c28180c5006e057c0248087004623cc1a98ec30dba1e842e3867303da04b43718133185228cc3d384b6809300cc060800b004e0084281804906a60d9c76186dd0f42171c33981ed025a1b8c4fa8c39026612dc1f38c26809300840af8037018a00cc00580270a06023c1a983671d8619cc371836901d5008605b800b006603040898021004e01240588c9d06a6150c76187a10ce6326c0ca842b06aa3252058c0b7001600cc06081130042009c05883530e0e06843d085c7025a30542cd8c188163012405b800b006603040898021004e00ec1fa835303421e842e3812b046e02c408e85fd01d201dc14a811708ca166c2c98510822f031450c8cf11e16150c2f640b1846e0fd408b846506da166c7a380b1088d045e390817b179d02de0058033018202dc089c1f3022d02de01080330182002c0138503016e0124086854304b20f2c1a9830b06d60d543a187a10cf20e141d48ce90de2114423483eb0b3e33ba086c36719d502de1b38c98815f020c39040218066))) (q (ReplayFast.packedGroup 6 0xcd41ce87ab0c6d010e0128049015e002c27f88db01ce06740218edf037d039e012804900021d0c3d5835506d614a43a1805f001e0d24073835d07fa3c3c30c88cf04b61f6424c40e786d60d543a1805f001e0d2413b852900ae20fc26984d10e46096c12482550c360edc0a0855d070e039c07685a9119e04a416982df09da19742368384815f002c09a8b06809300040d280af1d920122057c1a5004a0354005800109fe02bc005819f02161c3c52c41a584a6093c0a0854e8217067c02183f500ae068c0d2810b06f6164a085c00b02163b7c5fa8cc702f61c820d2c19f00860fd4005805706c611347a7826902160c8476f8bf50e420d4c38441a39d223a747a7837906c5067e0058d250b962f8a057c001004a0d5474e807709a60dac29483f50152002c27f80c701aa1d0c3d58f4f066609a4198800f015e0c8478584f1069204c41d8881907821c8a0cec3671a4102c6793800b17c621ac058418987ea015c22683630746067208ac8490aa20e9a012c11506ce000476684cf00ae0dbc1b183ff07fa0fd408a8189021e3bfc22e85351f1a26e444e84f90b8a067c4628af1124e19cc37b855508160094735419f8a6a133c27c8355119e06ac424411583120a9400084cf00ae0dbc1b183f507fa0ffc29a8f8d1d9a04545258b03113a009c6b381c3057a090c34141158002068c0d5811480c714d46aa866700c610cc0f685ff09bd06260cf8001099e015c1b7836307fa0ffc7668189006a06ac1a5835504a206bc0d28720835f0d9c48981a515bd06260cf8001099e015c1b7836307ea0ff41ff8ecd0a6a06ac1a583550346062468e802702f23b0a0d5c4cf06de14d47c680c50f09068e1a58355034606220d2c4cf06de14d47c682c303ce17b42858f670b0a3cba0d1c0c1004e1e820cfc001099e015c1b7836307ea3b340cf8001099e015c1b7836307fa14d47c680c5113a17b20cfc721022b045477f4189850a2c0a0aac00b02aa2a420b1c0c11009042646d8109160d05861bf8e0482ab002c09d80bd154e06ec586414b825a04c4620413b820a03c4553411b887a10e428c834481af0dfc1c088cc80ef015c456403986de22ea011c46507de38cc7a3400180ee000401c800b13822c3c06a846500760d4c08d83a10f9e1d3c1b98af5154e2ba40ca80d70ce62b6c65480231595046e00583531522031c014800b018211941b68ec30ce6065457a835510c208c42308b1281ab002c58680d51c0a1f3c1a5891315e903560058b0d152202f42e5409986de015c1fa811b046e0f0c401814104da097c2b780d50132103c2358710822f0dd43cf86d7016a04ec17b83e306c20c22056c59f0756045a03bc00100ee1c5c03b8001007202b43e7810715e6244c58540ad80ee00043e7807702960dbc0008039042e38144368113027a1fd40d581551cd2120c41780ad10de36b40b089ab15e2210422c837f0ef1058606089131ada26ec34688410cee1df43f9878082ab044c3fa83a11c0a00ec06081ab019210c41bf881f08b22a8c39080d715ad044e1d0836f07ea044a0a5c00100ee041e1f784650a7a0dbc1d0886d0e9e0dcc2c885850e4a041c3cf84450c1e3972083c0b502760ee41f1864e80ef000401c80c100ee2a3c29e835300521e8435f8b0b0ce610ac0ca835515e5029e40e8d7307b2208203bc35300ed027e09c810680ef00e406080c7000214f403b809f06aa10ac09e87f51035027e29e80390182031c000814b014e048404f87fb122600a4546409f86de119433585c9073e1b0404f85f482972a747828a86814f029c4898aa31e0a2a32053c33908ca10ec0ca86730182155435f8025152615ac04dc46110b101de29e805707ea01dc04d80a70c92041e1b7805707ea0d8c26c8e190a7a085c1aa83850a52064442b88cf001e00dc1e683470eda189c1db40e38a62157a053c36f06c6135c54389ab1352041c56f80c100521afc13a8eff0cea2bc402a86b708ca16440718ac11cd21a84392409b86de015c1fa836309ae136470c83390136085c48980a713762a3410d82750d7e228433988710999026e021836f06c6136429e84650fda085c3bf87b5032a38dc3398e5d066e009472640778a7a01dc04d813985de0dbc02b83f506c6135c1aa852904ea08b442b83310bde00dc1e6409b81362a1c060889b15e101de08e82ef06de015c1fa836309ae136470c853d0136244c4dd8a8d014e030413a80290c82171c450812b00ee17f2053c47f15ae07243ef409b85de05a2049c1f909b61b1423b864c80330d4c29887ee80073b6c6b640018072024c582809306a600e406089bd00162c3c22e8003154a000404d8b0b1dfe10140878af3035e006204dc057137e26f43478f21011e135c6ff872d014e058c09c400188ba03040018aa500ae002c58780c7151e1cc42af8109072a000433a867916161be470d86f10d1e023c2058d590d920a3c095863907520c541458b1081270d9401c81a5042e073c0498b031dfe075c34686cb0f8a2bbc0fb81af02c201ba049c1cf06ca00e4060803b136e069429e836f042e22640a580c9098a2b5404d880f105e21bc0498ae303a60a84577809f01ae14345508ee302720b741ce807508a2118471c82811611024e01a89b70a7a0dbc10b8093046a058c0f18aef1542027c781868d0cee1b2c0298f81033e) (q (ReplayFast.packedGroup 6 0x406280571d9a03ac23280230a7a382c1aa81690efe19ac077802f0ede0da4355402f8076000433f8683032a19dc7308bb6804b03140018353005e04f429e807103aa01d40128161012d0096000818b06a6000c06380250216048407c80bf085e10dc40a859f191501d61b784cf1f1a1f3c1aa8121070a010c1538219107e1244483407180020d4c0c5807106d205b2038c00103161f3c1b480fd177e1004643402f8006009c000836f02263a9c06384cf005e0da404a402f86de3a9c26784d70072015c1aa81390b4e14a413a88cf10ae35cc01b81eb029a23a2001c00106a6000c0118355156200ec29e807114fe065443681070ce6121c6b58aaa804714f421540038002008c0c5813d156e1c5400187cf06aa031c53f80bf1035008e000836f00ae266c4ce8ea709ae09d426784d9022629fc1fa8353005e1644335811d00e214e428a864f1cba233c0114071800200ec21583551cc22344558402f80022adc0898a7f06de3a9c267809f0f3a2ac2012c001177a16bc5db40038b5e2ac2000c02500e20004069800b154e01d458340018006000476483a110da01c4005802f07de16441b9836d02e6225c23284f709de05241908750805f000c012807100023b24702834b0f9e02bc005814b03ea331c0178604815f01c406a407581820a7a038c0030002133c29a836f1f1a01c405781ef07a600d41aa807507de0fdc1fc829b1e1615cc29a84cf09f20dbc7c680f50bda12b203ac00100060f4c0388535099e03d403a8d6710da13e41008da109bd01d600080af00e21d34062800301ea10dc00e81ef06aa00d41e984cf06de14d47c68481065215c4131860f1e161e3c03a80e701da08446a48dcf1ecd03b60ea841d04f20b9424b40e7800201c407a80af03de0d541de84371d0214d40128d9f01ce1cf40968d7f182606843c540e7877a1cf43bc878104f60f543ba40b18a3e0d0446a40af800201c40018025015e0fdc1fc837f035502be2348437006a02bc1bf8334815f1d3400b801d1ad200d423284cf06de14d47c6848106fe0ccc0628dff0526049403787630eca12fc25d40a7840a065a045c1991b5901c6000836f0a6a133c001808b03de0d54062809700e20b0c0f380ed1acd025e0f7835507a6133c1b785351f1a21b41d084811c8210742f281348117000c01a8001099e0dbc29a8f8d018a0dfc7028335066611b42408dff0c0e175c26f82011ecd01c600081ef0696009409e80e700de0494447845908ba30e404b8b02800702bc0128001024604842f88003009216441948543063d000e0128071015e03bc00584ff018e000409181210be204f40a585430602161c18f835906ba134c268808b033e02c41768002811703141aa8743103608c404580a68163002c0aa80b118822fd41378d24815f002c0388025022a02bc08180d386ce002c0698c3c822b04ec5d640af801601c427f80c70002009439980c5022a0db41f788fb06c617c40574115827a052c402410380162a9c5488225160d03b609a8f6680e300040128071024612f407680c701ea10dc08a84370205045629a84cf022a0e1c17c837682070314267836f0a6a3e342318363087e1f74198820106fe137c22083be81eb0dbc29a84cf05660a2430483550a3e08ac1008d6681db009409e8071097a048c063816301cf04b409887f506ce30e2038c001099e0dbc29a8f8d004a138c063810b086e01c41f7876908ca01246b4835506023a0406281210b1e172433580810bb60e6419480230ae6359c308847b04220a0c249873d1b3e0b4407a40718002009408580c7027a04a4090836f0a6a133c21b80710bb6039c0088103026a359c19b80ed082a139209ac19b04c63d92081c35510ae10540f740e786de133c1b181fd01ce0fc420883b5077d01c606284cf06de14d47c68f6709f214dc2408485020639041b1842306520844106873b00e21f2c0a382ab0ecd04a60ea8000821714d426785330bca11ac2d38329060215da07ac2f9028e03d423c40ed8a6a18d40ff84de81cf0dbc29a84cf06c607f428584110b6207ba038c75709961dc2021c75909961dca012c001004a010c0768057011e0db426883fb00e204a41b380ed006a015c000802501ce010c1b688c9011e134409a825100160fec038812907a629440858dff01de1524189413586aa1cb429480c51bfd04a646483d30016270c4e081930f1e37fc57a83a91d2202cc56581098f661bb2076c0e700860fec012800101da042400588db06ce042e1b6844d001633b46908353004e155433a86730d02220402d81c719860dfc74e4109804a010c1fd80e701da002c27f80c700020d541448057011e0db40058743075a04241b38a4e82131d0c1aa85290016134402f86331d6a003c4678581069224cc1b38d4106a612d4230852a81db00041b6800b09fe031c5838a9108ba04241ca802901da2bd41a785550abe19d433986790df2220470d840b08d21b2431c8b1281db002c2a18355160e2a441ca89c113861d0c1a9805f075a21742ac832f0bd9039e021800101ce225c2f540e780860fec00580250002015c063808f08ca164c0248355015e080c12840af86da119470588971e9e068c2c88173064213cc0a4826a8093150c2154043801600940008049015e010c07381db1e4e0672073c03506d60d5439685290e86) (ReplayFast.packedGroup 6 0x4ec1828f090aca335a0b1cf09195d05861b480b90002058204fc0e70172000404f834b00920da40b0cf091a31027e05d80e708ca0fbc1b680b900020da404f86dd1a3207cc44b8cd6829b30bc1468cde81cf0d9c07380011a29039e78480b9829a058408e81050002010407680b901cd05860a6816100021b7a0b0c11d008209bc00081611d9a03aa0b0c0011f0d0536082814d06da0fbc232816106a2027a0b0c07b018e0fbc0008d1b0176010468c874d03aa3b340aac1210e65053600080671a36019c01680011a660d443fb414b8ec61d6425f8764828302ec01d802d1aca1b74348868d0e3219dc02584c30962143a09dc1f31ac63aa2044c33b0d061a6433b86870d7206840e8822f1ad602240bb834b029d04760008068809f14d41b784cf009d0446000853506de133c0f482eb124e070c33f876f02220c12073c3671a51037e7a7830081b700041b480ea81ab0da469840c98002030a04cc00103e1019e045806700020dbc04c84cf03aa3a9c01c8305085a3e6404e876f0cfe35546a9875b19c2036c618409d83a21b4a04cc041000234c465c8c7b0076009c76a868d0cee06846b5804b06963814314408b8116000401d8067018a14f41b78099099e3e345618afb1566035457c802b121a3b540d08ad315121a2c495803506961adc1998385066a0e74236847d060618ec0e28ae081170004020808b012602640ea8ae115a62bec5598a9f05fa35443ad40998002010457e409386de3a9c2678afc80cf00040208e8115fa03b400080411d0200ec57e80c919c634c401b8c7b1daa1a2c352809318660bf4217854d060a2fa403382350742047c04e409380820004740865715fa290c01b80c506de015c753809909ae18a413a8db3078d01c61b784db00b207e429e85230a4a10f41c28355012611dc3c98e0e802b00e43e1836f0a7a17542de85cf04ca024c00a807080730dbc29e85d50c9a136c0fc83e10c3a016401c80df1a9a364c0b28e0f04ea126c00a885681bf14f41b784db0126039c06bc3550b4d02be0008d2903ae31da020c3690002035c057805909b63d8402040d781be035a06ac00115f22bec1b784db03f214f429285ff156604c406a81d681bf02bc045c03906de016400081f90a7a10b457d8ab3153e1934400868b0d4a06c406f8a89006a1f3c045886c815f0da405740f1873a0cca057c0af01af000402040af800202bc5618ad30392057455984e30a7a03c454480c70176035c57081eb045e20c475782410b1220e2078c7cf1e662bb206bc0010a7a035c54f80f11e0a01ac1a583c508562bea06bc001007614f44d7811d02d22bec0eb86210d1502be1b2813b06aa0d2c06b80af06ea138c0008ab315f22bb41f7809f020e2a2209dc0d7015e0dd409cc53d0709035e057800108ca2be2057c0af06de000410b853d070a26cc5698ab315f62be41a581d71cd2035c345874f074221b43528a9f09060bf47208ae1083a177c1a140d780022acc57d88b1151102be228836f006e000410b8ab315f62be40eb813108d61a2c3468b010d4a19dc29880af0696035c35f813d02262a22057c9b31c0a0ccc544819100ae02ba094c6e30165046e13c8844822b0314081810b83ce359a081c4cf1f1a227207ec68902f903b600080eb86ce34aa074c3511145039e2ea81f9035a06f430b40b98176009c01d87f70172049a06ac45512dd034e0f6832a817311441a581ee815f2bec55981b1153d027e28e86be812b0da45f4408586ca2bf2040c03506aa0dac39687430036081a03ec36f0a6a133c2524019817e0062001c353000501c672d885680c735e46b988ce80070e0c001402f88fe06840e487da80173a9c26b82748007115c72f4001801600040178abb0002000c005830f005f018c1a9802f0a6a133c1b78003000201c40bc8ca880e33a04040406380c6000c000807080c700bc29a836f06aa0e14031805903f2175429b85dd0236191c3634063800200bc1aa83530076000c04a81a11ad619d403e83670002000c017835306aa14d404a81a1007635ac33a807d00aa19cc01580c5099e0dbc7c6806301ea3b3421b8abd0316167c04287d7093a29fa031c36f0a6a0d541c28451099e3e341538491156e018c48a87151bc607b444e83630656233c27c8389056d01f635e86b70d0200ac01d8ab518b605740e387e70ede05d423e8d67066a00340d981e7006a01f41588bb4812b000401783551d3a000c040c35b155501d62cf8531110901c66368367156100be001800101d2112455a4025817e2f0a001c0010006002c1a980251576009c01d807118e606543398ca9009a314427f8ec9005d01c600080030016009455d8355009200ba012c0030002002c64480030002002c55d802706a601c4639879d07ae16bc0128bc080e30004001800b06a62aec01387cf06aa0dac3a184ff04620ea47608c910cf21bc4250402f86d23232012c0b9031600d41d0872a8007000c000802506ea0fbc1a98075099e14d43b480f50092076421b846500220d54017886d0742098c0768d9f18ea314c0d0804e805f01d4012804906aa07543b4853509c60fbc1ba807110f20d4c00180270002031401781210cd602041cc83291d66070c02d80f91b6901d61a9800300760094000802306aa041c1b48bbf116a31c2038c353000600941ba83ef1c32)))) (q (q (ReplayFast.packedGroup 6 0x1a2c35e89b3135e140c2a1840302662bb402587bf00be2b0c269821d0ea60c1200dc01b00260004569401b8a8614dc00d85e703ba011c0c28167080601bc09285d70cde161426a874b00b2140c0098001156626cc54f8573025a0ddc09e8afb112611543118647112a12ac2828890808f19bc26a874b002600044d98047036a2bb2023c4d5008e00040098059011e2bec098848f06a237b2023c01300022aca00dc66f09aa1d2c02c8013000226cc00d851715f5006e009800115662c0422f81dd0a06150c20184270c020244236852f12f1004e0098001009a08f41b3804f00d2150c026801b06da011c0008a37147230bc1fd827f19be050c2a98cb4809f0134009800106ce2f94000804d003601a40688f9b0a86009c0238a37147231dc781868b0d1a1a0433b855300b632d40e18ca902861f7468a80a919bd0136027868d0cee1a2c34080270076006c1f7836d08ca382c0348047002600042a180490696013403b814300f62ee42d687e280f70db40b88777060a119c7cc810c80ef01a400d846507de150c1b68e0b02e2011c0098001179a285c2a987cf00f6325a027c01b07de0db42328e0b00d205c4023801300023a1c5e68a170312013a034c00106d200ec06d801b08ca004c5f480471c0a1f3c3a7834b18f634646198f7b1e05013e0008c171e063162023c01b002600040348041009e011c07580738f9e041a027c0691d02000400d8071099e14f40278301060a02747668f9900460d541a5803b0ede19fc34181950cee35ac657404f80360db4034853d099e3e347408ecd018a01c400980011f36013c1b38be519be32d402f81c70c1e1dbc0698726809f000436f80691d0200041b38cb506a206840348001009d017e1aa805e80d300040398d1b00262fac3e7806880e70da400d836d002600045228beb148e028469a80771d22384c65d87951e5632a4039838f0ce60ea409440778002004c5f583a10239017e01a80f10f09011e0008beb00822fa200dc01b00020354023801b00be009c01d8013000201dc70287cf06960da451e8a411a3204cc4b1848f011101de06d801b808e017c03b8081004e00ec28180130002006c1a58355010e28345088527195e04cc4b180899bda1bb4098867d0d26028a043c047004e01dc02f808100360d2c1aa8001034224ac04340818a06000465b87070286345c67080590101006e023805f1c0a01dc00d40878e0e31aa00dc04700be140c000809902861c1c00d805901021b7a03dc00102861c1c66b4077814a011c02f80011d92150c2a983671471017e0098001047a004c00080950002004c5f389e70a06150c2d68bc702862f3446585410a6e07745ea8bed1b9a14bc0e882cc808f011c000805f00262fac1b38d2d06f2381202fc0010186000469980a1148a291c0098beb0102346c1a8805f186a0624034405f8002004c5f58027026e0d9c4518d2d03423b2465d40478082011c03380ec809f013c36f404786de011c033853500023a0408a8099060a017c33f8d5506ce02ba02fc1d106ce0af463b404780ce133c29a836f000210b409e8e810132068402381e705863d9c6b3846d026a0d540f740479f360c1409281d111160834446401b80023e52009c013008e01dc05d803b013e00040c1801b1a6632ec0eb81a101f9006e03d809f008e0d541b5801b002601dc05d803b020a00040a0805f03da021c09384510a860e12043ce9b19c101ee009800101aa01ec04f804700760d5403b836b00020d9c22d8369063a08c4695407b808e0322009c09f06aa011c0008013009210ac02e80871f3e011c00080c300bf011c03b81f30281004e009809f008e01ec229835500ee04141b58001031a03143a1806300be0eb41d9800f002223dc025831d011202dc46787d9019e24cc0478123094502de425846f1d121b8437e8255011e185409180b681131d0c1d68355001e0ecc47b801108a60dac0dc8385119e10d4370883e80971d0c1d68355018a017c00783b311ee00441b585290a861e540dc88ce8027031404f804700f6114c03b80bb007600b400080130ce60d9c02581a11969004e04f81a9008e01ec3a1805f00263554023807700763b5c03d80011002359409581ed06ce0532043c05906d60d54294865906e2021c21588cf0b22137427a4047813e0d5405c80410002011c075809f06aa02e40008e9d03e1011e0b5803b013e0d5405c804100020224075809f06aa03943bd80630172011c03d80010a6a3b3407c81230ece01c41828987034e083410a829304e60b5a072c09f06aa02e4020800101da3a740f784cf013211b401d82c301120c1205cc02300cd01de04f800100ee31241b487bf18f501de09d83690286027c1b5800106aa1d0c00d807718b231ec02c836b06aa14a4062844d09aa0e2c07284d500b2150c18b82f10a6d01de04f836b06aa14a409d80c506d2050c05c80e706ce0cec08880771e9e13541348c548223000463b40e78276050c1b4809f01720dac1aa801b000219fc6aa8d6503da3a6c62c40b9800231ea04fc001013e039c63e809f01720d44000804118f60444113804e8277000463e40e7813e0004073870706a2231c62c8c4902be0da463d40e7813e02e60008c6a813f027c05c802d0002039c1a587f71e12345a073c1610a8602e401d80bb01ce000474e81630106) (q (ReplayFast.packedGroup 6 0x2c401388970a8616b40108707023204da010c141011603240d081c71c7e19d434086b700ee18ec01080d4816306240508707031e0242049c369012606241aa804881270da41aa8092813b14bc058409388ca012421580870a8a0d4c0178475010901de0e582bc80b31d0c1aa8087014a0214031860312cd0026002809d01ca039c060836701b601dc02c85430b5a024c08580ff021e05a42f88565063e037c2c880e908fa09a40d080eb038e00240b2410f82f6020c01e835502d5042e03b836701b6150c07280e70b5a024c3e78353038205ac0b481a103a21b52058c4610b3e02c2084c3e5054502c6058889e81e30dac0b7407f80360514009404b86aa0a240318743075a0db42948543009600d41e9805f066a3ad407888c90c6601fc092814a813b0da404e410786d2021a07dc00501ef0da40c94025804a02ec0608bec804b009463f40f18a860872020c12f008103b61b3800481af00a405f830c81670da405240658a5e23bc475861f11d9014e1288f0a8057116423080a2800b00ac0c281b100a604b4740800480a7085c09380050a8604a43df855302a201940cd402b8806053c094805302a200f41a8800501ae03b474080730336398433986e300561e7c1d480b28057035c01580ec81af066402981510f8a1e74374819b0e0a044c254816681630e041c18956812b0ed41dd855d049616a2029c12901ae04ac02980ed06de001410b812708ae167c1a9803706aa12e442b895701f60642029c36f042e049c23280530a72169c3cf86090ed60eb410480b11c52178432f402b805604aa029c12b025200ae017859f0a7a0664230802a805f05246bc8590805711944bb87e90a621da4078400d883e0b9c20e4005812a0014076812900a6054408487c4800b00140948095042e049c0cc800d038600ac09680710a7a041c0e480c101e207540d98ecd099e359c14984370fba127c0c2812b02ce145c24284810b8a11742cf80f70a26068400e87910e92066c6bf878e805704a40cc805302a21f0404a400d800a04a40cc805302a20254060800d0af6041c038812c801b014c0a8834d012a00f401580c10fbe15ec017847d025a042c078400586da04a40298151012a057c0878185000a0fbc0968e19020e05740e2834d033200f401580c10fbe1554017847d0cea03c4436800d1d9a067a087c15f0252043c1c883950336384c23e8199012a06840298151069e00ac01e80c100a215ec33a812d0d6e01c408381c51e89043e0af812903620664060845d021e06cc18d812a8367014c0a8809501ea1c1c096405386aa014c0da812d0b4e06ca0dac03300a5053e002812c80a706140da812906a602540d0835506d6085c2a1838508a2066406080530cf619e43368e1b0de206cc14480ed054e1ab42468167036e16741f6814f099106de0db81b9104e12d441781031d1106e613e88650966218c081823e836f06dc46f41b3825206640608353012a06841aa8063025606cc2cf81b784fa219a0dac1b1030906ce094835500c61ca409541b186ca03c20d7c1050edd00060008668830300040c041ad80021eea0d5c0010eb906a60008652834f000415f41a580021a120d1c0010ce104fe000813e833f000441d419d800227620cdc00114c506660008a66832f0004597419580022ce20c9c001172106360008b30831700045bf418980022d220c2c00114e5060e0008b2882fb0004592417980022c820bbc001164505d60008b1682e7000458d416d8002271a0b5c001170105a60008b7482cf0004532416580022cda0b1c001165905860008b3282bf0004536415780022dba0a8c00114dd05360008b1c828700044e5414180022de209ec00116f504ee00089cc826f00045aa413580022d32098c001168504b60008a788257000453d4129800229c2093c001132104760008b34822300045c2410d80022e52083c00114d503fe0008b2681fb000458f40f1800229da076c00114e903ae0008b9881d300045b440e780022d2a072c0011715036e0008b9281ab00045b540d380022cfa068c0011689033e0008b3c819300045b040c380022c6205cc001170d02de0008b7c815f00045a340a980022e3a052c001172d028e0008b9a814300045a0409f80022e0a04ec001173902660008b62812b0004534409380022d6a048c0011675023e0008b5c811700045a9408980022d5a043c001171102160008b9e810300045c6407b8002275203bc00113b901be00089d680d300044e8406780022722030c00113a5016e00089de80b300044ed404f8002273a023c4891c55010610f81b0803703fc3db894e80271ef4009896507ba2192009c3d907b62212000c0470082006c0098001000a2bfa023c01300022bf4023801b002600040028af915fe024c54f8ab300ce00ac0968049034218aa026c4cf0a6a13e445e81ee808f011c009800115fa006c0098001000a3a0457f404780260004561401b8026000400d8084807714fc26a81e105fd006e009800100362bfc7408ac3034200ac559808b1d9a03d454f8b01025a03a457680130002006c57f808b1d9a2a7c09680f7007626cc4d786af0592055c5448ae10526017a00dc0010026006c57d89b3135e140c2a18ab3121a075c0a88a890d1a0ea42a986770e862b0c6548aec8037006c0f9803b00260004030868d0d96) (ReplayFast.packedGroup 6 0x3e2003ce81011206841a980bf000a00b429a836f000e014406b8675045e01540ab8299022a01ac0c64007800e1a5a008c53506de1d2c2ea81dd002a040c3dc400f86ce03da005c00301da0442001c00300ae008c00580fd018e3824098842d01761cd2005c00f000a008c008800b02ed0046011802b001e000c0028057017e03e40638733024200140ea8016801f003c0a68141017e003c001805702c6008c05b80c71c12028409787348007003c008800308a211ac0638019029a05040c5809f017e0d4c0714019800600441a880190037041c002401988d6114401180190f3a01fc0524019807a05dc0ba8183018202b2001c00f004600140018177029a03f4005c70f02e9000e0158003001e004401180c7003202dc0a181410316028400580bf08b20b1443d847f0115006600880050046041c00bc79d01650036037870f00cd002e1c8836f027602dc050800b080e058a001c011001a11ac06380171ae6003c01b832d000a041c0118019016e027c001801a8033008c01e804d02ea024409a80190311005e007800d002e0dfc199401b829a027c0c580bf00e9005e0158023018e0dbc1cc839f028a0ca4206832f002e0d8c26c84d703460d34128819100de05b403383ab017a217a00bc36f009e01a40c8400d805614f4008800f004600ac1b7838506520cb4128801706ba135c20e80c70dfa0034023825f0b2a2294034400d8056005c26b801106de0e14194835d083a1bf40118f59018e03bc26d84d9065a003c00d801f1cba00340028025055e1d8412b83bb077e041a012c02f013d007e2e2802b06de0e141968329069611f401185e9060e007c479887d02b605fc012826b006200a40be80c3039a05ca014c79d00520582018c0d503160734064402980d600a401e82cf1cc1009607e8141010e065c04c8305005200f40358287039a08ca00fc7a7077e03f40a08087032e02641828029050e073406e8db90e261bb435384eb067e19dc457401b8dfa363c2b5806d0c8a0254025838f04920f4424d82010201005e015836f070a003c1968251065200440118f8d1d4e0d8c25283f107e6228405380170afe122c2d484730496092403c4017804600ac00788c306de0e1419480170826031c33183bf063203f405c813102a6065a00bc02b06de0e1419484250dfa17a423782b9034e0012008c00f00560dbc01184cf0a6a3e341b183f107e6004400b832d00a5005e015836f099e3a9c00285351ace14cc27c84370be2104c0d3820d055100461b784cf06c6169c0f7807d081a0cc2007c02b06de0d54294800f099e14d40f780111cca07f41f883f309f20314785401186aa00ac007836f0a6a07bc01185a700c6005c0088031068e215c741841504ae01941088f66801f007c00783551ca6120c01b8857004600ac2d3806306de14a413a805d00b6067402780cb0f5614c400d401f801e0d54012802b06de0d5400b8347004600dc42b8e83016a105c021841504ae007c2d38063070600c403282150422061c1a9803e8063015c01181350306028c0408195027e0102012c0330055003e1aa802300560dbc012800f069200c424880110e81003e0078045066a3a0c7368491068900c6294834706921eac2488274804b00ac1aa80230b4e018c19883cd06de0ccc00783470692124437e8011076e095c3b08033049636941d4884b000a14f401c8059045a04240128211041e0bd409a8183014602040ca80ef00810096228802304e20bcc0778319004a02cc0d681590d621a043b78181006205f202cc1eb064e0a84055403386de04e2015c0090066008c03b80c7010a06b41aa836b0012004c118810700560d4c2af852d00b1021600484030bf60da4009818880ef008c03b8175015e02843ce813080ef002401181ad018e001401380771e12046407e4077800a02dc0a0835308b2157c29680130315013638780b280630f7c08e402f8046060c051879d0101008e0248005006211941f780c7035a008c3b48ecd009a17c40d48154804700c40d68005018e1194024853d018a008c02b8117005e0da403b4023800a012401180c7006203140138355069611941b683ef1c161dfc03f80870316155433986e31efa0ea43cf802f077d01fe1b4800480ef021c04d80848047008c0244031800a04c40ba836d08ca0fbc70580490046031c05f83531c3214f41aa80cf014200f473086750d6e0da40c4876903aa16b43a380d300620242032c20f0f961d82025c57d0b5100961b481888027004c2a18009004a01a40a085ad0e0e04da012c0130a86009c024800906a60094025813b014216b406080210a8202dc03b809e80971c1c08c80670b5a0242012c3790a860d6418083570092004c1a980091c0a3a7406380250a8217942358001084203bc3b7867f0dc604cc01080a0804b168c03f852f0096027a009c543009200241b583550f7e03143e780f10a5208c40638219054e12142408d75047e35cc3a18e41011a180c7418857002213bc032801306a614bc012878880cb020409b81a100c901de300852f013a35dc290404b8102023c3c68182809300140768009004e0124068804b027a0464088404b81da012407d80ed00920184025404981260da400480b100920d2c03b40b188ca0fbc1b68e0b0162009c0c58119010d01de004846507de0db470583690126))) (q (q (ReplayFast.packedGroup 4 0x260088009001e00140768111002602a438780d0802704440308007000a009c1b784cf1f1a003c0018ecd01a206342aa80f30cea1a043b781c30c6201c40d540098022003c003800301da002403d80610e0e154c04440118a86001a007c003001e004400987cf02d5004e009836f000e14d42678f8d0022001400183d31d921f3c4368481018a0284720844d0041004e00887170005004600880ed027a001c3df808900060f4c030836f0a6a133c7c6805f048e03c41aa8111000a0a4c3038157034a04941a9832b03a208044534011801e03b406d400f800a003c1b38503000e000c03d8061027a017c1b5874306aa15a42b3804901c1003e281800b800e004c002400780fe000c00380050016002401387cf0036062c08c81888017001400180070f9e006c03f818b03121c3c03980a4800f003c0024003800a000c0768179000e034408280bb00920444063836903263b3407a8437024604342cf8814800f002c00180ed02f202a4003879d027a114c05f80050f3a04f41aa80890106055c1a9836903421d0c0c98f25075219d433c86810de21284086803b01a206ac0d74007800a000c07680f7000603b40058005015205e4740808903423c9433986e30f8a005409e800711ce0d541c881ab00220cc200ac0050a6a0dbc0018323022a) (ReplayFast.packedGroup 2 0x133c00183d310da12047c680111c820d8c00e8e050696003c19c82630ae20e8401a8ea7012e11ac471843706be047c009811b0f95004e00780810146065409a80d9028d004600183a1006a094c12280cd0af1000600384cf001e0ce41b7800500061ddc3b481710b221ec400084f7086e1e943d184c10f0d)) (q (ReplayFast.packedGroup 1 0x120427a837d083a00147204001801200040054005801e00140068068800300240078339000e000c1b784cf10da0e847648011014e0002008c36f000e) (ReplayFast.packedGroup 0 0x1c00180090002017429a83d310da38141d08ec90092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23540 : (runProg 6 (evenMask 217) (s23540,get4 s23540 0) p23540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h38 h52 h68 h71 h72 h88 h98 h104 h108 h116
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u104 (R u88 (R u72 Z395 72) 88) 104)
  have u80 := (R u104 (R u88 (R u72 Z399 72) 88) 104)
  have u24 := (R u88 Z1201 88)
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
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s23540 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4726,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R (R Z6322 u80 80) u108 108),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2325,(R (R Z7300 u80 80) u108 108),Z2325,Z2325⟩,Z3219⟩,⟨⟨Z475,Z5039,Z475,Z475⟩,⟨(R u91 Z1430 91),(R Z6903 u70 70),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u98 Z2573 98),(R Z7474 u80 80),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3373⟩,⟨⟨Z680,Z5443,Z680,Z680⟩,⟨(R u27 Z1560 27),(R (R Z7021 u70 70) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2805 u102 102),(R Z7715 u108 108),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3752⟩,⟨⟨Z920,Z5857,Z920,Z920⟩,⟨(R u104 (R u72 Z2056 72) 104),(R Z7143 u71 71),(R u104 (R u72 Z2056 72) 104),(R u104 (R u72 Z2056 72) 104)⟩,(R u121 Z2975 121),Z4242⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4934,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6512,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2379 u102 102),Z7347,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3266⟩,⟨⟨Z512,Z5089,Z512,Z512⟩,⟨Z1498,(R Z6926 u70 70),Z1498,Z1498⟩,⟨(R u52 Z2649 52),Z7500,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3434⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z5596,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1629,(R Z7047 u71 71),Z1629,Z1629⟩,⟨Z2854,Z7785,Z2854,Z2854⟩,Z3860⟩,⟨⟨(R u52 (R u4 Z1005 4) 52),(R Z6050 u70 70),(R u52 (R u4 Z1005 4) 52),(R u52 (R u4 Z1005 4) 52)⟩,⟨(R u98 Z2161 98),(R Z7173 u80 80),(R u98 Z2161 98),(R u98 Z2161 98)⟩,Z3075,Z4346⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4965,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1358,(R Z6643 u108 108),Z1358,Z1358⟩,⟨Z2420,Z7390,Z2420,Z2420⟩,Z3283⟩,⟨⟨(R u4 Z583 4),Z5183,(R u4 Z583 4),(R u4 Z583 4)⟩,⟨Z1514,(R Z6950 u70 70),Z1514,Z1514⟩,⟨(R u52 Z2665 52),Z7554,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3525⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z5748,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨Z1799,(R (R Z7073 u71 71) u80 80),Z1799,Z1799⟩,⟨(R u88 Z2900 88),Z7842,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z4094⟩,⟨⟨Z1094,(R Z6094 u70 70),Z1094,Z1094⟩,⟨Z2225,(R Z7200 u80 80),Z2225,Z2225⟩,(R u121 Z3149 121),Z4506⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z5014,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z1393 91),Z6706,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2454,(R (R Z7437 u80 80) u108 108),Z2454,Z2454⟩,Z3315⟩,⟨⟨Z647,Z5403,Z647,Z647⟩,⟨Z1537,(R (R Z6985 u70 70) u108 108),Z1537,Z1537⟩,⟨Z2748,(R Z7613 u108 108),Z2748,Z2748⟩,Z3619⟩,⟨⟨(R u65 Z862 65),Z5779,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u101 Z1903 101),(R Z7098 u71 71),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2935 121),Z4166⟩,⟨⟨Z1130,(R Z6176 u80 80),Z1130,Z1130⟩,⟨Z2241,Z7262,Z2241,Z2241⟩,Z3196,Z4642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4907,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R Z6346 u80 80),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2345,(R Z7306 u80 80),Z2345,Z2345⟩,Z3245⟩,⟨⟨Z484,Z5054,Z484,Z484⟩,⟨Z1461,(R (R Z6910 u70 70) u108 108),Z1461,Z1461⟩,⟨(R u98 Z2587 98),(R Z7481 u80 80),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3382⟩,⟨⟨Z684,Z5462,Z684,Z684⟩,⟨(R u91 Z1585 91),(R Z7026 u70 70),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2815,Z7720,Z2815,Z2815⟩,Z3757⟩,⟨⟨Z931,Z5870,Z931,Z931⟩,⟨(R u121 Z2096 121),(R (R Z7155 u71 71) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2979 121),Z4266⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4945,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6524,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2388,Z7365,Z2388,Z2388⟩,Z3270⟩,⟨⟨(R u91 Z544 91),Z5113,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1502,(R Z6931 u70 70),Z1502,Z1502⟩,⟨(R u52 Z2653 52),Z7519,(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3446⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z5635,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨(R u98 Z1752 98),(R Z7052 u71 71),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2858,(R Z7818 u108 108),Z2858,Z2858⟩,Z3874⟩,⟨⟨Z1042,(R Z6066 u70 70),Z1042,Z1042⟩,⟨Z2170,Z7183,Z2170,Z2170⟩,(R (R Z3102 u108 108) u116 116),Z4366⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4982,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u91 Z1380 91),(R Z6650 u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2431,(R (R Z7404 u80 80) u108 108),Z2431,Z2431⟩,Z3294⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5191,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1520,(R Z6956 u70 70),Z1520,Z1520⟩,⟨(R u52 Z2671 52),Z7565,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3574⟩,⟨⟨Z784,Z5752,Z784,Z784⟩,⟨(R Z1814 u97 97),(R (R Z7079 u71 71) u80 80),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u57 Z2915 57),Z4110⟩,⟨⟨Z1102,(R (R Z6112 u71 71) u80 80),Z1102,Z1102⟩,⟨Z2229,Z7209,Z2229,Z2229⟩,Z3172,Z4538⟩⟩,⟨⟨⟨(R u1 Z408 1),Z5019,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1401 27),(R (R Z6887 u70 70) u71 71),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u104 Z2469 104),(R Z7443 u80 80),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3321⟩,⟨⟨Z668,Z5409,Z668,Z668⟩,⟨Z1543,(R Z6990 u70 70),Z1543,Z1543⟩,⟨Z2768,Z7618,Z2768,Z2768⟩,Z3647⟩,⟨⟨Z878,Z5789,Z878,Z878⟩,⟨(R u38 (R u37 Z1915 37) 38),(R Z7105 u71 71),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,(R u121 Z2940 121),Z4186⟩,⟨⟨Z1139,(R Z6234 u80 80),Z1139,Z1139⟩,⟨Z2247,(R Z7275 u108 108),Z2247,Z2247⟩,Z3200,Z4662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4916,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z6375 u108 108),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2361,Z7317,Z2361,Z2361⟩,Z3257⟩,⟨⟨Z501,Z5068,Z501,Z501⟩,⟨Z1481,(R Z6915 u70 70),Z1481,Z1481⟩,⟨Z2632,(R Z7488 u80 80),Z2632,Z2632⟩,Z3388⟩,⟨⟨Z688,Z5478,Z688,Z688⟩,⟨(R u91 Z1592 91),(R Z7035 u70 70),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2830 u39 39) u53 53),Z7726,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩,Z3811⟩,⟨⟨Z935,(R (R Z6032 u70 70) u71 71),Z935,Z935⟩,⟨Z2117,(R Z7160 u71 71),Z2117,Z2117⟩,(R u57 (R u27 Z3003 27) 57),Z4302⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4953,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1329,Z6580,Z1329,Z1329⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z7378 u108 108),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,Z3274⟩,⟨⟨(R u91 Z554 91),Z5151,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1506,(R (R Z6937 u70 70) u80 80),Z1506,Z1506⟩,⟨(R u52 Z2657 52),Z7533,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3470⟩,⟨⟨Z733,Z5718,Z733,Z733⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z7062 u71 71),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u52 Z2870 52),(R Z7824 u108 108),(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3886⟩,⟨⟨(R (R Z1066 u5 5) u53 53),(R (R Z6075 u70 70) u108 108),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z2211,(R Z7188 u80 80),Z2211,Z2211⟩,(R u57 Z3118 57),Z4398⟩⟩,⟨⟨⟨(R u4 Z165 4),Z4990,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨(R u91 Z1384 91),Z6668,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2435,(R Z7409 u80 80),Z2435,Z2435⟩,Z3303⟩,⟨⟨Z618,Z5320,Z618,Z618⟩,⟨Z1527,(R Z6962 u70 70),Z1527,Z1527⟩,⟨(R u101 Z2732 101),Z7585,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3598⟩,⟨⟨Z796,Z5765,Z796,Z796⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z7084 u71 71),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,(R u57 Z2926 57),Z4130⟩,⟨⟨Z1112,(R (R Z6144 u71 71) u108 108),Z1112,Z1112⟩,⟨Z2233,Z7224,Z2233,Z2233⟩,Z3180,Z4566⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5025,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1421 91),(R (R (R Z6894 u70 70) u71 71) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2519 121),(R Z7458 u80 80),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3341⟩,⟨⟨Z672,Z5420,Z672,Z672⟩,⟨Z1547,(R Z7004 u70 70),Z1547,Z1547⟩,⟨Z2786,Z7624,Z2786,Z2786⟩,Z3727⟩,⟨⟨Z898,Z5811,Z898,Z898⟩,⟨(R u101 Z1995 101),(R Z7123 u71 71),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2944 121),Z4210⟩,⟨⟨Z1162,(R Z6267 u108 108),Z1162,Z1162⟩,⟨(R u101 Z2307 101),Z7281,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3204,Z4678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4922,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u72 Z1246 72) 88),Z6432,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2371,Z7327,Z2371,Z2371⟩,Z3262⟩,⟨⟨Z508,Z5082,Z508,Z508⟩,⟨Z1493,(R Z6919 u70 70),Z1493,Z1493⟩,⟨(R Z2642 u116 116),Z7495,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3415⟩,⟨⟨Z703,Z5578,Z703,Z703⟩,⟨Z1606,(R Z7040 u71 71),Z1606,Z1606⟩,⟨Z2843,(R Z7779 u108 108),Z2843,Z2843⟩,Z3824⟩,⟨⟨(R u91 Z977 91),(R Z6040 u70 70),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 Z2148 98),(R Z7165 u71 71),(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u121 (R u91 Z3040 91) 121),Z4326⟩⟩,⟨⟨⟨Z88,Z4960,Z88,Z88⟩,⟨Z1352,(R Z6632 u108 108),Z1352,Z1352⟩,⟨Z2414,Z7383,Z2414,Z2414⟩,Z3279⟩,⟨⟨Z565,Z5176,Z565,Z565⟩,⟨Z1510,(R (R Z6943 u70 70) u80 80),Z1510,Z1510⟩,⟨(R u52 Z2661 52),(R Z7549 u108 108),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3495⟩,⟨⟨Z766,Z5734,Z766,Z766⟩,⟨Z1765,(R Z7067 u71 71),Z1765,Z1765⟩,⟨(R u104 Z2893 104),Z7834,(R u104 Z2893 104),(R u104 Z2893 104)⟩,Z4066⟩,⟨⟨Z1089,(R Z6082 u70 70),Z1089,Z1089⟩,⟨(R Z2220 u108 108),(R (R Z7195 u80 80) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z3138 121),Z4486⟩⟩,⟨⟨⟨(R u101 (R u65 Z239 65) 101),Z5005,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨(R u91 Z1389 91),Z6684,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2442,(R (R Z7416 u80 80) u108 108),Z2442,Z2442⟩,Z3310⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z5376,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1532,(R Z6968 u70 70),Z1532,Z1532⟩,⟨(R u101 Z2740 101),Z7599,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3614⟩,⟨⟨(R Z803 u8 8),Z5773,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 Z1896 101),(R Z7092 u71 71),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2931 121),Z4150⟩,⟨⟨(R u88 Z1122 88),(R Z6158 u71 71),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2237,Z7243,Z2237,Z2237⟩,Z3188,Z4598⟩⟩,⟨⟨⟨Z455,Z5033,Z455,Z455⟩,⟨(R u91 Z1426 91),(R (R Z6899 u70 70) u71 71),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2532 121),(R (R Z7469 u80 80) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3355⟩,⟨⟨Z676,Z5432,Z676,Z676⟩,⟨Z1551,(R (R Z7016 u70 70) u108 108),Z1551,Z1551⟩,⟨(R Z2800 u102 102),Z7702,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3743⟩,⟨⟨Z906,Z5849,Z906,Z906⟩,⟨(R u104 (R u72 Z2044 72) 104),(R (R Z7138 u71 71) u108 108),(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,(R u57 Z2952 57),Z4226⟩,⟨⟨(R u88 Z1178 88),(R Z6300 u80 80),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u101 Z2316 101),(R Z7293 u80 80),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3208,Z4710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4730,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1231 88),(R (R Z6323 u80 80) u108 108),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2329,(R Z7301 u80 80),Z2329,Z2329⟩,Z3233⟩,⟨⟨Z480,Z5040,Z480,Z480⟩,⟨Z1446,(R Z6904 u70 70),Z1446,Z1446⟩,⟨(R u98 Z2577 98),(R Z7476 u80 80),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3375⟩,⟨⟨Z681,Z5452,Z681,Z681⟩,⟨(R u27 Z1570 27),(R Z7022 u70 70),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2806,(R Z7716 u108 108),Z2806,Z2806⟩,Z3753⟩,⟨⟨Z924,Z5863,Z924,Z924⟩,⟨(R u104 (R u72 Z2057 72) 104),(R Z7144 u71 71),(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,(R u121 Z2976 121),Z4246⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4938,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6514,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2380 u102 102),Z7348,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3267⟩,⟨⟨(R u27 Z518 27),Z5090,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1499,(R Z6927 u70 70),Z1499,Z1499⟩,⟨(R u52 Z2650 52),(R Z7515 u108 108),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3441⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z5601,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R Z1631 u24 24),(R Z7048 u71 71),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2855,Z7788,Z2855,Z2855⟩,Z3861⟩,⟨⟨(R u88 Z1016 88),(R Z6052 u70 70),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2162,Z7177,Z2162,Z2162⟩,(R (R Z3099 u108 108) u116 116),Z4354⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4969,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1377 27),(R Z6644 u108 108),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2427,Z7391,Z2427,Z2427⟩,Z3284⟩,⟨⟨Z588,Z5184,Z588,Z588⟩,⟨Z1515,(R (R Z6952 u70 70) u108 108),Z1515,Z1515⟩,⟨(R u52 Z2666 52),Z7555,(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3564⟩,⟨⟨(R Z776 u71 71),Z5749,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1811,(R (R (R Z7075 u71 71) u80 80) u108 108),Z1811,Z1811⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7846,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z4098⟩,⟨⟨Z1095,(R Z6096 u70 70),Z1095,Z1095⟩,⟨Z2226,(R Z7201 u80 80),Z2226,Z2226⟩,(R u121 Z3150 121),Z4510⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z5015,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u27 Z1395 27),(R (R Z6884 u70 70) u71 71),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2460 u40 40),(R Z7438 u80 80),(R Z2460 u40 40),(R Z2460 u40 40)⟩,Z3316⟩,⟨⟨Z654,Z5404,Z654,Z654⟩,⟨Z1538,(R Z6986 u70 70),Z1538,Z1538⟩,⟨Z2753,(R Z7615 u108 108),Z2753,Z2753⟩,Z3642⟩,⟨⟨(R u65 Z866 65),Z5780,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R Z7100 u71 71) u108 108),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,(R u121 Z2936 121),Z4174⟩,⟨⟨(R u88 Z1132 88),Z6190,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2242,Z7263,Z2242,Z2242⟩,Z3197,Z4646⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4911,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 (R u72 Z1237 72) 88),(R Z6348 u80 80),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R Z2352 u45 45),Z7307,(R Z2352 u45 45),(R Z2352 u45 45)⟩,Z3246⟩,⟨⟨Z485,Z5057,Z485,Z485⟩,⟨Z1469,(R Z6911 u70 70),Z1469,Z1469⟩,⟨(R Z2589 u116 116),(R Z7482 u80 80),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3384⟩,⟨⟨Z685,Z5464,Z685,Z685⟩,⟨(R u91 Z1586 91),(R Z7028 u70 70),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2824,Z7722,Z2824,Z2824⟩,Z3762⟩,⟨⟨Z932,Z5871,Z932,Z932⟩,⟨(R u121 Z2102 121),(R (R Z7156 u71 71) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2980 121),Z4278⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4946,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6530,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2389,Z7367,Z2389,Z2389⟩,Z3271⟩,⟨⟨(R u91 Z546 91),Z5115,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1503,(R (R Z6932 u70 70) u80 80),Z1503,Z1503⟩,⟨(R u52 Z2654 52),Z7520,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3447⟩,⟨⟨Z724,Z5647,Z724,Z724⟩,⟨(R u98 Z1753 98),(R (R Z7053 u71 71) u80 80),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2859,(R Z7820 u108 108),Z2859,Z2859⟩,Z3875⟩,⟨⟨Z1044,(R Z6068 u70 70),Z1044,Z1044⟩,⟨Z2175,Z7185,Z2175,Z2175⟩,(R (R Z3103 u108 108) u116 116),Z4374⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),Z4984,(R (R u4 Z162 4) u8 8),(R (R u4 Z162 4) u8 8)⟩,⟨(R u91 Z1381 91),Z6654,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2432,(R Z7405 u80 80),Z2432,Z2432⟩,Z3296⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z5192,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1521,(R Z6957 u70 70),Z1521,Z1521⟩,⟨(R u52 Z2672 52),Z7566,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3575⟩,⟨⟨Z787,Z5757,Z787,Z787⟩,⟨Z1818,(R (R Z7080 u71 71) u80 80),Z1818,Z1818⟩,(R u57 Z2918 57),Z4114⟩,⟨⟨Z1103,(R Z6134 u71 71),Z1103,Z1103⟩,⟨Z2230,Z7212,Z2230,Z2230⟩,Z3173,Z4542⟩⟩,⟨⟨⟨(R u1 Z411 1),Z5020,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1402 27),(R (R Z6888 u70 70) u71 71),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u104 Z2475 104),(R (R Z7454 u80 80) u108 108),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3325⟩,⟨⟨Z669,Z5412,Z669,Z669⟩,⟨Z1544,(R Z6991 u70 70),Z1544,Z1544⟩,⟨(R Z2775 u53 53),Z7620,(R Z2775 u53 53),(R Z2775 u53 53)⟩,Z3649⟩,⟨⟨Z883,Z5793,Z883,Z883⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z7119 u71 71),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u121 Z2941 121),Z4194⟩,⟨⟨(R Z1146 u70 70),(R Z6236 u80 80),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2248,(R Z7276 u108 108),Z2248,Z2248⟩,Z3201,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4917,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u72 Z1243 72) 88),Z6378,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2365,Z7319,Z2365,Z2365⟩,Z3258⟩,⟨⟨Z504,Z5069,Z504,Z504⟩,⟨Z1482,(R Z6916 u70 70),Z1482,Z1482⟩,⟨Z2633,Z7490,Z2633,Z2633⟩,Z3390⟩,⟨⟨Z689,Z5488,Z689,Z689⟩,⟨(R u91 Z1596 91),(R Z7036 u70 70),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2832 u39 39) u53 53),Z7731,(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩,Z3817⟩,⟨⟨Z936,(R Z6034 u70 70),Z936,Z936⟩,⟨Z2129,(R Z7161 u71 71),Z2129,Z2129⟩,(R u57 (R u27 Z3012 27) 57),Z4314⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4956,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1330,Z6584,Z1330,Z1330⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z7380 u108 108),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,Z3275⟩,⟨⟨(R u91 Z555 91),Z5153,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1507,(R (R (R Z6939 u70 70) u80 80) u108 108),Z1507,Z1507⟩,⟨(R u52 Z2658 52),Z7536,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3471⟩,⟨⟨Z735,Z5722,Z735,Z735⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R Z7063 u71 71),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2887,(R Z7825 u108 108),Z2887,Z2887⟩,Z4050⟩,⟨⟨(R (R Z1067 u5 5) u53 53),(R (R Z6076 u70 70) u108 108),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z2214,(R Z7189 u80 80),Z2214,Z2214⟩,(R u121 Z3132 121),Z4414⟩⟩,⟨⟨⟨(R (R u4 Z166 4) u8 8),Z4999,(R (R u4 Z166 4) u8 8),(R (R u4 Z166 4) u8 8)⟩,⟨(R u91 Z1385 91),Z6670,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2436,(R Z7410 u80 80),Z2436,Z2436⟩,Z3305⟩,⟨⟨Z621,Z5338,Z621,Z621⟩,⟨Z1529,(R (R Z6964 u70 70) u108 108),Z1529,Z1529⟩,⟨(R u101 Z2734 101),Z7586,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3602⟩,⟨⟨(R Z798 u8 8),Z5769,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u52 (R u4 Z1838 4) 52),(R Z7086 u71 71),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,(R u57 Z2928 57),Z4134⟩,⟨⟨Z1113,(R Z6146 u71 71),Z1113,Z1113⟩,⟨Z2234,Z7226,Z2234,Z2234⟩,Z3181,Z4570⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5026,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1422 91),(R (R Z6895 u70 70) u71 71),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2523 121),(R Z7459 u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3351⟩,⟨⟨Z673,Z5428,Z673,Z673⟩,⟨Z1548,(R Z7006 u70 70),Z1548,Z1548⟩,⟨Z2788,Z7631,Z2788,Z2788⟩,Z3729⟩,⟨⟨Z901,Z5820,Z901,Z901⟩,⟨(R u101 Z1996 101),(R Z7125 u71 71),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2945 121),Z4214⟩,⟨⟨Z1164,Z6270,Z1164,Z1164⟩,⟨(R u101 Z2310 101),Z7284,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3205,Z4682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4927,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u72 Z1247 72) 88),(R Z6506 u108 108),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z2374,Z7329,Z2374,Z2374⟩,Z3263⟩,⟨⟨Z509,Z5083,Z509,Z509⟩,⟨Z1494,(R Z6921 u70 70),Z1494,Z1494⟩,⟨(R Z2644 u116 116),Z7496,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3420⟩,⟨⟨Z704,Z5580,Z704,Z704⟩,⟨Z1622,(R Z7042 u71 71),Z1622,Z1622⟩,⟨Z2845,(R Z7780 u108 108),Z2845,Z2845⟩,Z3835⟩,⟨⟨(R u91 Z980 91),(R (R Z6042 u70 70) u80 80),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2150,(R Z7166 u71 71),Z2150,Z2150⟩,(R u121 (R u91 Z3041 91) 121),Z4334⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4962,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1355,(R Z6634 u108 108),Z1355,Z1355⟩,⟨Z2415,Z7385,Z2415,Z2415⟩,Z3280⟩,⟨⟨(R u4 Z576 4),Z5177,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨Z1511,(R (R Z6944 u70 70) u80 80),Z1511,Z1511⟩,⟨(R u52 Z2662 52),(R Z7550 u108 108),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3517⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z5735,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z7068 u71 71) u80 80),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u88 Z2894 88),Z7835,(R u88 Z2894 88),(R u88 Z2894 88)⟩,Z4074⟩,⟨⟨Z1091,(R Z6084 u70 70),Z1091,Z1091⟩,⟨(R Z2221 u108 108),(R Z7196 u80 80),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z3142 121),Z4490⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z5009,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u91 Z1390 91),Z6686,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2445,(R Z7417 u80 80),Z2445,Z2445⟩,Z3311⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z5377,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1533,(R Z6969 u70 70),Z1533,Z1533⟩,⟨(R u101 Z2742 101),Z7600,(R u101 Z2742 101),(R u101 Z2742 101)⟩,Z3615⟩,⟨⟨Z830,Z5774,Z830,Z830⟩,⟨(R u101 Z1897 101),(R Z7093 u71 71),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2932 121),Z4154⟩,⟨⟨(R u88 Z1123 88),(R Z6162 u71 71),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2238,Z7245,Z2238,Z2238⟩,Z3192,Z4614⟩⟩,⟨⟨⟨Z459,Z5036,Z459,Z459⟩,⟨(R u91 Z1427 91),(R (R Z6900 u70 70) u71 71),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2537 u97 97),(R (R Z7471 u80 80) u108 108),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3357⟩,⟨⟨Z677,Z5434,Z677,Z677⟩,⟨(R u27 Z1554 27),(R (R Z7017 u70 70) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2802 u102 102),Z7704,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3745⟩,⟨⟨Z908,Z5851,Z908,Z908⟩,⟨(R u104 (R u72 Z2046 72) 104),(R Z7139 u71 71),(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,(R u57 Z2953 57),Z4230⟩,⟨⟨(R u88 Z1183 88),(R Z6308 u80 80),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u101 Z2317 101),(R Z7294 u80 80),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3209,Z4714⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4904,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 (R u72 Z1233 72) 88),(R Z6326 u80 80),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2341,(R Z7304 u80 80),Z2341,Z2341⟩,Z3234⟩,⟨⟨Z481,Z5051,Z481,Z481⟩,⟨Z1447,(R Z6906 u70 70),Z1447,Z1447⟩,⟨(R u98 Z2584 98),(R Z7477 u80 80),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3376⟩,⟨⟨Z682,Z5454,Z682,Z682⟩,⟨(R u27 Z1571 27),(R Z7024 u70 70),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2811,(R Z7717 u108 108),Z2811,Z2811⟩,Z3754⟩,⟨⟨Z927,Z5865,Z927,Z927⟩,⟨(R u104 (R Z2058 u102 102) 104),(R (R Z7152 u71 71) u108 108),(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,(R u121 Z2977 121),Z4250⟩⟩,⟨⟨⟨Z35,Z4941,Z35,Z35⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6516,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2381 u102 102),Z7350,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3268⟩,⟨⟨(R u27 Z522 27),Z5091,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1500,(R Z6929 u70 70),Z1500,Z1500⟩,⟨(R u52 Z2651 52),Z7516,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3443⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z5606,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u88 Z1647 88),(R Z7050 u71 71),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2856,Z7789,Z2856,Z2856⟩,Z3866⟩,⟨⟨(R u88 Z1026 88),(R Z6058 u70 70),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u98 Z2163 98),(R Z7181 u108 108),(R u98 Z2163 98),(R u98 Z2163 98)⟩,(R Z3100 u116 116),Z4358⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4972,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1378 91),(R Z6646 u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2429,(R Z7398 u80 80),Z2429,Z2429⟩,Z3291⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z5187,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1517,(R Z6953 u70 70),Z1517,Z1517⟩,⟨(R u52 Z2667 52),Z7558,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3566⟩,⟨⟨Z780,Z5750,Z780,Z780⟩,⟨(R Z1812 u97 97),(R (R Z7076 u71 71) u80 80),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7852,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z4102⟩,⟨⟨Z1100,(R Z6098 u70 70),Z1100,Z1100⟩,⟨Z2227,Z7206,Z2227,Z2227⟩,Z3158,Z4526⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z5017,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u27 Z1399 27),(R (R Z6885 u70 70) u71 71),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u104 Z2463 104),(R Z7439 u80 80),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3317⟩,⟨⟨Z665,Z5405,Z665,Z665⟩,⟨Z1539,(R Z6987 u70 70),Z1539,Z1539⟩,⟨Z2764,(R Z7616 u108 108),Z2764,Z2764⟩,Z3644⟩,⟨⟨(R u65 Z868 65),Z5783,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u38 (R u37 Z1913 37) 38),(R Z7101 u71 71),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,(R u121 Z2938 121),Z4178⟩,⟨⟨(R u88 Z1134 88),(R Z6206 u108 108),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2243,(R Z7272 u108 108),Z2243,Z2243⟩,Z3198,Z4650⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4914,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R Z6373 u108 108),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2356,(R Z7313 u108 108),Z2356,Z2356⟩,Z3247⟩,⟨⟨Z497,Z5058,Z497,Z497⟩,⟨Z1470,(R Z6912 u70 70),Z1470,Z1470⟩,⟨Z2594,(R Z7486 u80 80),Z2594,Z2594⟩,Z3385⟩,⟨⟨Z686,Z5470,Z686,Z686⟩,⟨(R u91 Z1590 91),(R Z7029 u70 70),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2827 u39 39) u53 53),Z7724,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩,Z3763⟩,⟨⟨Z933,Z5872,Z933,Z933⟩,⟨(R u121 Z2106 121),(R (R Z7157 u71 71) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2981 121),Z4286⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4949,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1307,Z6532,Z1307,Z1307⟩,⟨Z2392,Z7368,Z2392,Z2392⟩,Z3272⟩,⟨⟨(R u91 Z548 91),Z5116,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1504,(R (R Z6933 u70 70) u80 80),Z1504,Z1504⟩,⟨(R u52 Z2655 52),Z7521,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3449⟩,⟨⟨Z726,Z5661,Z726,Z726⟩,⟨(R u98 Z1754 98),(R Z7059 u71 71),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u52 Z2860 52),(R Z7821 u108 108),(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3880⟩,⟨⟨(R Z1063 u5 5),(R (R Z6073 u70 70) u108 108),(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z2207,Z7186,Z2207,Z2207⟩,(R u57 Z3106 57),Z4390⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u8 8),Z4987,(R (R u4 Z163 4) u8 8),(R (R u4 Z163 4) u8 8)⟩,⟨(R u91 Z1382 91),Z6662,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2433,(R Z7406 u80 80),Z2433,Z2433⟩,Z3300⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z5294,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨Z1525,(R Z6958 u70 70),Z1525,Z1525⟩,⟨(R u52 Z2673 52),(R Z7581 u108 108),(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3589⟩,⟨⟨Z789,Z5761,Z789,Z789⟩,⟨(R u52 Z1826 52),(R (R Z7081 u71 71) u80 80),(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R u57 Z2921 57),Z4122⟩,⟨⟨Z1104,(R Z6136 u71 71),Z1104,Z1104⟩,⟨Z2231,(R Z7220 u108 108),Z2231,Z2231⟩,Z3174,Z4546⟩⟩,⟨⟨⟨(R u1 Z417 1),Z5021,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1403 27),(R (R Z6890 u70 70) u71 71),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7455 u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3326⟩,⟨⟨Z670,Z5413,Z670,Z670⟩,⟨Z1545,(R (R Z7002 u70 70) u108 108),Z1545,Z1545⟩,⟨Z2780,Z7621,Z2780,Z2780⟩,Z3651⟩,⟨⟨Z894,Z5798,Z894,Z894⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z7121 u71 71) u108 108),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u121 Z2942 121),Z4198⟩,⟨⟨Z1148,Z6250,Z1148,Z1148⟩,⟨Z2249,(R Z7277 u108 108),Z2249,Z2249⟩,Z3202,Z4670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4918,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z6382,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2367,Z7323,Z2367,Z2367⟩,Z3259⟩,⟨⟨Z506,Z5072,Z506,Z506⟩,⟨Z1483,(R (R Z6917 u70 70) u80 80),Z1483,Z1483⟩,⟨Z2639,Z7492,Z2639,Z2639⟩,Z3412⟩,⟨⟨Z690,Z5491,Z690,Z690⟩,⟨(R u91 Z1597 91),(R Z7037 u71 71),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2834,(R Z7776 u108 108),Z2834,Z2834⟩,Z3820⟩,⟨⟨(R u27 Z941 27),(R Z6036 u70 70),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2130,(R Z7162 u71 71),Z2130,Z2130⟩,(R u121 (R u91 Z3029 91) 121),Z4318⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4957,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1350,Z6592,Z1350,Z1350⟩,⟨Z2409,(R Z7381 u108 108),Z2409,Z2409⟩,Z3276⟩,⟨⟨(R u91 Z557 91),Z5154,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1508,(R (R Z6940 u70 70) u80 80),Z1508,Z1508⟩,⟨(R u52 Z2659 52),(R Z7546 u108 108),(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3472⟩,⟨⟨Z738,Z5731,Z738,Z738⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z7065 u71 71),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u104 Z2888 104),(R Z7830 u108 108),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z4054⟩,⟨⟨(R (R Z1068 u5 5) u53 53),(R Z6078 u70 70),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R Z2217 u108 108),(R Z7191 u80 80),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z3136 121),Z4446⟩⟩,⟨⟨⟨(R (R u4 Z167 4) u8 8),Z5002,(R (R u4 Z167 4) u8 8),(R (R u4 Z167 4) u8 8)⟩,⟨(R u91 Z1387 91),Z6678,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2439,(R Z7412 u80 80),Z2439,Z2439⟩,Z3306⟩,⟨⟨Z630,Z5366,Z630,Z630⟩,⟨Z1530,(R Z6965 u70 70),Z1530,Z1530⟩,⟨(R u101 Z2736 101),Z7587,(R u101 Z2736 101),(R u101 Z2736 101)⟩,Z3603⟩,⟨⟨(R Z799 u8 8),Z5770,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u104 (R u98 Z1845 98) 104),(R (R Z7088 u71 71) u108 108),(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,(R u57 Z2929 57),Z4142⟩,⟨⟨Z1114,(R Z6148 u71 71),Z1114,Z1114⟩,⟨Z2235,(R Z7241 u108 108),Z2235,Z2235⟩,Z3182,Z4574⟩⟩,⟨⟨⟨(R u65 Z447 65),Z5029,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1423 91),(R (R Z6896 u70 70) u71 71),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2525 121),(R Z7460 u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3352⟩,⟨⟨Z674,Z5430,Z674,Z674⟩,⟨Z1549,(R Z7007 u70 70),Z1549,Z1549⟩,⟨Z2790,(R Z7698 u108 108),Z2790,Z2790⟩,Z3732⟩,⟨⟨Z904,Z5832,Z904,Z904⟩,⟨(R u101 Z1998 101),(R Z7126 u71 71),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2947 57),Z4218⟩,⟨⟨(R u88 Z1175 88),Z6272,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u101 Z2311 101),Z7285,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3206,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4928,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1249 88),(R Z6508 u108 108),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R Z2376 u102 102),Z7331,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3264⟩,⟨⟨Z510,Z5084,Z510,Z510⟩,⟨Z1495,(R Z6923 u70 70),Z1495,Z1495⟩,⟨(R Z2645 u116 116),Z7498,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3432⟩,⟨⟨Z707,Z5584,Z707,Z707⟩,⟨(R Z1627 u24 24),(R Z7044 u71 71),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2847,Z7782,Z2847,Z2847⟩,Z3854⟩,⟨⟨(R u91 Z982 91),(R (R Z6044 u70 70) u80 80),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u98 Z2152 98),(R Z7170 u71 71),(R u98 Z2152 98),(R u98 Z2152 98)⟩,Z3052,Z4338⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4963,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1356,(R Z6641 u108 108),Z1356,Z1356⟩,⟨Z2416,Z7386,Z2416,Z2416⟩,Z3281⟩,⟨⟨Z578,Z5179,Z578,Z578⟩,⟨Z1512,(R (R Z6945 u70 70) u80 80),Z1512,Z1512⟩,⟨(R u52 Z2663 52),(R Z7551 u108 108),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3519⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z5737,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z7069 u71 71) u80 80),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7840,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z4078⟩,⟨⟨Z1092,(R Z6090 u70 70),Z1092,Z1092⟩,⟨Z2222,(R Z7197 u80 80),Z2222,Z2222⟩,(R u121 Z3143 121),Z4498⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z5012,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1391 91),Z6702,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2448,(R Z7420 u80 80),Z2448,Z2448⟩,Z3312⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z5378,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1535,(R Z6970 u70 70),Z1535,Z1535⟩,⟨(R u101 Z2745 101),Z7602,(R u101 Z2745 101),(R u101 Z2745 101)⟩,Z3616⟩,⟨⟨(R u1 Z836 1),Z5775,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 Z1901 101),(R Z7094 u71 71),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2933 121),Z4158⟩,⟨⟨(R u88 Z1125 88),(R Z6164 u71 71),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2239,Z7246,Z2239,Z2239⟩,Z3193,Z4622⟩⟩,⟨⟨⟨Z465,Z5037,Z465,Z465⟩,⟨(R u91 Z1428 91),(R Z6901 u70 70),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2541,(R (R Z7472 u80 80) u108 108),Z2541,Z2541⟩,Z3359⟩,⟨⟨Z678,Z5440,Z678,Z678⟩,⟨(R u27 Z1558 27),(R (R Z7019 u70 70) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2803 u102 102),(R Z7712 u108 108),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3749⟩,⟨⟨Z909,Z5853,Z909,Z909⟩,⟨(R u104 Z2054 104),(R Z7140 u71 71),(R u104 Z2054 104),(R u104 Z2054 104)⟩,(R u121 Z2973 121),Z4234⟩,⟨⟨(R Z1200 u71 71),(R Z6316 u80 80),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u101 Z2320 101),(R Z7296 u80 80),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3210,Z4718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4905,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1234 88),(R Z6328 u80 80),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2342,(R Z7305 u80 80),Z2342,Z2342⟩,Z3239⟩,⟨⟨Z482,Z5053,Z482,Z482⟩,⟨Z1455,(R Z6908 u70 70),Z1455,Z1455⟩,⟨(R u98 Z2586 98),(R Z7480 u80 80),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3378⟩,⟨⟨Z683,Z5457,Z683,Z683⟩,⟨(R u91 Z1580 91),(R Z7025 u70 70),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2813,Z7718,Z2813,Z2813⟩,Z3756⟩,⟨⟨Z930,Z5869,Z930,Z930⟩,⟨(R u121 Z2093 121),(R (R Z7153 u71 71) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2978 121),Z4254⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4942,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6522,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2382,Z7364,Z2382,Z2382⟩,Z3269⟩,⟨⟨(R u91 Z541 91),Z5092,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1501,(R Z6930 u70 70),Z1501,Z1501⟩,⟨(R u52 Z2652 52),Z7517,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3445⟩,⟨⟨(R Z722 u70 70),Z5618,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R Z1655 u80 80),(R Z7051 u71 71),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2857,Z7794,Z2857,Z2857⟩,Z3868⟩,⟨⟨(R (R Z1039 u68 68) u116 116),(R Z6060 u70 70),(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R Z2166 u108 108),Z7182,(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R Z3101 u108 108),Z4362⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4976,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1379 91),(R Z6648 u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2430,(R Z7402 u80 80),Z2430,Z2430⟩,Z3293⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z5190,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨Z1518,(R Z6954 u70 70),Z1518,Z1518⟩,⟨(R u52 Z2670 52),Z7559,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3572⟩,⟨⟨Z783,Z5751,Z783,Z783⟩,⟨(R Z1813 u97 97),(R (R Z7077 u71 71) u80 80),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u57 Z2914 57),Z4106⟩,⟨⟨Z1101,(R Z6104 u71 71),Z1101,Z1101⟩,⟨Z2228,(R Z7208 u108 108),Z2228,Z2228⟩,Z3170,Z4530⟩⟩,⟨⟨⟨Z406,Z5018,Z406,Z406⟩,⟨(R u27 Z1400 27),(R (R (R Z6886 u70 70) u71 71) u80 80),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2464,(R Z7441 u80 80),Z2464,Z2464⟩,Z3319⟩,⟨⟨Z666,Z5408,Z666,Z666⟩,⟨Z1542,(R Z6989 u70 70),Z1542,Z1542⟩,⟨Z2766,(R Z7617 u108 108),Z2766,Z2766⟩,Z3645⟩,⟨⟨(R u65 Z875 65),Z5787,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u38 (R u37 Z1914 37) 38),(R Z7104 u71 71),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,(R u121 Z2939 121),Z4182⟩,⟨⟨(R u88 Z1136 88),(R Z6208 u108 108),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2245,(R Z7273 u108 108),Z2245,Z2245⟩,Z3199,Z4658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4915,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1240 88),(R Z6374 u108 108),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2358,Z7314,Z2358,Z2358⟩,Z3251⟩,⟨⟨Z498,Z5066,Z498,Z498⟩,⟨Z1475,(R Z6914 u70 70),Z1475,Z1475⟩,⟨(R u52 Z2600 52),(R Z7487 u80 80),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3386⟩,⟨⟨Z687,Z5474,Z687,Z687⟩,⟨(R u91 Z1591 91),(R Z7034 u70 70),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2829 u39 39) u53 53),Z7725,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩,Z3799⟩,⟨⟨Z934,(R (R Z6030 u70 70) u71 71),Z934,Z934⟩,⟨(R Z2112 u97 97),(R Z7158 u71 71),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2982 121),Z4290⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4951,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1324,(R Z6574 u108 108),Z1324,Z1324⟩,⟨Z2401,(R Z7377 u108 108),Z2401,Z2401⟩,Z3273⟩,⟨⟨(R u91 Z550 91),Z5127,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1505,(R (R Z6935 u70 70) u80 80),Z1505,Z1505⟩,⟨(R u52 Z2656 52),(R Z7532 u108 108),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3469⟩,⟨⟨Z728,Z5716,Z728,Z728⟩,⟨(R u98 Z1758 98),(R (R Z7061 u71 71) u108 108),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u52 Z2864 52),(R Z7822 u108 108),(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3881⟩,⟨⟨(R (R Z1065 u5 5) u53 53),(R (R Z6074 u70 70) u108 108),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z2209,Z7187,Z2209,Z2209⟩,(R u57 Z3112 57),Z4394⟩⟩,⟨⟨⟨(R (R u4 Z164 4) u8 8),Z4988,(R (R u4 Z164 4) u8 8),(R (R u4 Z164 4) u8 8)⟩,⟨(R u91 Z1383 91),Z6666,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2434,(R Z7408 u80 80),Z2434,Z2434⟩,Z3301⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z5317,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨Z1526,(R Z6960 u70 70),Z1526,Z1526⟩,⟨(R u101 Z2729 101),Z7583,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3593⟩,⟨⟨Z793,Z5764,Z793,Z793⟩,⟨(R u4 Z1827 4),(R Z7082 u71 71),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2924 57),Z4126⟩,⟨⟨Z1105,(R (R Z6142 u71 71) u108 108),Z1105,Z1105⟩,⟨Z2232,Z7222,Z2232,Z2232⟩,Z3178,Z4550⟩⟩,⟨⟨⟨(R u1 Z424 1),Z5022,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1404 27),(R (R Z6892 u70 70) u71 71),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2516 121),(R Z7456 u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3339⟩,⟨⟨Z671,Z5414,Z671,Z671⟩,⟨Z1546,(R Z7003 u70 70),Z1546,Z1546⟩,⟨Z2784,Z7622,Z2784,Z2784⟩,Z3708⟩,⟨⟨Z896,Z5799,Z896,Z896⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z7122 u71 71),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u121 Z2943 121),Z4206⟩,⟨⟨Z1160,(R Z6266 u108 108),Z1160,Z1160⟩,⟨(R u101 Z2304 101),Z7280,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3203,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4920,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1245 88),(R Z6422 u108 108),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2368,(R Z7325 u108 108),Z2368,Z2368⟩,Z3260⟩,⟨⟨Z507,Z5078,Z507,Z507⟩,⟨Z1487,(R Z6918 u70 70),Z1487,Z1487⟩,⟨(R Z2641 u116 116),(R Z7494 u108 108),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3413⟩,⟨⟨Z691,Z5505,Z691,Z691⟩,⟨(R u91 Z1598 91),(R (R Z7038 u71 71) u80 80),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2840,(R Z7777 u108 108),Z2840,Z2840⟩,Z3823⟩,⟨⟨(R u91 Z971 91),(R Z6038 u70 70),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2140,(R Z7164 u71 71),Z2140,Z2140⟩,(R u121 (R u91 Z3038 91) 121),Z4322⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4959,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1351,(R Z6630 u108 108),Z1351,Z1351⟩,⟨Z2411,(R Z7382 u108 108),Z2411,Z2411⟩,Z3277⟩,⟨⟨(R u91 Z558 91),Z5175,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1509,(R (R Z6941 u70 70) u80 80),Z1509,Z1509⟩,⟨(R u52 Z2660 52),(R Z7547 u108 108),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3489⟩,⟨⟨Z739,Z5732,Z739,Z739⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z7066 u71 71),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u88 Z2889 88),(R Z7831 u108 108),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z4062⟩,⟨⟨Z1086,(R Z6080 u70 70),Z1086,Z1086⟩,⟨(R Z2219 u108 108),(R Z7193 u80 80),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z3137 121),Z4470⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z5003,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1388 91),Z6680,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2441,(R Z7414 u80 80),Z2441,Z2441⟩,Z3309⟩,⟨⟨(R Z639 u5 5),Z5375,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1531,(R Z6966 u70 70),Z1531,Z1531⟩,⟨(R u101 Z2738 101),(R Z7598 u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3613⟩,⟨⟨(R Z801 u8 8),Z5771,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 Z1895 101),(R Z7089 u71 71),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2930 121),Z4146⟩,⟨⟨Z1115,(R Z6152 u71 71),Z1115,Z1115⟩,⟨Z2236,Z7242,Z2236,Z2236⟩,Z3186,Z4578⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5032,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1424 91),(R (R Z6898 u70 70) u71 71),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2529 121),(R (R Z7468 u80 80) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3353⟩,⟨⟨Z675,Z5431,Z675,Z675⟩,⟨Z1550,(R Z7008 u70 70),Z1550,Z1550⟩,⟨Z2797,Z7700,Z2797,Z2797⟩,Z3742⟩,⟨⟨Z905,Z5847,Z905,Z905⟩,⟨(R u104 Z2043 104),(R Z7127 u71 71),(R u104 Z2043 104),(R u104 Z2043 104)⟩,(R u57 Z2950 57),Z4222⟩,⟨⟨(R u88 Z1176 88),Z6276,(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨(R u101 Z2313 101),Z7291,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3207,Z4690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4930,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6510,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2377 u102 102),(R Z7346 u108 108),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3265⟩,⟨⟨Z511,Z5085,Z511,Z511⟩,⟨Z1496,(R (R Z6925 u70 70) u108 108),Z1496,Z1496⟩,⟨(R u52 Z2648 52),Z7499,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3433⟩,⟨⟨Z716,Z5587,Z716,Z716⟩,⟨(R Z1628 u24 24),(R (R Z7046 u71 71) u108 108),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2853,Z7784,Z2853,Z2853⟩,Z3859⟩,⟨⟨Z989,(R Z6048 u70 70),Z989,Z989⟩,⟨(R u98 Z2160 98),(R Z7171 u71 71),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u52 Z3069 52),Z4342⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4964,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1357,(R Z6642 u108 108),Z1357,Z1357⟩,⟨Z2418,Z7389,Z2418,Z2418⟩,Z3282⟩,⟨⟨(R u4 Z580 4),Z5180,(R u4 Z580 4),(R u4 Z580 4)⟩,⟨Z1513,(R Z6946 u70 70),Z1513,Z1513⟩,⟨(R u52 Z2664 52),Z7552,(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3524⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z5747,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z7071 u71 71) u80 80),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u104 Z2899 104),Z7841,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z4082⟩,⟨⟨Z1093,(R Z6092 u70 70),Z1093,Z1093⟩,⟨Z2224,(R Z7199 u80 80),Z2224,Z2224⟩,(R u121 Z3144 121),Z4502⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z5013,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z1392 91),Z6704,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2451,(R Z7435 u80 80),Z2451,Z2451⟩,Z3314⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z5379,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨Z1536,(R Z6983 u70 70),Z1536,Z1536⟩,⟨(R u101 Z2746 101),(R Z7612 u108 108),(R u101 Z2746 101),(R u101 Z2746 101)⟩,Z3618⟩,⟨⟨(R u1 Z842 1),Z5776,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u101 Z1902 101),(R Z7096 u71 71),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2934 121),Z4162⟩,⟨⟨Z1128,(R Z6166 u71 71),Z1128,Z1128⟩,⟨Z2240,Z7247,Z2240,Z2240⟩,Z3194,Z4626⟩⟩,⟨⟨⟨Z471,Z5038,Z471,Z471⟩,⟨(R u91 Z1429 91),(R (R Z6902 u70 70) u80 80),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u52 Z2554 52),(R (R Z7473 u80 80) u108 108),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3372⟩,⟨⟨Z679,Z5441,Z679,Z679⟩,⟨(R u27 Z1559 27),(R (R Z7020 u70 70) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2804 u102 102),(R Z7713 u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3750⟩,⟨⟨Z916,Z5854,Z916,Z916⟩,⟨(R u104 (R u72 Z2055 72) 104),(R Z7142 u71 71),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,(R u121 Z2974 121),Z4238⟩,⟨⟨(R u88 Z1229 88),(R (R Z6321 u80 80) u108 108),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u101 Z2322 101),(R Z7298 u80 80),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3211,Z4722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23540 ok23540)
