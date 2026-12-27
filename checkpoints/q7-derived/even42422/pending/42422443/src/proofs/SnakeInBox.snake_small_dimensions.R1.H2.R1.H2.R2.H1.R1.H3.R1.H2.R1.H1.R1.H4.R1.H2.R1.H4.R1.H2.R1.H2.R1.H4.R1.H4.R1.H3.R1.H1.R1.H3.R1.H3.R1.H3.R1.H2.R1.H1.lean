import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s26080 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3375457) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 9150539909450900865052) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 8560009910810986151962) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1925227)) (node (node (lf 14161240211) (lf 1116999920173121560) (lf 14161240211) (lf 14161240211)) (node (lf 11142328850567662002214) (lf 9150666016837537234984) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 121510330785989) (lf 8117414159328276348964) (lf 121510330785989) (lf 121510330785989)) (lf 1007733)) (node (node (lf 981886983952629915) (lf 954870335466537012) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515671) (lf 9372081013107238862932) (lf 1515671) (lf 1515671)) (node (lf 69825498701903) (lf 129757271130206) (lf 69825498701903) (lf 69825498701903)) (lf 16980484317)) (node (node (lf 122606218076311) (lf 1144039662764933220) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592303) (lf 6936696425724523053070) (lf 4362592303) (lf 4362592303)) (lf 1892455) (lf 3522841))) (node (node (node (lf 4630814725) (lf 3211631) (lf 4630814725) (lf 4630814725)) (node (lf 10920724719606218145828) (lf 9371972895929856196636) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1695939) (lf 1261594) (lf 1695939) (lf 1695939)) (lf 68727060930661)) (node (node (lf 117108525703317) (lf 1116999920441557020) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715618958) (lf 8412670162993851039802) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1540282755446259734) (lf 108863462883376) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 8389566565)) (node (node (lf 51129505521685) (lf 1080971125435793466) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953526453) (lf 81373255860236) (lf 12953526453) (lf 12953526453)) (lf 1843297) (lf 140203773386943)) (node (node (lf 53330676293663) (lf 6198817663272125448220) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325151) (lf 107761669537806) (lf 17114325151) (lf 17114325151)) (lf 1908841) (lf 3522857))) (node (node (node (lf 13490266265) (lf 3506553) (lf 13490266265) (lf 13490266265)) (node (lf 15637881001) (lf 9371846796239801221150) (lf 15637881001) (lf 15637881001)) (node (lf 13758931085) (lf 7231916398394055458848) (lf 13758931085) (lf 13758931085)) (lf 69826572574767)) (node (node (lf 10671546515) (lf 1135014319085289502) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783081) (lf 9298276008120105762874) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698569883) (lf 120958896275516) (lf 14698569883) (lf 14698569883)) (lf 9298276040562678857908)) (node (node (lf 88521223348365) (lf 1026930679290298440) (lf 88521223348365) (lf 88521223348365)) (node (lf 138001394393243) (lf 8560009903114404757516) (lf 138001394393243) (lf 138001394393243)) (lf 15504007331) (lf 16980517057)) (node (node (lf 123705863938201) (lf 8486258964412544385052) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953526433) (lf 5903651739295679725588) (lf 12953526433) (lf 12953526433)) (lf 57731139051561) (lf 3440955))) (node (node (node (lf 113260302033030) (lf 107214463729675) (lf 113260302033030) (lf 113260302033030)) (node (lf 1941645) (lf 8855301938875533361192) (lf 1941645) (lf 1941645)) (node (lf 14966972559) (lf 127554087092256) (lf 14966972559) (lf 14966972559)) (lf 62129856946225)) (node (node (lf 10268893333) (lf 878300895061114926) (lf 10268893333) (lf 10268893333)) (node (lf 134702859460757) (lf 9150611991234194735176) (lf 134702859460757) (lf 134702859460757)) (node (lf 139103053766813) (lf 1622086) (lf 139103053766813) (lf 139103053766813)) (lf 16846119099)) (node (node (lf 18144022454287) (lf 1026938375871692886) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685107381) (lf 122055186694156) (lf 12685107381) (lf 12685107381)) (lf 134706081112293) (lf 3178765)) (node (node (lf 1859747) (lf 8264952078723155656732) (lf 1859747) (lf 1859747)) (node (lf 125908377215173) (lf 8117414150532183326740) (lf 125908377215173) (lf 125908377215173)) (lf 136905372803301) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (node (lf 11342766243) (lf 8855401011470265925660) (lf 11342766243) (lf 11342766243)) (node (lf 180326886875206) (lf 8117306067439661121562) (lf 180326886875206) (lf 180326886875206)) (lf 16040960235)) (node (node (lf 46731190542357) (lf 878294296783290396) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040468655) (lf 9298113871936450363438) (lf 16040468655) (lf 16040468655)) (node (lf 121510330671253) (lf 120957285662756) (lf 121510330671253) (lf 121510330671253)) (lf 2056437)) (node (node (lf 18143888236565) (lf 1035935128759353396) (lf 18143888236565) (lf 18143888236565)) (node (lf 104465954029718) (lf 9298276029010826690656) (lf 104465954029718) (lf 104465954029718)) (node (lf 52232909938719) (lf 130857722298476) (lf 52232909938719) (lf 52232909938719)) (lf 139104664395965)) (node (node (lf 122608365592719) (lf 1144040762276560998) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341883) (lf 7231862345302922264590) (lf 8523341883) (lf 8523341883)) (lf 13208337187768711561254) (lf 3277083))) (node (node (node (lf 4765048839) (lf 3441009) (lf 4765048839) (lf 4765048839)) (node (lf 10920940896786848227366) (lf 9150666010240467468316) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1925315) (lf 129752707727386) (lf 1925315) (lf 1925315)) (lf 13429734148749317144652)) (node (node (lf 954848893111279762) (lf 878297595452440606) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 62125695688745) (lf 9298113878533520130106) (lf 62125695688745) (lf 62125695688745)) (node (lf 118211594469526) (lf 122057602613296) (lf 118211594469526) (lf 118211594469526)) (lf 7852564533)) (node (node (lf 33537050976269) (lf 900827140743299136) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953526441) (lf 7231817308207136849932) (lf 12953526441) (lf 12953526441)) (lf 193520556818464) (lf 17114833121)) (node (node (lf 53330676293661) (lf 7895918118056491204636) (lf 53330676293661) (lf 53330676293661)) (node (lf 11806208975238779568160) (lf 108861181181966) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 57731273498665) (lf 3375413))) (node (node (node (lf 109962438312070) (lf 3375485) (lf 109962438312070) (lf 109962438312070)) (node (lf 1925295) (lf 9298167906335885885470) (lf 1925295) (lf 1925295)) (node (lf 1062970472097415308) (lf 8781442900588476366880) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 110621361578709332567638062)) (node (node (lf 14429642887) (lf 878304193193394216) (lf 14429642887) (lf 14429642887)) (node (lf 16174686377) (lf 8855392024062220468288) (lf 16174686377) (lf 16174686377)) (node (lf 53332555817045) (lf 8781641074365243818044) (lf 53332555817045) (lf 53332555817045)) (lf 1693419988130267192)) (node (node (lf 121506840682637) (lf 1135017070347386952) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738222026805) (lf 8117360102938608271372) (lf 35738222026805) (lf 35738222026805)) (lf 59930430971941) (lf 16711950529)) (node (node (lf 1008894837821505688) (lf 9371702679952213475356) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 565315) (lf 84672327663636) (lf 565315) (lf 565315)) (lf 66527500509225) (lf 3309885))) (node (node (node (lf 2214715405) (lf 878294296514854936) (lf 2214715405) (lf 2214715405)) (node (lf 12685025421) (lf 8855337967672552390696) (lf 12685025421) (lf 12685025421)) (node (lf 5839167571) (lf 122056528871456) (lf 5839167571) (lf 5839167571)) (lf 13577312605488510992432)) (node (node (lf 12416393365) (lf 954870335063883822) (lf 12416393365) (lf 12416393365)) (node (lf 1098981675520925844) (lf 9371981927318366765128) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 139103053717661) (lf 129755660517446) (lf 139103053717661) (lf 139103053717661)) (lf 14020088513050675347516)) (node (node (lf 52228882915343) (lf 1135024766928781398) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557138589) (lf 120955675049996) (lf 106115557138589) (lf 106115557138589)) (lf 134705812644005) (lf 3326221)) (node (node (lf 10773348927599102173218) (lf 8264979100320919928860) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1026937276964839618) (lf 1212436) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 136904835899561) (lf 3162443)))) (node (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (node (lf 11745419427) (lf 8855446047466539712540) (lf 11745419427) (lf 11745419427)) (node (lf 127556839325892) (lf 8707655920994969059354) (lf 127556839325892) (lf 127556839325892)) (lf 16040943843)) (node (node (lf 83418980732527781374738436) (lf 878307490923020316) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131404458762415) (lf 8855301945472603127860) (lf 131404458762415) (lf 131404458762415)) (node (lf 1098999269653364884) (lf 130852890460196) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2056403)) (node (node (lf 15944730714125) (lf 1144021519816441908) (lf 15944730714125) (lf 15944730714125)) (node (lf 3825639449) (lf 9298240002412830916708) (lf 3825639449) (lf 3825639449)) (lf 140202833862815) (lf 1720444884831944766)) (node (node (lf 8191210140627843104910) (lf 1135043458626453624) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575599) (lf 8707601871202370748430) (lf 12953575599) (lf 12953575599)) (lf 128108608413863) (lf 3227941))) (node (node (node (lf 1630343) (lf 3391859) (lf 1630343) (lf 1630343)) (node (lf 128104984289447) (lf 9372062967922403770396) (lf 128104984289447) (lf 128104984289447)) (node (lf 6241755205) (lf 8191345245313766752282) (lf 6241755205) (lf 6241755205)) (lf 139104396091621)) (node (node (lf 1237015) (lf 900827138461597726) (lf 1237015) (lf 1237015)) (node (lf 4362477609) (lf 8486511182484352008250) (lf 4362477609) (lf 4362477609)) (node (lf 6376104027) (lf 120958090969136) (lf 6376104027) (lf 6376104027)) (lf 16712114389)) (node (node (lf 88521223397525) (lf 1026927930309902400) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622809) (lf 8191048000041778364428) (lf 16711622809) (lf 16711622809)) (lf 15101321377) (lf 17114800321)) (node (node (lf 6510092321) (lf 9150296715071022415900) (lf 6510092321) (lf 6510092321)) (node (lf 106115691323553) (lf 127552879132686) (lf 106115691323553) (lf 106115691323553)) (lf 66527500755017) (lf 3506485))) (node (node (node (lf 221195) (lf 3539325) (lf 221195) (lf 221195)) (node (lf 1548465) (lf 8855220874082240544808) (lf 1548465) (lf 1548465)) (node (lf 5302181903) (lf 8560136014899087638560) (lf 5302181903) (lf 5302181903)) (lf 140203907735727)) (node (node (lf 31338296188949) (lf 963877533915988008) (lf 31338296188949) (lf 31338296188949)) (node (lf 33538930286613) (lf 8855473088855513284672) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332555767837) (lf 122058944790596) (lf 53332555767837) (lf 53332555767837)) (lf 136905574121656)) (node (node (lf 121508719730829) (lf 1008922877850550356) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860061) (lf 103363488743436) (lf 68723570860061) (lf 68723570860061)) (lf 107598678076773038304280612) (lf 1144052860462039232)) (node (node (lf 1008911880453062808) (lf 7895990175650529263644) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1728707) (lf 7231844334202947633172) (lf 1728707) (lf 1728707)) (lf 136904835916005) (lf 3440961))) (node (node (node (lf 149536802717708) (lf 878307490654584856) (lf 149536802717708) (lf 149536802717708)) (node (lf 15906349221) (lf 9298113868637915480104) (lf 15906349221) (lf 15906349221)) (node (lf 14430134419) (lf 8781641058972081029152) (lf 14430134419) (lf 14430134419)) (lf 16175194349)) (node (node (lf 32437673631771) (lf 1035935128356700206) (lf 32437673631771) (lf 32437673631771)) (node (lf 466983) (lf 9372081006510169096264) (lf 466983) (lf 466983)) (node (lf 9298167940976811278492) (lf 1818718) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 16980599021)) (node (node (lf 105014166282395) (lf 1080987068958376032) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472861) (lf 8781695091172493295628) (lf 139101174472861) (lf 139101174472861)) (lf 130307497435301) (lf 3457297)) (node (node (lf 99517145063587) (lf 9371783744745506291740) (lf 99517145063587) (lf 99517145063587)) (node (lf 98530627489893313900199942) (lf 129752305074196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 132506789159081) (lf 3490133)))) (node (node (node (node (lf 2483134469) (lf 3244397) (lf 2483134469) (lf 2483134469)) (node (lf 15503515783) (lf 8486529180390187106332) (lf 15503515783) (lf 15503515783)) (node (lf 1695949) (lf 8781496940485470027802) (lf 1695949) (lf 1695949)) (lf 2056427)) (node (node (lf 99516339626131) (lf 1008913529384468508) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226767) (lf 8855464075059188760628) (lf 12819226767) (lf 12819226767)) (node (lf 1761367) (lf 107763951239216) (lf 1761367) (lf 1761367)) (lf 8389599349)) (node (node (lf 51129237069837) (lf 963877535123947578) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120705081) (lf 5903624713299868942348) (lf 8120705081) (lf 8120705081)) (lf 9371954918371161194654) (lf 17114816703)) (node (node (lf 35736342749213) (lf 8855301930079440338968) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325087) (lf 8191147080333092323342) (lf 12819325087) (lf 12819325087)) (lf 1071984270166999206) (lf 3375401))) (node (node (node (lf 13355901063) (lf 3408249) (lf 13355901063) (lf 13355901063)) (node (lf 15637749925) (lf 8855247890182446678046) (lf 15637749925) (lf 15637749925)) (node (lf 6241755149) (lf 6493992592248802672672) (lf 6241755149) (lf 6241755149)) (lf 9298240007368016167116)) (node (node (lf 10268893331) (lf 1026927928028200990) (lf 10268893331) (lf 10268893331)) (node (lf 11216124835161333678120) (lf 9371954898024021098554) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14832853203) (lf 8781695110963702595632) (lf 14832853203) (lf 14832853203)) (lf 16980549813)) (node (node (lf 86322065875085) (lf 1135014321366990912) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414197357364871227) (lf 7231844329804901122060) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 6913040483) (lf 16980582641)) (node (node (lf 106113677910169) (lf 7379454319987958022172) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953559217) (lf 122055320911886) (lf 12953559217) (lf 12953559217)) (lf 62129454227529) (lf 3424567))) (node (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 1351821) (lf 8855274917277769089064) (lf 1351821) (lf 1351821)) (node (lf 14966972615) (lf 8117450185926272122912) (lf 14966972615) (lf 14966972615)) (lf 9372026984762365821102)) (node (node (lf 1261038683667218452) (lf 1080971124227833896) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 11363716799950966136852) (lf 9371909869724328706120) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 105181121531399715726917660) (lf 120959433146436) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 8523833403)) (node (node (lf 8117414157133615939724) (lf 1117009268907638868) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570810909) (lf 8117450174931155845132) (lf 68723570810909) (lf 68723570810909)) (lf 128108474425509) (lf 3318163)) (node (node (lf 11208532131) (lf 8855220867485170778140) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 90169885884436) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 132506789404841) (lf 3178821))) (node (node (node (lf 10134659219) (lf 1008913529116033048) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 8855464068462118993960) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 96768029491236) (lf 46734814781461) (lf 46734814781461)) (lf 16175177961)) (node (node (lf 102815008792731) (lf 1144021519413788718) (lf 102815008792731) (lf 102815008792731)) (node (lf 319511) (lf 8855464092651374805076) (lf 319511) (lf 319511)) (node (lf 69825498701915) (lf 122060555403356) (lf 69825498701915) (lf 69825498701915)) (lf 139105067049149)) (node (node (lf 105014166282383) (lf 1035953271707844708) (lf 105014166282383) (lf 105014166282383)) (node (lf 16980091037) (lf 8117234003248553295886) (lf 16980091037) (lf 16980091037)) (lf 8707908163813707907236) (lf 3277077)) (node (node (lf 15369314469) (lf 9371846795140289593372) (lf 15369314469) (lf 15369314469)) (node (lf 127008023060679) (lf 7231844337501482516506) (lf 127008023060679) (lf 127008023060679)) (lf 8855486620552901755048) (lf 3244381))))) (node (node (node (node (node (lf 155655) (lf 3490145) (lf 155655) (lf 155655)) (node (lf 3154452519) (lf 9298113862040845713436) (lf 3154452519) (lf 3154452519)) (node (lf 8486466157489704943750) (lf 8707583863400931000346) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7449976939)) (node (node (lf 945840594210685075) (lf 1135014318682636312) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11879702695) (lf 8264979110216524578862) (lf 11879702695) (lf 11879702695)) (node (lf 121510330785941) (lf 107763145932836) (lf 121510330785941) (lf 121510330785941)) (lf 958563)) (node (node (lf 981886983818403986) (lf 963877534721294388) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564839) (lf 9298167937122211463254) (lf 1564839) (lf 1564839)) (node (lf 53332689936415) (lf 130856782774366) (lf 53332689936415) (lf 53332689936415)) (lf 16980484285)) (node (node (lf 105014032031887) (lf 1080990367493259366) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592287) (lf 87970459942926) (lf 4362592287) (lf 4362592287)) (lf 61029942616135) (lf 3162395))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 89464347826477860678582308) (lf 8855473069064303984668) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1794255) (lf 120956614574106) (lf 1794255) (lf 1794255)) (lf 62129722662989)) (node (node (lf 117110136316053) (lf 1135014318951071772) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 8486457139288823463994) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 8707755012281399296048) (lf 122609976631495) (lf 122609976631495)) (lf 8389566549)) (node (node (lf 33537319477261) (lf 1116999922454822970) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416622761) (lf 8117234002149041668108) (lf 12416622761) (lf 12416622761)) (lf 53332690051105) (lf 1148555359906676926)) (node (node (lf 35736342732825) (lf 6420178592157042720796) (lf 35736342732825) (lf 35736342732825)) (node (lf 1581121) (lf 8191237152325639897102) (lf 1581121) (lf 1581121)) (lf 62129454243941) (lf 3359023))) (node (node (node (lf 11275534470) (lf 3539321) (lf 11275534470) (lf 11275534470)) (node (lf 8560118009301034123428) (lf 8265096195010743402526) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906611405) (lf 96767761055776) (lf 15906611405) (lf 15906611405)) (lf 69826438291503)) (node (node (lf 14429642899) (lf 1144021518340046878) (lf 14429642899) (lf 14429642899)) (node (lf 132503030849705) (lf 9372062984415078187066) (lf 132503030849705) (lf 132503030849705)) (node (lf 16846119067) (lf 122058407919676) (lf 16846119067) (lf 16846119067)) (lf 2039929)) (node (node (lf 103914654638229) (lf 1035937878545055816) (lf 103914654638229) (lf 103914654638229)) (node (lf 16845856923) (lf 90169349013516) (lf 16845856923) (lf 16845856923)) (lf 8634112179769926238370) (lf 16980385985)) (node (node (lf 123708011454621) (lf 8855193845887406506012) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953460897) (lf 6936669407425293664276) (lf 12953460897) (lf 12953460897)) (lf 66528037642313) (lf 3522875))) (node (node (node (lf 113261375774854) (lf 107215269134347) (lf 113261375774854) (lf 113261375774854)) (node (lf 12685025445) (lf 7822320299542938452008) (lf 12685025445) (lf 12685025445)) (node (lf 16040714383) (lf 129753110380576) (lf 16040714383) (lf 16040714383)) (lf 62129856913457)) (node (node (lf 10805780631) (lf 878304193596047406) (lf 10805780631) (lf 10805780631)) (node (lf 134702322458773) (lf 9371972920119112007752) (lf 134702322458773) (lf 134702322458773)) (node (lf 139103322218709) (lf 120959567364166) (lf 139103322218709) (lf 139103322218709)) (lf 9372081034554964132026)) (node (node (lf 52229017165851) (lf 1035945575126450262) (lf 52229017165851) (lf 52229017165851)) (node (lf 12685107357) (lf 127552744914956) (lf 12685107357) (lf 12685107357)) (lf 130307766132933) (lf 3244301)) (node (node (lf 1351717) (lf 8486313007608072929308) (lf 1351717) (lf 1351717)) (node (lf 954875284611965122) (lf 107762072190996) (lf 954875284611965122) (lf 954875284611965122)) (lf 132506789388489) (lf 3162439)))) (node (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (node (lf 11745435815) (lf 9371909845535072895004) (lf 11745435815) (lf 11745435815)) (node (lf 13490512069) (lf 96767358402586) (lf 13490512069) (lf 13490512069)) (lf 15906726115)) (node (node (lf 46732801155093) (lf 878297595318222876) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524477583) (lf 8855446057362144362542) (lf 97318524477583) (lf 97318524477583)) (node (lf 134705007206549) (lf 122056797306916) (lf 134705007206549) (lf 134705007206549)) (lf 2007267)) (node (node (lf 18143888236557) (lf 1080971125033140276) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515577) (lf 8855473108646722584676) (lf 1515577) (lf 1515577)) (node (lf 69825364418591) (lf 129757136912476) (lf 69825364418591) (lf 69825364418591)) (lf 9335178535360133824700)) (node (node (lf 7010483411371519295630) (lf 1117024662070427760) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341871) (lf 90169483231246) (lf 8523341871) (lf 8523341871)) (lf 131407277777123) (lf 3293467))) (node (node (node (lf 1171591) (lf 3457393) (lf 1171591) (lf 1171591)) (node (lf 10920940896786848227364) (lf 9298239962830412316700) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1925339) (lf 130852219371546) (lf 1925339) (lf 1925339)) (lf 13429788193594314408012)) (node (node (lf 954862087250813074) (lf 878300893987373086) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362477615) (lf 9371900854828492554298) (lf 4362477615) (lf 4362477615)) (node (lf 122060220711062) (lf 127555160834096) (lf 122060220711062) (lf 122060220711062)) (lf 7852433461)) (node (node (lf 51129237020685) (lf 954870336271843392) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953526425) (lf 84671790792716) (lf 12953526425) (lf 12953526425)) (lf 193520556802080) (lf 17114833089)) (node (node (lf 4362346521) (lf 8264852999531353325596) (lf 4362346521) (lf 4362346521)) (node (lf 11806208975238779502624) (lf 1163278) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 66528037642343) (lf 3391797))) (node (node (node (lf 13423149208) (lf 3391869) (lf 13423149208) (lf 13423149208)) (node (lf 1532067) (lf 8855464062964560855070) (lf 1532067) (lf 1532067)) (node (lf 1695823) (lf 7231970441589584003104) (lf 1695823) (lf 1695823)) (lf 110621361574202983892762670)) (node (node (lf 7895918115861830975622) (lf 878307491728326696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16174817457) (lf 9298113881832055013440) (lf 16174817457) (lf 16174817457)) (node (lf 68725718605853) (lf 108864805060676) (lf 68725718605853) (lf 68725718605853)) (lf 206716307046456)) (node (node (lf 121508719763613) (lf 1144024264971190283) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026781) (lf 8707655913298387664908) (lf 35738222026781) (lf 35738222026781)) (lf 57731139018789) (lf 16175079617)) (node (node (lf 8265006124671624773784) (lf 6862972507520915324956) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 581699) (lf 8117261028144852451348) (lf 581699) (lf 581699)) (lf 108807456308923179341512744) (lf 3350935))) (node (node (node (lf 3288457229) (lf 878297595049787416) (lf 3288457229) (lf 3288457229)) (node (lf 15906349233) (lf 9150485872852442087464) (lf 15906349233) (lf 15906349233)) (node (lf 14430150867) (lf 129753110380576) (lf 14430150867) (lf 14430150867)) (lf 1657386792662138928)) (node (node (lf 12416458905) (lf 963877534318641198) (lf 12416458905) (lf 12416458905)) (node (lf 1098979476296204436) (lf 9150666034429723279432) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9298167940976811344076) (lf 130855172161606) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 14020088513050675216444)) (node (node (lf 52231030431771) (lf 1144031966183538774) (lf 52231030431771) (lf 52231030431771)) (node (lf 139101174472885) (lf 129751768203276) (lf 139101174472885) (lf 139101174472885)) (lf 128108474179749) (lf 3162383)) (node (node (lf 10773348921001831055364) (lf 8855274910680699322396) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630279) (lf 120956211920916) (lf 1630279) (lf 1630279)) (lf 128108474212521) (lf 3195211)))) (node (node (node (node (lf 1597603) (lf 3211625) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 9150593952646429409308) (lf 15503515811) (lf 15503515811)) (node (lf 876621) (lf 7231970438291049119770) (lf 876621) (lf 876621)) (lf 16846282987)) (node (node (lf 83418980840616371454885892) (lf 900827138327379996) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 131403519221903) (lf 9371846808334429126708) (lf 131403519221903) (lf 131403519221903)) (node (lf 1098995421161226388) (lf 127554355527716) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1859795)) (node (node (lf 33537051025429) (lf 878307492936286266) (lf 33537051025429) (lf 33537051025429)) (node (lf 8120639541) (lf 9150666050922397696102) (lf 8120639541) (lf 8120639541)) (lf 140202699579551) (lf 1720444884026638398)) (node (node (lf 8191210140627843072142) (lf 1144050657881211000) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575583) (lf 96766553096206) (lf 12953575583) (lf 12953575583)) (lf 127008828350631) (lf 3260709))) (node (node (node (lf 10134610055) (lf 3539315) (lf 10134610055) (lf 10134610055)) (node (lf 15637749927) (lf 9372080982320913285148) (lf 15637749927) (lf 15637749927)) (node (lf 7315497029) (lf 8560280126788628873242) (lf 7315497029) (lf 7315497029)) (lf 16175177957)) (node (node (lf 2080579607) (lf 954870333990141982) (lf 2080579607) (lf 2080579607)) (node (lf 62126769446953) (lf 8855446063959214129210) (lf 62126769446953) (lf 62126769446953)) (node (lf 6241869851) (lf 130853695766576) (lf 6241869851) (lf 6241869851)) (lf 16712114357)) (node (node (lf 88521223397517) (lf 1035935129564659776) (lf 88521223397517) (lf 88521223397517)) (node (lf 1531963) (lf 8559982881516640485388) (lf 1531963) (lf 1531963)) (lf 15101304993) (lf 17114734817)) (node (node (lf 88521357631641) (lf 9297870667660967264284) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575601) (lf 129751902421006) (lf 12953575601) (lf 12953575601)) (lf 66527500754985) (lf 3522869))) (node (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 1450125) (lf 9297969753449839362088) (lf 1450125) (lf 1450125)) (node (lf 7449862223) (lf 8781496943784004911136) (lf 7449862223) (lf 7449862223)) (lf 140203773452463)) (node (node (lf 10330428900450345598996) (lf 1008913530189774888) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 31339638464533) (lf 8412670170690432434248) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725987057693) (lf 127556503011396) (lf 68725987057693) (lf 68725987057693)) (lf 2056315)) (node (node (lf 6936696433977169445004) (lf 1026937276360065108) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738221977629) (lf 8117414146134136815628) (lf 35738221977629) (lf 35738221977629)) (lf 107598678058756990325784612) (lf 1144052859925168320)) (node (node (lf 1335331) (lf 8264925057125391384604) (lf 1335331) (lf 1335331)) (node (lf 1859779) (lf 87970862596116) (lf 1859779) (lf 1859779)) (lf 128108608659657) (lf 3473729))) (node (node (node (lf 149536802865164) (lf 900827138058944536) (lf 149536802865164) (lf 149536802865164)) (node (lf 15906152589) (lf 8855446054063609479208) (lf 15906152589) (lf 15906152589)) (node (lf 14698569875) (lf 8781713116566119088160) (lf 14698569875) (lf 14698569875)) (lf 16175194345)) (node (node (lf 85232590831888008332066826) (lf 1080971124630487086) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 466967) (lf 8412724220483030745172) (lf 466967) (lf 466967)) (node (lf 9298154428528259072156) (lf 1900648) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 16980599005)) (node (node (lf 122606352326811) (lf 1117015865977405536) (lf 122606352326811) (lf 122606352326811)) (node (lf 12685058205) (lf 8781713105571002810380) (lf 12685058205) (lf 12685058205)) (lf 134705543946405) (lf 3178773)) (node (node (lf 12148056227) (lf 8412616103305648078876) (lf 12148056227) (lf 12148056227)) (node (lf 98531217785703672605851654) (lf 130851816718356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 136904835670185) (lf 3359063)))) (node (node (node (node (lf 4630618117) (lf 3309933) (lf 4630618117) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 8855464061865049227292) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679555) (lf 107762474844186) (lf 1679555) (lf 1679555)) (lf 1941613)) (node (node (lf 117108525670547) (lf 1026927927893983260) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040583343) (lf 8855473082258443518004) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 107763951239216) (lf 52232641372183) (lf 52232641372183)) (lf 8121131109)) (node (node (lf 51131384569883) (lf 1008913531397734458) (lf 51131384569883) (lf 51131384569883)) (node (lf 3825541145) (lf 6936642381429482881036) (lf 3825541145) (lf 3825541145)) (lf 9371954918371161129118) (lf 17114718431)) (node (node (lf 35736342749209) (lf 9371846792941266337816) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325179) (lf 8781442890692871716878) (lf 17114325179) (lf 17114325179)) (lf 1044962122311188646) (lf 3408169))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (node (lf 12416589993) (lf 7822257243650597011486) (lf 12416589993) (lf 12416589993)) (node (lf 7315496973) (lf 6936714450018637217824) (lf 7315496973) (lf 7315496973)) (lf 1957999)) (node (node (lf 10671562903) (lf 1035935127282958366) (lf 10671562903) (lf 10671562903)) (node (lf 11879702697) (lf 8855464078357723643962) (lf 11879702697) (lf 11879702697)) (node (lf 16846135515) (lf 8781713125362212110384) (lf 16846135515) (lf 16846135515)) (lf 16443547861)) (node (node (lf 121506572230805) (lf 1144021520621748288) (lf 121506572230805) (lf 121506572230805)) (node (lf 11585104751533025091610) (lf 87970325725196) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 15504023779) (lf 16980582625)) (node (node (lf 123705863954585) (lf 7822176177757792567324) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953559201) (lf 8707863079980758712334) (lf 12953559201) (lf 12953559201)) (lf 62129454227497) (lf 3522871))) (node (node (node (lf 3154370575) (lf 3473791) (lf 3154370575) (lf 3154370575)) (node (lf 1941669) (lf 9150422822457658785832) (lf 1941669) (lf 1941669)) (node (lf 16040714439) (lf 1310752) (lf 16040714439) (lf 16040714439)) (lf 9372022478413690945710)) (node (node (lf 1261038684137005078) (lf 1116999921246863400) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 11363716797751741415444) (lf 9371954905720602493000) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 105181121517887267174711324) (lf 127556503011396) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 17114833147)) (node (node (lf 8117414155484147122316) (lf 1135023667417153620) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11658630518499585720348) (lf 108861046964236) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 130307497681093) (lf 3514795)) (node (node (lf 1351843) (lf 9150368772665060474908) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 96766955749396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136904835915977) (lf 3227973))) (node (node (node (lf 10403094675) (lf 1026927927625547800) (lf 10403094675) (lf 10403094675)) (node (lf 61026184060967) (lf 9150611973642008690728) (lf 61026184060967) (lf 61026184060967)) (node (lf 51132995510293) (lf 8117360116132747804708) (lf 51132995510293) (lf 51132995510293)) (lf 16175177905)) (node (node (lf 102815008776339) (lf 878304193998700596) (lf 102815008776339) (lf 102815008776339)) (node (lf 1396149973103722518) (lf 9298185950421209350228) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 53332690034719) (lf 129757136912476) (lf 53332690034719) (lf 53332690034719)) (lf 16980549869)) (node (node (lf 122606352326799) (lf 1080989267981631588) (lf 122606352326799) (lf 122606352326799)) (node (lf 9298023808194401697948) (lf 6936669404126758780942) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 9003056068993060733092) (lf 3293461)) (node (node (lf 125906229469349) (lf 8265096193911231774748) (lf 125906229469349) (lf 125906229469349)) (node (lf 127007083520135) (lf 87971265249306) (lf 127007083520135) (lf 127007083520135)) (lf 9150634525732254580904) (lf 3277149))))) (node (node (node (node (node (lf 286727) (lf 3514795) (lf 286727) (lf 286727)) (node (lf 6912548903) (lf 9371900838335818137628) (lf 6912548903) (lf 6912548903)) (node (lf 1646665) (lf 6936714446720102334490) (lf 1646665) (lf 1646665)) (lf 8255283307)) (node (node (lf 1220629) (lf 1144021517937393688) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 7822320302841473335342) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 108862657576996) (lf 117112149942421) (lf 117112149942421)) (lf 1007699)) (node (node (lf 981886983952621714) (lf 1008913530995081268) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564823) (lf 9298185957018279116896) (lf 1564823) (lf 1564823)) (node (lf 69825498701855) (lf 129757942218856) (lf 69825498701855) (lf 69825498701855)) (lf 16980353213)) (node (node (lf 122606218076303) (lf 1117019164512288870) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523358271) (lf 87970459942926) (lf 8523358271) (lf 8523358271)) (lf 13208364209916567371846) (lf 3195163))) (node (node (node (lf 4764852231) (lf 3309935) (lf 4764852231) (lf 4764852231)) (node (lf 10920940892388331929636) (lf 9150620974244193681436) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1925327) (lf 122056126218266) (lf 1925327) (lf 1925327)) (lf 68727060930637)) (node (node (lf 117110136348821) (lf 1144021518205829148) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416622121) (lf 8855392020763685584954) (lf 35737416622121) (lf 35737416622121)) (node (lf 122060220809414) (lf 1441840) (lf 122060220809414) (lf 122060220809414)) (lf 8389566517)) (node (node (lf 51129505521677) (lf 1135014320964337722) (lf 51129505521677) (lf 51129505521677)) (node (lf 12416622745) (lf 5903651734897633214476) (lf 12416622745) (lf 12416622745)) (lf 193520556818524) (lf 17114833145)) (node (node (lf 4362346525) (lf 6862900449926877265948) (lf 4362346525) (lf 4362346525)) (node (lf 35738221944865) (lf 8560172033800502018062) (lf 35738221944865) (lf 35738221944865)) (lf 66527500755045) (lf 3457327))) (node (node (node (lf 13423018118) (lf 3187075) (lf 13423018118) (lf 13423018118)) (node (lf 1433763) (lf 9150539910550412492830) (lf 1433763) (lf 1433763)) (node (lf 14832738445) (lf 96767761055776) (lf 14832738445) (lf 14832738445)) (lf 110621361578709332567834702)) (node (node (lf 10671546503) (lf 878297596123529256) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607919) (lf 7822320312737077985344) (lf 132504104607919) (lf 132504104607919)) (node (lf 9224371956933029675162) (lf 129754989428796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 206716307144808)) (node (node (lf 121506840682645) (lf 1080973874818842696) (lf 121506840682645) (lf 121506840682645)) (node (lf 1126004373065261210) (lf 96766418878476) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1876069) (lf 16712081633)) (node (node (lf 123708011454617) (lf 9150341751067296202780) (lf 123708011454617) (lf 123708011454617)) (node (lf 7121298999747529801888) (lf 7231817312605183361044) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 66528037642281) (lf 3178813))) (node (node (node (lf 113261375897743) (lf 878287699444989976) (lf 113261375897743) (lf 113261375897743)) (node (lf 11879620749) (lf 8412616109902717845544) (lf 11879620749) (lf 11879620749)) (node (lf 1071978770998018190) (lf 130852622024736) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 62129722695729)) (node (node (lf 10805780629) (lf 878307492130979886) (lf 10805780629) (lf 10805780629)) (node (lf 846777897163456660) (lf 8855473093253559795784) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 123709890928797) (lf 122059079008326) (lf 123709890928797) (lf 123709890928797)) (lf 2072701)) (node (node (lf 52229017165839) (lf 1080981571400237142) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100906021021) (lf 129751768203276) (lf 139100906021021) (lf 139100906021021)) (lf 130307766132901) (lf 3260685)) (node (node (lf 55528894308389) (lf 7822257242551085383708) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026932878649893058) (lf 108861583835156) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 132506789388457) (lf 3211591)))) (node (node (node (node (lf 1597575) (lf 3359079) (lf 1597575) (lf 1597575)) (node (lf 11342766215) (lf 8412724189696705167388) (lf 11342766215) (lf 11342766215)) (node (lf 15638012103) (lf 96767358402586) (lf 15638012103) (lf 15638012103)) (lf 16846266603)) (node (node (lf 46732801187861) (lf 878300893853155356) (lf 46732801187861) (lf 46732801187861)) (node (lf 131403519221927) (lf 8855464071760653877294) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098999269653364932) (lf 127554355527716) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2007251)) (node (node (lf 33537319477275) (lf 1116999922052169780) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362543157) (lf 9150621013826612281444) (lf 4362543157) (lf 4362543157)) (lf 140202833862871) (lf 2089087)) (node (node (lf 8191075032088930599054) (lf 1135039060579942512) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341855) (lf 8191093037137563779086) (lf 8523341855) (lf 8523341855)) (lf 131407277777095) (lf 3178789))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (node (lf 11342766245) (lf 9372026939125384740892) (lf 11342766245) (lf 11342766245)) (node (lf 1053962173398220994) (lf 120956614574106) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 13429788191944845590604)) (node (node (lf 954862087519248530) (lf 878304192522305566) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 62126769446959) (lf 8265105217603160948794) (lf 62126769446959) (lf 62126769446959)) (node (lf 999917328870719638) (lf 129754184122416) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980582645)) (node (node (lf 51131384569877) (lf 963877535526600768) (lf 51131384569877) (lf 51131384569877)) (node (lf 12416524441) (lf 84671790792716) (lf 12416524441) (lf 12416524441)) (lf 15101321437) (lf 17114800369)) (node (node (lf 6509830169) (lf 8412426952121298173980) (lf 6509830169) (lf 6509830169)) (node (lf 11806208975238511067168) (lf 120955809267726) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 62129454243913) (lf 3424565))) (node (node (node (lf 106507) (lf 3416479) (lf 106507) (lf 106507)) (node (lf 128655344124066) (lf 6862972514117985091624) (lf 128655344124066) (lf 128655344124066)) (node (lf 6375989319) (lf 103364830920736) (lf 6375989319) (lf 6375989319)) (lf 140203907735783)) (node (node (lf 1253401) (lf 900827139132686376) (lf 1253401) (lf 1253401)) (node (lf 1080969475564880040) (lf 8855446067257749012544) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 53332555767885) (lf 1605700) (lf 53332555767885) (lf 53332555767885)) (lf 16712114409)) (node (node (lf 121506572181645) (lf 1144024264971190339) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311931) (lf 8781442889593360089100) (lf 68723839311931) (lf 68723839311931)) (lf 64328745918533) (lf 1144052860462170336)) (node (node (lf 1008911880453079196) (lf 7379481341585722294300) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1614019) (lf 6493974571253223391252) (lf 1614019) (lf 1614019)) (lf 108807751488355205487591464) (lf 3375425))) (node (node (node (lf 3288604687) (lf 878300893584719896) (lf 3288604687) (lf 3288604687)) (node (lf 15906250893) (lf 9371846801737359360040) (lf 15906250893) (lf 15906250893)) (node (lf 14295916691) (lf 8560280130087163756576) (lf 14295916691) (lf 14295916691)) (lf 1657386792527921200)) (node (node (lf 828750302635278484) (lf 1008913530592428078) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1098981675319459988) (lf 9372026963314640552008) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8265136760400524181660) (lf 127556637229126) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 14020088513050138345532)) (node (node (lf 88521357615255) (lf 1026943873429831776) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953559197) (lf 130851279847436) (lf 12953559197) (lf 12953559197)) (lf 134706081079493) (lf 3211535)) (node (node (lf 10773348927598900822020) (lf 9150422815860589019164) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 56630687899719) (lf 122055723565076) (lf 56630687899719) (lf 56630687899719)) (lf 136905372803273) (lf 3293515)))) (node (node (node (node (lf 106663500726406) (lf 3309929) (lf 106663500726406) (lf 106663500726406)) (node (lf 11745419399) (lf 9298167905236374257692) (lf 11745419399) (lf 11745419399)) (node (lf 876635) (lf 8117414153830718210074) (lf 876635) (lf 876635)) (lf 1958123)) (node (node (lf 86321931657363) (lf 954870333855924252) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745419407) (lf 9298113875234985246772) (lf 11745419407) (lf 11745419407)) (node (lf 9003002017000365523092) (lf 103365904662576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 137455329886418)) (node (node (lf 51129237069845) (lf 900827140340645946) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362543145) (lf 78074720927756) (lf 4362543145) (lf 4362543145)) (lf 9371954918371161194702) (lf 17114816751)) (node (node (lf 8191210140077751713934) (lf 1144052856904466556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 96766553096206) (lf 17114341567) (lf 17114341567)) (lf 131407143297191) (lf 3309861))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (node (lf 11879653541) (lf 6862945487022662680606) (lf 11879653541) (lf 11879653541)) (node (lf 5167947789) (lf 8707854079378573721626) (lf 5167947789) (lf 5167947789)) (lf 16980517101)) (node (node (lf 5838675991) (lf 963877533244899358) (lf 5838675991) (lf 5838675991)) (node (lf 7583703081) (lf 9150593969139103825978) (lf 7583703081) (lf 7583703081)) (node (lf 6376087579) (lf 8707854091473201627184) (lf 6376087579) (lf 6376087579)) (lf 16980549861)) (node (node (lf 103914654638235) (lf 1080971125838446656) (lf 103914654638235) (lf 103914654638235)) (node (lf 34638710399003) (lf 6493974566855176880140) (lf 34638710399003) (lf 34638710399003)) (lf 123709958095008) (lf 17114734785)) (node (node (lf 106113677910173) (lf 9371657643955939688476) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575585) (lf 130851414065166) (lf 12953575585) (lf 12953575585)) (lf 57731273269289) (lf 3359031))) (node (node (node (lf 9887797112474035109892) (lf 3383707) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1941681) (lf 7822257249148155150376) (lf 1941681) (lf 1941681)) (node (lf 6375989263) (lf 107762877497376) (lf 6375989263) (lf 6375989263)) (lf 9372026984762366017742)) (node (node (lf 1261025489527685140) (lf 1026927928699289640) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 33538661720085) (lf 8855392028460266979400) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718556701) (lf 129755526299716) (lf 68725718556701) (lf 68725718556701)) (lf 8523849851)) (node (node (lf 8117288054694580748428) (lf 1035944475614822484) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723839311925) (lf 8560136003903971360780) (lf 68723839311925) (lf 68723839311925)) (lf 130307766132963) (lf 1144050660901912768)) (node (node (lf 2617548835) (lf 8412499009715336232988) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 8117288049742616723476) (lf 1613893) (lf 1613893)) (lf 128108608659625) (lf 3522881))) (node (node (node (lf 1204243) (lf 954870333587488792) (lf 1204243) (lf 1204243)) (node (lf 15906349197) (lf 9298167911833444024360) (lf 15906349197) (lf 15906349197)) (node (lf 8043744303020015894674) (lf 7231916400593078714404) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 132507192074417)) (node (node (lf 85232590957988797898440714) (lf 1116999921649516590) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516135) (lf 9150593983432754987092) (lf 516135) (lf 516135)) (node (lf 9298167940976408625308) (lf 1933420) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 16980598973)) (node (node (lf 88521357582479) (lf 1135030264486920288) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980091061) (lf 6936642382528994508814) (lf 16980091061) (lf 16980091061)) (lf 9003074085041039229124) (lf 3195157)) (node (node (lf 125906229436579) (lf 8855337961075482624028) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 120956211920916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9150666052579048063176) (lf 3490135)))) (node (node (node (node (lf 2483200005) (lf 3342701) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 9150611967044938924060) (lf 1384489) (lf 1384489)) (node (lf 1794253) (lf 8117450182627737239578) (lf 1794253) (lf 1794253)) (lf 62129722712165)) (node (node (lf 117110136283283) (lf 1035935127148740636) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452239) (lf 9371846811632964010042) (lf 16040452239) (lf 16040452239)) (node (lf 1540282755446358086) (lf 8707746005082144538672) (lf 1540282755446358086) (lf 1540282755446358086)) (lf 8121131093)) (node (node (lf 18143888187405) (lf 1026927929907249210) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120639529) (lf 7231790286609372577804) (lf 8120639529) (lf 8120639529)) (lf 9371954918370892693662) (lf 17114718399)) (node (node (lf 4362346527) (lf 8855446045267516456984) (lf 4362346527) (lf 4362346527)) (node (lf 12819226783) (lf 103363622961166) (lf 12819226783) (lf 12819226783)) (lf 1071984270166769830) (lf 3424553))) (node (node (node (lf 11342651527) (lf 3449251) (lf 11342651527) (lf 11342651527)) (node (lf 128105521225897) (lf 8264979101420431556638) (lf 128105521225897) (lf 128105521225897)) (node (lf 14832738501) (lf 90170691190816) (lf 14832738501) (lf 14832738501)) (lf 69826572574823)) (node (node (lf 10268893319) (lf 1080971123556745246) (lf 10268893319) (lf 10268893319)) (node (lf 12953460911) (lf 8855473085556978401338) (lf 12953460911) (lf 12953460911)) (node (lf 14832853147) (lf 8117450201319434911804) (lf 14832853147) (lf 14832853147)) (lf 16443547829)) (node (node (lf 121506572230797) (lf 963880284506996808) (lf 121506572230797) (lf 121506572230797)) (node (lf 1414197357364863002) (lf 87970325725196) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 15772459235) (lf 16980582593)) (node (node (lf 123708011454623) (lf 8264898035527627112476) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288670369) (lf 8707908115977032499214) (lf 106115288670369) (lf 106115288670369)) (lf 66527500738633) (lf 3359035))) (node (node (node (lf 81605370723245044522893318) (lf 3506559) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1548429) (lf 9297996775047603634216) (lf 1548429) (lf 1548429)) (node (lf 13893165199) (lf 120957017227296) (lf 13893165199) (lf 13893165199)) (lf 1974385)) (node (node (lf 1261038684137005076) (lf 1135014319756378152) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 103916265447573) (lf 8486529204579442917448) (lf 103916265447573) (lf 103916265447573)) (node (lf 139103053766869) (lf 129755526299716) (lf 139103053766869) (lf 139103053766869)) (lf 16980598971)) (node (node (lf 8117414157133615890572) (lf 1144030866671910996) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11658900736126696718364) (lf 1146892) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 130307497681061) (lf 3547567)) (node (node (lf 15235063971) (lf 9297942725255005323292) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115943859833552900) (lf 96766955749396) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 136904835915945) (lf 3260741))) (node (node (node (lf 14161191059) (lf 1035935126880305176) (lf 14161191059) (lf 14161191059)) (node (lf 61026184060943) (lf 8855473075661373751336) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327135043605) (lf 8707655926492527198244) (lf 64327135043605) (lf 64327135043605)) (lf 16175145137)) (node (node (lf 837756402579759250) (lf 878307492533633076) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564857) (lf 9298239993616737894484) (lf 1564857) (lf 1564857)) (node (lf 69825498701911) (lf 130856648556636) (lf 69825498701911) (lf 69825498701911)) (lf 16980549853)) (node (node (lf 122608365609119) (lf 1117018065000661092) (lf 122608365609119) (lf 122608365609119)) (node (lf 1564735) (lf 84671925010446) (lf 1564735) (lf 1564735)) (lf 9003074083391570215076) (lf 3424537)) (node (node (lf 15369412773) (lf 8412670146501176623132) (lf 15369412773) (lf 15369412773)) (node (lf 7896134315035445444742) (lf 87971265249306) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9150666052579047833768) (lf 3293533))))) (node (node (node (node (node (lf 286739) (lf 3539297) (lf 286739) (lf 286739)) (node (lf 6912598055) (lf 8265105201110486532124) (lf 6912598055) (lf 6912598055)) (node (lf 57729259987013) (lf 90170288537626) (lf 57729259987013) (lf 57729259987013)) (lf 7449960547)) (node (node (lf 29139004497941) (lf 878288799225069596) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702671) (lf 9371846805035894243374) (lf 11879702671) (lf 11879702671)) (node (lf 134705007206597) (lf 1343524) (lf 134705007206597) (lf 134705007206597)) (lf 1666398940121808978)) (node (node (lf 1286173) (lf 1026927929504596020) (lf 1286173) (lf 1286173)) (node (lf 1368215) (lf 9298194964217533874272) (lf 1368215) (lf 1368215)) (node (lf 69825364451415) (lf 130857453863016) (lf 69825364451415) (lf 69825364451415)) (lf 139104664527069)) (node (node (lf 122606218043535) (lf 1135033563021803622) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341791) (lf 8117288046444081840142) (lf 4228341791) (lf 4228341791)) (lf 13208364209916567371814) (lf 3244315))) (node (node (node (lf 4764917767) (lf 3375473) (lf 4764917767) (lf 4764917767)) (node (lf 10920940896786378440740) (lf 9298194926834138529820) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1794243) (lf 127553684439066) (lf 1794243) (lf 1794243)) (lf 13429788193594314408036)) (node (node (lf 810733705035423890) (lf 878294296917508126) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3288719401) (lf 9150539925943575281722) (lf 3288719401) (lf 3288719401)) (node (lf 122060220809366) (lf 120958090969136) (lf 122060220809366) (lf 122060220809366)) (lf 7852564565)) (node (node (lf 51131384602653) (lf 1144021520219095098) (lf 51131384602653) (lf 51131384602653)) (node (lf 16711622837) (lf 6936669403027247153164) (lf 16711622837) (lf 16711622837)) (lf 1585320401457348640) (lf 17114833137)) (node (node (lf 6509830173) (lf 7822131141761518780444) (lf 6509830173) (lf 6509830173)) (node (lf 11806208975238779568176) (lf 8707745986390446866446) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 57731273498697) (lf 3211569))) (node (node (node (lf 13423149190) (lf 3219847) (lf 13423149190) (lf 13423149190)) (node (lf 1532079) (lf 9298113863140357341214) (lf 1532079) (lf 1532079)) (node (lf 15906480269) (lf 8707655924293503942688) (lf 15906480269) (lf 15906480269)) (lf 110620845065368920025317422)) (node (node (lf 14429708439) (lf 878300894658461736) (lf 14429708439) (lf 14429708439)) (node (lf 12953460905) (lf 9371846814931498893376) (lf 12953460905) (lf 12953460905)) (node (lf 1810525) (lf 8560280145480326545468) (lf 1810525) (lf 1810525)) (lf 206716307144760)) (node (node (lf 103914654638221) (lf 1117002671837872200) (lf 103914654638221) (lf 103914654638221)) (node (lf 1548349) (lf 96766418878476) (lf 1548349) (lf 1548349)) (lf 59930430971973) (lf 16712081601)) (node (node (lf 864779649745649816) (lf 9297915703657241051164) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1597507) (lf 84672327663636) (lf 1597507) (lf 1597507)) (lf 62129453998121) (lf 3277117))) (node (node (node (lf 927837191354310790) (lf 878288798956634136) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 15906250917) (lf 8486403086197690269736) (lf 15906250917) (lf 15906250917)) (node (lf 1728595) (lf 120957017227296) (lf 1728595) (lf 1728595)) (lf 1657386792662171752)) (node (node (lf 101715631349909) (lf 900827139535339566) (lf 101715631349909) (lf 101715631349909)) (node (lf 1098981675520925860) (lf 9150620998433449492552) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 139103322218653) (lf 127556637229126) (lf 139103322218653) (lf 139103322218653)) (lf 68726792364093)) (node (node (lf 52228882915351) (lf 1117010368419266646) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953559221) (lf 130851279847436) (lf 12953559221) (lf 12953559221)) (lf 134705812644037) (lf 3293453)) (node (node (lf 10773132748219717271556) (lf 7896044218846057807900) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1026937276696404162) (lf 8117459186528457113620) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 136904835899593) (lf 3457353)))) (node (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (node (lf 15503532199) (lf 8486511165991677591580) (lf 15503532199) (lf 15503532199)) (node (lf 15638012101) (lf 8117360110635189665818) (lf 15638012101) (lf 15638012101)) (lf 1941739)) (node (node (lf 83417800140907063963435012) (lf 878304192388087836) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015240155279) (lf 8855473078959908634670) (lf 105015240155279) (lf 105015240155279)) (node (lf 990909030104334484) (lf 129753378816036) (lf 990909030104334484) (lf 990909030104334484)) (lf 2056419)) (node (node (lf 51129505521691) (lf 1135014320561684532) (lf 51129505521691) (lf 51129505521691)) (node (lf 3825639465) (lf 9150666049822886068324) (lf 3825639465) (lf 3825639465)) (lf 123710025162911) (lf 1720444884832075838)) (node (node (lf 8191210140627843104918) (lf 1144046259834699888) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575611) (lf 8560027918612425900046) (lf 12953575611) (lf 12953575611)) (lf 131407277777063) (lf 3195173))) (node (node (node (lf 1368199) (lf 3539313) (lf 1368199) (lf 1368199)) (node (lf 11879653543) (lf 9298275991627431346204) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 122056126218266) (lf 1679437) (lf 1679437)) (lf 13429788193594314358860)) (node (node (lf 954862087519273109) (lf 878307491057238046) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 7583703087) (lf 8412724206189379584058) (lf 7583703087) (lf 7583703087)) (node (lf 1794139) (lf 130853695766576) (lf 1794139) (lf 1794139)) (lf 16712114405)) (node (node (lf 51131384569869) (lf 1008913531800387648) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622825) (lf 8117261023746805940236) (lf 16711622825) (lf 16711622825)) (lf 123710025212065) (lf 17114800353)) (node (node (lf 53330676293657) (lf 8855148809891132719132) (lf 53330676293657) (lf 53330676293657)) (node (lf 11806208974138999439392) (lf 122055320911886) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 62129454243881) (lf 3473717))) (node (node (node (lf 122891) (lf 3441021) (lf 122891) (lf 122891)) (node (lf 1450149) (lf 7084333443002902364200) (lf 1450149) (lf 1450149)) (node (lf 7449731143) (lf 8117414157129253093408) (lf 7449731143) (lf 7449731143)) (lf 132507192058031)) (node (node (lf 18143619768341) (lf 954870334661230632) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482805) (lf 8855464081656258527296) (lf 1482805) (lf 1482805)) (node (lf 68725987057749) (lf 120959433146436) (lf 68725987057749) (lf 68725987057749)) (lf 16712016057)) (node (node (lf 121508719730837) (lf 1144024269602144328) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860085) (lf 7231970430594467725324) (lf 68723570860085) (lf 68723570860085)) (lf 59930162274341) (lf 1144052860462170304)) (node (node (lf 1008911880453079192) (lf 7822203199355556839452) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1630403) (lf 6936696429023057936404) (lf 1630403) (lf 1630403)) (lf 132506789404901) (lf 3408193))) (node (node (node (lf 3288604685) (lf 878304192119652376) (lf 3288604685) (lf 3288604685)) (node (lf 12684927117) (lf 8265096200508301541416) (lf 12684927117) (lf 12684927117)) (node (lf 14698602707) (lf 8707854082677108604960) (lf 14698602707) (lf 14698602707)) (lf 132507192107241)) (node (node (lf 1269787) (lf 1026927929101942830) (lf 1269787) (lf 1269787)) (node (lf 516153) (lf 9372062992111659581512) (lf 516153) (lf 516153)) (node (lf 9298167940976811344028) (lf 1802332) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 14020088509751603462204)) (node (node (lf 88521357615247) (lf 1035951072684589152) (lf 88521357615247) (lf 88521357615247)) (node (lf 16980123837) (lf 8191345237617185357836) (lf 16980123837) (lf 16980123837)) (lf 134706081079461) (lf 3260687)) (node (node (lf 10773348927599102173188) (lf 9297996768450533867548) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 98531217821735768226848834) (lf 127553281785876) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 136905372803241) (lf 3391829)))) (node (node (node (node (lf 1409392645) (lf 3178861) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 9371954881531346681884) (lf 15503581351) (lf 15503581351)) (node (lf 99740291233317385855844362) (lf 8560136011600552755226) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 1925347)) (node (node (lf 99516071190675) (lf 963877533110681628) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 8855446060660679245876) (lf 16040452263) (lf 16040452263)) (node (lf 1098999269653250196) (lf 7305793455477668479024) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2007157)) (node (node (lf 33537051025421) (lf 954870335869190202) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543129) (lf 5682263784414951669772) (lf 4362543129) (lf 4362543129)) (lf 8265145767599913156766) (lf 17114816735)) (node (node (lf 1318945) (lf 9150395792063801491480) (lf 1318945) (lf 1318945)) (node (lf 12819325103) (lf 8117360104038119899150) (lf 12819325103) (lf 12819325103)) (lf 1071984270166999238) (lf 3326245))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (node (lf 12416524453) (lf 7822176178857304195102) (lf 12416524453) (lf 12416524453)) (node (lf 7315628109) (lf 8781641055673546145818) (lf 7315628109) (lf 7315628109)) (lf 16980484325)) (node (node (lf 5838725143) (lf 1008913529518686238) (lf 5838725143) (lf 5838725143)) (node (lf 7583834161) (lf 9298167921729048674362) (lf 7583834161) (lf 7583834161)) (node (lf 14967087323) (lf 8781650074967428808752) (lf 14967087323) (lf 14967087323)) (lf 16980549845)) (node (node (lf 121506840682651) (lf 1116999922857476160) (lf 121506840682651) (lf 121506840682651)) (node (lf 67624059232283) (lf 6936696424625011425292) (lf 67624059232283) (lf 67624059232283)) (lf 1859683) (lf 17114603713)) (node (node (lf 123705863954589) (lf 6420223628153316507676) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557105825) (lf 120955809267726) (lf 106115557105825) (lf 106115557105825)) (lf 66528037642341) (lf 3408183))) (node (node (node (lf 13691486349) (lf 3408255) (lf 13691486349) (lf 13691486349)) (node (lf 1548453) (lf 8264979106917989695528) (lf 1548453) (lf 1548453)) (node (lf 7449731087) (lf 107762877497376) (lf 7449731087) (lf 7449731087)) (lf 8855513644349823500462)) (node (node (lf 10330428900450345598996) (lf 1035935127954047016) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11363716799950966136868) (lf 9371900862525073948744) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 105180088500219139439820828) (lf 130855037943876) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 8389615675)) (node (node (lf 8117414157133615939732) (lf 1080980471888609364) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723839311901) (lf 107761535320076) (lf 68723839311901) (lf 68723839311901)) (lf 128108474425541) (lf 1135043461647171776)) (node (node (lf 6644080675) (lf 8486285986010308657180) (lf 6644080675) (lf 6644080675)) (node (lf 55531042054213) (lf 8707583860102396117012) (lf 55531042054213) (lf 55531042054213)) (lf 132506789404873) (lf 3547567))) (node (node (node (lf 1812111379) (lf 963877532842246168) (lf 1812111379) (lf 1812111379)) (node (lf 1062952877964951692) (lf 8486529186987256873000) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1744981) (lf 96768029491236) (lf 1744981) (lf 1744981)) (lf 16175194289)) (node (node (lf 87421711769747) (lf 1135014320159031342) (lf 87421711769747) (lf 87421711769747)) (node (lf 516119) (lf 9298167936022699835476) (lf 516119) (lf 516119)) (node (lf 1826911) (lf 1949806) (lf 1826911) (lf 1826911)) (lf 139105067180253)) (node (node (lf 122606352326807) (lf 1144037463741677664) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100905971869) (lf 81373390077966) (lf 139100905971869) (lf 139100905971869)) (lf 9003074085041039229092) (lf 3227925)) (node (node (lf 12148088997) (lf 9150485866255372320796) (lf 12148088997) (lf 12148088997)) (node (lf 127007486189767) (lf 6936696432321592819738) (lf 127007486189767) (lf 127007486189767)) (lf 9150666052579048063144) (lf 3178845)))) (node (node (node (node (lf 4630683653) (lf 3162479) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128485) (lf 9298185919634883772444) (lf 57727649128485) (lf 57727649128485)) (node (lf 1925325) (lf 108861986488346) (lf 1925325) (lf 1925325)) (lf 68726792478821)) (node (node (lf 99516339658901) (lf 1080971123422527516) (lf 99516339658901) (lf 99516339658901)) (node (lf 131403384938639) (lf 8265096210403906191418) (lf 131403384938639) (lf 131403384938639)) (node (lf 1540282755446358038) (lf 8781532981377116962864) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 8121131061)) (node (node (lf 33537319477269) (lf 1035935129162006586) (lf 33537319477269) (lf 33537319477269)) (node (lf 8120639513) (lf 81373255860236) (lf 8120639513) (lf 8120639513)) (lf 9371950412022486253726) (lf 17114587327)) (node (node (lf 6509830175) (lf 8855473066865280729112) (lf 6509830175) (lf 6509830175)) (node (lf 17114325167) (lf 8117414147233648443406) (lf 17114325167) (lf 17114325167)) (lf 1071983720075411622) (lf 3457321))) (node (node (node (lf 13490135175) (lf 3473785) (lf 13490135175) (lf 13490135175)) (node (lf 15637815465) (lf 9150422816960100646942) (lf 15637815465) (lf 15637815465)) (node (lf 15906480325) (lf 8117306070738196004896) (lf 15906480325) (lf 15906480325)) (lf 62129856897071)) (node (node (lf 14429659287) (lf 1116999920575774750) (lf 14429659287) (lf 14429659287)) (node (lf 16174686383) (lf 9150666026733141884986) (lf 16174686383) (lf 16174686383)) (node (lf 14967070875) (lf 1540156) (lf 14967070875) (lf 14967070875)) (lf 16443416757)) (node (node (lf 121508719730843) (lf 1008916280780783688) (lf 121508719730843) (lf 121508719730843)) (node (lf 12685107355) (lf 8117288045344570212364) (lf 12685107355) (lf 12685107355)) (lf 15369789603) (lf 16980517089)) (node (node (lf 106113677893785) (lf 8412471988117571960860) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953526449) (lf 8781713106670514438158) (lf 12953526449) (lf 12953526449)) (lf 66527500738601) (lf 3391803))) (node (node (node (lf 95668115988614) (lf 3539327) (lf 95668115988614) (lf 95668115988614)) (node (lf 1941693) (lf 9371783751342576058408) (lf 1941693) (lf 1941693)) (node (lf 16040845519) (lf 122056528871456) (lf 16040845519) (lf 16040845519)) (lf 62129856946281)) (node (node (lf 88520954929301) (lf 1144021519011135528) (lf 88520954929301) (lf 88520954929301)) (node (lf 134702859460773) (lf 8855464086054305038408) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510733455517) (lf 8781695121958818873412) (lf 121510733455517) (lf 121510733455517)) (lf 17114816699)) (node (node (lf 1302559) (lf 1008923977362178134) (lf 1302559) (lf 1302559)) (node (lf 12953559227) (lf 120955675049996) (lf 12953559227) (lf 12953559227)) (lf 125909316706469) (lf 3383707)) (node (node (lf 1368227) (lf 9371729701549977747484) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 8117360107336654782484) (lf 125907840344261) (lf 125907840344261)) (lf 128108608430249) (lf 3293509))) (node (node (node (lf 10403111059) (lf 1080971123154092056) (lf 10403111059) (lf 10403111059)) (node (lf 11142112670088899641358) (lf 9150620980841263448104) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12544308438262509879316) (lf 8781442902787499622436) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1085498367919587504)) (node (node (lf 981871590655615122) (lf 900827139937992756) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515687) (lf 9298276022413756923988) (lf 1515687) (lf 1515687)) (node (lf 53332690001951) (lf 127558247841886) (lf 53332690001951) (lf 53332690001951)) (lf 16980549821)) (node (node (lf 87421577519247) (lf 1135032463510175844) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592315) (lf 84671925010446) (lf 4362592315) (lf 4362592315)) (lf 9003074085041038983332) (lf 3490073)) (node (node (lf 1026919682362613922) (lf 8855392004271011168284) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8486430125394151096454) (lf 8117288053041151606810) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9150666052578913616040) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p26080 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x213442547bf909a1efa3d1c8550f451f263ff87c88f7321143dc47eb908a207a343c8330d0d105e3f584168fd31fb420b47b98fd2105a17dc7b905f51ede3db82fa9bab0e2c6ea4dd788e2375a201c3cf0805265e18c899688eb0f4423a43e3879a0f8a200c3cf08010ff61e783fc8a870f4c2a143e9879a0fa21f3c3cd07cd0f961e683e49caf0f3472b429f88c60a7a6efc3cd1bbd35d62f48d749a430f346904e59806e117469e4dc3809a044403b8dc300a9395e21e84870ae60fa2681c4bb1a0539560ed801482e308ec117817102da0c22727c0e51c6608ec1178ddb1c9e071a729c419084613b2728c28b061120963ff88249beb118c6fa4e4f9bb60ec416083090066017a726c3c30cfa08fc20782cd1c97012c02380eb050a3912721c0e51c8539261de8e45805a3912723c3b105220b32722c02f0611390e0548009008539066b186289acf10f46b34e3f847e012a26cc6e709b10a7e01a829f00c538f635a870a9c770c8c0534d0389721a52672cce5089a113c6814e1584820c223ddc2fb0fae1eea707c7531c1e1d525fdce150236049c5fd4e1598ba04346114c3186520f125fbc6171c292dbe2ff85fd0a76167a411c823166e2c9c0878b529047208c08581251829208e627811917ed1fee3fd88230fb92cc66188b6f02362cc2618c117025e30c271cc6e70c5538de14c83089c6b02ac0ad4e338056010a718c39906892c965928123021a049c5974b259c6204bc08d8b249c632cfc08b8bfe8c33186434a4811907a2042418c8310d0d38be30a8658889733842288bab0896380c2278cf69c370a7430a8e1a9c5b0f342078dde9c572c540378b829c5302ec6ee4e23887a388a3bac8470ee9389e18283c49c470f3471184ea9c4b1b0434a4e23890e12043094835818e12a23bbc8350eed38860ed81fe9c3f0f4c30b842c9c3b00ac0234613885a184630986110d29386e126800b00cd3396675845319c93866008842c9c2f12fc0804e1583c209326f6c5311bd91c86390851a9c271a2c347870a9c231c6c32c4e0f8d5a1c2a6b5c43d1ad538361e986949c0f04cc70380569c1700ac0314e0986560f12703c41d01fd381607280448f8f208c3e347698f961da2701c02b1c030a740314dff879a11042b583e49bfb18541264dfb805601826fcc4bf01fd37de2228d669beb0a4c031478990461e226f9c1db04ed37c633b86589bdf076c1264ded8e36146a37ac6f50dfe1a526f5c03108160ffa6f4c51d0ff9379e1da83c106113796696862a9bc71d5c32887509bc3090407480489bbf10f424483e29bbb011c022832d01d9376e0ba8179061137661028d0c903710ec00b80551a5a18a228ec7ff1035146628e84230a31375e06184a69bab1b54320870e9ba7027c6e8c32505d1373e18082fd032936b6194804290a736b44294dcd8f6a0b626e5c0f1067537263e68dc790aa214a6e2c4b502d203ca6e1c0f31b831e0c3b04dbf88d612a26dec7690f961f823eac7d50fae21423d6c83d0f5936ee04582d88f7b21543de4db98bb22f16107859a963b2f4458e810b178936de2aa86949b6b064416c4db38d3a127c36487f39b5a1fca3d9c12d165d1d763ae87b28fdf21343f740d99b4603626d8c36b064236be35c82e89b5b215441b4dab863a36826d4cd9d04511e7e416879e9b4f1f4441dc83d1075369606d8da38eb621026d0c2291b3f1b246cec79f105a20fa6cdc32105d106463d58838831b063418281909b3304545924bc3978604645f04d978eba1f526cac53b0ae9364e6c580da8efb20f43be4d91810a035a6c7c53b0b351ed63e787ab909a1eaa3afc75f0f6a0bea6c6c7d10f3b20f43ce480d90aa20326c5c77d107a1f42415c82d10552f060928bc09b130a34184477f8232042c5ea475b8eb61dfa6c3c6df0d29361636b83389b0721543f94d81828a07426becd7d012135fe0ec821a9afb1f743bcc8230ef135ee25e80fe9af302fc6bbc46b094d35d63578d5c9ae71a3c2bb4d718d6e1c2a6b7c2130a8216622bfc6890d2212422bcc5790d1615fa6b6c32f0d621b426b5c145091213b26b4c07b01fd359e0a480569acb050402b4815877e0ecc18447598eb220526b1c8190fb720d43ed414d888a053402b43ff879e0ffa24bc329065a073a247c48f0d1a125a6b0c6890d2212323d2c82d0f49357e107859c9abb0cbc3684d5b8146124a6acc3310da1355e10b8d558a7616626a9c06100c6011c02280c7073a0cb46924d518512195a6a7c4330a8e18a26a6c7651a97208c3fd4d498792153c1ed4d47879210cc2a7802107b5351635a86949a8700841e483db03da35063ef87958ffe1e5269fc39d061134f614380629a7708fc0234d39808e011469bc32d04851f8e42287e29a6b19843144d33846a011a698c239008d1dae422876a9a5f038c1844783908a1e0a3c2c785108e1db2696c81b0ffe1d9a695c7630f2320d43c84d2985e60bdc1d44803900a200a24fc469093d349e26881a70a4d025604a80149a4b083c1844d2387361b7c1a24d2188820f9268fc32b037e03b268ec38303420eb268dc6531a33085c2cf42818c7e081c1404d179a2e2c4c2dd8a7e9a2f168c2d48a809a2b168c2d38aea9a27083c2cc4d118b4614e42a8423d817e129a118c23d04620c22687c30d06920e9a686c5390b0d265e1868317132d) (q (ReplayFast.packedGroup 6 0x335460d8b57087620c25a7cb2900ee3a4c0798113169d3df6012845100b9386e0358ba094cb386c5324f7b8856107433886389e071a7c7814f79907620a27bbc5b3144521263de884894ff17142d78ae68b8f16b42e185c714fd3dd621a8ed89ee7101c6664f7197ee340a329c6530c9e1d3270dce1b1ee2171c2dc8a7a9ee3386c54085c1161d386e2e185c90b7a29e2532ca651c362b7c2df8aea9c3716ec2e28ae094cb29a453585b714c9019625d84bd083a109c211829d00ca072c3708df71099072e0e58f371c3537c638d8df09edf046425980f29edb00c41fe44f5804a0fca277c4ef083a13d27b5c0c5017601127b4c6dd1c613d9e0228047041634da6f2c43b1bca01527b2c1371af50fc601283f09ec7102c4194df39be6024c1a784da9ec31b9c26d4e9789663a5a7afc7fb09b53d761dd81d09d6b1d8402a43bd82da3ad21dbc0e507620edc1de8ec91c8a01e475a4f5b888a015a7acc16f1bf53d5e22380568c3f187c1ee4f55808a011c05d884a9ea73a1c7054f51840a3d0e18a8f429e9f0cfc0814f4d848a00527a5c02b1be93d2610285a9044d3d1e2f98d5c900f1a6c362478181b614a43c088069e8b005410883089e8708a46c6cd8d075934fe10b8d3e9e830e2c3874f3f8b4a34322c6c40d0062163279ec3cd087a10b279dcd751ada0f9a79cc7550ea61ab46ae4f37871e0d1275cc0371d713cd636a870e9e671a8c18b83551b753cc634e80d71b461b1a797c38507513cb61c183a886ef0ddc6e94f2b8116035a718c0f91c613ca61c18f2786321b1c6d383a880cb0a1c30a84631bea0194216800b02de1b846fe4f2587421c8a78fc1331e3d18ae3dc88170c551ebe3cf87ae9e4704dc25e84ec9e4310ac2764e9b8d92369c1d3449989323a6a78fc17303913a6e22f8e9a9e3b04c40b98d6882f711840bd80608c1b1c0429984f1085618e2305c60d0c16121c24086948f2f1e5c40e4f1b879e14fc29d801508020ffc22c8dd68c270f3c3094f198b220c2278bc45907fd3c5625f81929a9310cc6a44f078d7a3c1a789c6dd06893c463018f0b1df53c3e6a081ea9e1b39440c3c18700c13c2e28e87e89e1300842a783dc827304e402b4f0783fa0b9a2b1c40f0ac5184e22d86129067117401888329e0b111409e80569e070c4c3644f0180ee3ba2757c01f1d5d3bfe3f686e89dfb156c2b686949c5338a40224efb8a9e34d277cc40b1bbd3bd60158e5110963bd277bc4891aa602a405686bd01d20b9a0c1c76900a905fe02f817f0306212c1848ef581d238ca69ac6031a693bce0158d3c9c2b08cc70a4ef18d6a15da777c4530f7120ce1fe883307fd39460308e5100c53b2e76580549c6f0a5471b4189830e06241844e51873a3942776c471095104ee09d807b02053bae0fa80149dd3058c773c4b501e53b9673383e89bdb113c6f64ee381d23912770c00b03fd3b7e01d83088e0f110c383848b09e53b760f085429d7b3af434a458d88b6163276dc2831d493b660b488308ac710fc2b183e49daf0ca41214ed5814e1afc0544ed38dba38c2768c17b08c237ea767c463053e376c6fd4ecd8a6613c21f7c44f0b060fba765cdbd07b53b2605380a91d8f1afc1734ec58d7a0bb2761c5bd13893b062cc8693094d3afe261834302053af603e84749d7705bc73c4e9382223a4a757c4311d5d3ae622e80629c03118c7004eb7805606cc0bc81751d6b212c0214eb388861c0431c4eb18a960f6a757c47b07b13ab61d181ce9d4f3a9c31c4eab8db61c8a36fc39b0dbe1c8a6dbc5611b6d3aa6030803306113a9e37284da9d4b03ac6974ea3887e15c4750c40b07c93a7e11c80429d07007c7414e9d881600c40224e9b8e36145274cc4631c053a5e03b811501e51b863708e309d2b030406280149d2701dc0794e918d7615f230fc61f09b53a3e00480449d1b0f941f18e8b8d7615da744c01d03de024c2a2847707d120b6215882c812303340484e878832015a742ce4500853a0e3148d631cc53a0622080569cff0a24166429383ba0a4a73ec3c3038d39ee1e181ce901f1ffc4074e79826235a273bc405008d39d611f82cc9ce71efc3e74e7183b20052737c2891cdb0f0c33b82cc9cd71f0c42f4e698256005c02a4e678abe15cc34a4e65897e20b2731c47b07b9398629d85769cbf001c0f54e5d8e361d4a72dc0e310953926018840b008d37ce259807701e937b62c183f29b8b08d40214dc3876239226adc0e50085354e21e848907d134564258d1481cf12d441840df81be039c1844d1586120a34166455988b60ff2149c5590b16150a032c29308c60192687c45d006e019a42ac4b90976157c34a458f8b1e086a426cdf31bf916362c683fe909708bc11d8308908f117401b8060908b10f41f2483d80620f3c72a48338056354a40dc04d103520c600b8dc2905b117c6f6472188be1c8240fc0511b891dfe088877e90131afc6ad43d987920f621eec3c907b90f6e1e483da87eb0f2c1fa40f580a203d21f7c3cb07dd0fce1e583f2900b169468a40f380a203ca02ec04f00b90fc61e583f08faf0dfc6874055809a01523e1c7d70f851e863eb87a08f031f5c3c042fb907a0bea3e5c83d10111e5e3e58796882f211c20b478f908e1e3a3fac8050fe91fc640287f0901720b44054771905a1dc23f3c82d0fcd1ffe42688308fdb) (ReplayFast.packedGroup 6 0x4545964f6b879e0f443134e0782de04cc7038057001210640304f5d873a01140238f6b1c5203a410583089e57011c7b58e149e2f1ac46ac4efd8e3e05f428d478582d2207c3c28f7c9dbf083c1214e79865a0c2272ac4110089386602285f10085380e25e8f4e8e131c2434a4de5897a04fc6f24dfd9ab207426f2c33f0201378e214865a9b9f1d040e84dc1864a0b9214ec29d0cfd35ee01880469a9300946f64d4380563d4c0d9805e977b10a400a44c180f639e42608d7b1daa12340544ba78b2e16743478bf71c3e0c0c25f8344974b00c41ff4b9d8a76165a0b6c02b047608bc6ed805e80ff01fc0b680fe97230c8c1724b8f80f20384055455d8ade157434a4b8986260b6a5a7c6e70c0637922e8c5390b110d0626183410ba129fe42c871094d710d400d83d8901f103c1f246058a72151c302880f1a19299e2ad856d1a0613aa251c5cf1aad020625f84a3010211d2179c3111e55037605b849e81ab037417980d490630c4c363403980723b7a3c6c44107c51e2616a8a908edf1c842cf46e19b3e088a338ce2104ed194e3d782da8c9b16fc6d5462f806e11741fe4627817e12a22e8ce19020513860c882da891710f41f443f188a20fc214bc077103d092e34e86c68397072c5c48b8f0a8e2e420e5c1cb0a96153c5de41cb974e15245d2419589523c5c2534149863e02cc17d40f594fe29ac2d58a6681e710cc5b2406580ee005c07a8dc100a9008e03280230856108c079872b0e821dbc32c40f38046019438286fd01e613840e640f3897a12dc3708f811ee20a7405d819480cb37dc03240c581463e32032c627029203cc0e58023085601941dd87570ea2378c33886730e3a1934062824b1a063b7412b8578849712e425e84270916092c0718e4501060052062c4df06f61afc7b840658292072c01184bb097a031403286530d761e22032c1cb097a12ec0628065004617441da884d052e3a92313c0eb0045052627781490f19137605e80b90029078631384130c5d03ce01184b9097a10742138df701ca038c04184dd07d20f8c01f840f01e600540f0878d0e021bf42bb478d8aaa072c01184bb097a13bc03280c5037e17463ab8de30ce2213226ec4bd0972008c07280e3010603ac0e584bb09ba121c2e8875107763cdc01187898ede3dc22e8c4270e3a3e4472280148397008c07281ca8b170a5c14d83088aab052c38284ee8663087c53c42938aea096c2bd41cb8396008c19884b908561b44149814b0e0a13bc2498d030aae162a149c1cb004637dc19886d10ce610ac21187890ba2195c1448d030526155413b47898856162c68146538e023dea2c5c58b1db9072e01184b9097a1bf435886b30d5e13bc7bd814b028a05240e580e30106194c13b476f852e0a6c752465381e600f471041cb80461bf435884ef037e10ac21182890cee39b43a98657041e1c7475240f3884e3952062cd231e6e1d42032c3c30cee1d5a02ec21f05aa07ba011c653084612f425d8065029605140a48e0309c2041c25c84b7095e03140118f7b0ac215bc079402380ca052c0a48423097a12ec0a28e03039603141518653020e12dc2578f8b109a09e414d82771cae20c45ab8b1f0866007c5b08b2b162a11540b48077103e1e1c3c487db0ede3df402e8b5b00461634022878d16c520c61518f8b00d610ec5d78b7d16ee2e84418815f039e0f047428e45047201142028f82818b031425e80650ca6108c0a281491c0612dc257824f1cae3dd23c6c4050a8e0f6a062c6530d16108c21584bd097601940a581450292380c2708107097212dc2578b9d04ee0f0c1448677039e39b432c86570eae057c7188dcf043a083c38e85dd1a4a166c6fe80c7018a3a741fe81d3080a32fc3c68b4f1efe0b546478c8b180e2e2c5a184331db12d3e5f88be317b22c7c21980211a9236f402a478d8f1a2fc45f78be317b210cc6a1478d9efe007c5a784331dfa1e345a14efd80aa20c43b38c070f2a079a5a7cf7f16d630a421a88308f1b00740f3878d0f2a1e0c3ef8d49169d350e2a48d42973b12bc7bd8efd04aa3dd2329c423097a12ec032814b028a052470184e1020e12e425b84af1eba3dc414486531ef6096c5ce8efd1eeb2d145c98bdb1952302c7ba8c98973b12e425d84bd096e12bc7a680f38a8a2e7458f80f31dfa2d5a079c01f162a32fc5a18b6116562d8c16a816900ee087c07981ef0f221e1a7c9c3db1a8207ba5cec54500d62e2c5ce8b771762006416a8efd043e2e840f784350f2a1d9c02a4f4d8aaa340a329c42300ca052c0a48e031eba3dc414482770ca63d340e781f905360f047424f8781860052329cf5d1ee20a240328149029609dc27081451f0e194c7104f9183c2340a7c3cd9b05d20c9c6f14653847210ac0328f5d1ee213846818edd1aba194a7c1c017086a015476c87630fb60f6c7c5854717613d7625e84bb00ca052c0e5ce311e6e073a032c4bb097a108c7c3829d1eba01940e587011ef61b847c18f709f1f199466a4f8d8d7e0baa7c5cb65195a01ac5d94f87897a07247c58f4d0dfa3e1a7c5c6e106be07427c4c0c100293d3625e84b7084e3e040ca80c501823d347b84f8783a212f425b841d084e0eec1da83c300ae065406280c1002a076c12282771ee23e0c7bd4f859bee09da7c1c6fd0d7613ba400cdc710013e061ce8f709eff))) (q (ReplayFast.packedGroup 6 0x3084258881b02de33bc0948de5197d3ad61ea90031d9e038c67b8f450c0619846708c67080e10148218cf2846f00ac1ea82371c0a321c2028d470fbe380428e8d3519ed0b7e826809500560f542a285470a9e33cc6438e9f1a623fd411b80e3080a2fa47c48cef05be404a705c1111c163ad216fc02b1fea3a7c11c81b30376376c80b81d905bd2fbe5f78c2701ce33fa7a2c02b1fea3b447a2504f8832108c38284f2a09b0254825c06f18b5412621584750c213b3e0158ff51d9d3d8623d84b11ec1411e0a284eea08b2f942038beea07740ec6835043805634c2820c6610cca341a81fc3d303ba005281ec54f0a8e323281dc40719d540e610b859ca06f1ad42be503590a61c3a400c7110a4f20042935033829613ba818c32106113ac63ed8eb0812b329404a8b5d1c0e308467a8ed11d320964817c051205212d4678502d8dce40ae07b8cf6a05310cc6438cf1205233da705c4531c1540a62298f10a04f097465f50258056017a811c6610c063abc6b18e389bd337a40f050218dce078280fcd470a9e1b9c803501d88ee13ba2c8c45d07fe211c2c8817902ea406e70a8ea500954066123837aa02f00ac11c804701c63fd46ed81bb0366076480a81ff0ba638dc10d50159ba20ba435c84eea02738dc02f42df83fe0b7c1ba84ef09260f4423680149e8b0f3c22e8eb9108e05e46ed8f45042e375c201500380563fd4801804308ba211c11681791d513fd60758ff4a023082c121423780563f94072822d046e400c6ed8846a01f10cc1ed8d630c594036301844f0f71105e301844f082d402e37380f6895f09746914499895e126204acca5012a33d45ae8e9904b233dc3018c870cc23ff2804c3cf0821401e3ef90058a3a0782801c0451d3e1042787c54f1e1d40061c9836d07893ffe1aa81909ffb00842a78c669fef0c041214fef83ee0c8c1b982e49faf11147eb4eb180423ac27e9c0e100f202a27aec0bb06113c662c18ae481f7038403c80ca8183018c210842508c20054126805f018203ea728c1ab15992f062068de11e320ffa315c259048503de30186610c5502e60038092812b03dc202802b16ba38747e98bc1008a087411c842108c633d467b8ca5190e39440e98015012a02e46ee4f1187923c4277dc4bd09e53946010854f1df61e5c0f54e0b80a23fda5ffc54f0c5103de2028e0b084211742308bff1c3a3f4c0158045065a09647b3824300be0c1c18181df031e03dc00a4e0b880a2f0207dc39901f6063a5ffcb63080e2d6a5e0c02b1bf63d74705413b897a04ea3bfc77f178204740958bfe97831dfc5e08bca830f05747f78158806700cc0c34bd5806a39425e7cbd5025e04ac5e74bd5989e04a45ea43d980aa36f41ec428f851e05e402f4fe581ca38ca7c4ceaf1b7a3992145c28b1d720a3c22e8fe51de90a2e11d823f1d720a3c145884708ba0f3c7a5802b1fd2100c6b78f889ff710440234ff9888618e421584ea9fef12d43dc4c25896612c46124f0d88c200ac7864d3b805634ea3e3c0550f8e0d6a7fac23700853fce0158e049fe311840334fef80f604127f6c6bd05cd3fae344868f0af53aa66ed8ea89fd3031c1844f8980563e244254fe78d6a15ea7f2c0e11c653f0605d8e509f6b02ec0764f0f80423c3a260c1310981017600e805c9d0710dc7414f3185663ed26c9c19b1b253b6625a8ed880cb0444032460d88861832794c31f1e613bf634c8f2883230c4c0c845c78a623bf207ac5c701e9008e29980229df710cc77d4e63803e398a7d5c5a31f813ea61898faa9f1b0e147cf44f588a213d2784c3891f192e2634f8b8881e710d407945558a661552734c4331e11399621c8e689c8305cc7324dd98b523762633c4331c820f6a1b4c36918cd0dae1b58fa89fc711041f44edd8c2e3b72062c32501890dde35c83769b7f02fc6df4fe1897a04dc2784fdf87220a827eec23900953f6e2b086949fb314ec2ea8d128a5f14bc2764fd7820e015a72dcfd7008a396c0234fd7805e00b4752884b00953f562078d3a9fa700ac02b8f5308323f467ae8dfa9f9f108c0304fcd812e0052706c3d11c193c060848f009e3b12fc78e4fcb88160f8a787cf0f07b53bbe2588eee9f93180c32f86288f0b09f43c24e6b87121b6419c8e6b0e1d06467d581911e053f1e03d80fc9ce30f3c01d8e709f8b1b5c3754b258d421b5c31086e890472c944114fc389fe03726e8c6bf014637427e0c2070c7e34327dfc69b0b7e3ef618e86c89f770c7c1254fb9863a17143654f7f87123dfa7dbc6990d8d364e05983171b263cb206bc0b501ad3e7634f8f9c9f6b0c542e28e9b8d3e3a6a7d9c6b11e8d3ec634c85c50d913ebe35282d89f5b0c6434c834d0dae0ea43ea86e89f571a7c16b4fa986423e9e35c82e69f4b027c0764fa3813e054a418c69f10613e8632086d91e813e7e36a87109f3b369c4184f9b8f9a371c3874f99862e217c6cb83ac9f2f362c06a4d2b9a5607b2793c6991e4d3e5638284f09f1b1b643884c2f82ca30ba7c1c3230d7a07ec1754f7f8db214143884a7f8d663dfa17dc2fb14fd363618a8d8d04453e0619382e89eff0c9c3684d9b864e1acc17347c78f8e1d92633c6bf014a366a616cc2d17fa04646334c2d821604946164bb99efe2e140b18bb89eff05a40b08c689ef710ec02a4f7597563dc60358ca4965b) (q (ReplayFast.packedGroup 6 0x293e52882b7055e293a528ca5105562982771c03708ba0ffa76dc4411ac9384622f8e109d6f111c6b246498a0a1922758c0330129393e2208dfb8266015a6c4c03d002934ee31b857c83db00740f64c2d8d4a3f12507c0ef02a91b3e13080948c5310e421a8cce8ad71d5c3a986cf0e3e0c22230c56b10890a3e3d782d6851710cc69d42878ac23d3211dc4351db508de192901482ff0c741114033849e00cc7a58cf68067094c019416d9d020114050878c829f045c40e403382da00cc0a7828b19c100ce019828b00560a3c7f28e4f109608ec75b8236829f05b40198cf1029e2d72019c46100663c3417e8ef4829f05fc6fd816d18b613dc01582871faa3d2c0608d6f001e3bcc6798583029e14d46778c2d0a46283c1288158829f377c0a784051dee041c3148761190e207421d8768903b006402a46298c5230820a7c489029d05fe6fd802b079a05b403d801500560a1c0ef817e8c531e0c3f180031dd105b63148ee3050e20740b68d889a7710ec5ab481d9ec60f34015828f1e960a1c02f816d02ea05bc0218ea503be005410d80830d26165a314c2530c521da2001c0031bd91da612a8cf48e13141c32246298e123d8c771802b0c52324c32f8603168630f45ec8c85009a10ec00b811d00aa206c3b387610a8a20943f1865f0c060f2c2278583201a191c322827900c6106423083e51916101475846299dc633cc5ae85490cbe180c00c843b0c5220743b4805518b604745f447098e123b8c6698b5718aa320c5f18549023a34ea047c01d023e0b540474f15817e12aa771c02b1faa37ee3848ccc83db0b540f64d2b82520b546958054991b06cc6fd4407991a101c642470984a61c245ae47938ef21e4a76dc43116bd2d566e0804a96832d540868b409d83044460a4bcb82ea3d125e1cbc3022e04bc5e54eb18a0e0fba384c2550e12390a72cceb1190d34ee301865f10351c2669d8e590c591be637c87089a77101469d4aeb820a056a241c48300fa02a2534c0f515d62b942d98a689d7b3c540814e8386e602aa73fc06917a50cfe19f81049ceb01a4630470780d2316a37bc4430e0e13cc37b8ebc8a5f095472144b7896e0514297416382c62df2725c42b09e5187e072861f076d390e20a8cf49c7f077c1264e2f80f604c40534e03808e3b8c0254415849e1052146c309051a0b346dec3950cb1105612884350036370c65f812308290a361468dbc882b01543b187db0829053e0a7904e9aa318546a84dc38306316a6dec2910611353e7e08060827f04fc7014bf3851238ba1eacdc70e21060e0c1802b17e6017c0ba828f07860f5442582cc87ab060c5f98d4f07aa0b246c4c02b1d723fea6a7cbf3078619f473a4d33825e045c6114c6782ea3b025f9c28703051b8618e86e08fc3153c80747df886a39946de8e628f7340143b3476b8062100230fcdc31b89132e5be811116ed10566a38c8687bb051472143db81ca38fa142c54f200e351a0f0c12900a9060e0f08285175633cc2a383db0cee1974202801b086a18b467b80310c0638146998d4f17d2321c40c861f103610543ed8cef020e0f740c1901c87b733cc2a383c3080a1f7c3168c87006238145f484150996038c075876b1e72212c38e83a119ee0734301865f07b51dae2a38c87082a2fa430d83d50af20f0c1668a651b12356467b87b90d5a180c32f83db1d0510565f4801b086a0f24298853319e233bc3b584551cca04ac23d84148997012c11d822f00620f0c00d843503a239ec79c81070fc2015467b87670c06197c28e8d4e882b105426547e18742116c7f483fc8fbf101411a8047006218b6679840719c10f6e083881a83c30a14725865d0cee093c1e1801b086a40f41ed8c670fbe1f84301851d0ed2078402a8fd30dce04a467e862d17e5392e142824f003610d481e83db0fc21da402a8e4b0a6633bc0978fd29c97006c21a903d07b61f843b48055020e0f0c72581d1039a039473f8cef1f122fa273fc01b086a40f41ed87e10ed201540838e830dca1c1437e900f197e356430181290eaa2fcc1d0884b1cfd18b62998d8083071b94382862d197e207409481829c97392c0e84e8399d613ba6c4ce471b11392e05d81cc99d73c5c3ab4285878619f4127823f1cea2eac14284051c951ee62a7801b086a0f2467b860308ae1dac3f084cb0ed2400c5f5476b9cd21426677847b17d10a163dc8c870a9e0f0c33e8e75003610d46a387e10ed2015408385090a660a1476d81d08a13006c21a83c30cfa1f843b48055020e1f643f1876b1cea09e402683c9202e33ac7be83f102be39f40e680e50a62404c8068e830a1233e280bc23f081a392a809ccfd1f122fca675cceb19c6180c22b84caa00701540948fd384a232fa3dcc3c30cfa08fc73f44cb809a1f7c3ec87e10a3a1ee43b4862d09960152777c4190a2d35ee2068d7a9b0303946c04b4f825e2d3a75aceef175d3a0e00d84350fc21da402a87d9009a0f24301900d0996403a30fc01b025611ec7418e65082b10543b28d4b0ec61f6c219861e9bcb006c27584f108ee041c1ec4619849a2fdc30c4095994a025467a42df881a09041198ddb00be38dc11bc0fb094a1a342358fd3171e050c1734095a09a3b4404a8435003633c416f823717d23ad46f284631bf6057c0b780e718413796678804d19ee40bc81486030cc2) (ReplayFast.packedGroup 6 0x16d41624ba7883e392a06ec50b01b92d661278dc10766212c7014b418ed60ff422d8d6e96672d645a08b3296b32d6460b812318012d6608b810b18a12c4e1e7862d11252c36824865894d329a46288c17021e331a534ca691802046c6364a69824e043461945b588462f5207ac5b514d203d42d885c914f918262ca860908b62b9c32c4a25944a2c344e085ab13852c362e28f76944b271451485af14490b161c982c4961711d4371869495cf0e548184ae583723ed2570c4d118b9088618e82211b3a1b1a56fc097207e3f341e7859a95030e4410b90308b6b29a407a8b130b6a2a02162c2c503152b761c983b11f8e208a1fdc53b01820fec2cd49a9837e3e92402c80513522b9c2db8ae494f30c940764a0b974227de0348c548583093c16047b393ee1ecc58b811b16451ece08987b293ef04a45e149b9937216fc4fb47c585d21a3404142c185821f148184a07940e282c58585c31619282e2d885ad161d281e5708add0b562b7a4d4c5b90b7a2c4a3e2c2c7072a0c94173868b1b363fb42d087c50b36166422d82cb17e50b061928dc1012e366c7f683b70582082406087c585961f1a27aca250b522712162cebd01f9030610980c08583004c21482c505820932162c013001a13d410d82c50f8d13d610b842f8852004c12643b7864a0e3c2178dc105ce027c34490311e6e077c01c83b70b421f1414184f50842003420d8427085235a40dc82c7006a086c0c9845f174d13d60ef832509e91f1e53b8d17161e29e458647c59b820c943e243b7871e10bc6e08325076e1f1607283c480730c941e780391f990ede1c78325085e0b9c818868903be0a0c12a82a304023cdc6e0809f06d6366c6e883b709ee3c7425f822f1c8a094c7e683cd0836163c3e284f30596380c20289a909aa281c4ac87370f8d26a64d48b59197a048c62c4a0789aa134c4a843b7a062077c04f83b7013e0c9472280331f9a064c2138d68818308647e6403583be00d406049a99c862d7a3e3c6991352233c4ab895d0f8e23a24d4c4d519dd1f1e18e8c2e8f8b256c46e8f391321163e4448895114622843518daa885f0c941c7842f049e0f1227ace451f9910be072842e8893112427a8a070a16285a27ac50509fe282a224c9ab135213f44da442f837e06e40e28325071e076c1998dd107460b3c17482371b621a2435e90311e6e09640fb825b049e091c5b6858f085e107407f80090436160422483e716ba32fc2028f8b081613d409786e70f8e271c4ee8017054e2f6a27acee506b61f1c3e280170fc62f9c27a8b789dcb04a45f54449837e071411b84488b1f06e41c7832505d240c4344824716da093c12c868d1ba23b942c78e1b9932386c5ab500d99323fa63308cd696db00d402f4b51886e10ec5ac458f9ba20c9417486890d1a3b941c781c5037206fc127824704b607dc12c9031046e076c722804700be163c5a88ca48b1f086c2c785951ff52d4611d840516a22dae0358baa96a32c845b48b6b16a2408c5b64eeb8dce04b423d8a02841b3bac7f64209841a08227e0c7bd14a1130607284c09c77012c7478e3b20193ec67e08fb09cf3118c015829f008a011c77980bd1cf13c860fb8fe88413082400a4eff8d3616dc3644c2f8c820e2c36488530e252ee610582a096ff107c79041ef97722ff46178b7e83d31a7c7818eff107100060f7800103d135ce3448d728fc300843f0468f8d121a3c2be4f398d3a36aa53dcf39059929e62d78a7a94ef29dc82c8a790b4a29f282cc5bf0b662c2a82bc5b7202f405c3644a778b8a16ac2db8a76a0ab168c82850538bba2f12828c63d1fb5413e7ed904d8c763462817c6410b8a405c7a250298c823f6e387866b1056216a341c63f0cd620a4408883b0b0e1a0c3644d7d9fb618e2535c077003e04446be8a6a9e1f10cc787501d902220a280bcf790cd51f561a683a70faa2c9280ac6d70dd22126424833a9fd30c8c7d346ef84163fa2376c6ed0d021bba809c5b7100d40061c981bd03253aae1cf8eaa875f0dd41d5c1f71b350bbe1d782ef075536d634f8db51e053ec6018840b1d3a011c6bc8fd90ed512de21e84b697c3102c0188048824b049408e8be09d9b110c7664c2d869e30b277bc3171ded3eb60da90009deb0dfc7d64eed8d563bd2528c38914a103ee01680fa9cc70c747d846058862398a287c0c70a1d030e0618eec8a9b15343024fcf8e2a195275dc02b02de3f3c75d500d80963a3c76481f7014d2f060188bc09be30f2c806445f88be37c2785c2391af537fe2078dfe9a6b180c7858d349de31a4c2bb4d778d261a2c24844a38c9e128a318c6311de1143e2878d76a0230c8c6ed500f81ca050c0e35007825e2072802c14304ed1ebe18787aea0070e741504fe9873a3fa2658cc9b196211ec5ee4ff1858640427a6cea1081600c478d8f4c8def340c37b4ecd8e023b327eac1291035185e1f283e30d76185a7e9c45f0e36196a7e0c4591f1300c41ff8fd9008d12de24484b68c2f185c2bb4e398c0610dc3308e389ecb05cc7b24e5d8a6239727a6cea11d163f2a7a5c02b1fe1150610985410b350f7624483dc9e8b17147814f0d817e0fe4776859b007e084c00a4ef783363cb23d7c2d70f5e089a77ac31101160b6a05ec0bb017a0182593cb53163604545934ef380c60e740304ee99dc20122528c6d90671)))) (q (q (ReplayFast.packedGroup 6 0x28ca30cc3b501d917ee503827d145d11d66e881f31616039401882e303ee07cc6e883251e0e17ec1268619085611d23b7c43f07d117ee1c98dd10c4e3c54349846f1e961c84585859f007e17ec223444989ee3c5422446a785520c94783800f0396279c005903107262b9c1db8dd10d66366c17481f303ee1d1c53f8d7b0d4e3c542248cf08d4f0e4c28c8b0b0c4e00fc349846f0ede17e2154c3251e0e003c0e589e7001640c41c9837d07622b9c09d83b71ba21d2c3a48a4b0552273c4d189df13b627544ec86a7138626dc7de88371b8e3e7c79a84f70a1618ec31e89d113ae08f478a869307f217fc2cc49c3864a3c1c4ea8dd1139e07dc1218277007a01042b1805f14d22732154c3251ba20df47838a4b055228844fe8a1b143a375450a8a0c85530c946e8837d1e0e292c35082a913fe28a44f589af145a27cc4e181f7048609dc01e80410ac6017c4fa8a6987ae386a4f9c6d704060c747de88370f7a371c3af8f9f02cf059c19e42a9864a0df47838a4b0d4229a451889f31392080c18e8fbd055236a24f9c3251e0e37440fb824304ee158c01e804100be27cc70d4a698c4219046ea885b10560abc3344a4b93de28cc4ee8a1f145628bc36c86410e1e216441d8806942b1a743518a2e93cf06fc7d14805863a080c11341cb8396053440247ef8db21fba4e9c31d04951fbe50b89d313f6284c50889bd0d3a190481a84678b8a3ef20e5c1cb064a09647d341cb801e002c818839306fa0ec457383b71ba2379c0ab89a9010a072c4f38a15134e268c4da89b30db21a8c23386c51362366c53f8747047226bc4d0864105523f6a233c6a3136a20dc41c8dc70fde37547cf89af09ee1d2c22489ab047a133c233847e942b003c8188de702ae0ec47a9832500160e4c1be8ae7142a27744ef80571e0e27540f784f70b6a3e7c3a5874910b227644ed883b202528560078de702ae0ec47a9805b1755279e4d289ef1ba2279435189f1064a09641738d9b0d1a27b44f38f9f141b216441d86c493cf13dc285823d13cd281e50a89b30a0a28ca4f9ca0513f20f5c51041cb8b420c946e8800f2062379c0ab8b7900160e4c1d8813b1ea629fc12c8fed04863d5c0e589d5135a26fc4dcc2a700b62e520e5c5a1039617242df89b700b626822e4c9b100b6276a2e0c5c90b823b0a2e4ca1d0b9226fa4d4cde714f1201612c8dc082af027c0ab400fa0620e4c1db8325001e10ac4d48100888f32ac5d8806d18c1003e19289a9001d09f636288531e1105864dc89f2821b284c50685bf1379003e1d883b720620e4c7e38def1b81002e8188393076e0c94083800f038a002c7e380ec80cf2014503400b9ba2003c09d81c50e86041c005841f064a0edc1d8874b00ae2cc2005c3251ba20edc09d83b1001e07143a587431662041c0058f0700ce3d6c5e14067888e18e2005c3251ba20edc09d8ae70762003c0e2874b0e862cc481883931fae019c0868659001504360838e8680cf0c947838dd1076e2b9c00781c50e961d0c3a481f303ee29a401f8b0b01d9002e1928dd116f22d64783824d0016019c5fd8c95021a30645bd8c050cc209f42a78a8c821b10cc028810d189e30ec6298b810966115c788410d821e04345de8b9f0cc2153c0b08a4a9663041c4118ba7166237bc13b4b319e0e3aca007c10720620e4c1d883b71ba20c940078b311f8e2d2441184ef16fe37bc7d34bc397863314093811b18052bce57984d109a62bea579caf309aa2c12086cc3718e204346644bc3998a31bc0868c34977b30fc604810d19012de67838fe296170b8c04b8fcd207e109c2148f6b16152d665bc8b5918b2043460e4b79997a304c0878c4a96b3049c08d8bf896930edc8188393020e2cc47e3800f029a2d22534ca650bfe29a25a4cbfb197d2cce1a88cbe9663003c53c47c58f8a2d7a11bc1071b82385c0ef81f3002a1084213851a801f40c41c983b1076e03940838237001e015c20e8101164f0b2c65f8beb0226308a56ecc9517be044c60742cb997e04b408d8bc6801f041c16580fd0202003c215824c8f8b1f140358c9502522f7a3e2cb7902522e7a3d9cc9517be04a45a445b58832107428d458f9662330a1d8c39120610b1607282e8858306e41c9818e85070e4410a903083bf0c9404b87c4827704ec04b8b59076e205401f828303be2ef412641539022161a09dc2c5064a0ba434680830d662d640a98db11b8204ec16082a31ba2010401f80ed07623a940f982010b1e00520a9c2c5037e027c0a982651b810b161db85b5012e027c7e381b900660b122dac325078603b2261ce7516c50b2e083823704190a3620d842709d904ee1e1813a841b1ecc1068bc302563b02106c7b3164d04ee08383b7064a04ec20e820d0206025c076420d841a094c411420d8276107c20d84190582111459982cb058e2d64192803f01da35ec7e6809703e608341738d9b0d1617dc0ef828d0b3d04ee0838dd10276130c02b882309e6109c09d84c305960b1c0838b5905820c9401f80ed00ae3f3404b8b3303e608346cd8bd50bed130e0838dd11df60c940768107076e0c9404b805715ba16d4818413b820e0edc19286b91f4e36c4133809717ce04ec08184c30e152f9e08383251f4e09940f9874303fa36c435c8dd1104613b45bf84271a06150c5eac0c1102916d67e381030372) (q (ReplayFast.packedGroup 6 0x59e26a83250276002c18183c5037e06e40e2819704020edc0b381d9123603c415a82a715662a0c7838735150208541088aaf15722ac47e685bf1f7e0e3417488370d1a20346e382370ba23e7c1f5850b095a2ab2078c0f101de039456e41d982760c940058303078a065c26a810082cf040451e40c180720c9409d800b06060f140df81c51ba213bc00780c109aa0d4466040fd870e372a060c039064a04ec0058303078a06e40e2820101fa2c2453a897514921a7418e838702ce030458385b31f7a20dc41f880d0ebe1e7c05b8b0303b20b9c0f1822683b31a3435e84a9160a0fac2e84167863a0c946e082e903c61af458285bf1f7e20fc3cf82268203025c4e940fd801e00e409d832500160c0c1e280e5076e04ec192800b06060f140dc81bf038a37442778b2709a203f408080090846107403080570f8903c66078fc702021ecc20e80568073003c192813b00160c0c1e281bf0372071410083b71ba200e457b8aff1552291c53880f1063a3c1c57d85bf1f7e20dc41f8dc70f3e3dfc580873515fa0ad411181e31b823f1c6054039864a04ec0058303078a06fc0e28dd109de003c0dc83b7007229bc57a8a43153e1a641c380f106a21b5c19d87c10f8620ec4288fbf02c23c1c5794039801e0c9409d800b06060f140df81b9076e37442698039148a2a9c1c380f106a21b5c19d8c150f863f1c42882e90d2e058201cc00f09a60c9409d800b06060f140dc83b71ba21a6401c831d02ce16fc2d981d902c2213c0efc83b0d8d07666e88325122e2a8455186bd01820ba20b3c69909a606e47de88371072371c3f681611476059c39a8aab039714141c68f9e82cf134c34c8fbd10721fb40b081d9154905861a88fc4807328dc52a838701e20d4436b88491f89003e192813b00160c0c1e281bf037207141db8dd1001e058401c816713ca269c4fd8a0113761a647de8837107e371c4158f7f140a1cd44ff82b50cda188478389fc82cf0c9409d800b06060f140df81c51ba200e437284ef02c2003c0dc819704020edc50a81670e6a07c426781df099e072a0f8c201142628444de8467056a0c746d441df945227140ecc2b5194d059e3728a1502ce26944f889e913da0e344d141678dca28540cb86d703b226ac5098a17137a0e1c18e8fbd106e1ef46e3875f02ce1c420ecc4cf03b226c451885050a4e3dfa0ecc4cf0dca28540e5c6c5012f2104401852a8073058400783250276002c18183c5037e06e40e283b71ba200e404b89ef140628ac50a87350bf5025e395874113fe28a44f589af142228b434e850504f900e60b0800f064a04ec0058303078a06fc0dc81c5076e374401c81cb1f4e36c439581d9012e39c422481f11f9a0a0c4e789cb13b6077c4ef41f1911e225445281df1141072e1008dd1114627745018a2f138e08541088a151f9a0ad46e081e30dc100e61928303078a06fc0dc8dd104f22db40e58039136626e44e34039842606fc0dc81c5060636c439580c10072223c44a88a5114211240efc69d04f9072e1928303078a06fc100810d145e271c513831d054e1a0a0b0c3250276002c18183c5007f1acc162400f8b4229fc00783250276002c18183c5037e06e40e28dd109da2a045b6803f021b03946d8403f821a13bc2cc84f5136e271c4d089bb099e016c5db400f864a04ec0058303078a1af4162400b8552168453f800b001e077c0e589e7055204ec01f85a1064a090c01e804103f607c40b081f50b7a228400a41f5913600520b0c893002900fe1fd82a9001e072c4f3800b20620e4c1d8813b1ba207d43a584ef05c617040868161007e017c2cc84f5136e271c4d089bb099e016c0cf8de7170d13d62df8a1f13aa26b44fe84cf00b613d22ccca01145e276c2e489c5099e13d61538b9689db13b427a8a1c89db13b44df85a5138113b62d985bf14310fde2108de285c70c9478341f58552003c0e589e700160ec46e8832505c61af47f681f505d10b8e005800f0396279c1548a250b420ec409d83b7064a0b8c173868b0b32166c304884c85c7002c00781cb13ce0aa45328a2520620c9430c83fb0552168400781df07622b9c1db8dd1007e0b8c585903f002615046b78f0d07ee2c321fdcdd10016003c0e589e705520c947d38db10e820ec435c81f507f616840f8803d00822b7c03343fb9ba20ec4005800f0396279c15486b9064a3e9c6d8874103ea299451285a1007e076c56f41f58b422b9c0fa81fb144a363c29d85990c1236541e7845b0cb22b7c20f83fb07c50aa600781cb13ce002c818837d07622b9c6e882a90e7a13b43a086810d4e1a7451889db0d2628a2353c9cf140a27fc349c641055e3f6a276c13b05521d0c00781cb13ce002c818839307622b9c1db86a71bce1d041928fa70d7237444e1902506fa111c11c8d7b0fde26a462f85b50a3212a4348869308de1c84276859f0e1615942fb49c38892343c7858446936b19047a047ef93d21fbc50b49a9833e269413e89b48d4f002c00781cb13ce284c00590310726003c0e589e715ce28c41db89ed0db20ec44ed82a906fa1a9c3a0902914511a9e4f689b1146214144ed8f210d4d268e28286c504fa20dc4f78dc71f3d1a9e15389c904fa271223ac1f70bb2090a154c6a7076e2b9c1d89031001e072c15481df027626a423a82770e9a19e467945fb8bf6) (ReplayFast.packedGroup 6 0x27544de44ef958e1afc06282e713360d1c1b08373153a27e41bf84ee93cb13ec56381970e7e2bc41aa874505de3e7457749dd907620c24ebc7c5133607044fc44fb958e0ac453682ab150e0adc57689d709f5276e1ba8f2093af0c2c4ed44fb93ae1f4441d87ad158e0aac54382b114da0adc57682a309f60c8c1978a9310622bba27dc9e50416090c0fb8a9313ba13ea4f2c5a10bde17945778ae313bf1a6c36449dd8692276457787390bde2bc412181e308fd27667818fa90b42078c12149d7958e0aac54382b114da0adc576819713b20cb44eb89db861a0c645498aef03ee17bc7f849d9958e0aac54382b114da065c4cd831713af13ec4eac37f07520d1c1a4834d15263c8457849d185560e041d649cb868e272a4e7cd6d15ad27362f78a7e939706d4563834906aa2a747b48af0939300ac02249c796ea27160358b1a938707dc5c849c1837e38224dbc329058e0f1213ac34d06fe186c13a8ef5202a065c50749af87020e9a4a6ca9303ca2bbc2df819103ca16fc18e8349153a091c54385c90f42210c7df464b9f7e20fc3cf822a8c4f0c841b383c48c470c742e8cd9f045514661c8836f135d13ee1238a9c88df0bc417a83ad1b4e3efa1f5c1b115da0adc0af864b129a1e741f58a6d062a34743e98771105613ec02543eb8c9616840af8ae315da0adc1f58d1d0fa620ac33686210c462bc21f5caed15c6192c2d082b70bba2ba44d98a8703622534408815f0a420e8c178830d062e1744549899b07d626dc28c86271b7e11bc56b87530a360ddc72989f9039a2b824a6c7d105de34741a3830b061a0c545498a6d12971acc0fb82e68fd30c3453f8a928c9714841d1833b02be2b8c29081b115da0e8c0e78c610ea616ec3568d5d14d913ee571852103622bb415b83a30b4219b43108af10c4629b42fc89c10b02073427d8c430b6a00cc1f280f100e5188e2d0852103622bb415b83a30bba0ebc5748a9313662a1c12382bb153a310c1a489b90399140e18c83ad1b4e3bfa27dc52115da29040ce83830746252c4a68a6d062a0eb43e887d30f3a20ac336866b0c4218743118af11382073462f8c430a0613ec16687e904f2209432549c1862a0ddc1bc8a93197e07941a489bf8b9226f654e89bb848e2a1a4dbc521148206741d185f90bea0cbc10589b7039a26ec56c84ff057632a24ddc521074602fc1848397153a1d4c1bb8a93069226e61bc8cbe936f08fc62149b38c7e3eac80e866a936336a473149af857a0f123f7c00f02221fba4d6cda50d9126ae1888fae81130234044886c9353222444681e51135269e58e8111167204245944217842e0c224d2c5e30821268e32a82170cb1268609081271635224e21f83e290bb15042cd83d300290b0605d82c090ab190c65c478580ee1e12426c20b097921266a98d6b1cae2152400c5331f291fce76686790fe51ac63588dfc8223044461047f5887a3f2c24084871d4200c420584bb1e361a5237cc43d081e203c1f185570ace120468186f909e11fce143860c8fe31c0c3ab46119a0612043088f3c8fdf2fd408c8bc88f8b023416c47b381760e84692418f85fa0c040db80f9031d1ec610f8a4e8f033a0c054477f878a38246d64779871e1d7e1c8824c8ebb17940234721801a011a353c3131b691a1621483d307a210842b485d31f9e1a52341c2470dc519d637886fb1c19194e03b84b308f63abc3ec87dd0f061de46a58df28c9b081c3218d0c8c331a6c3264609813e37022fdc3930325172610182a50445170633a823f1c8e00b22cac0ff041903f636b80fc807700ec2ca83fe89bf118c26f45bd8a8a3aca2ccc4dd01d91186207846089bf139426f84e91c4514ae6d18830858b0d6404682c48a4f0c4c34f87c10f7e1eb441d87cf1f523ef410f83a689eb0c640ccc1991e590a7e1cc80bb0a2206ec36f829f032513be0d18f2681bb1a7406e87f30d8d13b60d180891e4e0bdc79444cb8d3a11a43ff44bd873a3d7223fc6a506aa0b5a224c20900910fee0d68780876f02d406d43b18a160e3406e8f9f0fea217206fc00b06ce0c1c6e080df1c11034e18b87b10f561d6c3e78d2901a50e1e1d1874e86cb1acc7c043278d660c9c17540c981923e1a19dcd590d5a1d4a174c6a903ca194c11342e386ca3c4a162c6a305b21ec43ae87f110a211fc34286ea805b0b14017802d20350b16022804704663a92154c4e309190a0e12d824284fb1f4441d86ca846f134c3754215828e3a02108c02f008d07c658f8e7f16ed07663718e0c82cf0c0c121413b840a08a2087c77f021e2cbc5918109167d002e1b3800a821f043c6cc8b18821f04840878b16821b3f0441b410187260e448124097812e201a078c52f1415030603584ca814712f425c8082807f18b466d4039864a028c076400f96422cb45b4400b864a04ec0058303078a003c072822d1b81003e192813b00160c0c1e2810d064a04ec0058303078a00fc192813b00160c0c1e281bf038a3744277800f032e0edc01c80c101e22adc5608a5d09a20402078c00f064a04ec0058303078a06fc0dc81c5032e0edc26a8167156a28fc52d80f1056a2afc39a81d91585059e351800f09aa0c9409d800b06060f140df81b9038a065c1db816714ae28d407881d914be1cd452c82af0a5629344018a811e0e210453b86c483b31b54282838d1001))) (q (q (ReplayFast.packedGroup 6 0x1a644fc805901b60c6416780bf15da034c7ff86c91b6a078c41b883f10860234406879f1b2e2b5c0cc8a4103e629b44a68ae30c6603f42e78ae9040a0ac411440fd8d7615dc29b853b15d208141148587054618ec33f40d395de036c02c89f901f22bc405f8aed158e1a6418c85a10352290410b8ae301fa1eac3e7827f14da07e40f982ad1336068c06942ad865a3fc4152ca87055626ba13fc3190b662ba42518a87054a26ba07ec7c505ae0b6456b81e3010a021c07e899a842f0b3c5778ac70d32036c18c894d14da20c441c87ab05b207ce0428087133606ec1968fb48353168457780db00b227e407c8af1017e2bb41678ac70d320c6427a87d10f5a1f1416b82d915ae078c0428087133603f4571894d0b4a29b457482c9065a3b7a07ec5a1129e1aec31985770a7e14ec6bb8ae90b6629b419685330b3102fe5638699063203f4520838309ea3cc43e88a6d0f5a20ec16c8eff1e0602140438ae30b4216ac4cd8ae9017e06a207ec31901fa2b5c26a82c481fb1a6418c850f01fa398c77f8f0314da2b8c2d085ab15d206a6107853b1fb2166c22d8f6c81fb0c6441f88390f3e1eac16c8085010e266c0dd8fb5065a29b415985c5035103e64fc805901b62bbc563831901f22bb40d081f315ae03f410b8a931b6a3c0c04388431336365c0dd81991481085e1ba8cbe83e7068418c869d0d9220e442187ab1b2e1f1454989db14da0acc0d282ee834316dc0d086b515c503f65638aef15da016418c86b701fa2a4c0d08db51e060214043883f1086266c3cf8d97033229047da832d14da0acc0d4cf3105ea08a20d0c5a10b8a16dc2d58a6d15c62ba40fc86371cc103f61ba8dd11336068c62640f98e7e036a02cc0db158e2bbc07c8af100b227e40d084e315ae1a7407e834b153a091c54383531526276c53682a507020c64233883f10861e7c6cb8399075a068c4cd41a181f22bc41a58a9d048e2a1c1a98a9313b629b415283810dba0d1c18c873f03362bb45718eff0a0620fc0d1879f0732266a02ccaef158e036c07c8af1068e139c02c837715260d2454e82470dba3da45438a410702066c571873f15da0ab40ce8502833718dc71e405995de2b1c06d80f915e2266c02c8a9d06922a4c4ed804a80b30d1c07c8af1048e3da45438a4103362a4c4ed805914d9066e07c8af11062066c1c083191086365c1d682ad01fb1cfc57640f9868e0c641ab8355069a27e45498a9d01fa266c02c8a6d0646270c0fb80a505ce2b5c3448fbb1c622104520875b034101661a3831901f22b8c35e81fd1e0e0bb418082fd014a2b5c7dd883710861e8c6cb8058834302cc0cd8d9081f30c647df883710861e8c6cb81a106020bf402cc9bb07020a9410183ad032e066c52080f90316016413f41a19f7e210c6cb883f0f3e16fc1a38319048e2a1c1c082a50b920eb40f1819b05ce29043448e3081fb253c192809f0c123c1c4e181e303e62b8c53684dd1f7e16fc41f879f1e9220145748a87072e085a06dcaef158e0c6407e8a93034220fc3cf80db064a06a41a38f0715c60e645788357069a27e454e809f1fde182453681e30b7e17244dd4399864a0d1c7838ae306320ddc4ed8fa713f229b40f1834b0b7e26fa0d4c0fd1526036c1928aef0342210c6cb883f0f3e2b1c56d83190ea20ddc4ed837513f229b47838fa703522b8c0f183a90b7e0bd411341af86fe361206dc39914da2b6c563899b035e2bbc07e8a930342210c6cb88410eb60c6415883ad05ee036a1ccc0fd152607dc07e8a9306462b6c563899b035e2bbc0d088431b2e21043ad831909de0d1c7d3875083432b1c56d8319129e092c56b81a1133606bc36386cb0d321a6c2d08af115c60e645368f83064607ec042809d1f4e08241a38243054603546c582ee87330c64363869b15c61a6457886cb0b423ee42d98aed15d214ec0fe863083432b1c18c81a1075e29b20d0cac706320e6207ecaef034220c205fc32d017e03f407641a1958e2b6c57783190342210c6cb81b107520e041bf89bc89df34a406d41a186320d1c1a98355069227e45788a9d048e3da45438a41034220c44218d9713a10fae2748d70875f092c7df8ad715c607f4062439984962b5c06281fb15c61a6c36341df83be1f4219dc0ff0fdd0b8e07c839905c503f627d8ac701fa2bb42778aef0f961d4c07e8aed158e13ec2778aef0f962b6c1978197075e2a4c18689d50fa620ac1f58cbf06f207440e6884d150e0cec2d085dd0cd618fc57443eb875e2a4c1a989f9139629046ba83ea8f97065c39d8af10fd20bbc3e887ad0f9629fc54989cf12971a941868f3313ad1fa6197834706aa252c54947cb8bd22b8c31086a10bba2ba440887cb1f56344454381e30fd20bbc1a383551b362a4a3f4c7cf0fda091c54e834d164913be07e8aed158e065c18c84ef13b6275454987d10d3e20ec77f86c915c616842d581f90d6a18dc7308ae889df1b0c3a740fd958e065c07e84ef15de0c643a889db15263e744ea44ef81fa0b2427d8ac7032e1ce42f78af10fd2273454986a506aa325417787d10f5a0b640428d6d1e762b5c8198cb081fb2b1c07e83190e8a2bba07ec2c909f62b1c0cb89e515260c8c0fb89db15e21d1457784ef15ae279c4cd81c1037627e4520835709ea32543e683610f7a03f454e49e79f76210c6cb89d593a2) (ReplayFast.packedGroup 6 0x9542bc426787a60f3c46e826712fe093c35982bf192616a42dd8987131a19dc2cb42bf8d66099c4bf82bf132223740f28a7f121d1ace2d0824f04ce25fc15f899111ba0a8c214842707a60f441e7872103ca243c3598d9b0d2a0dcc1dc83610cfa228c49c82cd0dc624940d28d1b06fe3d444c347218b42093c133897f057e264446e82a30e42176c4c382050f32243c6cd837307720d844518939124a06941bf8d8c8f330a8c4fc87990f3a20343e882a307a60f442f685db131a261c7d58dd911ee18f415e899512721b346c387d7124927e62d082248dc30e2c814467b879a0f3c31f8cdf2076390c5b84267857e26441e983cd0d5e099c33d82bf132200342f38d308cf70afc4c886af07a60f34006857b0bce011a15fc8dd05460c744fc82bf11ee080c33d898d059a17141dc83bf1e0e243c6d48f448cf70a8c1e983cd079e19dc33d867d173a15d42bc89870d2e078c2d986e0857f0afc46e831d0d860a8c1e983cf131a171415e874f1a36261c1028da911ba26342e2831d001a1b24781869d121e256c4de804293f323744fd88f7040627e44bf49fb91ba1b0c1e983cf13f608144c382f11a360af43a749fb92fe23744fcc5bf1f7e20fc3cf831d054608a24fac01d1a5527b609689ec83b30e540ec47b3865a1eca400c14b100127ce0188b40806b0a5401a465186562b9222dc43316a100ee22d803a85870b0c32849f1873e2ee24f7c0171c151536301854c93db10dc7b049eb886e408a4f4c4331e21279e2198bfe882f0f2c20b49e587a60f3c82949d7801a10841958d4e93ab14bc5b249cf9a36260a4e6c35f0499272e101820511e105a60b48bfc93570f341e880a509ca26aa4dfc4c7092907662148427071e07624dec3cd07a220224ddc3cd201123361e983cf128636e446649ab8d7e1252044c905011a2542043c0891202021c43a49a192ae023448540fb879a00340088e150466032c07d8ea5134d266e35b83cd07a212324a6cf6b1259252e21380111e9d21461cd824c909f003473b4651873e19445dc484d8d7a15f206dc19d01b5124e35b83cd07a2124a273c0130d6a139a402c00d00851fa62148421072236f23e5c3cd001a011c20280f116ad193e1e6800d079e3fea178c3d3079e193c68c422b83ca2382112c22b05e208923e2c95705531adc15447c391ca0adc479466f8852106c210866f0cae175431c47a9871e10ba3d1c38f04991a4e1e983cf13122f1446f463187a60f3c4998bc51195185e1e983cf12f22f1446a4537930a16dc4bc44ef89de14dc4c545cf8db638322e4c9370b4a24c22d7c59911fe11fe186847e8b3325fc2d389488b0f1abc2bd45378b662362293c4111289148e0068421057a018a28fc427002206cc575450f801a011227dc42708423dac28f44f5913a0fb444b44ef8b5616bc46d44ed841e167a273c6b903fd138e47e834f1225135627280a1091d128e20d836d00ad11d600381e6875f13dc25643998d3a1b12089c1130862007c32943878d6a15d21bac4351bc90bce448891306a224e2079c0f30516337206cc0b5063e036436341af99de148c6784127959a0aac5454125883e185a091c1291039047e0d781250246049c08f8b2285d310c47af860485b30c5c7cb83ac858b02ac3c08d9a84cf15ec1338574856710dc3c68d2108ee15146f484da855b183c31c42a58f5a20ec364854905ad09fe196884c84fb0e2c34942378d321b5411b42758142347a10bc3131dfd07ce04589aa835f2f3c0928b19025a2cfa0d4c6dd0e15068e34c8f270d8e0bdc6d24125834604944d08b5283472f3c59b41a1863a0c4c52941999b9a0bba07ec31b0d3616fc36440f9833e036e02d8b8281af188433640d3861e0ba205fc38f1381027e15983a680b302d4179403981b62bbc563831900b2027c54980d300722bc439f8aed1e06210c6cb82b70fae26bc4de403981a6027c549803900b22bbc56386e501f22a741b18387017e091c06b40f99e0620dc3de81ae81a72bbc04f8a930072016406d8ac701f20d8c1bc8a9d15e20dfc06985271b09034e563837915e20d8c54e837f01a61ea43de8d8481a70d8c54e837915e203f456386d706fe168434f831905ae0b640f1808504ea066456b8d771d16034c57141998d3e2b1c18c82d9010a29b44a58dbb13360cb45638fb51482067477e40fd898e30b44ee884e81f3016465f40d785562a1a069cd850f821f0c3d6885105ae152437440bf86323e7406b409f807201645638aef013e02fc57681a1070d02fe2d08373063202fc64a80d7059219dc3e88a6d107616fc2d980d315c62ba417f8d54817f168415582b1150e29b419181f71fe1027e01c837300b2036c5778ac7063202fc39f8af10d321b2442088430eb6365c07c8a6d1386027c4cd81ab09dd03e618c83730562035e64a89af057e2a1a05fc03906e601645778ac706322bb41c389db06ee29b44cd82b304fa3bdc1d38a4106fe3da454e403980b2036c5778ac701f22bc405f8a930d320c6401c86c681a7034c7838ae281a73efc2d28a6d15d20b24107847480731a644fc83191072210c3f68d9703322904069899b037602ec01c8ad709aa058454e82470549034e18c88431b2e066452088410eb6068c27683a905de2b5c1bf850f153a2b641b080d7010a270c1588a6c817f2bbc56380f915e2)) (q (ReplayFast.packedGroup 6 0xf3c41a427b8be20034210827b05f30184779800d1e5509ee2f2893107a60f3c6dc89330a7217c449485ef126e19cc2d080b704ce24b41f68807106e20346c185850b1209ec10082f911ca128416182a1073a24ec28588ae84cf00347b58e18834708e42f883d3079e36e40068267034624cc4948e19190a0fb44a64267801a10840308ef31e55068e13382390ce619e42f780b707a200340d18c77055623d410582c30542091c4c9837d073a248c36a88bf1c320d3419c84fb0f7e08f442b89670a163e320d1c5ef01ae168418c86c91086365c41f880b106e1ef47ff85e50be20f4c1e78db9001a068c17d88e111e223bc47385390aa60f5c47480c500890bee006820b05860a84123837d073a386417d838d1b0a0c9c493438d868e0d5c1a68609111d0c9e1d48a51033a22b217dc91111f60b161a68a5084cf08e433c85e50bde17c42d083d3079e36e405b8429084e0f444c38949132225fc29c83190d361b2441b883f0f7a202c2a9809507ae256c0d188f70586091c4ca86e3124a1a5452886bf0692243a0d1c2ab18ed02de0d182c9016d066643d89531262241c35181ab062e066211ac1f90b0d068e1e783d3016e099c2d08bc5079a08d417d898d13060b144c585b10b4a25144bd80410af621fc35e831f058e242c0d18934858b0f3c1e980b704ce16845e282fb1306263411a82a30022161c4bd85a70d4225140208fb310fe255c16382c5126a0c9c0d58317121606661aa808b0331068e1aa81ab03450bee05b8267079e0f4c2d08bc5046a08741c689bb05f50e362d085ad0b8616e44c285870c2d0bee2d089430b56168c4a385871281099e05b823f04cd0aee421834d1b2e0e9a133c4290836099c31c8d05016e099c15d897b079a334c11a903c8577108421483cf07a602dc5e282bb0cae099c20d863905f625e447782530cf50bee1e783d3016e2f141e68621130e23dc31f8cdf0cf6099481e42bf89862ec2133c0b7079a099c0fc82be84cf08fc05b41bb8c763cd20c5c1ad1359035e1e983cd0d2e1a8434c857d12f9034e456834f115502de402826701ae0f0c0dd864f0b42109c2108f6b016e1d24398851513ae086c069897712be22dc1c6850b1f3e21643ce874907720a8c11281e31b362414187822904060af447640d381a6062a10dc0bb0bf5062e45a88c301e313f467840d3833e317c28284ff12d502de06b82670c9e19f405b874d0546275c1e183bf0376168400680f105f625cc1ea818b11ea086c07c88bf1f6a02ec02380850016174c48680d312f9086e47a83c30852004c00684210cae261410d863f102a319405d819f117d0f560dd8203031623d217dc2a304ce193c2d0867d037602dc3a680f101ae0f0c34182010406205405d818b115223b4179c19f18b5062e15e80d681e30f4c1e7898b0d3236ac1018205139e23ca05bcf6b01ae06ec133864f0cfa16841518737006602dc4c5898f05e60c7434c8fbd0daa02ec41b883f2002371c3cf84f704520bd438840b784ce193c0dd80d700660f341e185a1001a011c20280f10e6e0ecc1df83b90cfa0a8c214841b002602dc7da80bb0316400409c852d0f9632fc5af86e713aa18e42e982bd04360f5205bc2670c9e06ec06b87371ed6168415185f9060e0804005868312ce264c45f890d0daa02dc1c6850b061e0bea2fcc2670c9e06ec06b85a10e6e19f415182bd07ab10a41e98421079e19641ea859f0bf11a0e18e89b08bf319ac2fc88f90c7e26222fcc6d504fa18f447843d59052209c41d8dc71cc623d46ea899285e725944c5898f117a1a647de86d5071a142c1ea883684d70d541a688fa81af099c327867d059a06ec2d082a307a60f3c06b874f1a360bcc49a898b13060c5434c826b1f790bce06b864f04ce19f41e783d3059a1d3c68d81bb0b420a8c179824704c70c5413487d104c617e44d8892284c70c5413145f9862a0bd4102809f069a247a179c93712660c74731826b840a36a2134c83b0f3a398c11482051309098e1bf834d013d035e327867d059a035c39783d307a21b3434a8429084e1a0a06bc64f0d9a19f416681bb0b420a8c1e983d1079e1d4c68d8d8701ae260c49a8971124208140d8837f1e85035e1e982670c9e1b341e8867d0ea6361c1e782cd1a360f3434a81bb01ae0bcc65f826b04d2098c34789310bf2188420289d519a90bce1e982670c9e1b341e88d87122600341a382f3069e1b8447e40d787a60f4436686950b420034359891b0362035c1a3835506ae23ec44786e19b36374c6e240d785460f3465f82ef04d6098c3e9868f1056035c48e46b3862a0a8c1e683d307a21b3434a85a106fe0d343ea8cbf074e09ac13187d10d1e1e7409d897886770dfc1a683a684db091c46441bb8d66232c133826d001a010c023841b0376099402b8269197e18241aa88c6837700cc21380110dc2039429981c103760cec44446e1880a0f340788b5c8d67099c136873711be1b5432785a10cfa236415182bd0dc22312136c00d0086193c02384050066099c33e83cd11a61acc1dc83bf078632fc07889fb04da2d724fdcc5b19ea2d740cf86e7114e33bc0a68fb48f33236421484210e62179c2ed88df11aa235c32a87218c7a188468446b391b210a420d87570bce18e446a862119e916ee46383551195064e5c781928b0f0f4c1e68586857f) (ReplayFast.packedGroup 6 0x264206dc92f11da036c45b40c7884e0f4421083cf094a12a4063851a8587022c06c42bb8626138441842a187a20f3c06384ac84f7264c27e8972812f1a9434c890c807f00e41e783cd082200e404b827b016e0a8415d83cd079e00fa15dc3d3079e36e410e800d119a24a4161804504fe0aea161c70d0852108432d88e70556215215dc70d07a213ec458823d127a142c67f42a18072025c10e80b70542233415d863b0c8619fc473820b0a1e096c69b42bb801a011404b827b016e0f4c1e78db900720a8449483851e6a215c3d5870d0852108419682bb0586196c65742c3865a215c3d58ff103c611fc0fb88fe8577087446682ab11ce3fc40f181f903ee16ba150c3cd1ee60f3c31683cd079e332a13dc10d001a011421082a104f609fc030427b816e0034022839103be00e41948ff10e960f3470d825704f50a86086800d016e00e404b870d065201141e983cf1b72087421483cd0842018c32d867f054234dc1398e1b0c5a186c3a587470daa23344a388e70d32081c32181a310ae21643f688110dd23cfc1a3894104f615bc0ec42a1816e00e404b870d07a60f3c6dc84210852196c33f800d00c6043419480450e960f3418181df1c36097c13dc0b7001a01140ef8427083600441e289c10372381458984f10b29077e20d8057094627020d1c6431e81025e01c821d079a0f3c04b87470e6a264c34984110576253a04bc1a300720f4c1e78db9043a02dc0ef819704f61cb439982c301f2010404b8631126e24a42d88446812f06c44b78973012e24fa13dc197043a24ec34981b10356111c4bb88850e8a264c2d88041129d077e0d18039079e08741e681df0d2610441e6800d079e253c0228f6b0c5a25ac1f68cca83bf00e41e683cf08220b0c396803907a60f3c6dc80b7001a011413d82a1130a24cc0ef88f085430a8449b82bb8b6233ca150c3cd079e025c47a82ab0c5a326204bc3cf0b6232ac1558f6b012e23aa13dc92911ce251c0efc2ab07020c6434c81df0759068e0868421001a0184031827f0089043601c89ba81f303e40d581ad125d03e643881b110f1025e2d883ed19cd00e601c80970be20ca405b835f0cf2003407c8d3104ed03e61c783c50836003413d8056812f00e419485e50bde16841e983cf1b721d2c39a80f9012e261c4c8897f124a25d44038837101a371c3268f091efe23dc27e88c10dde25a204bc5a10be217bc2f2803906521d2c39a80f90cf202dc086819703462474491891b100e025c41b84d31b8e223c0e58fad1159068e1dd8cbf001a0d441a781a304f706fc02241a38836015c44681f704ed043601c8329016e10a4009810d0ebe0f12086c5a10bde179401c874b0e6a03e4213841b00220d1c251836706da13c4081826704f6043449188fb0346223a13dc013001a00444be8907034607d2133c973120a22640d1c6a7010a043a086c5ef021a22840d384d318b904362d0810d100d03e64ca8993124e26044bb8699100e20e43f681a301f226dc1a3836d1f8a134c45240f9801a10841c983911de6230c07c88f88347065c1dd8097197e134c267834f114a25741b48910807317c4006842105f200e2062c6d706fe0d3419c40398576068c13d82390ce617bc05b83d1079e0aac01c830d06320c5c486899111ea2204062820b05860a841df84fb12b2264c18288bf095a0ec44b340398576068c13d82ab047219cc33c85e50bde168405b826700721f4441d82fb01ae1b2447a820b05860a841cb8993058a248a133c5e50bde16843e0883b04ce0bee4c889df12fd099e3df88570f8220ec11c86730cf217bc2d080b701ae1b2447a820b05860a841df899306fa22fc36a871104ce142c4b340398576068c13d82ab047219cc2f780b70072264447a82c3077e0c9c4c940398576068c13d82ab0ce617942d080b7007225fc47b869b04160b0c1508397077e1b244ca837d124a230441b82670db2371c4b4850b0e2100e605b8239034609ec15d82ab007219cc33c85ef0b420f4c1e78db901ae1b2441f87e705f60e341df88f111d60fb42d08408877f082c80142fb8b4208e42f7867901ae1b244208803106e371c05b81a304f60aec1558673077e0bec1618733115223b41c1819d0a523c9c27b834d0dbe238a17dc8f911860bec1c1819d06aa0ea21dfc2bb034609ec15582390ce602dc7c683271152142c13388ea864f0e1410582a1072e0bec1aa8326807319cc33c85ef0be216844a4894711ce035c18c820b05860a841cb86c900720df41ce8915106e210c1a687bd1b2e0c9a15dc1a30cf217942f880b7079a0aec4a083579932153c65642bb816e0f3c65081a304f608e433986790bde16841e983cf1b7202dc5c982bb130e261406b83190d9220dc42187bd1b2e0d5c478820b05420e5c17d87d7123d0d5e4c28319130e016c4d789d111760d1c1ab835503560e3427a89090c1221f215dc0b717260fb42f285ef0b420aec1c083bf00b60e3445f83d506320eb43e8883b0d921a6434d897e87ab06740d58f6b10cd0efe1c0896712d2258434c83190d9220dc421880d1b2e19341d6896b03621ccc4af42bb8ce617bc2d080b704ce259c4b488eb0d320c6410582a1072e1b241be82bb123109ee33c85e50be20f4c1e78db9016e24c4499892904f60efc1f6826712590efe1e683cf192e153c651438d87a2))))) (q (q (q (ReplayFast.packedGroup 6 0x77c7d683c5008a01846fb8d65038617cc2f58fdf091e270c1a2c74d0e2a389218fc03f041602dc1948243072200e4214841b001a18e42f5804504be34bc1e2428183f20a02160c1a31f150a062148039083618e405b828103470f340d1428184b23e2a0ccc931056e06620dec98b12ca21fc48582c312ad062e0c5898b0316260c2d2897a831714dc2d185ab12f9054e01c898d007e06f40a982c5056e24e4140873113220104441831f131a0f3c1e98d1b130e16ac1c8832904160f4418480b10e2a1cdc34a89750d2e062a140c03f0072263416282b712720e440a9820b016e003402281df040f00340228e791d4a07161ab8baa837b00fc01c898d058a0adc49c83910652108421481530c76082c05b83d3079e265432a859b13ca06242d085d5129225fc0de83cd001a011473c81df1c3506f64c883d712b6091c49281491cd6243c1a381f71d8d06261e983cf072d054e01c898d007e02dc214841b07a60f341e78d19130e054c31e8995073e2ee40c48639037a02548068c9c837b263405b83cd0cc2068e04a8cd48313108400680b7007e0f4c1e78d19130e00e44c681530c7a26541cf8bb900c2082c0c482b7127207e419482430bd63caa0c4c421001a02dc01f83d3079e34644c38039131a054c31e8995073e2ee403083cd046a26442d58189129217ac2084189801a10147958caa82a702dc65781530072263401f820b016e109c006842100220adc49c824703f20ca47ef824300c217ac7d680450206062416041538072263401f820b016e10a420d800d084218e40a982b712720ca47ef80611f5a015c210800d00c20f340d180951fd1068e5b98ddb00de31ca0a9c03f07a60f3c68c8987007226344bf85a30852106c31c80b7079a327c65d8cb90a9e08e463f414987121b6481a8f02807f00e42148421007e19641d88149046a071421480390836052411a8639065e108401f8659076202dc0de82f902a6263c4c488f9050226020a9c039007e10842148659076205241978235037a0be420d8639016e0f3436a834506fa260c4bd82070c86068c29c8c9f197621642a3815286fb02dc01c8421085200fc32c83b1029208d420d8639065e06f417c8345069b1904657434591e623c4477863d068906f6214841b0c72108432c800d00c602dc3a481bd069a23cc478872111dd0d36210800d00c602dc20489830c860f520dec421085219644c78977077e23e20a4c03f007210842148659076202dc20d874f0e9a052431c81c5037a263c4c488f913020abc140c63f068906f6210800d00c60a0447988f111de06f431e8621177e32ec0368c7285031b54140898312f20abc32083458c4232ea140c2070c86068c42c88110502262c79f897a8503068c42c88111f5625f42d5827c838b263447b898712fe0abc2d189b2829300e42108429007e19641d880b70292263447b8345130d052601f80390e9a108421486590762003403180b702920c0c1be81d9071e0e4c35e81c50502263c1a2898885030ec4140898311760abc320805b17350a0636a83290346215c42c885b0f5620ec3d2828113162484485834f13b10a061578280838b23cc47c88f511e2238431e8f350b56214c7814149865210a4009814911f20fb40dec42708360f4400883cf077614c429981c3037a129402b888b01fe22a4475850b0b1d052621084290cb20ec40068063069a260c4c5898f040e1b541c581a310b210bc0e281bd10fe052445e442f865210a400983ed939a0f121a6c32907620d1415789890c822e6c02d88bb037a0f1462484a300d22d321a2c2af07d908d62f48234807f00fc009842910a100fe01c80b708520f4c21083cf007e0d3439883450c76195c38a820f0b3616842ea866f085e12a415788f511de18848098f790ccd12a61e983d10cd632b434a88290c421a5c41d86c512f910be10783d3079e166c2ef85d50842003403188f312f610bc02d8f2b117910be1e68ba11766153c11c8b8a868b0d1436f842e86af01b40358b3a868b0ec405b8039007e0d3439b8731084200340318717068a23cc47a88f10b560d5c6578bb500da01ac6328b67077612a21abc03911e610840068063016e10a420d83d307a20d5c5c98bb10d2a19842618bb286af00e447983290842003403180b706ae198403584d309460f14254c4a9197d134e214841b07a60f445b18d7d1f15130e2b086388953106c02b8d6502663fbc79b88e1069e238a1abc329016e32ac25483c5016e0f3401c8429083600b411c85eb18ee18e41ab88ee8953128c1dd84a1968a11fe0348c42868b0ec401c8329016e1024210800d00c610a41e68013002211fc5d0824d06be0d141e28f1d1eca2ddc5d6847b091e255a23fc4290026016c45e824d06be0d140b983c487ab106c6578bb500da01ac02d8c6516ce0f5445e44098842003403180b7055e0efc4b783ed8c7e32ba1eac1b500ad0efe1578427083632bc5c9863f00b622ec7d684f1113a134c65343b187a60f3c2764327879a003400883cf08220c9c70a80410a22143406543978bbe166a1a6c03905f20b12193c039079a0f3c3ab85f308210be63e182ab055e24d2162c0b719490436257824c807f00e405b88f7131a0abc6524039821a00fc4a483d3079e36e44c38039001a0b141f689691ed60112162c949079e33b42cc85b11aea) (q (ReplayFast.packedGroup 6 0x186c04a811117b6039423f8b92821b034c05b83cd0312168401c800f001a31d40868046817f034c05b83cd0312168401c800f001a011c05f8c75021b1a14806810c817f02dc63b843301a615140a480b7017e3254137810b16890526007884e827f04fc04b835901af231c311890c817f034c05b81890b4200e4007800d01ae15a40218149044a1e8442180bf121e3c0c4c840bf868e025c311890d11420d3c1aa8923017e24da0a4c34702ae22240ec89c0821b23644c6890b1316025c18785d08217006c76540d7816e31da069c1890b4200e400780b70852106c1e98013001a0f3c31c81ff0bee035c64a8671021a31f40a4804301a6042a0a4c0b7001e3c1463d86e7027f2374487899103421a7c2e8410d8852106c31c80b7001e035c0a4867082171d3c68d810c81af035c0078039031217dc009842907a60f3c1b6836302161d3a06bc0b7001e00e40c48429083618e42d080570ce20d1c09f894b01ae2374487899103ca0642085cd1b0499035e1a38429083618e408581530c42035a085c01303fe2d2c63e8c111352109c20d8119021632d44008c46827f0d1c1e68013001a00444be890703ea1a9c042808d12a6123c09f8111168d05260a48c94837b003c46e82b5131906de15a82af1189066644482b5113d06261e7800f079a00347fd41578b7623720aac4ef11ae260c2e2898481f70f4c1e6857b04e615d201cc00f00721abc00680470086179c6ac403980720d1c00780b70852106c009863903fe09dc05b80fb001e004c0ff803918f2052605b8347001e10a420d8639001a010c0698149195a054e09e81e512161884487414992fe241c1aa8930827b237431088d881f7003c214841b0c7200e41a380b7001a00fc338804301a7106c02b84290026270406c87a2818310a4006842100220f3c4d1885d0ca900fe01f88d9056224d201fc2b5056e232a01cc00f0852106c1e6800d079e011c20885a10bce00e42ed8639007e0b1415a82b70f32232a01fc8d912f6242c4c181e50d4208143d74039801e23744c6890f12fe0ad418786a903ca0a3c4fc400f807200fc0a980d3001e03040fc80fb04ae32fa07dc0fb0c42242c1a78105848e248207dc907069e091c48e40d7921606444c540cb8b4216c429340c18182034c30d80b704ee030400780d30c36054c01f80b7079a003412380d70af217ac02280cb01b30e440ef40d7883600fc06080b7048e015c0078153041600e41e983cd07a2003421080cb06520e441e281df1f5a090c6fb81c31aca0114030848f0be60d147ef40cb820a32fa060c0c1007e128c1dd820b016e0ca412180cb0b420e441a3800f01a6186c01c8429084e106c1e983cd001a108400880d70afa17542f586bb008a3cac7e88e1501c23f7c32a873709d60cfc0aa810f04ce0bcc44340d782a603041dd84a3007e003c069861b041600e405b8429084e106c1e684210022091c1b6810303de035c0c48041014e269c087809509e23f7c39b865481af00fc10580b701820ca4121839102a60eec251803901a638541b681ef0022109c12381030196168400783d3001a10841e785f5008a3cac7e8859f1a363dac07080fb03e218ec08880d712fa241c48e81491301035e2a78b42819700fc1058039016e10a4006842113ca1cc42f986551fa23f7a060c03f041602dc214842707a60f44006842101820cbc12185f30d9a091c022869504fe1b8c38a806113e1030601f8247079e0f4401c8757018214c425284270836200401f874f073e0f4c069861b001e082c05b83cd001a1084008837b0382050c0db848f00c2032c5dc83090e2a1a5436082410af103061e6800d079e030419682411ca9030601f803902a61d3c1cf80d30c36035c10580b704860c241238039007e1d3c1cf83d3001e082c05b83d106f603045dc825d0e2a1a5406c82071949036601c8757001e17ac09e84e50d8103060a980390eae003c069803f001a10840308fd1017a0e342f5813d09ca06f43108198801f034c30d8153007e082c01c80b70852109c1e983cd07a2003421083cf064607dc1218247001e1a5417586e30e2e1c54042839f094a2ee41848061012a40447e880bd201a17cc4c5887f12ca035c06c400f8072054c069815706e6186c0fb81a303de02dc20d805706ce0044213803f048e040c105832304860f4c21083cf0d9a1afc170874f09e6346c1cf85f5027a3aa465280c1001d07be009800d002207d4310889e83470f4c1e6884c82af034c30d803f016e106c00681f713860eac13b8d65029a04e402b8157008a04f41c88626827b00fc01c874f0eae0e7c193853481a702dc01c84290836034c31c8235063e00fc3a78281073e0f340068421027a3fac38a85eb17723cac030413d879a0f4400683cf1b6e10447b340d381a602dc12e82c081a70a0401f820b016e04f40698242827b331418f8153007e0c8c123810481a7331418f828102a600fc05b841b04ee015c123813d01a6366c082c26b09c5034e210800d00c200fc10580b7050200e40a9831f0e9e0e7c1848bb90e360044213810507a200341e784a50196182475281ef01a504f605b803f050200e418f800d073a3cac2f9874f0eae0c9c20d827700ae06dc29a813d0346063218fc281007e082c01c80b708360f4c1e683d1001a1084194839104860c7c16080570946) (ReplayFast.packedGroup 6 0x109c21080431ed6035c39a8515063a02dc1538121040a089c09d80d9021a25840788980821b078c01c8735019a003c05b81e5021a19c408789108277078c477810d04550486066813b11e1035e18e80c5001e003402180cd008e00e41e683cf054e23947db82f1107e24cc3cf82050b66089c20882051ed624b449784050cba109c20d83cd07a219e42f1893103ca23f440484eb1256133c2348d0b19b215347fe40c5819a1a64007800d00863dac0238039079a0f3c3a58733134a10442d085d701ae031418e8fbd107e20e43cf82b1127624b449889330daa14e47a481e511fa26f4265892a818b033434c800f018a232a06bc0cd0d32003c06b88d71196237c46a83190d9220dc421880d1b2e193419d826d1189035e0668699063a3ef441f88430f3e365c1148205139624cc19d813c819b003c006804700720f341e788dd019a1d143a58991127210444d2831d056216842eb80d705f50336007800d0086054c07288dd024224e415880cd008e101405b842708360f345ee8c9b02ae13ac2788df7026e11dc5a38a6b1819055e1e6848f1962256a0a9c975024224e40d8800f11ba0ac405b8c44824325d4007800d008600e405b87350e8e0cac4ca89910242054c0ab83c502c202ec005890f106220dc6e38f0906be24920b0c15300721cd44ba89950242109c210851b1182067c634415792ea00e439a89950242003c46e80b7084e003421083911de60e4c47b851b11820a9c02d8b9882a725d401c8735132a0484007800d008602dc213841b084200441dd81b9076a06fc28d80ff03be228c278858e829313dc27e82a111a1031615583190d92231441b87bd048e0314464413f91da1d2c472413b80720bc449987350e8e26244c286991f7a20dc6e381cb117604ec784813d848e247a09dc4f709fa0a844b1412189ee141427e88c1054225a2087c34706da08dc446410d864210a420d801306ce0b9c13b82e50d12359409c86271e6e1d7a01cc0b70072329205fc1fd034502f649581a51129027e43a81ab1255025e006804301c6002a01cc039001e02dc214841b001a00fc0de8321012e23640db839106ce3c1c31c88d5048e04f44648cc506a204340cc4097837a00e4007803f056a0a9c47983670722091c49080971666066204bc00f007e02dc01c8367001a043201cc00f013e06f40698039069e025c15a82a71242091c4794097801e027c0de80d300720d3c46c88c9048e06da01cc00f013e034c0de81890b4200e405f8f0310721fb43d58097007e02dc1e983cd0d4e064404281e3017a128c08782b5036e036443481f3119e048466281531d222352090c42908360f341e8861b0c7215844df86ec821f003c04f803f016e06242d081bd0072025c05f80bd001a236415388f301b2010a05ec0d30322078c05e810f11b20a9c47982770c36091c0f486d71241043e0c881e3056a06dc13b861b048e07a436b88c881a7231c15a890a817b0d7c1dd836d017a066205fc8db056a262a05ec011084e040c20d8f030d4e20e404287ed021e131c27886eb02c21cdc36a8926813f034c0c48039001e02dc006809f11ba231c46d8097017a02fc1a38359069e04fa05fc00f11ba151405b83cd0b42325425183bb017e310459a81210dae0d7c46441218d4e0c4c36488390fda1f7c37540bf801e23742d086a7010a02dc64a83130d9220e43f680bf0e6e237c36a86eb02420db444440bf801e0034469819f0086194445340bd831216840078039013e236c46e88c70626025c36488431b2e1d3c3ab815711963a6c17789af0fae0e0c0d281ab118a2324453888910d20a7c288818f0979027e06981890b4200e405b8149013e262c4c8890d128e0c3c2e980bd126e0d5464a826904c61f441b182ef034a228205ec039013e06240698149128e174c4c2898b016e10a421080bd1326195431e8cb2817b00e404f80bf121a06240698149128e174c18789911316078c2a285a1072a02dc1e68c99001e00341348829008619b40ef861b0c4a09dc5a2836d12960684085409f801e003404f80cd0085027e0c485a10072034c0bf80971f7a210c6cb883f0f3e0c74007800d04520bd410280bd008e174c499890913060d5404f40bd8312168418e80b70072034c0a4817f012e3ef441f879f0452080409d81d9106e371c007842908421cdc19581bb0ba619544e58fdf017a38da0ddc2f504020f3c4a781bb16dd04ee0c485a10072034c0a4817f012e3ef441f879f063a21cc2e9813b10f907660c4803901a605fc04b800f001a1d5c3a68395008616847de883f0f3e0c7405b800f001a1084195822904020c2405e81d903df174c02341d9840a080418e89cb1306405c31d8fde82ff06240698149063a16844c6890f12923d142e980d7907e261c3cf813a817f034c0c485a10072003c05f88dd121e26440a489490ba6261c102817f0f42210c78140bf8312168401c800f012e035c0c485a10072003c05b800d017e236c0c8834706b20d3c0ab813f911223241c7810d9382010a05fc039012e02fc06981890b420524311830f0b42262c4a385d3130a0814111879b0f421eac41782d70cd20d3c31f8923048e23d205fc0b718ee043405b800f01a606242b480390b4202fc09f8c950836041c02b800d168a07640d0804283b310a420d83d307a210841a086948343))) (q (q (ReplayFast.packedGroup 6 0x4f4090892b09a202345fa413d920213445fa8cc102522da2090c353192a0aac4e3808d048e23a2044c011015a24bc482808906a62dd44e28c9481db06c415b8c4281b324b427e893a81af0ac44ed80d381b2237a059c039001e0f34059804101a603944cd820d112a224444482b11961034e05980410072208c448889911120ac40d88c44816700e400684210166208c44888990362310c155835711163f445c240b3801e0f34072899b041a2254043c509199900e621480130ef2034c0078743024200343bf841b0166015c01c800f001a108406b8951112a0a3409e895d197e021c0dc84fb00c203b2043c011015236c40438beb025e2c7a09ec72b001d035e09e80d7001e02cc1e6800d00220f3c07280a700860dac11c8410827b124c007413b884e004436e86f30206208a090c3b907660f0c20d80b300ae0f3400689b70a46011c2028121170a2cec29789f68243106c0598057001e1d04395874307860ee41d989b70a460af409d81a7024104ee0068047080a1084214865912ee25c447686410f9614bc5b34121807202cc44a83c3001e1d0c3958427001a10841e781ad033e21944438dbf0a2a34f410d40df879a0f4415440cd879a0f443e240b38166003c01c8741019a037c19583770a321cac39e80a112ae06dc090895c814302840784121919e2404474902f12b1037e00780b3100a03361b88329136e14643d440b3801e00e420d81c3037e06d406f8d6501e221d40668db112020c4445980b312a214141fd40f18d6e02c206fc00f038600e406f895109d2003c01c899b12a1037e0e18421001a06d4030800f0072109c1e683d1019a1c3428d80df01db22cc2828b61175e0f0c0358ca8819b00e400780cd06d21ae42e7895c819b003c0da81bf032e00e4395873d12220334295899281bf1adc274848c819b257446188850d6e02c405983111b2102c61e683d109d2125201cc039043a0034058800f019a0ddc02140cd801e02c46d88477002202a4070800a8163003c3a080b08113022444c40b188ee02c40668039001e227c4d080de8163033401c800f01e21d04395873d01be242c4c7898b061e022c4e9887f10860cac0df851911e6080c1c587bb016203b2078c00f019a00e404280df87a60f343a0873d1216262c35582bb03c607944bd86b51a75033601c82b501e2171418e869d0ba219740078039079a03c439580df01821a741e981e306d63f9c15a80cd12f2079448440df807203c434e800f056a0f34233883f105617141e9866d0c3604840f1903701be197401c80f10b8a0ad434e821d063a405c31d83d3079e17dc2cf82011b55048615a85c50d3a188a087c1e50ba103c6007872b01be00e415a865d043a003c1e983d1132603c406085a1021e04346a285fe81830f4c1e780c10b2d043e01c82b501be264c007821d01e20f4c1e885a10ba625f408686950d72139c48681e5190d04361e983cf0da61b7413e892311ea0e2482740f193260f3432e800f08520f4c210865502aa261431e8caf1a0e335c33a85fd0bee342420286b5082a15f41328b6681bf1cf400740d7801a3812069c36f001d00e6007872b0e861cf401c85a101ae237c46988db0732210440180d3032e14a406cc1490a0a229a069c00f0072035c2d0874111b21cac46f84290842034c32a88d70c7a33da069c73d11b60e6441f882b0e82236439588df07a60f3c06982a30cd618ec3208d191189034e3a088d90e56237c1e983cf01a6346446281b70699034e3a188d30e7a236c1cc883f10561d0446c872b08ee10a421080110c761fa432c866b0a32189c19580d310d202ac0d6808b17a5035e007874107a60f44194823f01ae0ec42ef87e9005a1bd41e240d781ae003c39e874308ee106c0068421002208e41b580d900c205ec0b781b9036a0a840558057051a1fbc44688a110ca225c34f82c281b3035c11f83b5001e1cac21084290e8219545dc82390776106c009824d0dba3cdc6fd867504ed035e007872b084210a43a08655047e004c06b82331fbe0dbc3d189b681af0ca4007800d0842146403140b792da25cc482869b057500e600787410e7a1cac01c83b907860ecc4db83cf07a603042cb88d911be055446b863d1a0d00e600787410e7a1cac1e6800d079e00e41e083b51ff60f3c1e980c10b2e108405b818b018a035c4c7898b130625ec1cc8837101a19344798bb904163aa206bccab20823412062c675001d02de00783d3079a025e35a86370ae900e61e783d3001e1d0439580c10b2e1cf41e683d10072062c35a85750af61bc42ae4039801e0f340068421088e3bcc66980950e060f1470483291009003e0628039001e003402380d9031217b42f1897d012e03c406f8c86812f003c0068047007206242f680c50bc6236c05b801303fe329400780b7054e0ac447a89370722025c31340cd863a08142d98da0818b0b1406280cd0072003c006804701b2010c213841b079a004c1e880d711a626ec2f188d501e2037c64381ff1012233c27584cf19dd03c61e68ccc81bf153c67a40d9879a0f3c33c841081af0ac418e80c5019a1a64007800d0086011c01c80b701ae06242d085d70bc63ef441f879f054e03644b7896d027e3d240f2839103c6037c48240d9819a1a640c485a11f7a20e43f6883f0f3e003c00680470072178c2eb8679018a) (ReplayFast.packedGroup 6 0x1ad434b83d107a600e437a80c50db635c439286e5125e24d449b892b126223f42db8313042e405c41b883f108218ec6c1882b100619b430e80b109ee1c7c2948197033e00cc15f88af0166349c44840b382b205740c08085046217fc15d8ccd080a1f82058c3d1079e1c8c7928305115e12b47e1892c8113003c33a8039020602cc05a8089001e09dc0ab80b10db61c942e78d71126e1a5c35c892b11fa04ec042808b0a3e21c2058c429007202c408180b304ee24d42108755194a00fc4f28655058208e482041038112003c1bc8cbf0162040c0828ca482af00e4058800f0cea02d404486dd05c606a470781cf09ce0e6c1168ea4820b00e417c82b70209040e05880b5032e003c1bf8349024219d40814121801e1ad435686b9120e243448582b70a05040e1a4800f01120de405880390e161b6c3aa8ca5007e0eac15b890a81df266c07740f7814203be41886c701db1a7448040b7870a0dfc49340b1801e02241e983cd001a0de431a8277016e003c04483790c6a09dc0f180ed0e4e1ce405a81970852004c07784e703fe06a4385824d0da60bc405280b112fa26144c988db040a16a41c282b11e8502c618c80f70162040c41f80d30f3e26247a488de81630c644c088d512a6034c4e940a5814a02c2081cfbf0206235a069c385106e210c6e38d970e220eb415880d281ef0c64469896d0b7e0ac432540ef801e02241bc863504ee078c07687270e720f4c1e78db913b603bc4b9897712da24144b783190b4a040c0c888370692203448d864d048e23b2077c00f13b60f4c1e78db901120de431a827703c603b43938739016a065c01c8427084203bc36e8e310352091c6b881cf0a361a5c1fb80dd11ea26144c988bf0556190c2828cb681bb10841e884270a3608f418c86c7106e210c6e38d9701ee03744e888f881bb0c641c284fd01ba1c4c4aa864311d103de4e888ea81bb13f406e87131176190c45440ef832e03dc18c80ef120e24744c083491e5e1ed47d440f7921a264c491830d06923cbc078ce7314a103be0cb83190d3603bc4c48909123e0d247978cc5054a1f42077c69b0632065c37283cd0b4a14e40818837107e20e44218dc710161eac6cb855108b603bc47d8b89010a03c428f89171dda21ba077c3c706fe0eb41d4834910c2244436c8f090e1e140427c80f681db003c3938739011200e41e983cf126e24ec1bc863504ee078c0768931024236e44ed893311fa17247818837107220343de87ab0c9a2e244728085048e056c48980ef07121b6419e4121807224c40f1800f0e7224dc214801309ce232c0d4831d1f7e093441f82f10f3e3d2449940ed801e0f4c1e6800d016f1ad414981f90bc6011a05ac089024202d400783d307a2035c044815901de02dc01c800f084e061c07687390e4e24dc491899306fe1b6419e87bf10ae1c4427b827b027f0a844b340ed8072109c0448187016a02dc09f815901de003c21483d300260f442e786950da6093407689351242263c1bf833d0f7e215c38884f709fa0a844b240ed80720f4c1e780ed1276244c1c4833d0f7e215c38781558c7618f40a9cd19126504fe01c800f07a60f44006892f12e61ce44b882b7192a1a5436e891b069224141bb89db008502de05a80890072003c21480130d86173c3aa837902b2057405b80ef010a24bc4bb863506320e140d4870b04ee246c36981e3049a0cf417887c112de1eb441d8b890206241405f896c81af1b7434a40b781120574042815901de02d405b80390d86003c2e78755027e109c31a81a90e1609dc0c386d303c6035c3d587bf1712054c1bf833c82a7003c47d80a513b602fc48b88c9123a1a74158846f0441035e18c88571072092c06b8927070a1c4427b84fd02930a8448c40d78f9e215c007837f07520eb41a480c702923c2427e80d71205052648880a512b904fe00785cf0072109c49d812102b203bc31a81a90e16061c48986d307120cf43df88571e1204f627b82a101b102de0078089007203e40508377016a0f4c1e880b7036224ac47e869d0242057404282bb03c609dc378869482430de400740b7801e00e407c8377125e24140ce8831116e20e442182e30f56365c48d87d706920adc7d4897103c60de431a8276816b022401c800f0d2e1ad435686b9016a04f437f86fb02ba021409d81b1024202da09dc13b11f904f601c8937036225ca05ac089016a003c35c86ad0d6e022401c88fd1202243418c824b1086365c4e8813f11c102d61e68c57001e1bfc0ae80850df61ab435a8697007204f449b897d061a02d416d87ab0f9e274447a813f8d72004435b86ff02ba02ac37d86b5084e19c4123827f030d04f6042800f0df61bfc34b813b857604860f18276816b153c63540898072003c1e68011011203e40e880b50d2e1adc37f86b50d5a1ae476a86fb023e219444a889b114222340458bd117ae153c15d40b5827600e4044800f0b9e04844488865018e0c5c4528897016a13f41fd4121807202240e8800f07a60f44090413b807202240e8800f07a60f4444c8121816604ec34a41038d3616943644089811202ce00783d307a21bd2044c0b30022003c75f83d307a20224046c6b90d290226007899b0022109c0818039079a02b40448891112a32c4155824711150226007899b002202b421380ff020600e408f816f0112)) (q (ReplayFast.packedGroup 6 0x3332038c935126224dc2db866d10c6101467b844f082e1db43f283f31f563df403840b1807200fc13f82f880b30f441e784a5007201cc20d8011001e015c1bc80c712761b6c0cd89310e4a24dc0628727126a16dc49783eb125623f449680b3106e20fc4208d8310561d6c0588fc30c7622bc335803f05f209fc07c805910e1031e386803900e624bc2138421018e145406c8cf08167003c01c870b0d5a20c449b40a18db20e243868f7f0e2204f4457405b807224bc007841b0022015c1bc8427079a003421086dd05c6091c0cd8061115e2394498819f00b62e140998d231276146c12c82610a0a2e8c5dd854f171901ce007841b0022015c0398905061a028439c872712e625dc34f86c7106e210c3de8d97015a246c1718247116e23b40ce89d0815b0d2452840a1801e106c008805706f20284059891a81430314007841b0022015c1bc80390dba0b8c70788b7033a02b2039c1b1001e106c008805706f2031403986db0e4e1c2c050830d015a02cc007841b0022015c1bc80c50db61c2c34b819b07d61c9c39281b1020a248c4908917123a092c2db85031082405c1c088030c76238c29484f71d5502b600787270836004402b8379066612bc0828139026609641298bcd18720b5465f40a1801e04841c1837f11560b8c47d407383620044007807301421a2436986dd016e03a44cb80ad01f620dc4218dc71b2e0ea4077834912221c447bf84f709fa22ac150890281df249c38884f70a0a13f40a488ac81d303bc007807301421b7405b86d30362004439c80f7061a03a408282b70692263c07883a881d30c340078739016e06c41e983cf02060eb41a487cd1242249c6e380e90e1d03de485886d01b60adc7cc40ef801e01cc05086dd016e1b4c0d8801101de1ce408180f710da238406d83171b92274207bc0b7061a0d2407b8dc901fd040e007841b1372015a07fc921124e26d447140db81b6242a077c00f01421b7405b80730362265c05680f70fa220ec07740fb8d8e20c4365869b0b4203ec48340f787522744470834911c503761d689d1070a23e2056c90d015a248a050c073018a106c0088057001e0de401c8e0f001a386403983cd001a0f3c72a4073818a0284007841b0022015c0d8837900a60f4c1e786d30dba02dc06e8073061a02cc0828921124e0eb43e68dc7136a1c3c47180e98c7618f468c891e80e706c44858911056e02d442d877100e503760d8800f0836004402b873901ba03a4056890c81d31b7405b81b1063203dc41b88431b8e365c4e883ad07520ac407440dd801e1ce436e80b70da60f4449188fb124e20c441b8dc70e2213dc27e823d123102860d8800f0836004402b83790072109c00684210e16066c70786ad014224344c980ad12460b8c12380610a3622fc47a805b0a0a0aac1298b98815b0c344c983491e5e1f346e38f091efe13dc13d813f117d028600786970836004402b80a103620c6436388371086371c6cb89d1015a02dc1d683a9056203a406e891681d30d24463891111c23dfc13f88aa81bb109c1e6842111c6232448e8927008209fc48a88ad0a360f5c2828cd0815b0c640d8800f0836004402b80a10d8e210c6cb89d107a60f3c171824701ba22a46dc8d1d05622312044c35305dd00460088089079a00341e782c90cfa3fea008c00f01120a8c01c80c507a20f4c37a80111c1e1b7436987550d5a0f3c05689351276244c1c480e90b4209f47ed905111ca18ec0a940e9927624d41e983cd018215d449990551261036e48880b587a60f3c4da870f11c218ec31e8d19121102b60448011007203141e8800f07a61bd470786dd015a06c404480c5079a33d46668dc316b902b600782a300721d541e883d30dea24bc48d80b7015a02cc4828365010a32fc1a5889906ee0b6443c40b3869232fa056c039125e003c07c81a511320ddc65f83491209004604482a30072003c00684210e4a173c35a86b9016600444b98971120a25b418c8217106e210c4068d970fae246c1238063059a23b44e88fab032e03e44b787b301b50046059800f01120a8c2e786b507a20f4c37a80c50db635c439281b1002202d44ac895712a6140c1c0837f11d2091c48b4011816606c400785cf0d720f441e986f5018a1b6c6b884270842004405680e90a2e03fc0ae8f6b015503fe21384210a2e00e47b581ce81d302cc0d880ad08420f44044800f07a600e437a80c50db635c407481cf01ca147c1cd86df05123544166820f1d4903a600785cf0d7200e4213801102ba061c0558b8f01d20e6c68a86de815b02cc00780890546173c35c86b507a20f4c01c86f5018a1b6c6b88725084e004405681cd01fe047c65f8d2317fa227c450889b111e0cd428140b5816606c400780890546173c35c86b50d2e0f441e986f5018a1b6c6b88725001a00441d080b50e4618ec6fa8103015a04ec08f8cbf03e2227c450889b111a0b4482b413b801e1b6c1d08723007210840e882891aa21ecc1664103801a004408181b301560ef40ad41038326057205ac3a10166003c04482a30b9e1ae435a83d107a61bd406286db1ae21c940068513016a040c0ac8181030a3d5442584050f96390c59e4103802206cc0b98e34816b13dc00880ad016a047c0b9820c816b227c450889b112e0c642db850305ee36ca059c00f01120a8c1e685cf0d72) (ReplayFast.packedGroup 6 0x6940ce889f05c622f202dc0130d3e009c18c800d0c7a16ac80b4059804e004c18c800d0022003c394873f121623ec2d5805901b61a0436488431b2e0eb40d2819d111a0b8c455405986320f3442c885f1076365c36483ad0d3a06940d58901111a1354436403f804e0e14009800d0b020044007873b0e7e1b6402c890b007e02d202cc31907a60f341a487d71d361f442d0818b0f5a1ad42bd81e31f5100fe18c83cd10b2217c41d8d970fae0e9c1d6890b069606ac2d5888d10da1b2426a80ec802700340138011001e1ca439d873f1316264c15b863d070a004c486803f12461b647cd87d6807f009c008800f0e76003439f898b056e16041e983d10dba091c47a86950d6a062c4d9897c8027004400787290e76264c006873f131618f401382b707a60f4435c801301ae248a009c3850db21c3c42f8d97007e0c544ed88da801b009c008800f0e521cec39f800d1316264c4c282b7018216840868012807f0e9c1d6834b035622841bb888080270044007873b001a0f4c1e88013011a2432009c011001e1cec0068985004e1cfc4c582b70e52264c1e983d10026248c34a8247001a0044007873b0d6a25f4013873f13160adc4c28729132600e421484210cb223d41d8864109ce0b3446d81e518fd004e1c283d3079e1f5c36c87cd1b8e3e84387904d11e900360138011001e1ca439f8319001a260c06085a100b2242c7818837107e210c3de8dc70f3e365c01f800f00221cfc4858729018216844c7802708520f4c1e884210d2a1ad40568921020a091c32c83b1002500fe0138011001e1ca439f898f070a00e436986dd0e1e248431d87d7076200fa02cc00f00221cfc39480c10b42009c4c78385063200e41e983d1079e1ae434a86d30dba1bcc4908059106e210c6e38d970e1e014c31d8d1905f101661e686c90d3a35844ab4053874e0eb41a581ab113e0ddc43f400d804e004400787290e7e014c02d805900e2027c05080a51222231c1c2800d120e3efc2818837034a06746e3888d1156036c17186d911f5003600681ee814b028404f80270632003c1e983cd07a21a7c78188431b2e1f5c05286b50cea1a542be86dd03c6174446440a5814201c404f80271e06210c6cb87d7107e1e7c34f83190026091c464810f1239004e00980270022003c394873f007210a420d83d307a210841e78659059a03742cf819d04021bd433a8671049a015c17188a71172079411140a180e2027c1d885d50c76009c18c80a1120e1a6c80b40a186321a7c80b409f856e009a038c00f00221cfc01c8071012f276c01f40718022003c39480270d720f4c1e886950dba02dc18c8071106e210c6e38d97075a1ae41e983d10d2a1b7405b86d3079e06940d5819d012e0ddc44289b50e1e413443540978da622944328887136a0c9405d8d3f111502164d589bd10c901ce01c800f017a0ddc04f4071801e1ae41e983d10d2a1bcc0138319079a003477f86c90d3a35844a985d30baa011a02cc053004e0c64008800f0e52262415b838500b2242403883ad0fa220ec364869d01be255202dc053004e0c64008800f0e521cfc0608989056e0e1402c89090d72016c4218d97075a01c60d281ab113a0ddc43e405b87a60f3477f86c912f21a742ba89550e02266a02cc3191e063a6c42183530692365c44e891f075a0b8c0ce88ba80a7003c1e983cd0b4216dc2e280970c2d009e008800f0e761cfc01c8935126e009c2d085ab0b8a18c2013c039001e004439f89350e5224ec39d893707a60f4402c86950dba244c029885910761bcc1cc802680b300e4008800f0e5224ec39d89370e7e24d435a86b9126223f410b8837101a371c029891300b224cc7d5824711c9016601c8011001e1cec49b873f126a1ae447e86b512620c4c2db869700b200fc08788ca80b3003c008873f0e5200e449a893b0e7624dc35c88fd0d6a24c410b88371b8e014c489842908420ec4123865880a71b641c483d3079e26d4387815511c9009e4cd892a8023003c00886f30dfa3832008c039001e106c008805706f2009c35c8377014a276c2e780f900b203140d480b700a622144ae88df062e0ac41d682d90fa2021441d83650496264a029c059004e003c35c85cf0836004402b8379018a06a405b80bf06ee00e407c89db00a621e4469891b12da0ac402d846f0c31014e007841b0022015c1bc80270d720164062870b0da6173c0d480b7017e0ddc01c80f913b60294038831700a6034c48b8953119e03f402d407190de21a41588315075a1f346e38f7f1e12219c27b84fd054221da029c00f0836004402b8379004e1ae402c80c50e161b4c2e781a9016e0ddc01c80f913b60c5c069824b00e20ac402d82d900a6248a038c00f004e106c008805706ee00e407c89db06f2236c1b28d6518b5016e18b83d1079e0ac41d682d90fa21f34042877d1b8e36bc1b283b71e120c041d7896680b3003c01386b90b9e106c008805706ee00e407c89db014a0de4497805b10e224ac465893b12260c6c050885910761df412580d5126e014e0428364804f0044130805909ee00e4039800f0836004402b8379018e24ec39289370db6066c49888fd125e014c1e683eb0e4e1c6c4958831106e20fc420880d1b061dc441588030a52149407c819f099a13244578513125a11a424f849d004e02c4038892907ae)))) (q (q (ReplayFast.packedGroup 6 0x14ec0638125002233c401780e51aee0f8c20c803c805f031c06e8011020235dc053809d064600bc12140a784ee050c74780a68203031c06983e28073082c01c40dd818e034c7464089811203d201ec0e5007a3d9c32b80e081a72d7420c8b6b00c700ac7b38062817f10ec21b8b5e8023031c008866520823a64223401181a600442208fcb1d42392409e81688023034c0638cf100220472009cf05029a2ff414b8bd28023004462d816d07c200ac7408013090e13940a88cbf074a33cc05f8043033a3c5c6e980dd190d02fe0208101035a02fc4cc4013805614d40bf8101008629cc1588acd04ea0db4009410180822674728832906da04041e2416d805634840b68e1d008a37740fc83071a6d00467408fe30f1a316c015819f029a054465f83a50022010c67981a114c2087c045c259190d00460208f8300222b244cc8a9101162fa20cfc02b0a6a05fc0cf804314e60ac4566836d034304044e0419f80822674728836d002106762a48330827b07e409e419b889a10ec02686030b061c246f840df94120fbc26f8cf681a7412c5ae40899b1e022410840c7881e034c3c684771bfe1104678819b1d023b6c7278df7020e051c06f8cbf19de10dc37382b309b61ff43fc87950eee321c15a80c717d1066e069811d014b103c015816d014904760748baa810b04a404240d396ba034c08e81279d322daa08ec66119ed034e5ae8b6b01a6103c678802b008a011c0718233023a10f442283e30aae159c2f484810d2a14cc0168de7024d04762078ff31d323d8c070ccef16ba338467b8be9096210dc0268df10ec23992069c1c501c2103c42285451c5a316c5ae8be901a6047440d860319ed049e38c875481c3103c67885350336071401580a5008a011c6f080e11c2a38dc0808126833705fc62d4199881600c441e8dd70ab21dac1fe8419084a0f941f1853b0ae63f646ab8d5508da1a545f08def060e0d0c0728082832740843cb80008323103c71680a4831f1c1472b843d077620042aa8533097612e468187571cce077453f8d6d03fd062e64382d517d103d607a8cf2831310fc5338ff881bf309425a8c228043008416a807701be024a0c3c0fd19ed0616314823b16ad06065b3806b1769025e21b809680230b1c0084071803e01c20b2c43502c905fe27b81ae82f7103c2e0417980563a7a05cc0211f2500be01780b882d30f847d841638382012a04cc09902b503be07781631705059e0ae8cbe82cb006c1ec416196d62d7207bc0f7197d05760ae8b5f025a2c7a0aec12f1dc903de69980f716bd03c62a580f081fb3a6407e413d8b1a04f207fc0ff1c562e4a078c0f10c0900ee202803b1a7105665d687df16ed055e23d82e882ab01ac5d84153880a3812086c2d5025204320a4cd79027f129c7fb8be0827b102c74e8e49007634da09dc2910e3a0ecc53d40fd84aa03f209cc0e51aa612240a283dd00de02ba091c43f05da1afc2b683e8810b0b5409189f5010a1d8a090c54b021710d408540fd84c203f200ec01d05aa01743c98092823f3c7408ac4b316f9043e08d881e81b312dc06c40fd81fa2eaa086c4750125041674c8baa820731dc0368c3c81ff0d5c25040fd994a03ee0358b5c81f3006400b8bd881ef046c59540f19a820172077c16502d103b60888117178d03660728145090612246a984a501b103a60368c5a80f701ec0988ec881bf11e423e87fe80fb01f403d84c481bb07fc2a087c681b700542398082813f027c3f98425191903662b6855b0ded035e0158ef30059035614c81792049034e21e846307c60f9424385570c2103364168e108197185470840c9843e031e00e812d05aa11d4062c2d51d11030630a828908bd02fe0808c30817b095c6e88e20817704044db400d801a3a5205cc00d089102de00680c8816b00346c440b3801a0822058c00d085900560068014815b2e445aa40a5801a00ac0228ddd1c521374122902481431dd43c78e88813f19e47594097825e1362046c00d00f60052044c20f0baa363a042c777017101ce21585bc80e30454329406f864607ec7f6405b80b601bc0358c55012a2e0a037cc4300b701a40378b931d62326202cc00d0426086400a4053802e044402a403f88763f2201cc3610499009e1dd875680270c047134011865226dc0fc8166801f39a46b189e6801b003c008873f0e76003401f86b9011200e40138013063201641c2805b075a06940d5808500e61a74029863d202d014e1d6805300e102262c083d3079a1684277818b03f615ea02dc7cd1b8e1f4441d8027070a004c18c800d001e004439f86c90d021a74387863d019900e601f800f00221cfc01c809680b300fc01380130632004400787290e7e263c15b805900b6210c6cb83ad034a06ac45283771109016e009800d0022003c394873f131e16ac01383190d921a7406f895c80b3003c01380110e520e0405b824711f100fe009800d004e004400787290e7e00fc4c789110b560adc78188431b2e1f5c49380590706230c17188a5034a022202ccf031086365c3eb892706323a6c1d68353033a229417188c2807f003c008873f004e00fc08286d9070a004c15b890b06920ce44ee87c0807f009c1c2803f00b60162038c0711241016e013838500260c640068011001e1cfc1e683cf00b6248403883ad0fa220ec0658f0280e3) (q (ReplayFast.packedGroup 6 0x3aec6af858318420464511814300fa32fc56882ab151e09141238015157a02641a48a9a800300045ae4027805610342c84001994a33c40038f75004e01cc04780fd00c2335c3f985330e02041c0a581371836027c5f18077096a32fc00b84530886320c15682d50a8a158414382ed09d611dc042809308261dec3b98795104a1e0c0008e93056a0a9c3248a9680c3001c04780fd00c1027e2b2809f02f1018629984430e023f8400d8435079200ac67b8c2117d21fcc0a58cbf01ce27bc0af860104b601847598c870846151404184ea811f03947f98e33028a17ac306407399e233340138f75000e061401580fd19de33dc258808f1842028c5f484b10792039c4f7815f0c02018420c8072814700ac0728ff31c663a7c16f408f82de13047ac8be908321094039c47b0256006c02a87df0eca15146a58ea6804f3dd40478ccd000e03f422185330e02009c7f08cbf1842045c03984050c5a183c7718eb91aae3aca047cccd000e3dd40c380fd011e00ac6778c2119e60464331809d190e014c7fd84110c5a33846af8f18813b152c09087df080a3fcc5f4408f82de1304423848f082218b46778cf317d2198c23d8ad4811b0b5454d40738e02110c1ba8073021501f61e081b500be082c14140758282039471d4007800e3292036c53302961be4013402182d23a82008c01703c1001e00880071999004e6fb8b570a66052c1dd8d81039a2f8c0af816f01ce306a003c095000e2ecc03e8074800f01f40038cf1012a004c5c180ff029a11147828b7700ae2df478081510f161e1c65f87950f921ddc1d2802104b22e2a010c0770212153c16a81ed011e0d6c0ea81d701a2033c19b833500421eda009c09500da03fc782814d17a611140c680ef00ae041c0a88013197e1e2c3c382590f2a1f6c0818d470a9e0b542028001015a0ad451c400f8c06003a044cdf702c1020e23b808480fb02545d5800700f337dc07d407580da318a003c00719e901be4f687fb1d5d001e0088007199901766418cd30af219942a4819d04ba32fc3739021162220644ed879100ba2f8c07281411c5e286c08d8c1a800f33bc00380950239019e2588433079240b202cc4b10dce01d46438be902a60a12003c05904b233c404a805904ba2eac65f86e7096210cc03782b5190e153c03a806717d2050471d84051a8e3c3c05c87d9000e0b3c3c1810f1c5e308203ac12d02ad01be65f86e7190e153c1429021080a20643c887db0c0a39a423b80671d1e012c10e8001059e02ac5f4406781ca2fa202ccb5d00b202545b5405980b200441458cf116ae333c665804d0962386c02d80671906006403787611cca3dec5f1812f023232fc60d83bb02de403a037c4b11be23a6466b4067999601347678cd71be21d847328be301ca3fcc0bc841080b30044678803100b2019c04a80ff032e01bc5a18b1516be153c0278455096227a45b3858d0af22d8c332819d04ee0d1c1dd8acf05562a34105824704862aec1858323065e0dfc1d48a991f3a2c3a037c06b17162eb42a781591c0a356c202821d1e1e042c0e98119011a2df2033c03105162d5c6678e1b1906016c22e884700323d64779815f02ea306c08c80e71ef62f8c3b387611fca2f043ca8783043a334c7b785491cbd016602c809502c101665ab8e1b00b6014e5e58846806f00dc22e84411c0e3b6c75c8847049205d412280db016100f6018846d08d627cc00a40278a66052c1dd80270d621552008c01119e9008e04180b28023031c008866519e5004600880c70046066420580311e9a10641fe8deb1bae0164029846b007a0f9a029c23d027d008e00880c700463a0476d8df7028e096465f8c8719e6152401cccf319de321c5f490210f2e0172017c4410f1a35dc74640238022031c678802f080a008c01c805300de33842458d5319e62d745f4818f002e32fc0948f7b0ece1d8441287e300ea066c033407581be0fc45d5406f99e20044037802280a701bc1f085730abe0f7c2a28b5d0a66340c21d88491e4613ac5f486e50f72014a037c257197e112c67080bf07962d74677804d0962402c033ccf71d9e2daa01cc4ab03b602da011c02f0022031c678803900de09dc033843d0916009c40084870da210ac68180231f220bfc2ce854280cf019c7f28b5d02aa0674643406780ce2d72037c06f09163ecc13b80278a661c14013406f99c22d7405f83cb089a33cc0268cef190e12c42a48d3500d6041467b406799e633bc6438be900ce152409581351435019e05f80e117d2308474c8ed9175500e60178011018e33c41f083df007203ac07180e50082019c13b8cf301c2162c64383bb0f6100e601c80678aaa09da01cccf1007235cc13b80670f023f9403a807900fa1af416e83610aee2fdc70f858b08c9019e5ae806719e100e601c82770aaa019c5ae403980ea1af4191806f0aee090c29f853d007101d680280ae80cf049c070403d8d1a3bc2017c011018e00bc01e806707ce02f47748a7f00e9019e0638011005e00f402585731ab2022201ecf3b007a03940fc83e7108a35dc5e2806719e501d65328cf2805f031c01780d307c900be06380dd0d1614ec01780751ab203d203ac04b005f037429f80c70a8a0044017843d1bbe0f8c23b803d01c602d403a80a3100232fc6798b5d190e2fa4094801c807b27240b0402f81ba) (ReplayFast.packedGroup 6 0x2e5d580010016010433f400b96d6011407e8cf5197e2dac00f80010cba002a00fcb6b00123b6c5ae401b820e3a040ae400b99de2d746798be90016022a009c01701090026652801f01aa00240158ff50002004c82181790472175c0718ea51c6e35fa009c01f001200ac700800104b619fa004c0091bee2d740098ccc800b12d41e58019029e039c03289ef0ece1d843b1816b066e181c3ca87590fc61ddc00283ef08d20432009c01b086a004c00f80d51da200240148eb9004e117442382951eb23aa40af853304be0f0465f8d8101da2fbc02a876300e23962014c013005219e400040298012004c38085330886007c768807108220dd421180628027007c0048df71d6203cc7688cd100263e1200fc089001300a48138029001200ac000801f1c3203ac0718e371a85007e0148009003e00ec6678be304c2334c000865d0cfe3354767800b190500ee01486cf0011007e0008eb70282014c14e8f52801300a413080091999003e39f8dce80170b5410f8549032500260048259005100260058029000219743398009010e003c0008029001600242478087003e00c42068d7b1c3208cc2ec80e308020ffc0ca84191bce1a34348847100ae00540a38245197e1c2c01d86e719e900ee54482ab1595007e0008029001619cc12e8cbf089633d421883c90dce007c29880611756308402784b32055007e5d58cf1009e019a004c6730cba03940a08e19001202a423b801f001f33ec67e800f1911007e12e8cbf00ea101467a901f190d002e014825919de00a412e8cbf000219fc0378087091e00ec72082cb17d2007c00580310c5a044a01dccbf000219fc32e805d006200ec02c405d8af218b4208805d15a640f4680406f84ba000433f86150cba3594072814100ea106420e840508220164298871b0b6a14540e8817707f20f042c58fd280b300c465f806f191e322c81e805880df32fc80f8cf480bb12c402e8c8f17b2101c037405d80ba03c40968d05207a1b9c0ab405d97e2411480f40538056039470c4029999a000401481610cf20252014c16116ba0254014805308223fcc043827100b900a604a8029010e097c02e4071812a03f4202862d1d7218bc7718847052a319a02ec16702ca1014419862c805302547f98fe51d76104475c88470416404476b8029020e03dc3819018805333bc679809d190d00162c185cd0b960fbc6f6869b09360014014868703ce0b4c3dd40459bee2d72020c06b007309845ae402f990e087c6794001994a010413080008017306c60380f1184d00060208df70002002c6778cf5007209640174039842a3b6c2988df7081e1e342bf8d71005a0c1418183b50ad500be10a8cbf1db637dc0178fe30a8a33cc3328038805f37dc7278edb042a3a040838be9005e32fc37384370a6211dc2bf83e11ae2011425984db0ffa1fdc28e87c90f0638e474b815f00ba0e8c1da83c1037e0d74742824305aa082c0668c9080bb33ac0e74045984e301c33285491621002e020825d000201046fb8cef1bee01f4247853100ba00c422c800b008a10346bd802d174a1c7c1da85dd0ea9011616580731bee123c65f801f19aa334c0388f8f1c260e1c57c854904b2320a00fc43117d2007c67a86e7184212cc089807709b610143fc80450eee0242038c6e715fa0abc15b82b515122b2c0468a708017116429881331bf612fc0b98e4101023c7c03f81cd0b6a002c6f387170e561cc412c80710af210347c440718d821a542c98edc80bb01f40398df7091e0174666853100c20b2c65f80930dca01c46748c1f17ca12cc0898157080a15142a7802d190a0bf411c8d311b5e3b82038c4310a6201847688be9013201c47578c2916fa1f643ee89eb0fc6352c61583f10932136a04cc43107923b442028bab1842013c22884b319ea402c0168cf70536032a049cce1197e3b445f4809308620f245d58c21009e11442598cf520163bac67b81bf1cb9024e2188cbf012601c46104093997e10147ee804b19ea321c5c886e705aa2a5202ec41100ba18b456a82af056e0ad45428ac514c6023610583c10c5501860998dfb097e05cc0308df880fb14c46b280e51e3a050403a8419083a107c0e881c90b8e0f040bb83091d0a391470a820b041e104420185131c7e3b4c79b874d0d123d1a02eccd504b20172039cbe908f63332020cca500822d72036c0e51d3901860618eee800f10ec0268ed1197e01ac5da8ba9000e0f2c2278e652016047c5bb404180023b445b540078ece147471c8f8a8003001c130800116b9007607280728003329402080070002018421f856319e62fa4299870100da06247f08cbf08ee182c0888c211d6601dc2a28571003a321a030cef901b101060208ca480bf338401ec43f0ac6102c7e58ea10ada00f4248404180c2001c000843f0ac603f46788cef19ee33cc5f484390cc604ac0358bab1ec600ac670858300be308403e808f144602340ad81bf0382010479d87f0811f2e742cb8d7707d102365118a7d037e0ac4568407d8086357c511899f02b60d1c1dd8ad11b26039a02fccf70ac633cc7b18ce10b0600ac5f4816f00be40e45118135197e096c6438123011901ce21f856308163f2c7508be11d4600c4242855b1a2610040ca8307029101860728001000e158c07e8cef19ee33cc331806b17563d8c0158e3319c2))) (q (q (ReplayFast.packedGroup 5 0x10dc80540158872401a008c40f07b5003e21d80108017000402d400982a2015a003cec505da121c245400580423f2a001c02b0176068402140018012000c10a8b5d000200240028f75081e00ac00a40058012000c10a8b5d194a000c000812704be19fa001c0090002001c0158003087a0014207875d101d00166528001001619fc12d8cbf000600042998009087a002c33f87011fc2001c768800f0246006c6788df716ba14cc21e87011fc2003c7b1865d01da001460f8ce7190a2f9403b84b5043e0b5405087a7003e057c749878b003a1e1a00fc0d5204a09e414a82b91d4a3ab200ec7950eee0312002c00f0a6610f43808fe101da101432e8be91ec63b446728cf719e63084643802f0b0601dc16a80050142104c3f288131042191c32283ef0b9a09e438684fd0d8640943a881b513c1006e01589c9008e224c69c80e30902008a007c53301ca0514007801e8007001c01580090002000c2078015808e1794407841901ad000e6528001001619fc1308009197e000c00d800b000e3d8c000867f087e023c12d812316ba00540ad805f19e633dc2c1818b13c50056000800b0cfe096c6778439197e0024001801b0002002c33f843f000e3b4407c80550ece1d8c3ca8777002a33fc5f680c91915005621c8009003603e402a87651a9605bc812829501aa000433f802b09623a940218ff1092e148426b84770c661dba001c00700163aec07b8b5d19de3b4475d8009000219fc12d8ff3080a3d8c319876f002a057c0018cf0802b3f94072802b204a082c1228ed7002a026c0e34003887233dc6708cf31842321c40e87610f061f8c0018ee680173a64003cca50012001c018840b004e00ec00e800900160002013c009081610f44228fcb02d2002421e8fcb0902121c3fa8612803b158c21f803d1d42039400e855b009211646898dea801719fc72485d90bca37ac20c8ea0800f0024005840f0ac632fc0168bb3000e2eb46fb843d08c238b44228b1507c62e2c07c802916ed001e65f80090016158c0168bb3081e000432e86e7000e3a047278107004d001e004800b0ac600b45d98cbf00762ed471c8817086e2ea41e58603162a01340038eb4805b01e40208cbf0002002400585630076103c32e801b01f63a047278d210f1a17942b385e10afe012c0b1802d0e1606fc3a8871f008a014c6714045808a33d2029ccfd17d6308c3c28cf8808b1b9c61282b28083002476d804100d62d6a020c00b001238b476d80e5009e32fc01d85630896103c1e5806b03023e2c0168fdd16be02fc17e900b00f612cc595403b800219cc00540298a8a10ec0414027822a0aca00fc489208d) (ReplayFast.packedGroup 4 0x94465f80050cbe39346794005801e1d843f186030c76005c5a78fd519de151421e8845000a203c2028ce11a9233ca005ccf5001633da004c00103061da2003c0190a92007402a4003975600cc0098b5d04b2006c0098b5d002a025466684410012329400a8cf5190e0254666801316ba006c6b38c5b088233dc3308cbf074a053402b819117d2001c001867f0f11006e6778cf700262d7400a801b18b602546668441194a33d433080571ec6029412e803500063384679867f197e16742c183a515a1006e04a8ccd19ea329401b8e07042a33842258c21197e0f2c02884b30035005601c8013994a0004825400d805a002e00680010182002a006c707004d002e67880270052321c00c800b005e316c0008021051233cc2a4801319de007c25887670f2a094465f80150a4219dc736813b043a08bc42581eb1d4a074c0068e7a802700a4643800b19e200bc62d802119e615240008027087610f41288cbf02722fa476c8013184211dc2998f22805f01a4013401f990e00646778e651ef62fa408c801f184100b607e8cf4801703f40054023804633d2005cccd19ea009c011800a804f2d7412980268053093c013c00101d23292011c1830e0d00860bd8000803f03940988e7d02e239ba00ac0151a9a025a00ecd2d007d000e1b680028037)) (q (ReplayFast.packedGroup 2 0xa000c027000a3dc40008be900163334383806d19c200446798583004a039422b804f049e321c0048cf50876180c32f80070a92041c01f861f038e205c3f187eb1be237b41fa8645080a141c72d817d19e1002e7b88023001309547b84005801a33da000c707000a095400040058012002c0008cf5199a) (ReplayFast.packedGroup 0 0x800300022eaa001c02b1c02))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26080 : (runProg 6 (evenMask 217) (s26080,get4 s26080 0) p26080).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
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
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h8 h40 h44 h64 h66 h68 h85 h86 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6601 u40 40) u44 44) u104 104) u108 108)
  have u89 := (R (R (R (R Z6602 u40 40) u44 44) u104 104) u108 108)
  have u59 := (R (R (R (R Z6603 u40 40) u44 44) u104 104) u108 108)
  have u123 := (R (R (R (R Z6604 u40 40) u44 44) u104 104) u108 108)
  have u128 := (R (R (R (R (R Z7802 u40 40) u44 44) u64 64) u104 104) u108 108)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s26080 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3758,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z936,Z5162,Z936,Z936⟩,⟨Z1815,Z7303,Z1815,Z1815⟩,Z2700⟩,⟨⟨(R u65 Z450 65),Z4112,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1170 u21 21),Z5412,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2148,Z7516,Z2148,Z2148⟩,(R u57 Z2915 57)⟩,⟨⟨(R Z668 u69 69),Z4436,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1381 91),Z5816,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2390,(R (R Z7809 u40 40) u104 104),Z2390,Z2390⟩,(R u128 Z3198 128)⟩,⟨⟨Z763,Z4692,Z763,Z763⟩,⟨(R u27 Z1558 27),Z7071,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2594,Z3439⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3820,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1010 u4 4),Z5182,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u101 Z1894 101),(R (R (R (R Z7370 u40 40) u44 44) u104 104) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2764⟩,⟨⟨Z498,Z4180,Z498,Z498⟩,⟨Z1199,Z5674,Z1199,Z1199⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z7653 u44 44) u108 108),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,(R u57 Z2951 57)⟩,⟨⟨Z684,Z4500,Z684,Z684⟩,⟨(R u91 Z1421 91),(R (R Z6910 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2435,Z3257⟩,⟨⟨Z787,Z5057,Z787,Z787⟩,⟨(R u91 Z1598 91),(R (R Z7129 u40 40) u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2647,Z3515⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3863,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u68 Z1035 68),Z5276,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u101 Z1938 101),Z7424,(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2815⟩,⟨⟨(R u91 Z550 91),Z4248,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1232,Z5705,Z1232,Z1232⟩,⟨(R u101 Z2320 101),(R (R Z7712 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z2998⟩,⟨⟨Z708,Z4568,Z708,Z708⟩,⟨Z1483,Z6942,Z1483,Z1483⟩,(R u121 Z2529 121),(R u128 Z3305 128)⟩,⟨⟨Z816,Z5083,Z816,Z816⟩,⟨(R u128 Z1651 128),Z7173,(R u128 Z1651 128),(R u128 Z1651 128)⟩,Z2663,Z3593⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3922,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u86 (R u85 Z1131 85) 86),Z5369,(R u86 (R u85 Z1131 85) 86),(R u86 (R u85 Z1131 85) 86)⟩,⟨(R u101 Z1999 101),(R (R Z7464 u40 40) u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2863⟩,⟨⟨(R u68 Z593 68),Z4372,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1352,Z5776,Z1352,Z1352⟩,⟨Z2365,(R (R (R (R Z7769 u40 40) u44 44) u104 104) u108 108),Z2365,Z2365⟩,(R u121 Z3150 121)⟩,⟨⟨Z726,Z4628,Z726,Z726⟩,⟨(R u86 Z1531 86),(R (R Z7011 u40 40) u104 104),(R u86 Z1531 86),(R u86 Z1531 86)⟩,Z2578,Z3372⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5120,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1752,Z7242,Z1752,Z1752⟩,Z2684,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z964 91),Z5168,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R (R Z1843 u4 4) u40 40) u44 44),Z7314,(R (R (R Z1843 u4 4) u40 40) u44 44),(R (R (R Z1843 u4 4) u40 40) u44 44)⟩,(R u101 Z2729 101)⟩,⟨⟨Z472,Z4128,Z472,Z472⟩,⟨(R u85 Z1178 85),Z5557,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2161,(R (R Z7540 u40 40) u104 104),Z2161,Z2161⟩,(R u121 Z2931 121)⟩,⟨⟨Z672,Z4452,Z672,Z672⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5850,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2395,(R (R Z7815 u40 40) u104 104),Z2395,Z2395⟩,Z3203⟩,⟨⟨Z770,Z4708,Z770,Z770⟩,⟨(R u27 Z1566 27),Z7085,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2618 u59 59),Z3446⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3828,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1014 u4 4),Z5187,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1899 101),(R (R Z7374 u40 40) u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z2776 u22 22)⟩,⟨⟨(R Z507 u66 66),Z4200,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1208,Z5678,Z1208,Z1208⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7662 u40 40) u104 104),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u57 Z2955 57)⟩,⟨⟨Z688,Z4516,Z688,Z688⟩,⟨(R u91 Z1425 91),Z6922,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R (R (R Z2460 u40 40) u44 44) u64 64),(R u128 Z3293 128)⟩,⟨⟨Z793,Z5065,Z793,Z793⟩,⟨(R Z1629 u64 64),(R (R Z7137 u40 40) u104 104),(R Z1629 u64 64),(R Z1629 u64 64)⟩,Z2651,Z3563⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3873,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u86 (R u85 Z1072 85) 86),Z5296,(R u86 (R u85 Z1072 85) 86),(R u86 (R u85 Z1072 85) 86)⟩,⟨(R Z1957 u104 104),Z7432,(R Z1957 u104 104),(R Z1957 u104 104)⟩,Z2830⟩,⟨⟨(R u91 Z558 91),Z4268,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u86 Z1240 86),Z5721,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨Z2330,Z7721,Z2330,Z2330⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨Z712,Z4584,Z712,Z712⟩,⟨Z1501,Z6976,Z1501,Z1501⟩,Z2554,(R u128 Z3309 128)⟩,⟨⟨(R Z825 u72 72),Z5087,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7181 u44 44) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2667,Z3603⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4060,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u86 Z1135 86),Z5378,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u57 Z2067 57),(R (R Z7469 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z2881 u64 64)⟩,⟨⟨(R u68 Z605 68),Z4388,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R Z1356 u89 89),Z5782,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2374,(R (R Z7773 u40 40) u104 104),Z2374,Z2374⟩,(R Z3180 u64 64)⟩,⟨⟨Z739,Z4644,Z739,Z739⟩,⟨Z1538,(R (R Z7016 u44 44) u108 108),Z1538,Z1538⟩,Z2582,Z3380⟩,⟨⟨(R Z905 u22 22),Z5131,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R Z1763 u66 66),(R (R (R (R Z7265 u40 40) u44 44) u104 104) u108 108),(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2688,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z973 91),Z5174,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1865 u104 104) u108 108),Z7340,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u101 Z2738 101)⟩,⟨⟨Z481,Z4148,Z481,Z481⟩,⟨Z1183,Z5604,Z1183,Z1183⟩,⟨(R Z2166 u108 108),(R (R Z7544 u40 40) u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z2940 121)⟩,⟨⟨Z676,Z4468,Z676,Z676⟩,⟨(R u27 Z1397 27),Z5858,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2418,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z774,Z4724,Z774,Z774⟩,⟨(R u91 Z1584 91),Z7092,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2630,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3835,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1022,Z5191,Z1022,Z1022⟩,⟨(R u37 Z1910 37),Z7383,(R u37 Z1910 37),(R u37 Z1910 37)⟩,Z2790⟩,⟨⟨Z512,Z4216,Z512,Z512⟩,⟨(R u8 Z1218 8),Z5688,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z2278 37),(R (R Z7667 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2975 121)⟩,⟨⟨Z698,Z4532,Z698,Z698⟩,⟨(R u91 Z1430 91),Z6927,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u128 Z2471 128),(R u128 Z3297 128)⟩,⟨⟨(R u8 Z797 8),Z5070,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1640,(R (R Z7148 u40 40) u104 104),Z1640,Z1640⟩,Z2655,Z3569⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3879,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u86 (R u85 Z1123 85) 86),Z5336,(R u86 (R u85 Z1123 85) 86),(R u86 (R u85 Z1123 85) 86)⟩,⟨(R u37 Z1971 37),Z7440,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2841⟩,⟨⟨Z577,Z4284,Z577,Z577⟩,⟨Z1319,Z5743,Z1319,Z1319⟩,⟨Z2342,(R (R Z7743 u40 40) u104 104),Z2342,Z2342⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z717,Z4596,Z717,Z717⟩,⟨Z1510,(R (R Z6985 u44 44) u108 108),Z1510,Z1510⟩,Z2563,(R u128 Z3313 128)⟩,⟨⟨(R Z829 u72 72),Z5107,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7192,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2675,Z3616⟩⟩,⟨⟨⟨(R (R u8 (R Z376 u4 4) 8) u40 40),Z4080,(R (R u8 (R Z376 u4 4) 8) u40 40),(R (R u8 (R Z376 u4 4) 8) u40 40)⟩,⟨(R u86 Z1139 86),Z5388,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u121 Z2106 121),Z7477,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u128 Z2887 128)⟩,⟨⟨Z621,Z4404,Z621,Z621⟩,⟨(R u27 Z1364 27),Z5788,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2379,(R (R (R (R Z7798 u40 40) u44 44) u104 104) u108 108),Z2379,Z2379⟩,(R u128 Z3186 128)⟩,⟨⟨Z753,Z4660,Z753,Z753⟩,⟨Z1542,Z7032,Z1542,Z1542⟩,Z2586,Z3395⟩,⟨⟨Z911,Z5137,Z911,Z911⟩,⟨Z1787,(R (R Z7269 u40 40) u104 104),Z1787,Z1787⟩,Z2692,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3813,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z982 91),Z5178,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1889 101),Z7351,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z491,Z4164,Z491,Z491⟩,⟨(R u85 Z1188 85),Z5639,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2170,(R (R Z7644 u40 40) u104 104),Z2170,Z2170⟩,(R u57 Z2947 57)⟩,⟨⟨Z680,Z4484,Z680,Z680⟩,⟨(R u27 Z1401 27),Z6902,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2431,(R u128 Z3241 128)⟩,⟨⟨Z780,Z5008,Z780,Z780⟩,⟨(R u91 Z1591 91),Z7113,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2642 u123 123),Z3508⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u68 Z1031 68),Z5243,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u37 Z1914 37),Z7399,(R u37 Z1914 37),(R u37 Z1914 37)⟩,Z2800⟩,⟨⟨(R u91 Z541 91),Z4232,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1223 u22 22),Z5692,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u101 Z2307 101),Z7683,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z702,Z4548,Z702,Z702⟩,⟨(R (R Z1469 u21 21) u25 25),Z6936,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,(R u57 Z2490 57),(R u128 Z3301 128)⟩,⟨⟨Z809,Z5078,Z809,Z809⟩,⟨(R u128 Z1647 128),(R (R Z7153 u44 44) u108 108),(R u128 Z1647 128),(R u128 Z1647 128)⟩,Z2659,Z3575⟩⟩,⟨⟨⟨Z300,Z3883,Z300,Z300⟩,⟨(R u86 (R u85 Z1127 85) 86),Z5359,(R u86 (R u85 Z1127 85) 86),(R u86 (R u85 Z1127 85) 86)⟩,⟨(R u101 Z1995 101),Z7447,(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2856⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4300,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R Z1330 u25 25),Z5767,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2353,(R (R Z7748 u44 44) u108 108),Z2353,Z2353⟩,(R u57 Z3118 57)⟩,⟨⟨Z721,Z4612,Z721,Z721⟩,⟨Z1519,Z6995,Z1519,Z1519⟩,Z2571,Z3326⟩,⟨⟨(R u65 Z859 65),Z5111,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1734,(R (R Z7207 u40 40) u104 104),Z1734,Z1734⟩,Z2680,Z3632⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4096,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1148,Z5404,Z1148,Z1148⟩,⟨Z2126,(R (R Z7505 u44 44) u108 108),Z2126,Z2126⟩,(R u128 Z2896 128)⟩,⟨⟨Z647,Z4420,Z647,Z647⟩,⟨(R u27 Z1374 27),Z5803,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2385,(R (R Z7803 u40 40) u104 104),Z2385,Z2385⟩,Z3194⟩,⟨⟨Z758,Z4676,Z758,Z758⟩,⟨(R u86 Z1546 86),Z7047,(R u86 Z1546 86),(R u86 Z1546 86)⟩,Z2590,Z3417⟩,⟨⟨(R u86 Z922 86),Z5156,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1799,Z7297,Z1799,Z1799⟩,Z2696,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z941 27),Z5163,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1817,Z7304,Z1817,Z1817⟩,(R u37 Z2703 37)⟩,⟨⟨(R Z455 u89 89),Z4116,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u85 Z1175 85),Z5525,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2150,(R (R Z7523 u40 40) u104 104),Z2150,Z2150⟩,(R u57 Z2916 57)⟩,⟨⟨(R Z669 u69 69),Z4440,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1387 91),Z5821,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2391,(R (R Z7810 u40 40) u104 104),Z2391,Z2391⟩,(R u128 Z3199 128)⟩,⟨⟨Z764,Z4696,Z764,Z764⟩,⟨(R u27 Z1559 27),(R (R Z7074 u40 40) u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2600,Z3441⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨Z1011,Z5183,Z1011,Z1011⟩,⟨(R u101 Z1895 101),(R (R Z7371 u40 40) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2765⟩,⟨⟨Z501,Z4184,Z501,Z501⟩,⟨Z1201,Z5675,Z1201,Z1201⟩,⟨Z2207,Z7657,Z2207,Z2207⟩,(R u57 Z2952 57)⟩,⟨⟨Z685,Z4504,Z685,Z685⟩,⟨(R u91 Z1422 91),Z6911,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2439,(R Z3263 u123 123)⟩,⟨⟨Z789,Z5059,Z789,Z789⟩,⟨Z1606,Z7132,Z1606,Z1606⟩,Z2648,Z3536⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3864,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨Z1037,Z5278,Z1037,Z1037⟩,⟨(R u101 Z1939 101),(R (R Z7426 u40 40) u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2824⟩,⟨⟨(R u91 Z554 91),Z4252,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1234,Z5706,Z1234,Z1234⟩,⟨(R u101 Z2322 101),(R (R Z7713 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3052⟩,⟨⟨Z709,Z4572,Z709,Z709⟩,⟨(R u85 Z1493 85),(R (R Z6951 u40 40) u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2537,(R u128 Z3306 128)⟩,⟨⟨Z819,Z5084,Z819,Z819⟩,⟨(R u128 Z1652 128),Z7177,(R u128 Z1652 128),(R u128 Z1652 128)⟩,Z2664,Z3596⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3930,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u86 Z1132 86),Z5373,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u101 Z2000 101),(R (R Z7465 u40 40) u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2866⟩,⟨⟨(R u68 Z596 68),Z4376,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1353,Z5778,Z1353,Z1353⟩,⟨Z2367,(R (R Z7770 u40 40) u104 104),Z2367,Z2367⟩,Z3155⟩,⟨⟨Z728,Z4632,Z728,Z728⟩,⟨(R u86 Z1534 86),(R (R Z7012 u40 40) u104 104),(R u86 Z1534 86),(R u86 Z1534 86)⟩,Z2579,Z3375⟩,⟨⟨Z883,Z5122,Z883,Z883⟩,⟨(R Z1760 u66 66),(R (R Z7249 u40 40) u104 104),(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2685,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z967 91),Z5171,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u68 Z1848 68),(R (R Z7335 u40 40) u104 104),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u101 Z2732 101)⟩,⟨⟨Z475,Z4136,Z475,Z475⟩,⟨Z1180,Z5568,Z1180,Z1180⟩,⟨Z2162,(R (R Z7541 u40 40) u104 104),Z2162,Z2162⟩,(R u121 Z2932 121)⟩,⟨⟨Z673,Z4456,Z673,Z673⟩,⟨Z1394,Z5853,Z1394,Z1394⟩,⟨Z2401,(R (R Z7820 u44 44) u108 108),Z2401,Z2401⟩,Z3209⟩,⟨⟨Z771,Z4712,Z771,Z771⟩,⟨(R u27 Z1571 27),(R (R Z7087 u40 40) u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2621,Z3447⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3829,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1015 u4 4),Z5188,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1901 101),(R (R Z7375 u40 40) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2777 u22 22)⟩,⟨⟨(R Z509 u66 66),Z4204,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u8 Z1209 8),Z5679,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7663 u40 40) u104 104),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u57 Z2956 57)⟩,⟨⟨Z689,Z4520,Z689,Z689⟩,⟨(R u91 Z1426 91),(R (R Z6924 u40 40) u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R (R (R Z2461 u40 40) u44 44) u64 64),(R u128 Z3294 128)⟩,⟨⟨(R u8 Z794 8),Z5066,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R Z1630 u64 64),(R (R (R (R Z7145 u40 40) u44 44) u104 104) u108 108),(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2652,Z3564⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3874,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u86 (R u85 Z1073 85) 86),Z5299,(R u86 (R u85 Z1073 85) 86),(R u86 (R u85 Z1073 85) 86)⟩,⟨Z1958,Z7434,Z1958,Z1958⟩,Z2832⟩,⟨⟨Z560,Z4272,Z560,Z560⟩,⟨(R u86 Z1242 86),Z5723,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨Z2339,(R (R Z7733 u40 40) u104 104),Z2339,Z2339⟩,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨Z713,Z4585,Z713,Z713⟩,⟨Z1503,Z6979,Z1503,Z1503⟩,Z2557,(R u128 Z3310 128)⟩,⟨⟨Z826,Z5103,Z826,Z826⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7182,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2670,Z3613⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4068,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u86 Z1136 86),Z5379,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u121 Z2093 121),(R (R Z7471 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R Z2884 u40 40) u64 64)⟩,⟨⟨(R u68 Z608 68),Z4392,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R Z1357 u89 89),Z5783,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2376,(R (R Z7774 u40 40) u104 104),Z2376,Z2376⟩,(R Z3181 u64 64)⟩,⟨⟨Z740,Z4648,Z740,Z740⟩,⟨Z1539,(R (R Z7019 u44 44) u108 108),Z1539,Z1539⟩,Z2583,Z3382⟩,⟨⟨(R Z906 u22 22),Z5134,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1765,(R (R Z7266 u40 40) u104 104),Z1765,Z1765⟩,Z2689,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3794,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z977 91),Z5175,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1876 37),Z7343,(R u37 Z1876 37),(R u37 Z1876 37)⟩,(R u101 Z2740 101)⟩,⟨⟨Z484,Z4152,Z484,Z484⟩,⟨Z1184,Z5616,Z1184,Z1184⟩,⟨(R Z2167 u108 108),(R (R Z7548 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R u121 Z2942 121)⟩,⟨⟨Z677,Z4472,Z677,Z677⟩,⟨(R u27 Z1398 27),Z5863,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2427,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z775,Z4728,Z775,Z775⟩,⟨(R u91 Z1585 91),(R (R Z7110 u40 40) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2636,Z3493⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3841,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u68 Z1025 68),Z5192,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u37 Z1911 37),Z7384,(R u37 Z1911 37),(R u37 Z1911 37)⟩,(R u86 Z2792 86)⟩,⟨⟨(R u27 Z518 27),Z4220,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1219,Z5689,Z1219,Z1219⟩,⟨(R u37 Z2285 37),(R (R Z7671 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2976 121)⟩,⟨⟨Z699,Z4536,Z699,Z699⟩,⟨Z1447,Z6928,Z1447,Z1447⟩,(R u128 Z2477 128),(R u128 Z3298 128)⟩,⟨⟨Z804,Z5071,Z804,Z804⟩,⟨(R u128 Z1641 128),(R (R Z7149 u40 40) u104 104),(R u128 Z1641 128),(R u128 Z1641 128)⟩,Z2656,Z3570⟩⟩,⟨⟨⟨Z247,Z3880,Z247,Z247⟩,⟨(R u86 (R u85 Z1124 85) 86),Z5350,(R u86 (R u85 Z1124 85) 86),(R u86 (R u85 Z1124 85) 86)⟩,⟨(R u37 Z1972 37),Z7442,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2850⟩,⟨⟨(R Z586 u4 4),Z4288,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1321,Z5755,Z1321,Z1321⟩,⟨Z2345,(R (R Z7744 u40 40) u104 104),Z2345,Z2345⟩,Z3105⟩,⟨⟨Z718,Z4600,Z718,Z718⟩,⟨Z1512,Z6986,Z1512,Z1512⟩,Z2565,(R u128 Z3314 128)⟩,⟨⟨Z830,Z5108,Z830,Z830⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7194 u40 40) u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2676,Z3617⟩⟩,⟨⟨⟨(R (R u8 (R Z379 u4 4) 8) u40 40),Z4084,(R (R u8 (R Z379 u4 4) 8) u40 40),(R (R u8 (R Z379 u4 4) 8) u40 40)⟩,⟨(R u86 Z1140 86),Z5399,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u121 Z2109 121),Z7486,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u128 Z2890 128)⟩,⟨⟨Z640,Z4408,Z640,Z640⟩,⟨(R u27 Z1365 27),Z5796,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2380,(R (R (R (R Z7799 u40 40) u44 44) u104 104) u108 108),Z2380,Z2380⟩,(R u128 Z3187 128)⟩,⟨⟨Z754,Z4664,Z754,Z754⟩,⟨(R u86 Z1543 86),Z7034,(R u86 Z1543 86),(R u86 Z1543 86)⟩,Z2587,Z3412⟩,⟨⟨(R u86 Z914 86),Z5151,(R u86 Z914 86),(R u86 Z914 86)⟩,⟨Z1788,(R (R Z7270 u40 40) u104 104),Z1788,Z1788⟩,Z2693,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3816,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z985,Z5179,Z985,Z985⟩,⟨(R u101 Z1890 101),(R (R Z7354 u40 40) u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2753⟩,⟨⟨Z492,Z4168,Z492,Z492⟩,⟨(R u85 Z1189 85),Z5643,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2188,(R (R Z7645 u44 44) u108 108),Z2188,Z2188⟩,(R u57 Z2948 57)⟩,⟨⟨Z681,Z4488,Z681,Z681⟩,⟨(R u27 Z1402 27),Z6906,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2432,(R u128 Z3245 128)⟩,⟨⟨Z783,Z5020,Z783,Z783⟩,⟨(R u91 Z1592 91),Z7116,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2644 u123 123),Z3509⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u68 Z1032 68),Z5249,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u37 Z1915 37),Z7400,(R u37 Z1915 37),(R u37 Z1915 37)⟩,Z2806⟩,⟨⟨(R u91 Z544 91),Z4236,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u86 Z1228 86),Z5694,(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨(R u101 Z2310 101),Z7685,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z704,Z4552,Z704,Z704⟩,⟨(R Z1470 u25 25),(R (R Z6938 u40 40) u104 104),(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R u121 Z2516 121),(R u128 Z3302 128)⟩,⟨⟨Z810,Z5079,Z810,Z810⟩,⟨(R u128 Z1648 128),Z7164,(R u128 Z1648 128),(R u128 Z1648 128)⟩,Z2660,Z3579⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3884,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u86 (R u85 Z1128 85) 86),Z5360,(R u86 (R u85 Z1128 85) 86),(R u86 (R u85 Z1128 85) 86)⟩,⟨(R u101 Z1996 101),(R (R (R (R Z7461 u40 40) u44 44) u104 104) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2858⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4304,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R Z1331 u25 25),Z5773,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2354,(R (R Z7750 u44 44) u108 108),Z2354,Z2354⟩,(R u121 Z3132 121)⟩,⟨⟨Z722,Z4616,Z722,Z722⟩,⟨(R Z1521 u22 22),(R (R Z7001 u40 40) u104 104),(R Z1521 u22 22),(R Z1521 u22 22)⟩,Z2573,Z3337⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5112,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1735,(R (R Z7230 u40 40) u104 104),Z1735,Z1735⟩,Z2681,Z3635⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4100,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1155,Z5405,Z1155,Z1155⟩,⟨Z2135,Z7506,Z2135,Z2135⟩,(R u128 Z2900 128)⟩,⟨⟨Z656,Z4424,Z656,Z656⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5805,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2386,(R (R Z7805 u40 40) u104 104),Z2386,Z2386⟩,(R u128 Z3195 128)⟩,⟨⟨Z759,Z4680,Z759,Z759⟩,⟨Z1549,Z7057,Z1549,Z1549⟩,Z2591,Z3418⟩,⟨⟨Z924,Z5158,Z924,Z924⟩,⟨Z1801,(R (R Z7299 u40 40) u104 104),Z1801,Z1801⟩,Z2697,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3763,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z945 27),Z5164,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1818,Z7309,Z1818,Z1818⟩,(R u37 Z2708 37)⟩,⟨⟨Z459,Z4120,Z459,Z459⟩,⟨(R u85 Z1176 85),Z5542,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2152,(R (R Z7531 u40 40) u104 104),Z2152,Z2152⟩,(R u57 Z2924 57)⟩,⟨⟨(R Z670 u69 69),Z4444,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1388 91),Z5841,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2392,(R (R Z7812 u40 40) u104 104),Z2392,Z2392⟩,(R u128 Z3200 128)⟩,⟨⟨Z765,Z4700,Z765,Z765⟩,⟨(R u27 Z1560 27),(R (R Z7075 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2615 u59 59),Z3443⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3824,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1012 u4 4),Z5184,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z1896 101),(R (R Z7372 u40 40) u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2767⟩,⟨⟨Z504,Z4188,Z504,Z504⟩,⟨Z1206,Z5676,Z1206,Z1206⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R (R (R Z7660 u40 40) u44 44) u104 104) u108 108),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u57 Z2953 57)⟩,⟨⟨Z686,Z4508,Z686,Z686⟩,⟨(R u91 Z1423 91),Z6917,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R (R (R Z2456 u40 40) u44 44) u64 64),(R u128 Z3291 128)⟩,⟨⟨(R u8 Z791 8),Z5061,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1620,Z7133,Z1620,Z1620⟩,Z2649,Z3540⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3866,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u86 (R u85 Z1069 85) 86),Z5282,(R u86 (R u85 Z1069 85) 86),(R u86 (R u85 Z1069 85) 86)⟩,⟨(R u101 Z1940 101),(R (R Z7427 u44 44) u108 108),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2827⟩,⟨⟨(R u91 Z555 91),Z4260,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1236,Z5708,Z1236,Z1236⟩,⟨Z2325,(R (R Z7715 u44 44) u108 108),Z2325,Z2325⟩,(R (R (R Z3073 u44 44) u59 59) u64 64)⟩,⟨⟨Z710,Z4576,Z710,Z710⟩,⟨(R Z1496 u89 89),(R (R Z6974 u40 40) u104 104),(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2541,(R u128 Z3307 128)⟩,⟨⟨Z822,Z5085,Z822,Z822⟩,⟨Z1653,Z7178,Z1653,Z1653⟩,Z2665,Z3598⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z4052,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u86 Z1133 86),Z5376,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R Z2009 u104 104),(R (R Z7466 u40 40) u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,Z2872⟩,⟨⟨(R u68 Z602 68),Z4380,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R Z1354 u89 89),Z5779,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2368,(R (R Z7771 u40 40) u104 104),Z2368,Z2368⟩,Z3158⟩,⟨⟨Z733,Z4636,Z733,Z733⟩,⟨Z1536,(R (R Z7013 u40 40) u104 104),Z1536,Z1536⟩,Z2580,Z3376⟩,⟨⟨Z898,Z5129,Z898,Z898⟩,⟨(R Z1761 u66 66),(R (R Z7257 u40 40) u104 104),(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2686,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3784,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z970 91),Z5172,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u68 Z1854 68),(R (R Z7336 u44 44) u108 108),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u101 Z2734 101)⟩,⟨⟨Z478,Z4140,Z478,Z478⟩,⟨Z1181,Z5573,Z1181,Z1181⟩,⟨(R Z2164 u108 108),(R (R Z7542 u40 40) u104 104),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2933 121)⟩,⟨⟨Z674,Z4460,Z674,Z674⟩,⟨(R u27 Z1395 27),Z5854,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2414,Z3211⟩,⟨⟨Z772,Z4716,Z772,Z772⟩,⟨(R u27 Z1572 27),Z7090,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2626,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3830,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1018 68),Z5189,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z7377 u44 44) u108 108),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R Z2778 u22 22)⟩,⟨⟨(R Z510 u66 66),Z4208,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1210,Z5680,Z1210,Z1210⟩,⟨(R Z2222 u123 123),(R (R Z7664 u40 40) u104 104),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u121 Z2973 121)⟩,⟨⟨Z690,Z4524,Z690,Z690⟩,⟨(R u91 Z1428 91),(R (R Z6925 u44 44) u108 108),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u128 Z2464 128),(R u128 Z3295 128)⟩,⟨⟨(R u8 Z795 8),Z5067,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R Z1631 u64 64),(R (R Z7146 u40 40) u104 104),(R Z1631 u64 64),(R Z1631 u64 64)⟩,Z2653,Z3566⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3875,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5328,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1969 37),(R (R Z7437 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2837⟩,⟨⟨Z565,Z4276,Z565,Z565⟩,⟨(R Z1252 u72 72),Z5734,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2340,(R (R (R (R Z7741 u40 40) u44 44) u104 104) u108 108),Z2340,Z2340⟩,(R u128 Z3089 128)⟩,⟨⟨Z715,Z4587,Z715,Z715⟩,⟨Z1504,Z6980,Z1504,Z1504⟩,Z2558,(R u128 Z3311 128)⟩,⟨⟨(R Z827 u72 72),Z5105,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7190,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2672,Z3614⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4072,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u86 Z1137 86),Z5381,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u121 Z2100 121),Z7475,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R Z2885 u40 40) u64 64)⟩,⟨⟨(R Z614 u108 108),Z4396,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1358 u89 89),Z5785,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2377,(R (R Z7778 u44 44) u108 108),Z2377,Z2377⟩,(R Z3182 u64 64)⟩,⟨⟨Z751,Z4652,Z751,Z751⟩,⟨(R u86 Z1540 86),(R (R Z7020 u44 44) u108 108),(R u86 Z1540 86),(R u86 Z1540 86)⟩,Z2584,Z3384⟩,⟨⟨(R Z908 u22 22),Z5135,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1773,(R (R Z7267 u40 40) u104 104),Z1773,Z1773⟩,Z2690,Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3799,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u91 Z979 91),Z5176,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1885 37),Z7347,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z486,Z4156,Z486,Z486⟩,⟨(R u85 Z1186 85),Z5623,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2168,(R (R Z7636 u44 44) u108 108),Z2168,Z2168⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z678,Z4476,Z678,Z678⟩,⟨(R u27 Z1399 27),(R (R Z6893 u40 40) u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2429,(R u128 Z3239 128)⟩,⟨⟨Z776,Z4732,Z776,Z776⟩,⟨(R u91 Z1586 91),(R (R Z7111 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2639,Z3495⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u68 Z1027 68),Z5196,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 Z1912 37),Z7385,(R u37 Z1912 37),(R u37 Z1912 37)⟩,(R u86 Z2794 86)⟩,⟨⟨(R u27 Z522 27),Z4224,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u8 Z1220 8),Z5690,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u37 Z2291 37),Z7675,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2977 121)⟩,⟨⟨Z700,Z4540,Z700,Z700⟩,⟨Z1450,Z6934,Z1450,Z1450⟩,(R (R Z2483 u104 104) u108 108),(R u128 Z3299 128)⟩,⟨⟨Z806,Z5072,Z806,Z806⟩,⟨(R u128 Z1642 128),(R (R Z7150 u40 40) u104 104),(R u128 Z1642 128),(R u128 Z1642 128)⟩,Z2657,Z3572⟩⟩,⟨⟨⟨(R Z272 u22 22),Z3881,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u86 (R u85 Z1125 85) 86),Z5354,(R u86 (R u85 Z1125 85) 86),(R u86 (R u85 Z1125 85) 86)⟩,⟨(R u37 Z1973 37),(R (R Z7445 u40 40) u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2853⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4292,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1324,Z5757,Z1324,Z1324⟩,⟨Z2348,(R (R Z7745 u40 40) u104 104),Z2348,Z2348⟩,(R u57 Z3106 57)⟩,⟨⟨Z719,Z4604,Z719,Z719⟩,⟨Z1513,Z6988,Z1513,Z1513⟩,Z2568,(R u128 Z3315 128)⟩,⟨⟨(R u1 Z833 1),Z5109,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1712,Z7196,Z1712,Z1712⟩,Z2677,Z3619⟩⟩,⟨⟨⟨Z406,Z4088,Z406,Z406⟩,⟨(R u86 Z1141 86),Z5401,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z2112,Z7502,Z2112,Z2112⟩,Z2892⟩,⟨⟨Z643,Z4412,Z643,Z643⟩,⟨(R u27 Z1371 27),Z5799,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2381,(R (R (R (R Z7800 u40 40) u44 44) u104 104) u108 108),Z2381,Z2381⟩,(R u128 Z3188 128)⟩,⟨⟨Z755,Z4668,Z755,Z755⟩,⟨(R u86 Z1544 86),Z7042,(R u86 Z1544 86),(R u86 Z1544 86)⟩,Z2588,Z3413⟩,⟨⟨Z918,Z5153,Z918,Z918⟩,⟨Z1791,(R (R Z7272 u44 44) u108 108),Z1791,Z1791⟩,Z2694,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3817,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,Z5180,Z989,Z989⟩,⟨(R u101 Z1891 101),Z7356,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2754⟩,⟨⟨Z495,Z4172,Z495,Z495⟩,⟨(R u85 Z1190 85),Z5671,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R Z2191 u44 44) u59 59),Z7649,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,(R u57 Z2949 57)⟩,⟨⟨Z682,Z4492,Z682,Z682⟩,⟨(R u27 Z1403 27),Z6907,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2433,(R u128 Z3246 128)⟩,⟨⟨(R u8 Z785 8),Z5038,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1596 91),(R (R Z7120 u40 40) u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2645 u123 123),Z3510⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3861,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1033,Z5251,Z1033,Z1033⟩,⟨(R u101 Z1936 101),(R (R Z7403 u40 40) u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2811⟩,⟨⟨(R u91 Z546 91),Z4240,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u86 Z1229 86),Z5698,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R u101 Z2311 101),Z7691,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z706,Z4560,Z706,Z706⟩,⟨(R (R Z1473 u21 21) u25 25),(R (R Z6939 u44 44) u108 108),(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,(R u121 Z2519 121),(R u128 Z3303 128)⟩,⟨⟨Z813,Z5081,Z813,Z813⟩,⟨Z1649,Z7167,Z1649,Z1649⟩,Z2661,Z3589⟩⟩,⟨⟨⟨Z326,Z3885,Z326,Z326⟩,⟨(R u86 (R u85 Z1129 85) 86),Z5361,(R u86 (R u85 Z1129 85) 86),(R u86 (R u85 Z1129 85) 86)⟩,⟨(R u101 Z1997 101),(R (R Z7462 u40 40) u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2859⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4308,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1345,Z5774,Z1345,Z1345⟩,⟨Z2361,(R (R Z7751 u44 44) u108 108),Z2361,Z2361⟩,(R u121 Z3138 121)⟩,⟨⟨Z723,Z4620,Z723,Z723⟩,⟨(R Z1526 u22 22),(R (R (R (R Z7009 u40 40) u44 44) u104 104) u108 108),(R Z1526 u22 22),(R Z1526 u22 22)⟩,Z2574,Z3339⟩,⟨⟨(R u65 Z866 65),Z5113,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1737,(R (R Z7231 u44 44) u108 108),Z1737,Z1737⟩,Z2682,Z3637⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4104,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1158,Z5408,Z1158,Z1158⟩,⟨Z2137,Z7509,Z2137,Z2137⟩,(R u128 Z2903 128)⟩,⟨⟨(R Z665 u69 69),Z4428,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1379 91),Z5812,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2388,(R (R Z7806 u40 40) u104 104),Z2388,Z2388⟩,(R u128 Z3196 128)⟩,⟨⟨Z760,Z4684,Z760,Z760⟩,⟨Z1553,(R (R Z7060 u40 40) u104 104),Z1553,Z1553⟩,Z2592,Z3434⟩,⟨⟨(R u86 Z927 86),Z5159,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1813,(R (R Z7300 u44 44) u108 108),Z1813,Z1813⟩,Z2698,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3764,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z954 27),Z5165,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1821,(R (R Z7312 u40 40) u104 104),Z1821,Z1821⟩,(R u37 Z2712 37)⟩,⟨⟨Z471,Z4124,Z471,Z471⟩,⟨(R u85 Z1177 85),Z5550,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2160,(R (R (R (R Z7539 u40 40) u44 44) u104 104) u108 108),Z2160,Z2160⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z671,Z4448,Z671,Z671⟩,⟨(R u91 Z1390 91),Z5845,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2394,(R (R Z7813 u40 40) u104 104),Z2394,Z2394⟩,Z3201⟩,⟨⟨Z768,Z4704,Z768,Z768⟩,⟨(R u27 Z1565 27),Z7076,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2616 u59 59),Z3445⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3826,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1013 u4 4),Z5185,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1898 101),(R (R Z7373 u40 40) u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2775 u22 22)⟩,⟨⟨(R Z506 u66 66),Z4192,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u8 Z1207 8),Z5677,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7661 u40 40) u104 104),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u57 Z2954 57)⟩,⟨⟨Z687,Z4512,Z687,Z687⟩,⟨(R u91 Z1424 91),Z6921,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R (R Z2458 u44 44) u64 64),(R u128 Z3292 128)⟩,⟨⟨(R u8 Z792 8),Z5064,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R Z1628 u64 64),Z7134,(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2650,Z3546⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3868,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u86 (R u85 Z1070 85) 86),Z5283,(R u86 (R u85 Z1070 85) 86),(R u86 (R u85 Z1070 85) 86)⟩,⟨(R u101 Z1941 101),Z7431,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2829⟩,⟨⟨(R u91 Z557 91),Z4264,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u86 Z1238 86),Z5716,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2329,Z7719,Z2329,Z2329⟩,(R (R (R Z3075 u44 44) u59 59) u64 64)⟩,⟨⟨Z711,Z4580,Z711,Z711⟩,⟨Z1500,(R (R Z6975 u44 44) u108 108),Z1500,Z1500⟩,Z2553,(R u128 Z3308 128)⟩,⟨⟨(R Z824 u72 72),Z5086,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1659,(R (R Z7180 u40 40) u104 104),Z1659,Z1659⟩,Z2666,Z3602⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4056,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u86 Z1134 86),Z5377,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z2064,(R (R Z7468 u44 44) u108 108),Z2064,Z2064⟩,(R (R Z2880 u40 40) u64 64)⟩,⟨⟨Z603,Z4384,Z603,Z603⟩,⟨(R Z1355 u89 89),Z5780,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2371,(R (R Z7772 u40 40) u104 104),Z2371,Z2371⟩,Z3178⟩,⟨⟨Z737,Z4640,Z737,Z737⟩,⟨(R u86 Z1537 86),(R (R Z7014 u40 40) u104 104),(R u86 Z1537 86),(R u86 Z1537 86)⟩,Z2581,Z3378⟩,⟨⟨(R Z904 u22 22),Z5130,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1762 u66 66),Z7259,(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z2687,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z971 91),Z5173,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u68 Z1860 68),Z7337,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z480,Z4144,Z480,Z480⟩,⟨Z1182,Z5577,Z1182,Z1182⟩,⟨(R Z2165 u108 108),(R (R Z7543 u40 40) u104 104),(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u121 Z2939 121)⟩,⟨⟨Z675,Z4464,Z675,Z675⟩,⟨(R u27 Z1396 27),Z5857,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2415,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z773,Z4720,Z773,Z773⟩,⟨(R u91 Z1580 91),Z7091,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2627,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3832,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1021 68),Z5190,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1905,(R (R Z7378 u44 44) u108 108),Z1905,Z1905⟩,(R Z2779 u22 22)⟩,⟨⟨(R Z511 u66 66),Z4212,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u8 Z1211 8),Z5687,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2276,(R (R Z7665 u40 40) u104 104),Z2276,Z2276⟩,(R u121 Z2974 121)⟩,⟨⟨Z691,Z4528,Z691,Z691⟩,⟨(R u91 Z1429 91),Z6926,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2465,(R u128 Z3296 128)⟩,⟨⟨Z796,Z5069,Z796,Z796⟩,⟨(R Z1632 u64 64),(R (R Z7147 u40 40) u104 104),(R Z1632 u64 64),(R Z1632 u64 64)⟩,Z2654,Z3568⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3876,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u86 (R u85 Z1122 85) 86),Z5329,(R u86 (R u85 Z1122 85) 86),(R u86 (R u85 Z1122 85) 86)⟩,⟨(R u37 Z1970 37),Z7438,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2839⟩,⟨⟨Z566,Z4280,Z566,Z566⟩,⟨Z1307,Z5739,Z1307,Z1307⟩,⟨Z2341,(R (R Z7742 u40 40) u104 104),Z2341,Z2341⟩,(R u128 Z3096 128)⟩,⟨⟨Z716,Z4588,Z716,Z716⟩,⟨Z1507,Z6982,Z1507,Z1507⟩,Z2560,(R u128 Z3312 128)⟩,⟨⟨(R Z828 u72 72),Z5106,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7191,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2674,Z3615⟩⟩,⟨⟨⟨(R u8 Z367 8),Z4076,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u86 Z1138 86),Z5383,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u121 Z2102 121),Z7476,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2886⟩,⟨⟨Z618,Z4400,Z618,Z618⟩,⟨(R u27 Z1363 27),Z5787,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2378,(R (R (R (R Z7797 u40 40) u44 44) u104 104) u108 108),Z2378,Z2378⟩,(R Z3184 u64 64)⟩,⟨⟨Z752,Z4656,Z752,Z752⟩,⟨(R u86 Z1541 86),Z7022,(R u86 Z1541 86),(R u86 Z1541 86)⟩,Z2585,Z3386⟩,⟨⟨(R Z909 u22 22),Z5136,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1786,(R (R Z7268 u40 40) u104 104),Z1786,Z1786⟩,Z2691,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3810,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z980 91),Z5177,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1888 37),Z7349,(R u37 Z1888 37),(R u37 Z1888 37)⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z488,Z4160,Z488,Z488⟩,⟨(R u85 Z1187 85),Z5634,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2169 u108 108),Z7643,(R Z2169 u108 108),(R Z2169 u108 108)⟩,Z2946⟩,⟨⟨Z679,Z4480,Z679,Z679⟩,⟨(R u27 Z1400 27),Z6901,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2430,(R u128 Z3240 128)⟩,⟨⟨Z777,Z4988,Z777,Z777⟩,⟨(R u91 Z1590 91),Z7112,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2641 u123 123),Z3496⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u68 Z1029 68),Z5199,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1913 37),Z7386,(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u86 Z2797 86)⟩,⟨⟨(R u27 Z531 27),Z4228,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u8 Z1221 8),Z5691,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u101 Z2304 101),Z7680,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2978 121)⟩,⟨⟨Z701,Z4544,Z701,Z701⟩,⟨Z1457,Z6935,Z1457,Z1457⟩,Z2488,(R u128 Z3300 128)⟩,⟨⟨Z807,Z5074,Z807,Z807⟩,⟨Z1646,(R (R Z7152 u44 44) u108 108),Z1646,Z1646⟩,Z2658,Z3574⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3882,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u86 (R u85 Z1126 85) 86),Z5356,(R u86 (R u85 Z1126 85) 86),(R u86 (R u85 Z1126 85) 86)⟩,⟨(R u37 Z1974 37),(R (R Z7446 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2855⟩,⟨⟨(R Z588 u44 44),Z4296,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1329 u25 25),Z5760,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2351,(R (R Z7746 u40 40) u104 104),Z2351,Z2351⟩,(R u57 Z3112 57)⟩,⟨⟨Z720,Z4608,Z720,Z720⟩,⟨Z1516,(R (R Z6993 u40 40) u104 104),Z1516,Z1516⟩,Z2570,(R u128 Z3316 128)⟩,⟨⟨(R u1 Z840 1),Z5110,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1726,Z7199,Z1726,Z1726⟩,Z2679,Z3620⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4092,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u86 Z1147 86),Z5403,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z2117,(R (R Z7504 u40 40) u104 104),Z2117,Z2117⟩,(R u128 Z2894 128)⟩,⟨⟨Z645,Z4416,Z645,Z645⟩,⟨(R u27 Z1372 27),Z5800,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2382,(R (R (R (R Z7801 u40 40) u44 44) u104 104) u108 108),Z2382,Z2382⟩,Z3192⟩,⟨⟨Z757,Z4672,Z757,Z757⟩,⟨Z1545,(R (R Z7045 u40 40) u104 104),Z1545,Z1545⟩,Z2589,Z3415⟩,⟨⟨(R u86 Z920 86),Z5154,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1797,Z7296,Z1797,Z1797⟩,Z2695,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3818,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1002,Z5181,Z1002,Z1002⟩,⟨(R u101 Z1892 101),(R (R Z7362 u40 40) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2758⟩,⟨⟨Z497,Z4176,Z497,Z497⟩,⟨Z1193,Z5673,Z1193,Z1193⟩,⟨(R (R Z2193 u44 44) u59 59),Z7650,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u57 Z2950 57)⟩,⟨⟨Z683,Z4496,Z683,Z683⟩,⟨(R u27 Z1404 27),(R (R Z6909 u40 40) u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2434,(R u128 Z3247 128)⟩,⟨⟨(R u8 Z786 8),Z5047,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u91 Z1597 91),Z7122,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2646 u123 123),Z3512⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3862,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u68 Z1034 68),Z5255,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u101 Z1937 101),Z7405,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2813⟩,⟨⟨(R u91 Z548 91),Z4244,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u86 Z1231 86),Z5702,(R u86 Z1231 86),(R u86 Z1231 86)⟩,⟨(R u101 Z2317 101),(R (R (R (R Z7705 u40 40) u44 44) u104 104) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z707,Z4564,Z707,Z707⟩,⟨(R u85 Z1481 85),Z6940,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u121 Z2523 121),(R u128 Z3304 128)⟩,⟨⟨Z815,Z5082,Z815,Z815⟩,⟨(R u128 Z1650 128),Z7170,(R u128 Z1650 128),(R u128 Z1650 128)⟩,Z2662,Z3591⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3886,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u86 (R u85 Z1130 85) 86),Z5362,(R u86 (R u85 Z1130 85) 86),(R u86 (R u85 Z1130 85) 86)⟩,⟨(R u101 Z1998 101),(R (R Z7463 u40 40) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2860⟩,⟨⟨Z592,Z4312,Z592,Z592⟩,⟨Z1351,Z5775,Z1351,Z1351⟩,⟨Z2362,Z7764,Z2362,Z2362⟩,(R u121 Z3144 121)⟩,⟨⟨Z724,Z4624,Z724,Z724⟩,⟨(R u86 Z1528 86),(R (R Z7010 u40 40) u104 104),(R u86 Z1528 86),(R u86 Z1528 86)⟩,Z2577,Z3341⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5114,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1750,Z7232,Z1750,Z1750⟩,Z2683,Z3639⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4108,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1169 u21 21),Z5409,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z2140 u44 44),Z7510,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R Z2908 u104 104)⟩,⟨⟨(R Z666 u69 69),Z4432,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1380 91),Z5814,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2389,(R (R Z7808 u40 40) u104 104),Z2389,Z2389⟩,(R u128 Z3197 128)⟩,⟨⟨Z761,Z4688,Z761,Z761⟩,⟨(R u27 Z1554 27),(R (R Z7061 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2593,Z3437⟩,⟨⟨(R Z933 u66 66),Z5161,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1814,Z7301,Z1814,Z1814⟩,Z2699,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26080 ok26080)
