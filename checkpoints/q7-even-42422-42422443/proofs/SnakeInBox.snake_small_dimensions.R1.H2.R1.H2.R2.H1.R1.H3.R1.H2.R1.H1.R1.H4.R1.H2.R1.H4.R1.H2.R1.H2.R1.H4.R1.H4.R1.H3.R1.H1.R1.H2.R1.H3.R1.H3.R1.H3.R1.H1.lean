import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s34598 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104664395965) (lf 1153011673150980132) (lf 57349)) (node (lf 6641602578041397330052) (lf 8855148807692109463576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139101174472885) (lf 8486403086197690269736) (lf 139101174472885) (lf 139101174472885)) (node (lf 1594330349893869602) (lf 1112503470458011718) (lf 1594330349893869602) (lf 1594330349893869602))) (node (node (lf 1450145) (lf 9482770506747171700960) (lf 1450145) (lf 1450145)) (node (lf 1053944579064430763) (lf 9298059816646293913624) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1468229559387750471) (lf 9298167914032467279916) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1117024664621465800) (lf 8781695088973470040072) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 88520954929301) (lf 3473717) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783085) (lf 8264952078723155656732) (lf 106114751783085) (lf 106114751783085)) (node (lf 134705007206549) (lf 8855337980866691924032) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856716849) (lf 127554758180906) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12819112095) (lf 3309929) (lf 12819112095) (lf 12819112095)) (node (lf 8120639529) (lf 810734801056595998) (lf 8120639529) (lf 8120639529)) (node (lf 1135028616763703452) (lf 9372081028500401651824) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8389566517) (lf 8781370836397368541204) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 2483101701) (lf 115457101795695841518534718) (lf 8560289146082511536176) (lf 2483101701)) (node (lf 15503581351) (lf 6641602569237720039448) (lf 15503581351) (lf 15503581351)) (node (lf 8523358271) (lf 1080956277062664232) (lf 8523358271) (lf 8523358271)) (node (lf 108203214782563847118798886) (lf 87970057289736) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 46732801122323) (lf 3227913) (lf 46732801122323) (lf 46732801122323)) (node (lf 130304007577771) (lf 9371954879332323426328) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933166964745) (lf 8265006131814288850990) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 130851816718356) (lf 1941613) (lf 1941613))) (node (node (lf 102815008792731) (lf 3326269) (lf 102815008792731) (lf 102815008792731)) (node (lf 434227) (lf 8265042150715703230492) (lf 434227) (lf 434227)) (node (lf 66526426882133) (lf 9372081002112122585152) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303419363561) (lf 12617187388) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 35736342732825) (lf 3252619) (lf 35736342732825) (lf 35736342732825)) (node (lf 67624059232299) (lf 9150620975343705309214) (lf 67624059232299) (lf 67624059232299)) (node (lf 140202699612375) (lf 16577200160) (lf 140202699612375) (lf 140202699612375)) (node (lf 2023655) (lf 8781695095570539806740) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1237127) (lf 70927023841377) (lf 990906273405534288) (lf 1237127)) (node (lf 92919941079177) (lf 8264925054926368129048) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738221944865) (lf 7084360466799689891884) (lf 35738221944865) (lf 35738221944865)) (node (lf 62129454243941) (lf 8707529810309797806088) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 117110136316053) (lf 3293467) (lf 117110136316053) (lf 117110136316053)) (node (lf 61026184060971) (lf 8486213928416270598172) (lf 61026184060971) (lf 61026184060971)) (node (lf 1917146) (lf 8486340042399976734772) (lf 1917146) (lf 1917146)) (node (lf 1957999) (lf 90170691190816) (lf 1957999) (lf 1957999))) (node (node (lf 51129237069845) (lf 3244369) (lf 51129237069845) (lf 51129237069845)) (node (lf 101716973625493) (lf 1116978477548732444) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769369) (lf 9372026963314640552008) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445818464107210014928) (lf 120960238452816) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 106113677893785) (lf 3473791) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738222026805) (lf 9297933724652820332584) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690018337) (lf 16577593424) (lf 53332690018337) (lf 53332690018337)) (node (lf 8389615675) (lf 8781496943784004911136) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10268778629) (lf 70926620958785) (lf 1062970465587003480) (lf 10268778629)) (node (lf 32438747504683) (lf 8486340027006813945880) (lf 32438747504683) (lf 32438747504683)) (node (lf 141300197695649) (lf 9371810775139363586092) (lf 141300197695649) (lf 141300197695649)) (node (lf 66528037642313) (lf 8117459179931387346952) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14429659287) (lf 3408169) (lf 14429659287) (lf 14429659287)) (node (lf 16040583343) (lf 6641602571436743295004) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 9372026952319524274228) (lf 14295916691) (lf 14295916691)) (node (lf 140203773452463) (lf 108862657576996) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 121508719730837) (lf 3211615) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564851) (lf 756691605528051742) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 8855473106447699329120) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 140752253354076) (lf 2056439) (lf 2056439))) (node (node (lf 1351717) (lf 8264843990133075312664) (lf 1351717) (lf 1351717)) (node (lf 33538661785629) (lf 837761896379007016) (lf 33538661785629) (lf 33538661785629)) (node (lf 141302345490653) (lf 806237801720135700) (lf 141302345490653) (lf 141302345490653)) (node (lf 114852675792889672658419804) (lf 8560289137286418513952) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 286727) (lf 9445872513900345000124) (lf 936842186887659562) (lf 286727)) (node (lf 810742502000967812) (lf 6862945483724127797272) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 103915996946589) (lf 8855392010868080934952) (lf 103915996946589) (lf 103915996946589)) (node (lf 128658297348258) (lf 135803645395024) (lf 128658297348258) (lf 128658297348258))) (node (node (lf 1543675923) (lf 9482770504547611443392) (lf 1543675923) (lf 1543675923)) (node (lf 26941055131685) (lf 8855392002071987912728) (lf 26941055131685) (lf 26941055131685)) (node (lf 118210990497927) (lf 9372026947921477763116) (lf 118210990497927) (lf 118210990497927)) (node (lf 9150666052579047833768) (lf 87970862596116) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 828750302635278484) (lf 3408183) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 132504104607919) (lf 9297969746852769595420) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232775721031) (lf 1008911876358930496) (lf 52232775721031) (lf 52232775721031)) (node (lf 70926084186193) (lf 103365904662576) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 12819095707) (lf 3244399) (lf 12819095707) (lf 12819095707)) (node (lf 12416622745) (lf 837756398820868126) (lf 12416622745) (lf 12416622745)) (node (lf 53332690001951) (lf 16577003528) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980582645) (lf 7305757411287486660628) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1122437) (lf 141304358887615) (lf 8781641074365243818044) (lf 1122437)) (node (lf 26940786663461) (lf 7822194189957278826520) (lf 26940786663461) (lf 26940786663461)) (node (lf 8523341855) (lf 9150620980841263448104) (lf 8523341855) (lf 8523341855)) (node (lf 131407277777063) (lf 103363220307976) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 46732801187861) (lf 3391763) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915728511141) (lf 8855473066865280729112) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874249) (lf 8855446057362144362542) (lf 57729796874249) (lf 57729796874249)) (node (lf 8389501029) (lf 93468823470106) (lf 8389501029) (lf 8389501029))) (node (node (lf 120409073901723) (lf 3440961) (lf 120409073901723) (lf 120409073901723)) (node (lf 1482931) (lf 9298059818845317169180) (lf 1482931) (lf 1482931)) (node (lf 53332287348761) (lf 9150548940839411433544) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303419363505) (lf 129754989428796) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10625612834976808796184) (lf 3449251) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 105016045559979) (lf 6420241649148895789096) (lf 105016045559979) (lf 105016045559979)) (node (lf 1144037465621479638) (lf 16577232932) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 113643749955258445950943320) (lf 8560136011600552755226) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 13356032135) (lf 70927023808577) (lf 8191345275000580702288) (lf 13356032135)) (node (lf 101716705222821) (lf 7379508360984463310872) (lf 101716705222821) (lf 101716705222821)) (node (lf 96718788228421268288241712) (lf 9297969755648862617644) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 66528037642343) (lf 7674584199774221926408) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7822230220957885309074) (lf 3490079) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11142328850567662002214) (lf 6346436651858344083484) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1712209) (lf 9371783757939645825076) (lf 1712209) (lf 1712209)) (node (lf 1648386740367253606) (lf 108862389141536) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 51131384602653) (lf 3391829) (lf 51131384602653) (lf 51131384602653)) (node (lf 6936804533563976614036) (lf 9298239962830412316700) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103972048137830297584074776) (lf 9150593983432754987092) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 9445818464106941382832) (lf 130855843250256) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 15100813465) (lf 3309953) (lf 15100813465) (lf 15100813465)) (node (lf 33539064504365) (lf 7379481348182792060968) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555800657) (lf 16577691740) (lf 53332555800657) (lf 53332555800657)) (node (lf 16980599003) (lf 8191291205416773091360) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11342651529) (lf 141304359002361) (lf 1071978764487606360) (lf 11342651529)) (node (lf 1342104577746755618) (lf 7896071238244798824472) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 9445602264933595545760) (lf 8855337969871575646252) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 108807751488355205487591464) (lf 8560226073697495678984) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14429642887) (lf 3309867) (lf 14429642887) (lf 14429642887)) (node (lf 35737416622125) (lf 8264916049926136627228) (lf 35737416622125) (lf 35737416622125)) (node (lf 981902380739747986) (lf 9298059835337991585850) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1144046262788341934) (lf 122056797306916) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 990895282651873428) (lf 3440993) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564823) (lf 9371702681051725103134) (lf 1564823) (lf 1564823)) (node (lf 139103322218715) (lf 9298240000213807661152) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056419) (lf 140752387571806) (lf 2056419) (lf 2056419))) (node (node (lf 29140078370853) (lf 9150287705672744402968) (lf 29140078370853) (lf 29140078370853)) (node (lf 95509714830349899919622172) (lf 7379562412976084877352) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 141302345490593) (lf 846761400327438362) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224768189) (lf 7674638258362913259556) (lf 141304224768189) (lf 141304224768189))))) (node (node (node (node (lf 1204357) (lf 2089087) (lf 936845485422542896) (lf 1204357)) (node (lf 6912598055) (lf 7895963151853741735960) (lf 6912598055) (lf 6912598055)) (node (lf 7084401006900703232156) (lf 8855401018067335692328) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 64328477483045) (lf 1062963873282097232) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 59926403964965) (lf 8855401009271242670104) (lf 59926403964965) (lf 59926403964965)) (node (lf 126457260597382) (lf 7084360467899201519662) (lf 126457260597382) (lf 126457260597382)) (node (lf 16846266603) (lf 103364025614356) (lf 16846266603) (lf 16846266603))) (node (node (lf 1269787) (lf 3522871) (lf 1269787) (lf 1269787)) (node (lf 12953460909) (lf 8486340029205837201436) (lf 12953460909) (lf 12953460909)) (node (lf 122609976631447) (lf 9371954901322555981888) (lf 122609976631447) (lf 122609976631447)) (node (lf 62129454063665) (lf 120958090969136) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 8191210140627843104918) (lf 3375473) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711688377) (lf 8855301933377975222302) (lf 16711688377) (lf 16711688377)) (node (lf 1576312652513853470) (lf 1112516660436992008) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 16980549813) (lf 8191291198819703324692) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1105927) (lf 9445881521099734106334) (lf 8707800060372300988486) (lf 1105927)) (node (lf 57727649128485) (lf 8486276976612030644248) (lf 57727649128485) (lf 57727649128485)) (node (lf 17114341567) (lf 9298275998224501112872) (lf 17114341567) (lf 17114341567)) (node (lf 127008828350631) (lf 120955406614536) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 83418980840616371454885892) (lf 3277077) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 846773498580123812) (lf 9372026936926361485336) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13490512009) (lf 9150620984139798331438) (lf 13490512009) (lf 13490512009)) (node (lf 132507057873069) (lf 114359544709146) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 981886983952629915) (lf 3162439) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1482805) (lf 1008892085149630492) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 9371954905720602493000) (lf 53332287332425) (lf 53332287332425)) (node (lf 132507057856689) (lf 13288276038) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10625756967207516209176) (lf 3391869) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 138001394393243) (lf 7379472340983537303592) (lf 138001394393243) (lf 138001394393243)) (node (lf 1144036915530088606) (lf 16577331248) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141303956185273) (lf 6493992592248802672672) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 9740061028098481635332) (lf 70926889590897) (lf 9445732879214366670928) (lf 9740061028098481635332)) (node (lf 128105521225897) (lf 8486313005409049673752) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115691421857) (lf 9297996777246626889772) (lf 106115691421857) (lf 106115691421857)) (node (lf 66527500754985) (lf 9445471630853560107016) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1237015) (lf 3244321) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 7084306414808068325404) (lf 12819243183) (lf 12819243183)) (node (lf 15101206729) (lf 8265042163909842763828) (lf 15101206729) (lf 15101206729)) (node (lf 140203907735787) (lf 122056528871456) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 103914654638235) (lf 3227993) (lf 103914654638235) (lf 103914654638235)) (node (lf 9002857884217955877012) (lf 9372080982320913285148) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16846135515) (lf 9150593984532266614870) (lf 16846135515) (lf 16846135515)) (node (lf 1007715) (lf 15570108504) (lf 1007715) (lf 1007715))) (node (node (lf 2885984291) (lf 6346382606463792283672) (lf 2885984291) (lf 2885984291)) (node (lf 68723570860077) (lf 9150368779262130241576) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555735073) (lf 16577790056) (lf 53332555735073) (lf 53332555735073)) (node (lf 17114816699) (lf 990879885126467616) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 7379454317793297612932) (lf 141304358969537) (lf 9445732885811436437596) (lf 7379454317793297612932)) (node (lf 102815948431523) (lf 9298023787849274884120) (lf 102815948431523) (lf 102815948431523)) (node (lf 14295834757) (lf 8265096202707324796972) (lf 14295834757) (lf 14295834757)) (node (lf 132506789404841) (lf 999873890375893000) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 48929945346057) (lf 3457327) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737416605737) (lf 9297933718055750565916) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544200349672429731860) (lf 9298167921729048674362) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 70926084202605) (lf 140748495257636) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 52231030448159) (lf 3391845) (lf 52231030448159) (lf 52231030448159)) (node (lf 2023575) (lf 8264916051025648255006) (lf 2023575) (lf 2023575)) (node (lf 139103053766813) (lf 9372081019704308629600) (lf 139103053766813) (lf 139103053766813)) (node (lf 1859763) (lf 130857722298476) (lf 1859763) (lf 1859763))) (node (node (lf 88255274378863047984037892) (lf 6346391613663047041048) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139101174472891) (lf 864783494143279144) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345375905) (lf 806237802793877540) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304224719085) (lf 8707655926492527198244) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1335443) (lf 69827243663455) (lf 1044931877553242160) (lf 1335443)) (node (lf 15503532199) (lf 8855193843688383250456) (lf 15503532199) (lf 15503532199)) (node (lf 9298010295745849426076) (lf 9150593959243499175976) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13134604257418583777316) (lf 1153049059969204328) (lf 13134604257418583777316) (lf 13134604257418583777316))) (node (node (lf 14161240211) (lf 3547567) (lf 14161240211) (lf 14161240211)) (node (lf 59927477755949) (lf 8486511163792654336024) (lf 59927477755949) (lf 59927477755949)) (node (lf 48933703852103) (lf 837765194913890350) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943787) (lf 120956211920916) (lf 16040943787) (lf 16040943787))) (node (node (lf 10404224882845128286226) (lf 3178813) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16174686377) (lf 8265006121918684200988) (lf 16174686377) (lf 16174686377)) (node (lf 1108007568553951382) (lf 9298239982621621616704) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 132507192107241) (lf 130853695766576) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 53328528793629) (lf 3482023) (lf 53328528793629) (lf 53328528793629)) (node (lf 9150449853405299277976) (lf 8855446048566051340318) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025195679) (lf 16577151002) (lf 123710025195679) (lf 123710025195679)) (node (lf 974951) (lf 1062930883168370708) (lf 974951) (lf 974951)))) (node (node (node (lf 1122439) (lf 9408965512754617893054) (lf 8781641079862801956934) (lf 1122439)) (node (lf 57727649128457) (lf 9371720692151699734552) (lf 57727649128457) (lf 57727649128457)) (node (lf 12819226783) (lf 7895990184446622285868) (lf 12819226783) (lf 12819226783)) (node (lf 9076843046387410583718) (lf 130851011411976) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 117108525670547) (lf 3162395) (lf 117108525670547) (lf 117108525670547)) (node (lf 1062952877965025444) (lf 7084261378811794538524) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14027399305) (lf 7084387492795500675124) (lf 14027399305) (lf 14027399305)) (node (lf 131957302050988) (lf 127553684439066) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 18143888236565) (lf 3293511) (lf 18143888236565) (lf 18143888236565)) (node (lf 93091568025198314593337380) (lf 9298167905236374257692) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972287513) (lf 8855473093253559795784) (lf 48933972287513) (lf 48933972287513)) (node (lf 141303419314385) (lf 129755660517446) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 106113677910169) (lf 3359103) (lf 106113677910169) (lf 106113677910169)) (node (lf 9224227824150620029082) (lf 774711501595705384) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010329693) (lf 16577511494) (lf 70925010329693) (lf 70925010329693)) (node (lf 1121531563521933496) (lf 792721501253402656) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 9740205152083657170950) (lf 70926889525313) (lf 8781713142954398154832) (lf 9740205152083657170950)) (node (lf 8560118005452542083208) (lf 9371756720948718764056) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115557105825) (lf 8486367059599694495788) (lf 106115557105825) (lf 106115557105825)) (node (lf 62129454227497) (lf 8117360100739585015816) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5838725143) (lf 3195173) (lf 5838725143) (lf 5838725143)) (node (lf 12819226795) (lf 756690506016423964) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 9298167918430513791028) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735727) (lf 140748226822176) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 121508719730843) (lf 3244381) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564857) (lf 6862945487022662680606) (lf 1564857) (lf 1564857)) (node (lf 14967070875) (lf 9372026971011221946454) (lf 14967070875) (lf 14967070875)) (node (lf 2056437) (lf 122060555403356) (lf 2056437) (lf 2056437))) (node (node (lf 15235063971) (lf 7084252369413516525592) (lf 15235063971) (lf 15235063971)) (node (lf 68723839311925) (lf 8855247895680004816936) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010280481) (lf 16577822828) (lf 70925010280481) (lf 70925010280481)) (node (lf 70926889607261) (lf 1153009474127724576) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 11678236806) (lf 141304224686305) (lf 8781713149551467921500) (lf 11678236806)) (node (lf 129205167055019) (lf 900803495069286424) (lf 129205167055019) (lf 129205167055019)) (node (lf 14228717700) (lf 8855401020266358947884) (lf 14228717700) (lf 14228717700)) (node (lf 136905372803273) (lf 8560280116893024223240) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 31338296188937) (lf 3260721) (lf 31338296188937) (lf 31338296188937)) (node (lf 11216124826914795126824) (lf 6862999529118679597084) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 121510330785941) (lf 9150620990736868098106) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129856913489) (lf 114360618450986) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805829787) (lf 3408231) (lf 10805829787) (lf 10805829787)) (node (lf 3825639449) (lf 8486285987109820284958) (lf 3825639449) (lf 3825639449)) (node (lf 139103053717661) (lf 1144046255204073572) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389599349) (lf 7305631310497920057364) (lf 8389599349) (lf 8389599349))) (node (node (lf 99517413499043) (lf 7379409281792660979736) (lf 99517413499043) (lf 99517413499043)) (node (lf 103916399599773) (lf 9371810772940340330536) (lf 103916399599773) (lf 103916399599773)) (node (lf 9445746397716005126304) (lf 1044933531249999914) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304224653501) (lf 8191291207615796346916) (lf 141304224653501) (lf 141304224653501)))))) (node (node (node (node (node (lf 155653) (lf 139104127525053) (lf 8781641061171104284708) (lf 155653)) (node (lf 810742502202319010) (lf 6346436649659320827928) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 106115557073053) (lf 8855337967672552390696) (lf 106115557073053) (lf 106115557073053)) (node (lf 15772475619) (lf 1112519963132674118) (lf 15772475619) (lf 15772475619))) (node (node (lf 1712289) (lf 9482770506747171700928) (lf 1712289) (lf 1712289)) (node (lf 1053944578930204834) (lf 9371846792941266337816) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1468220762355195910) (lf 9371954890327439704108) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1117024664621465768) (lf 9445777875628221857800) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 101715631349909) (lf 3506485) (lf 101715631349909) (lf 101715631349909)) (node (lf 11879702701) (lf 8486313007608072929308) (lf 11879702701) (lf 11879702701)) (node (lf 16443416725) (lf 9150485886046581620800) (lf 16443416725) (lf 16443416725)) (node (lf 70926084186217) (lf 129753781469226) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14966595743) (lf 3195245) (lf 14966595743) (lf 14966595743)) (node (lf 8120639513) (lf 8486313008707584557086) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232471708) (lf 9372081032898448162936) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 7852564565) (lf 9445453623052120358932) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 2483200005) (lf 141304358985967) (lf 8781695110963702595632) (lf 2483200005)) (node (lf 15503515783) (lf 6862963498122637312024) (lf 15503515783) (lf 15503515783)) (node (lf 4228341791) (lf 1116985074618499112) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777123) (lf 90169080578056) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 29139004497941) (lf 3260681) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915460059301) (lf 1035911484024848408) (lf 103915460059301) (lf 103915460059301)) (node (lf 57729259986953) (lf 8855301942174068244526) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930661) (lf 140747421515796) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 120407194837147) (lf 3350935) (lf 120407194837147) (lf 120407194837147)) (node (lf 483379) (lf 900805694092541980) (lf 483379) (lf 483379)) (node (lf 48934106603545) (lf 8855392028460266979400) (lf 48934106603545) (lf 48934106603545)) (node (lf 132507192074449) (lf 120958896275516) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 53328528777241) (lf 3375481) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638576050203) (lf 9150666011339979096094) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245099679) (lf 11006271524) (lf 122610245099679) (lf 122610245099679)) (node (lf 2023639) (lf 7674566195271317061658) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1368199) (lf 70927023841345) (lf 999913472794493008) (lf 1368199)) (node (lf 128104447402149) (lf 8855220865286147522584) (lf 128104447402149) (lf 128104447402149)) (node (lf 70922862567473) (lf 7379508371979579588652) (lf 70922862567473) (lf 70922862567473)) (node (lf 66527500755045) (lf 8707583853505326350344) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117110136348821) (lf 3326235) (lf 117110136348821) (lf 117110136348821)) (node (lf 61026049810471) (lf 8855148809891132719132) (lf 61026049810471) (lf 61026049810471)) (node (lf 761937) (lf 8855274923874838855732) (lf 761937) (lf 761937)) (node (lf 62129856897071) (lf 93469226123296) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 51131384569883) (lf 3260753) (lf 51131384569883) (lf 51131384569883)) (node (lf 103915996881045) (lf 8855473069064303984668) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426767385) (lf 8265105231896812109908) (lf 66526426767385) (lf 66526426767385)) (node (lf 9445818464107210014896) (lf 122059750096976) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12953329821) (lf 3506559) (lf 12953329821) (lf 12953329821)) (node (lf 35738222026797) (lf 9371720700947792756776) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010329681) (lf 1466456) (lf 70925010329681) (lf 70925010329681)) (node (lf 8523833403) (lf 8560181050895361425440) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11342520453) (lf 70926084087873) (lf 1071977664975962200) (lf 11342520453)) (node (lf 10994520702001000833058) (lf 9150422813661565763608) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 141300197630113) (lf 7896107278036934131756) (lf 141300197630113) (lf 141300197630113)) (node (lf 66528037642281) (lf 936823495189987336) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10671546515) (lf 3162411) (lf 10671546515) (lf 10671546515)) (node (lf 8781505959783715651750) (lf 6862963500321660567580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698602707) (lf 8265006138411358617658) (lf 14698602707) (lf 14698602707)) (node (lf 1144046262788374758) (lf 114360215797796) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 846764701413228692) (lf 3277151) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1466535) (lf 8486258965512056012830) (lf 1466535) (lf 1466535)) (node (lf 68725987057693) (lf 9150621011627589025888) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023651) (lf 127558247841886) (lf 2023651) (lf 2023651))) (node (node (lf 24741763391523) (lf 702645111464624152) (lf 24741763391523) (lf 24741763391523)) (node (lf 68723570810925) (lf 8486340035802906968104) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025212065) (lf 936847138716516372) (lf 123710025212065) (lf 123710025212065)) (node (lf 114852675792889672658419772) (lf 9445732852826087604256) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 286739) (lf 9445872513899808129212) (lf 999892582073565226) (lf 286739)) (node (lf 810742502202318980) (lf 7084306412609045069848) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 139100905971885) (lf 8265105207707556298792) (lf 139100905971885) (lf 139100905971885)) (node (lf 59930430972003) (lf 999913478498795600) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 1812111379) (lf 9482761497348356702400) (lf 1812111379) (lf 1812111379)) (node (lf 33538393350187) (lf 9150539907251877609496) (lf 33538393350187) (lf 33538393350187)) (node (lf 127008023044231) (lf 9298276000423524368428) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117024664621220008) (lf 90169885884436) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 828746454143238280) (lf 3424567) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16174686383) (lf 7084387479601361141788) (lf 16174686383) (lf 16174686383)) (node (lf 52232775720983) (lf 8855446067257749012544) (lf 52232775720983) (lf 52232775720983)) (node (lf 70926084186161) (lf 108863462883376) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14966579355) (lf 3285391) (lf 14966579355) (lf 14966579355)) (node (lf 16711622837) (lf 8486340030305348829214) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701855) (lf 806234502379896840) (lf 69825498701855) (lf 69825498701855)) (node (lf 16712114389) (lf 8781496937186935144468) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 11074183301) (lf 141304358756543) (lf 936857580050448454) (lf 11074183301)) (node (lf 22542605918217) (lf 7895981166252251250712) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575611) (lf 9150666016837537234984) (lf 12953575611) (lf 12953575611)) (node (lf 128108608413863) (lf 108860778528776) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 83417800140907063963435012) (lf 3178773) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 130304007577765) (lf 9150620972045170425880) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745161) (lf 9298167915131978907694) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693613) (lf 96767358402586) (lf 7315693613) (lf 7315693613))) (node (node (lf 120409073868947) (lf 3473729) (lf 120409073868947) (lf 120409073868947)) (node (lf 1532083) (lf 8265105201110486532124) (lf 1532083) (lf 1532083)) (node (lf 66526426882121) (lf 8855446071655795523656) (lf 66526426882121) (lf 66526426882121)) (node (lf 132507191877809) (lf 130854501072956) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10625756950164884652056) (lf 3539321) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 105016045559963) (lf 6641602578033813061672) (lf 105016045559963) (lf 105016045559963)) (node (lf 1008928926708973726) (lf 12013879338) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 113643749955258445950943288) (lf 9445624763136495632410) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1122313) (lf 70927023743073) (lf 9445723872015111913552) (lf 1122313)) (node (lf 128104984289445) (lf 7896017195049270280216) (lf 128104984289445) (lf 128104984289445)) (node (lf 96718788228421268288241696) (lf 7084387488397454164012) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129454243913) (lf 738665111585325064) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7822230218758660702340) (lf 3522847) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702699) (lf 6420223628153316507676) (lf 11879702699) (lf 11879702699)) (node (lf 7584096337) (lf 7822284277342989189172) (lf 7584096337) (lf 7584096337)) (node (lf 1648379043718676526) (lf 114359947362336) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 51131384569877) (lf 3408215) (lf 51131384569877) (lf 51131384569877)) (node (lf 9002857885867424759972) (lf 9372026939125384740892) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103972048137830297449857048) (lf 9150666041026793046100) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 9445818463007429755056) (lf 140751448047696) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 15101075617) (lf 3342721) (lf 15101075617) (lf 15101075617)) (node (lf 33539064504349) (lf 8264925063722461151272) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010313305) (lf 14899634270) (lf 70925010313305) (lf 70925010313305)) (node (lf 16980598971) (lf 8560226086891635212320) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13490135177) (lf 141304359002353) (lf 1153043558988234840) (lf 13490135177)) (node (lf 96218878664867) (lf 8265006119719660945432) (lf 96218878664867) (lf 96218878664867)) (node (lf 9445602264933595480224) (lf 9150485875051465343020) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 108807751488355205353373736) (lf 8707800026287440527368) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7895918115861830975622) (lf 3326251) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416622121) (lf 774704904525938716) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 1008908577824047162) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983726) (lf 127554355527716) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 990895282853224596) (lf 3514795) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 2023615) (lf 6420241643651337650206) (lf 2023615) (lf 2023615)) (node (lf 123709890977949) (lf 9372026976508780085344) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056403) (lf 129757942218856) (lf 2056403) (lf 2056403))) (node (node (lf 55528894308389) (lf 9297861658262689251352) (lf 55528894308389) (lf 55528894308389)) (node (lf 95509714830349899516968988) (lf 7822284270745919422504) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 141302345474257) (lf 936836688792412192) (lf 141302345474257) (lf 141302345474257)) (node (lf 139105067180253) (lf 792723700276658212) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 1335429) (lf 70927023824991) (lf 8560226095687728234544) (lf 1335429)) (node (lf 11342766243) (lf 8264898033328603856920) (lf 11342766243) (lf 11342766243)) (node (lf 9298023808194401697964) (lf 1008898682219397160) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13134604257418583777378) (lf 1112519963803762768) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 10403094675) (lf 3227907) (lf 10403094675) (lf 10403094675)) (node (lf 59927477723179) (lf 9150548914451132366872) (lf 59927477723179) (lf 59927477723179)) (node (lf 1035945575462789254) (lf 8486313017503677579310) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15906726059) (lf 108861583835156) (lf 15906726059) (lf 15906726059))) (node (node (lf 32437673631771) (lf 3359035) (lf 32437673631771) (lf 32437673631771)) (node (lf 16174686381) (lf 8855274910680699322396) (lf 16174686381) (lf 16174686381)) (node (lf 118211661586583) (lf 1080969471202197568) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926083956785) (lf 122057602613296) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1318945) (lf 3408241) (lf 1318945) (lf 1318945)) (node (lf 12416524441) (lf 8855337962174994251806) (lf 12416524441) (lf 12416524441)) (node (lf 1576329145255452702) (lf 1062947927477813256) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 16443416757) (lf 8781587009179482718228) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1543577607) (lf 9445881521099734106302) (lf 8781587036667273412678) (lf 1543577607)) (node (lf 31338833158153) (lf 8855211858086892765208) (lf 31338833158153) (lf 31338833158153)) (node (lf 12819325103) (lf 9372080988917983051816) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 122054918258696) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 83418980840616371656237060) (lf 3293461) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1062946280693907620) (lf 9372080980121890029592) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128107132035271) (lf 9150666020136072118318) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127639725) (lf 10335485978) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 981886983818403986) (lf 3211591) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 33538930286613) (lf 8486511165991677591580) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526963769429) (lf 1035937872303915080) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303419347153) (lf 120959567364166) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 88521357631641) (lf 3416479) (lf 88521357631641) (lf 88521357631641)) (node (lf 105015911211163) (lf 7822194198753371848744) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 12617932860) (lf 1843297) (lf 1843297)) (node (lf 1153058410315284712) (lf 8707628902695739670560) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 9740205143286557491204) (lf 70926889590881) (lf 8707908152260916215888) (lf 9740205143286557491204)) (node (lf 6789194545579406164104) (lf 8855247886883911794712) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 141300197744817) (lf 7379562415175108132908) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731273269289) (lf 9445498652451324379144) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 2080579607) (lf 3277089) (lf 2080579607) (lf 2080579607)) (node (lf 131404458762415) (lf 7379454319987958022172) (lf 131404458762415) (lf 131404458762415)) (node (lf 16174948553) (lf 9298059832039456702516) (lf 16174948553) (lf 16174948553)) (node (lf 132507192090799) (lf 127554087092256) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 121506840682651) (lf 3277145) (lf 121506840682651) (lf 121506840682651)) (node (lf 466983) (lf 6346436652957855711262) (lf 466983) (lf 466983)) (node (lf 14832853147) (lf 1080981565830103126) (lf 14832853147) (lf 14832853147)) (node (lf 811091) (lf 15838576728) (lf 811091) (lf 811091))) (node (node (lf 2886000675) (lf 6420169582758764707864) (lf 2886000675) (lf 2886000675)) (node (lf 68723570860061) (lf 6862999535715749363752) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010313249) (lf 15838576691) (lf 70925010313249) (lf 70925010313249)) (node (lf 16846250171) (lf 999887084515426336) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1302663) (lf 141304358904001) (lf 8707908158857985982556) (lf 1302663)) (node (lf 129205167038635) (lf 9371810764144247308312) (lf 129205167038635) (lf 129205167038635)) (node (lf 1736904) (lf 8855392013067104190508) (lf 1736904) (lf 1736904)) (node (lf 136904835915977) (lf 1044909887320686600) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 18143619751945) (lf 3178801) (lf 18143619751945) (lf 18143619751945)) (node (lf 62126769446957) (lf 7084333436405832597532) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400632852) (lf 9371954898024021098554) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946257) (lf 96768432144426) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 86441664369572614550798358) (lf 3424613) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9076653869361316282518) (lf 9371720695450234617886) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218709) (lf 1080990361923141732) (lf 139103322218709) (lf 139103322218709)) (node (lf 1728691) (lf 140753327095916) (lf 1728691) (lf 1728691))) (node (node (lf 88255274414894044026257412) (lf 6641539518842936737816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 103916399665325) (lf 8855301938875533361192) (lf 103916399665325) (lf 103916399665325)) (node (lf 1153045214564942032) (lf 936847139790258212) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224719069) (lf 7674737337554715590692) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 89070240841860) (lf 69826438225983) (lf 8560280138883256778800) (lf 89070240841860)) (node (lf 11745419427) (lf 9150341748868272947224) (lf 11745419427) (lf 11745419427)) (node (lf 9298023808193998979228) (lf 9298167911833444024360) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892455) (lf 1153057309863182440) (lf 1892455) (lf 1892455))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 59927477723173) (lf 8855446045267516456984) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874311) (lf 8855274920576303972398) (lf 57729796874311) (lf 57729796874311)) (node (lf 15772442795) (lf 122055723565076) (lf 15772442795) (lf 15772442795))) (node (node (lf 1270031589472165906) (lf 3195197) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 16174817457) (lf 8486367050803601473564) (lf 16174817457) (lf 16174817457)) (node (lf 1108003719927611542) (lf 9372026958916594040896) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303419363565) (lf 140749300564016) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 35736342749209) (lf 3539313) (lf 35736342749209) (lf 35736342749209)) (node (lf 1531963) (lf 9371954882630858309662) (lf 1531963) (lf 1531963)) (node (lf 140202833862871) (lf 10737836064) (lf 140202833862871) (lf 140202833862871)) (node (lf 974935) (lf 1071938082557329428) (lf 974935) (lf 974935)))) (node (node (node (lf 10134560903) (lf 2105473) (lf 9445723866517553774662) (lf 10134560903)) (node (lf 57728185999369) (lf 6641611576436974796824) (lf 57728185999369) (lf 57728185999369)) (node (lf 17114325167) (lf 8264925065921484406828) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266164902) (lf 140746616209416) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136283283) (lf 3195163) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 7895918118056491204636) (lf 1433647) (lf 1433647)) (node (lf 15638012041) (lf 7379535397975390371892) (lf 15638012041) (lf 15638012041)) (node (lf 1135039063399415980) (lf 129752707727386) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 33537319477275) (lf 3342663) (lf 33537319477275) (lf 33537319477275)) (node (lf 93091568025198314593337364) (lf 9371954881531346681884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526426865689) (lf 9150620998433449492552) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303419314353) (lf 130855172161606) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12953329823) (lf 3383707) (lf 12953329823) (lf 12953329823)) (node (lf 9224218816401005428890) (lf 8486276985408123666472) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690051105) (lf 13959299123) (lf 53332690051105) (lf 53332690051105)) (node (lf 1153058410315186360) (lf 8560081971703559094304) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 9740205152083657170948) (lf 70926889394241) (lf 9445795929609149972560) (lf 9740205152083657170948)) (node (lf 8560118009301034123400) (lf 7379535382582227583000) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 141300197728433) (lf 8855301941074556616748) (lf 141300197728433) (lf 141300197728433)) (node (lf 66527500738633) (lf 8560136001704948105224) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10268893331) (lf 3227941) (lf 10268893331) (lf 10268893331)) (node (lf 131404458746027) (lf 8486258964412544385052) (lf 131404458746027) (lf 131404458746027)) (node (lf 5839151123) (lf 9371954894725486215220) (lf 5839151123) (lf 5839151123)) (node (lf 140203773485287) (lf 93469494558756) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 103914654638229) (lf 3293533) (lf 103914654638229) (lf 103914654638229)) (node (lf 1515687) (lf 7084306415907579953182) (lf 1515687) (lf 1515687)) (node (lf 14698569883) (lf 1080987063388242016) (lf 14698569883) (lf 14698569883)) (node (lf 2007267) (lf 127558113624156) (lf 2007267) (lf 2007267))) (node (node (lf 11476983971) (lf 7379400274593406222360) (lf 11476983971) (lf 11476983971)) (node (lf 35738221912093) (lf 9150395800859894513704) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010214945) (lf 15973376110) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926889492573) (lf 8191345248612301635616) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1319049) (lf 141304224555201) (lf 9445804950002544263272) (lf 1319049)) (node (lf 129205167022243) (lf 8486403077401597247512) (lf 129205167022243) (lf 129205167022243)) (node (lf 1736836) (lf 9371909854331165917228) (lf 1736836) (lf 1736836)) (node (lf 136905372803241) (lf 8781641045777941495816) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 48930482233353) (lf 3309873) (lf 48930482233353) (lf 48930482233353)) (node (lf 11216124835161333678124) (lf 7084360458003596869660) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14295916693) (lf 8265042170506912530496) (lf 14295916693) (lf 14295916693)) (node (lf 62129856913457) (lf 11409227818) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 105014166282395) (lf 3457383) (lf 105014166282395) (lf 105014166282395)) (node (lf 8120639541) (lf 8855220868584682405918) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232520916) (lf 9150666050922397696102) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8121131109) (lf 7674566191972782178324) (lf 8121131109) (lf 8121131109))) (node (node (lf 99517413531813) (lf 8264852997332330070040) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100906021037) (lf 7896107275837910876200) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214564843680) (lf 936847140595564592) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304224522429) (lf 8781587017975575740452) (lf 141304224522429) (lf 141304224522429)))))) (node (node (node (node (node (lf 286725) (lf 9445872513900345131228) (lf 9445732855025110859812) (lf 286725)) (node (lf 774711505958748292) (lf 6420223625954293252120) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 139101174472877) (lf 9150485872852442087464) (lf 139101174472877) (lf 139101174472877)) (node (lf 15504007331) (lf 1153057307581481030) (lf 15504007331) (lf 15504007331))) (node (node (lf 1712305) (lf 9482770506747171569856) (lf 1712305) (lf 1712305)) (node (lf 1053944579064422562) (lf 7896161310237346398232) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1468229558448218118) (lf 9150666019036560490540) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1080992019110232232) (lf 9445804897225986129928) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 6789122479188201341064) (lf 3522869) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11879702697) (lf 8855247889082935050268) (lf 11879702697) (lf 11879702697)) (node (lf 1098999269653364884) (lf 8855392024062220468288) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129722695761) (lf 130853293113386) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 122608365609119) (lf 3162479) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953526453) (lf 8855247890182446678046) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 1466487) (lf 1826911) (lf 1826911)) (node (lf 7852564533) (lf 7674638249566820237332) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 10000343173) (lf 141304358985951) (lf 8560181066288524214332) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 7084324427007554584600) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8523341883) (lf 1134999473396416552) (lf 8523341883) (lf 8523341883)) (node (lf 128108608643271) (lf 93467615510536) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 46731190542357) (lf 3293449) (lf 46731190542357) (lf 46731190542357)) (node (lf 130303739125925) (lf 1080947480969642008) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333810761) (lf 8265042160611307880494) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129722662957) (lf 87971265249306) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 120409073885339) (lf 3375425) (lf 120409073885339) (lf 120409073885339)) (node (lf 417827) (lf 8855337961075482624028) (lf 417827) (lf 417827)) (node (lf 53332287348809) (lf 8265105225299742343240) (lf 53332287348809) (lf 53332287348809)) (node (lf 132507192074417) (lf 122058407919676) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 53330676293661) (lf 3408249) (lf 53330676293661) (lf 53330676293661)) (node (lf 94905178124558541550665770) (lf 9298239963929923944478) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202699612319) (lf 12013830180) (lf 140202699612319) (lf 140202699612319)) (node (lf 2039929) (lf 8707583863400931000346) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1630343) (lf 70927023808625) (lf 1071971067906162768) (lf 1630343)) (node (lf 97318121824393) (lf 6862999526919656341528) (lf 97318121824393) (lf 97318121824393)) (node (lf 70922862567457) (lf 8264952087519248678956) (lf 70922862567457) (lf 70922862567457)) (node (lf 57731273498697) (lf 9445453616455050592264) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 6641530511650192507012) (lf 3490077) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 61027123585067) (lf 9150296715071022415900) (lf 61027123585067) (lf 61027123585067)) (node (lf 893009) (lf 9150422829054728552500) (lf 893009) (lf 893009)) (node (lf 69826572574767) (lf 96767761055776) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 33537319477269) (lf 3293521) (lf 33537319477269) (lf 33537319477269)) (node (lf 134702859460773) (lf 9150620974244193681436) (lf 134702859460773) (lf 134702859460773)) (node (lf 103972048137830297584173128) (lf 9150548947436481200212) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 8892402629997261095088) (lf 127557308317776) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15100813469) (lf 3539327) (lf 15100813469) (lf 15100813469)) (node (lf 35738222026781) (lf 6641611585233067819048) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332689952801) (lf 2023512) (lf 53332689952801) (lf 53332689952801)) (node (lf 17114833147) (lf 9445624766435030515744) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13490004101) (lf 116061638510497148659695680) (lf 1153042459476590680) (lf 13490004101)) (node (lf 1342097980676988962) (lf 7379562404179991855128) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 7121298999747529801888) (lf 8265042159511796252716) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 62129453998121) (lf 8117504215927661133832) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14429642899) (lf 3195179) (lf 14429642899) (lf 14429642899)) (node (lf 1450033) (lf 7084324429206577840156) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 8855301948771138011194) (lf 14430134419) (lf 14430134419)) (node (lf 1080995317913796782) (lf 11006574628) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 990879889489084564) (lf 3318163) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1466519) (lf 8855193846986918133790) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441811996) (lf 9298194964217533874272) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2023635) (lf 129757271130206) (lf 2023635) (lf 2023635))) (node (node (lf 55528088969251) (lf 8486204919017992585240) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723570810909) (lf 8855274917277769089064) (lf 68723570810909) (lf 68723570810909)) (node (lf 141302345490641) (lf 1112503467102568468) (lf 141302345490641) (lf 141302345490641)) (node (lf 114852675792886373586534460) (lf 8781415881189735350308) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 1161947396767268868) (lf 9335178535360133824700) (lf 1153014971685863466) (lf 1161947396767268868)) (node (lf 3154452519) (lf 7379454317788934766616) (lf 3154452519) (lf 3154452519)) (node (lf 139100905971869) (lf 963862685945610280) (lf 139100905971869) (lf 139100905971869)) (node (lf 57731139264549) (lf 1112511167710609488) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 5570207763) (lf 3162371) (lf 5570207763) (lf 5570207763)) (node (lf 59926672416811) (lf 8265105198911463276568) (lf 59926672416811) (lf 59926672416811)) (node (lf 126458200129735) (lf 9372062976718496792620) (lf 126458200129735) (lf 126458200129735)) (node (lf 16040960235) (lf 93468420816916) (lf 16040960235) (lf 16040960235))) (node (node (lf 828750302635278472) (lf 3473719) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106114751766697) (lf 7379535384781250838556) (lf 106114751766697) (lf 106114751766697)) (node (lf 103367511432038939215151126) (lf 9150593972437638709312) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926084153425) (lf 114361021104176) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 14966579351) (lf 3309935) (lf 14966579351) (lf 14966579351)) (node (lf 12953526441) (lf 9150422816960100646942) (lf 12953526441) (lf 12953526441)) (node (lf 69825364418591) (lf 936847137911209992) (lf 69825364418591) (lf 69825364418591)) (node (lf 16712114357) (lf 7674737328758622568468) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1220741) (lf 140204578824415) (lf 8191291226307494019142) (lf 1220741)) (node (lf 26940786663433) (lf 8264916047727113371672) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575599) (lf 9298239969427482083368) (lf 12953575599) (lf 12953575599)) (node (lf 131407143526599) (lf 114358336749576) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 83418980732527781374738436) (lf 3195157) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 130304812916909) (lf 9150666008041444212760) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027399367) (lf 9371954891426951331886) (lf 14027399367) (lf 14027399367)) (node (lf 13429788193594314358828) (lf 103364428267546) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 837756402579759250) (lf 3522881) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466531) (lf 9298122869240100470812) (lf 1466531) (lf 1466531)) (node (lf 48934106505241) (lf 9150593976835685220424) (lf 48934106505241) (lf 48934106505241)) (node (lf 141303419347177) (lf 140750105870396) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10625756967207516225564) (lf 3187075) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 103916399583387) (lf 6862963506918730334248) (lf 103916399583387) (lf 103916399583387)) (node (lf 1144037465621479582) (lf 16577282090) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 113643491687329514818043960) (lf 8117504225823265783834) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 22541666164743) (lf 70927023743041) (lf 8707863116264642429008) (lf 22541666164743)) (node (lf 101716168319113) (lf 8264952076524132401176) (lf 101716168319113) (lf 101716168319113)) (node (lf 96718788228421268019740704) (lf 8264979109117012951084) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 62129454243881) (lf 8117306057544056471560) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7822230220957683957892) (lf 3178785) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 131403519221931) (lf 6641584557038233780252) (lf 131403519221931) (lf 131403519221931)) (node (lf 1513271053890756680) (lf 8265006135112823734324) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1648386740367253550) (lf 10738139168) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 85837127663781805736280084) (lf 3539287) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9002857885867424759956) (lf 9298275991627431346204) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967087323) (lf 9372026969911710318676) (lf 14967087323) (lf 14967087323)) (node (lf 958563) (lf 14764703832) (lf 958563) (lf 958563))) (node (node (lf 8265006124671624773784) (lf 5829873772398985314328) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 68723570860085) (lf 783718700850462760) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555800609) (lf 16577708126) (lf 53332555800609) (lf 53332555800609)) (node (lf 17114816747) (lf 8781587015776552484896) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13490266249) (lf 141304359002305) (lf 1153051255569743960) (lf 13490266249)) (node (lf 102816082665643) (lf 864774698050256920) (lf 102816082665643) (lf 102816082665643)) (node (lf 9445602264933327044768) (lf 9298059827641410191404) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136905372803303) (lf 8781587002582412951560) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1253401) (lf 3359023) (lf 1253401) (lf 1253401)) (node (lf 62125695688745) (lf 8855211860285916020764) (lf 62125695688745) (lf 62125695688745)) (node (lf 48933972369429) (lf 8486511182484352008250) (lf 48933972369429) (lf 48933972369429)) (node (lf 1974385) (lf 129753378816036) (lf 1974385) (lf 1974385))) (node (node (lf 1302559) (lf 3195235) (lf 1302559) (lf 1302559)) (node (lf 1368215) (lf 7379472335485979164702) (lf 1368215) (lf 1368215)) (node (lf 139103053766869) (lf 9298276029010826690656) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056371) (lf 130857453863016) (lf 2056371) (lf 2056371))) (node (node (lf 55528894341157) (lf 9371648634557661675544) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557187757) (lf 7896071247040891846696) (lf 106115557187757) (lf 106115557187757)) (node (lf 123709890896033) (lf 936836691409895456) (lf 123709890896033) (lf 123709890896033)) (node (lf 139105067180221) (lf 8117360116132747804708) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 1204359) (lf 70927023726687) (lf 8781587024572645507120) (lf 1204359)) (node (lf 11745435815) (lf 756688306993168408) (lf 11745435815) (lf 11745435815)) (node (lf 9298023808194401697948) (lf 8486511172588747358248) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13134568226422340206628) (lf 1153035865829670992) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 14161191059) (lf 3318163) (lf 14161191059) (lf 14161191059)) (node (lf 33538393350181) (lf 9371909843336049639448) (lf 33538393350181) (lf 33538393350181)) (node (lf 126458200121478) (lf 8855247898978539700270) (lf 126458200121478) (lf 126458200121478)) (node (lf 16040943843) (lf 114359142055956) (lf 16040943843) (lf 16040943843))) (node (node (lf 32437539397651) (lf 3440955) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953460905) (lf 9297996768450533867548) (lf 12953460905) (lf 12953460905)) (node (lf 122609976533143) (lf 8855473088855513284672) (lf 122609976533143) (lf 122609976533143)) (node (lf 111225898279995991730552880) (lf 127555160834096) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 18144022470681) (lf 3441009) (lf 18144022470681) (lf 18144022470681)) (node (lf 16711622825) (lf 1008893184661258270) (lf 16711622825) (lf 16711622825)) (node (lf 123710025195735) (lf 12013699092) (lf 123710025195735) (lf 123710025195735)) (node (lf 991351) (lf 990873288056700948) (lf 991351) (lf 991351)))) (node (node (node (lf 2617319431) (lf 9445881521099733975230) (lf 9445669823322025230406) (lf 2617319431)) (node (lf 57727112224777) (lf 9150359763266782461976) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819325087) (lf 7084333445201925619756) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266394310) (lf 127552476479496) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 99516071190675) (lf 3326229) (lf 99516071190675) (lf 99516071190675)) (node (lf 1062952877965025450) (lf 6198817663272125448220) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 128106595147913) (lf 9298239972726016966702) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091565) (lf 120956614574106) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 981886983952621714) (lf 3227975) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 31339638464533) (lf 8855446047466539712540) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287332377) (lf 1080973869248708680) (lf 53332287332377) (lf 53332287332377)) (node (lf 141303419347121) (lf 122059079008326) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10805829789) (lf 3441021) (lf 10805829789) (lf 10805829789)) (node (lf 7010609527555859234970) (lf 7895981175048344272936) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332690051161) (lf 16577429564) (lf 53332690051161) (lf 53332690051161)) (node (lf 9445854497302812360888) (lf 7305703374689027883040) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 9740205152082650513412) (lf 70926889590849) (lf 8781695128555888640080) (lf 9740205152082650513412)) (node (lf 8560118009301034123428) (lf 9150395792063801491480) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115557171377) (lf 7822284272944942678060) (lf 106115557171377) (lf 106115557171377)) (node (lf 66528037642341) (lf 7674638242969750470664) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5838675991) (lf 3293473) (lf 5838675991) (lf 5838675991)) (node (lf 16040468655) (lf 7822176177757792567324) (lf 16040468655) (lf 16040468655)) (node (lf 16175079633) (lf 8855446060660679245876) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735783) (lf 129753110380576) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 103914386186389) (lf 3178845) (lf 103914386186389) (lf 103914386186389)) (node (lf 93696104730989123072213014) (lf 6420223629252828135454) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070931) (lf 8855473100950141190230) (lf 14967070931) (lf 14967070931)) (node (lf 111830139851395718072385586) (lf 15972810840) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11208532131) (lf 6641530511643681980440) (lf 11208532131) (lf 11208532131)) (node (lf 35738221977645) (lf 7084360464600666636328) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010280529) (lf 15839158380) (lf 70925010280529) (lf 70925010280529)) (node (lf 16846119099) (lf 1062937480238137376) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1433735) (lf 141304224751841) (lf 8781695135152958406748) (lf 1433735)) (node (lf 102816082649251) (lf 7896107267041817853976) (lf 102816082649251) (lf 102816082649251)) (node (lf 14228717700) (lf 9150539918246993887276) (lf 14228717700) (lf 14228717700)) (node (lf 136904835915945) (lf 1062924286098604040) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 48930482233365) (lf 3211569) (lf 48930482233365) (lf 48930482233365)) (node (lf 62126769446953) (lf 8486285986010308657180) (lf 62126769446953) (lf 62126769446953)) (node (lf 12544308438262711230484) (lf 1035930175722520634) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 62129856946225) (lf 103365502009386) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10551960982613844549654) (lf 3457381) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1515577) (lf 7084333437505344225310) (lf 1515577) (lf 1515577)) (node (lf 123709890928797) (lf 1117019159478976612) (lf 123709890928797) (lf 123709890928797)) (node (lf 9224480056518695862450) (lf 140753461313646) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 95119098552483) (lf 6862900447727854010392) (lf 95119098552483) (lf 95119098552483)) (node (lf 103916399665309) (lf 9150449844055423057960) (lf 103916399665309) (lf 103916399665309)) (node (lf 1013431976714698912) (lf 846775147645337642) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 141304224719037) (lf 936838888352776228) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1089541) (lf 115457138711704186634747966) (lf 8707854091473201627184) (lf 1089541)) (node (lf 15503515811) (lf 9371702677753190219800) (lf 15503515811) (lf 15503515811)) (node (lf 4362592315) (lf 9371954888128416448552) (lf 4362592315) (lf 4362592315)) (node (lf 61029942616135) (lf 81372987424776) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1220629) (lf 3178761) (lf 1220629) (lf 1220629)) (node (lf 97318390292645) (lf 9150593950447406153752) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453641) (lf 9150422825756193669166) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846250155) (lf 127553281785876) (lf 16846250155) (lf 16846250155))) (node (node (lf 1270046982769180699) (lf 3244349) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8855301943827497320616) (lf 8855301932278463594524) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1108007568553853078) (lf 9298276011418640646208) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 132507192107217) (lf 108864268189756) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 53328528793625) (lf 3391859) (lf 53328528793625) (lf 53328528793625)) (node (lf 34638710399019) (lf 1035914782559731742) (lf 34638710399019) (lf 34638710399019)) (node (lf 123710025162911) (lf 12013797408) (lf 123710025162911) (lf 123710025162911)) (node (lf 2040055) (lf 1153002877057957908) (lf 2040055) (lf 2040055)))) (node (node (node (lf 11208302727) (lf 70927023841401) (lf 9445732873716808532038) (lf 11208302727)) (node (lf 89464347826477860678582308) (lf 6862972505321892069400) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 17114325151) (lf 8855220876281263800364) (lf 17114325151) (lf 17114325151)) (node (lf 9076870067985174806694) (lf 6051198663690790535176) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117108525703317) (lf 3244315) (lf 117108525703317) (lf 117108525703317)) (node (lf 26941189349415) (lf 8264852999531353325596) (lf 26941189349415) (lf 26941189349415)) (node (lf 1044949476249747592) (lf 8264979113515059462196) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 138554371817644) (lf 130852219371546) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 51129505521691) (lf 3178833) (lf 51129505521691) (lf 51129505521691)) (node (lf 93091568007182266614972436) (lf 1035913683048103964) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526963769417) (lf 9150666034429723279432) (lf 66526963769417) (lf 66526963769417)) (node (lf 132506789224625) (lf 140750776959046) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15100813471) (lf 3408255) (lf 15100813471) (lf 15100813471)) (node (lf 9224227823600260169882) (lf 8855211866882985787432) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690018385) (lf 13960110160) (lf 53332690018385) (lf 53332690018385)) (node (lf 2056315) (lf 8781442900588476366880) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13490004103) (lf 70926621089889) (lf 9445804936808404729936) (lf 13490004103)) (node (lf 8560118009301034107016) (lf 7896044216647034552344) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 141300197728417) (lf 9150449846254446313516) (lf 141300197728417) (lf 141300197728417)) (node (lf 66527500738601) (lf 7674737322161552801800) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10671562903) (lf 3260709) (lf 10671562903) (lf 10671562903)) (node (lf 16040452267) (lf 8855193845887406506012) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 9150620987438333214772) (lf 14430150867) (lf 14430150867)) (node (lf 131407411994799) (lf 96768029491236) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 121506840682645) (lf 3342685) (lf 121506840682645) (lf 121506840682645)) (node (lf 1515671) (lf 7379454321087469649950) (lf 1515671) (lf 1515671)) (node (lf 16846119067) (lf 1117015860944076896) (lf 16846119067) (lf 16846119067)) (node (lf 2007251) (lf 129757136912476) (lf 2007251) (lf 2007251))) (node (node (lf 15235113123) (lf 7822122132363240767512) (lf 15235113123) (lf 15235113123)) (node (lf 68723839311917) (lf 9297969753449839362088) (lf 68723839311917) (lf 68723839311917)) (node (lf 106390194929469984315408416) (lf 16577839214) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (node (lf 70926889492541) (lf 8781641058972081029152) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1450121) (lf 141303956119745) (lf 1450121) (lf 1450121)) (node (lf 837765199746654370) (lf 8855337958876459368472) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1630279) (lf 8855446056262632734764) (lf 1630279) (lf 1630279)) (node (lf 132506789159081) (lf 8560289124092278980616) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 48932092846089) (lf 3375413) (lf 48932092846089) (lf 48932092846089)) (node (lf 11216124835161333678120) (lf 7379508363183486566428) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16443482325) (lf 900825485301841984) (lf 16443482325) (lf 16443482325)) (node (lf 70926084202577) (lf 120957688315946) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 122606352326811) (lf 3539303) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362543129) (lf 6862999530218191224862) (lf 4362543129) (lf 4362543129)) (node (lf 1008927827197329564) (lf 9298276037806919712880) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8121131061) (lf 8560009907512451268628) (lf 8121131061) (lf 8121131061))) (node (node (lf 95119098552453) (lf 711652310719381528) (lf 95119098552453) (lf 95119098552453)) (node (lf 139100906021021) (lf 8265042157312772997160) (lf 139100906021021) (lf 139100906021021)) (node (lf 1153045214430625952) (lf 1112503468981616688) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 139104664527069) (lf 999889283538681892) (lf 139104664527069) (lf 139104664527069)))))) (node (node (node (node (node (lf 155655) (lf 9445872513900345131196) (lf 9445624771932588654634) (lf 155655)) (node (lf 810740302977712260) (lf 6641584554839210524696) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 139101174472861) (lf 7896161319033439420456) (lf 139101174472861) (lf 139101174472861)) (node (lf 15772442787) (lf 114361222496336) (lf 15772442787) (lf 15772442787))) (node (node (lf 114361021759624) (lf 9482770506746634698944) (lf 114361021759624) (lf 114361021759624)) (node (lf 1417261) (lf 8265096191712208519192) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 9298239971626505338924) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020816129196200) (lf 84672327663636) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 720660063086346376) (lf 3359031) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953460911) (lf 9150395794262824747036) (lf 12953460911) (lf 12953460911)) (node (lf 1761367) (lf 8265105220901695832128) (lf 1761367) (lf 1761367)) (node (lf 62129722695729) (lf 140748897910826) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671579287) (lf 3211631) (lf 10671579287) (lf 10671579287)) (node (lf 12416622761) (lf 9150395795362336374814) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701911) (lf 12013600776) (lf 69825498701911) (lf 69825498701911)) (node (lf 7852433461) (lf 792714904183635988) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 11074084997) (lf 141304358887647) (lf 990895278289256508) (lf 11074084997)) (node (lf 1384489) (lf 7379472332187444281368) (lf 1384489) (lf 1384489)) (node (lf 4228243487) (lf 8855473075661373751336) (lf 4228243487) (lf 4228243487)) (node (lf 131407277777095) (lf 96766150443016) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 46732801155093) (lf 3326217) (lf 46732801155093) (lf 46732801155093)) (node (lf 130304812884139) (lf 1116976278525476888) (lf 130304812884139) (lf 130304812884139)) (node (lf 48933703852041) (lf 8486511175887282241582) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584194605) (lf 90170288537626) (lf 7584194605) (lf 7584194605))) (node (node (lf 102815008776339) (lf 3408193) (lf 102815008776339) (lf 102815008776339)) (node (lf 417811) (lf 9150485866255372320796) (lf 417811) (lf 417811)) (node (lf 66526963769431) (lf 8855401035659521736776) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303419363537) (lf 127555966140476) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 53330676293657) (lf 3424633) (lf 53330676293657) (lf 53330676293657)) (node (lf 94905178124558541550665754) (lf 9372026940224896368670) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699579551) (lf 11006828580) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926621024345) (lf 8781388854094412939290) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 13355901063) (lf 70927023808609) (lf 1153035862406791248) (lf 13355901063)) (node (lf 128104984289447) (lf 7084360455804573614104) (lf 128104984289447) (lf 128104984289447)) (node (lf 70922862469153) (lf 8855247897879028072492) (lf 70922862469153) (lf 70922862469153)) (node (lf 57731273498665) (lf 6936714436824497684488) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7822122132367603810436) (lf 3440927) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11142328850567662002218) (lf 9371657643955939688476) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 893021) (lf 9297996781644673400884) (lf 893021) (lf 893021)) (node (lf 69826438291503) (lf 103364830920736) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 51129505521685) (lf 3342673) (lf 51129505521685) (lf 51129505521685)) (node (lf 134702322458773) (lf 9150666010240467468316) (lf 134702322458773) (lf 134702322458773)) (node (lf 103971162662587912732344344) (lf 8855446078252865290324) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9445818464107209818288) (lf 129756331606096) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12953329817) (lf 3277185) (lf 12953329817) (lf 12953329817)) (node (lf 68723839311931) (lf 6862972514117985091624) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329633) (lf 14765416540) (lf 70925010329633) (lf 70925010329633)) (node (lf 16980599019) (lf 8117504229121800667168) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 110511187370117) (lf 116061638501487749844697152) (lf 1062971565098647640) (lf 110511187370117)) (node (lf 1342104577880981547) (lf 7822284261949826400280) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 9445602264933595545776) (lf 900814490185564204) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500509225) (lf 8191291192222633558024) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14429708439) (lf 3244331) (lf 14429708439) (lf 14429708439)) (node (lf 26941189365801) (lf 7379472334386467536924) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569875) (lf 9298023806540972556346) (lf 14698569875) (lf 14698569875)) (node (lf 1144046262788374702) (lf 120957285662756) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 990895282853224602) (lf 3342687) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564839) (lf 9150341752166807830558) (lf 1564839) (lf 1564839)) (node (lf 123709890978005) (lf 9150666047623862812768) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023603) (lf 130856782774366) (lf 2023603) (lf 2023603))) (node (node (lf 29140078338083) (lf 8855139800492854706200) (lf 29140078338083) (lf 29140078338083)) (node (lf 68723570745373) (lf 9150422822457658785832) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025113761) (lf 98416223518740) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304224768237) (lf 7305703376888051138596) (lf 141304224768237) (lf 141304224768237))))) (node (node (node (node (lf 1106053) (lf 9445872510601273245884) (lf 8560181059691454447664) (lf 1106053)) (node (lf 6912548903) (lf 7822176175558769311768) (lf 6912548903) (lf 6912548903)) (node (lf 139100905906333) (lf 8486466136592473571368) (lf 139100905906333) (lf 139100905906333)) (node (lf 59930430971941) (lf 1044949474772582480) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 82814444134824463330082835) (lf 3195139) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 33538124898341) (lf 963853889852588056) (lf 33538124898341) (lf 33538124898341)) (node (lf 117661167575174) (lf 9372080991117006307372) (lf 117661167575174) (lf 117661167575174)) (node (lf 15906726115) (lf 96766955749396) (lf 15906726115) (lf 15906726115))) (node (node (lf 828750302635262088) (lf 3506487) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11879686313) (lf 8264979100320919928860) (lf 11879686313) (lf 11879686313)) (node (lf 122609976631495) (lf 9298167925027583557696) (lf 122609976631495) (lf 122609976631495)) (node (lf 70926084153393) (lf 11811881008) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 14966841503) (lf 3342703) (lf 14966841503) (lf 14966841503)) (node (lf 12953526425) (lf 8265006123018195828766) (lf 12953526425) (lf 12953526425)) (node (lf 1576329145255452758) (lf 1044933528968298504) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 16980549845) (lf 936830092259754004) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1351813) (lf 140203773386943) (lf 8560226107782356140102) (lf 1351813)) (node (lf 26940786647049) (lf 774702705502683160) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575583) (lf 9372026945722454507560) (lf 12953575583) (lf 12953575583)) (node (lf 131407143526567) (lf 9127526408) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 83418980840616371656237074) (lf 3227925) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 130304812884133) (lf 9298239960631389061144) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638012103) (lf 1035923578652753966) (lf 15638012103) (lf 15638012103)) (node (lf 139104396091627) (lf 108861986488346) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 981871590655615122) (lf 3547567) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1466515) (lf 9371909845535072895004) (lf 1466515) (lf 1466515)) (node (lf 66526426882073) (lf 9298167929425630068808) (lf 66526426882073) (lf 66526426882073)) (node (lf 132507057856721) (lf 114362497499206) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10625756967207516225560) (lf 3219847) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 138001394393259) (lf 7084324435803647606824) (lf 138001394393259) (lf 138001394393259)) (node (lf 1144037465621446814) (lf 12013928496) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141303956283625) (lf 1153006175592841242) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 40134926082057) (lf 70927023611969) (lf 8781650092559614853200) (lf 40134926082057)) (node (lf 128105521160357) (lf 810731502521712664) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115691421873) (lf 8855274919476792344620) (lf 106115691421873) (lf 106115691421873)) (node (lf 66527500755017) (lf 8781388844198808289288) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7822230220957885309060) (lf 3211553) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702695) (lf 6862945485923151052828) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353737) (lf 9298023803242437673012) (lf 132506252353737) (lf 132506252353737)) (node (lf 13503584177088541540398) (lf 120957017227296) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 88521223397525) (lf 3178841) (lf 88521223397525) (lf 88521223397525)) (node (lf 9002839869819446395028) (lf 9372062967922403770396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853203) (lf 8855446079352376918102) (lf 14832853203) (lf 14832853203)) (node (lf 958547) (lf 14898937944) (lf 958547) (lf 958547))) (node (node (lf 1335331) (lf 6198808653873847435288) (lf 1335331) (lf 1335331)) (node (lf 33539064438813) (lf 8855220874082240544808) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010313297) (lf 15570722920) (lf 70925010313297) (lf 70925010313297)) (node (lf 17114816731) (lf 9445669802431304302624) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 110512261243017) (lf 141304358969569) (lf 1153052355081388120) (lf 110512261243017)) (node (lf 129204361732267) (lf 8855301930079440338968) (lf 129204361732267) (lf 129204361732267)) (node (lf 9445602263833815416992) (lf 9371846803936382615596) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132506789404873) (lf 9445669789237164769288) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 18143619768341) (lf 3440943) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446959) (lf 9150359765465805717532) (lf 62126769446959) (lf 62126769446959)) (node (lf 51133264076821) (lf 8855446063959214129210) (lf 51133264076821) (lf 51133264076821)) (node (lf 62129856946281) (lf 130852890460196) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 52229017165851) (lf 3375461) (lf 52229017165851) (lf 52229017165851)) (node (lf 2023591) (lf 7895981169550786134046) (lf 2023591) (lf 2023591)) (node (lf 121510733455517) (lf 9372063005305799114848) (lf 121510733455517) (lf 121510733455517)) (node (lf 1859795) (lf 140753058660456) (lf 1859795) (lf 1859795))) (node (node (lf 88253503491431971867082756) (lf 6198817661073102192664) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557187741) (lf 8265006128515753967656) (lf 106115557187741) (lf 106115557187741)) (node (lf 141302345474209) (lf 1044933530578911264) (lf 141302345474209) (lf 141302345474209)) (node (lf 139105067049149) (lf 8191147092427720228900) (lf 139105067049149) (lf 139105067049149))))) (node (node (node (node (lf 1335431) (lf 70927023595583) (lf 999895880608448560) (lf 1335431)) (node (lf 11342766215) (lf 8486258962213521129496) (lf 11342766215) (lf 11342766215)) (node (lf 9298023808194401632412) (lf 8855446054063609479208) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13134604255219359170596) (lf 1071984262045827123) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 10403111059) (lf 3326211) (lf 10403111059) (lf 10403111059)) (node (lf 59926672416805) (lf 1008889886126374936) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 8264979110216524578862) (lf 1646665) (lf 1646665)) (node (lf 16846282987) (lf 9932832788) (lf 16846282987) (lf 16846282987))) (node (node (lf 32437673615379) (lf 3522875) (lf 32437673615379) (lf 32437673615379)) (node (lf 132504104607913) (lf 7822284264148849655836) (lf 132504104607913) (lf 132504104607913)) (node (lf 1108007568553951430) (lf 9150666030031676768320) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 111225898279994892218925104) (lf 129754184122416) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 35736342749213) (lf 3457393) (lf 35736342749213) (lf 35736342749213)) (node (lf 16711622809) (lf 8486511167091189219358) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862875) (lf 12013748250) (lf 140202833862875) (lf 140202833862875)) (node (lf 1040503) (lf 1044916484390453268) (lf 1040503) (lf 1040503)))) (node (node (node (lf 4764803079) (lf 9445881518900173848766) (lf 8560280150977884684358) (lf 4764803079)) (node (lf 31339370061833) (lf 9297933715856727310360) (lf 31339370061833) (lf 31339370061833)) (node (lf 17114325179) (lf 7379481350381815316524) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394278) (lf 129751499767816) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 99516339626131) (lf 3408153) (lf 99516339626131) (lf 99516339626131)) (node (lf 1062952877763674276) (lf 6862900449926877265948) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15638077641) (lf 9372026949020989390894) (lf 15638077641) (lf 15638077641)) (node (lf 138554573168874) (lf 122056126218266) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1286173) (lf 3260743) (lf 1286173) (lf 1286173)) (node (lf 33538661720085) (lf 9150593952646429409308) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426865737) (lf 1117002666804543560) (lf 66526426865737) (lf 66526426865737)) (node (lf 132507057660081) (lf 127556637229126) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805829785) (lf 3539325) (lf 10805829785) (lf 10805829785)) (node (lf 9224227824150620029098) (lf 8264916056523206393896) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690051153) (lf 13289021510) (lf 53332690051153) (lf 53332690051153)) (node (lf 1153058410315284664) (lf 7674638256163890004000) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 79791760605869319544422404) (lf 70926889525345) (lf 9445777915210640457808) (lf 79791760605869319544422404)) (node (lf 8560081976655523119240) (lf 9297969744653746339864) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115557171361) (lf 8265006130714777223212) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129454227529) (lf 792708307113869320) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5838659603) (lf 3326241) (lf 5838659603) (lf 5838659603)) (node (lf 11745452199) (lf 8264898035527627112476) (lf 11745452199) (lf 11745452199)) (node (lf 131956429430984) (lf 9150593965840568942644) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192058031) (lf 130852622024736) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 121506572230805) (lf 3195229) (lf 121506572230805) (lf 121506572230805)) (node (lf 1515699) (lf 6641584558137745408030) (lf 1515699) (lf 1515699)) (node (lf 16846151899) (lf 9150666042126304673878) (lf 16846151899) (lf 16846151899)) (node (lf 2023669) (lf 17180917848) (lf 2023669) (lf 2023669))) (node (node (lf 11476967587) (lf 6862891440528599253016) (lf 11476967587) (lf 11476967587)) (node (lf 35738221977629) (lf 8486313014205142695976) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332287299617) (lf 15838666860) (lf 53332287299617) (lf 53332287299617)) (node (lf 2072701) (lf 1071944679627096096) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1433759) (lf 141304224751809) (lf 9445777921807710224476) (lf 1433759)) (node (lf 129204361715875) (lf 8265042148516679974936) (lf 129204361715875) (lf 129204361715875)) (node (lf 1638532) (lf 8265105209906579554348) (lf 1638532) (lf 1638532)) (node (lf 128108608430249) (lf 1071931485487562760) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 48929945329673) (lf 3244337) (lf 48929945329673) (lf 48929945329673)) (node (lf 91882494649641645491191848) (lf 8855220867485170778140) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14832804051) (lf 1116994970223149114) (lf 14832804051) (lf 14832804051)) (node (lf 70926084202601) (lf 108863060230186) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 88521357615255) (lf 3359079) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362543157) (lf 8264925058224903012382) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218653) (lf 1117024657037197412) (lf 139103322218653) (lf 139103322218653)) (node (lf 2007157) (lf 6493974571253223391252) (lf 2007157) (lf 2007157))) (node (node (lf 99517145063587) (lf 7084261376612771282968) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100906021045) (lf 9298023796645367906344) (lf 139100906021045) (lf 139100906021045)) (node (lf 1153045214564941984) (lf 936847140192911402) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224653533) (lf 8117504231320823922724) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1409359877) (lf 115457138711704186634616894) (lf 8781641067768174051376) (lf 1409359877)) (node (lf 11745419399) (lf 6420241640352802766872) (lf 11745419399) (lf 11745419399)) (node (lf 4362592303) (lf 1035920280117870632) (lf 4362592303) (lf 4362592303)) (node (lf 61029808136231) (lf 84671522357256) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 29139004465171) (lf 3211529) (lf 29139004465171) (lf 29139004465171)) (node (lf 103915728511147) (lf 9298167903037351002136) (lf 103915728511147) (lf 103915728511147)) (node (lf 57730333745223) (lf 7822284274044454305838) (lf 57730333745223) (lf 57730333745223)) (node (lf 9224444023324234498218) (lf 129752305074196) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1270046982634954770) (lf 3309885) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1466419) (lf 9298023790048298139676) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 9372062987713613070400) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507192107185) (lf 114361826410556) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 53330676293663) (lf 3539315) (lf 53330676293663) (lf 53330676293663)) (node (lf 33539064422427) (lf 1116979577060360222) (lf 33539064422427) (lf 33539064422427)) (node (lf 140202833862815) (lf 10738393120) (lf 140202833862815) (lf 140202833862815)) (node (lf 2089207) (lf 8781641052375011262484) (lf 2089207) (lf 2089207)))) (node (node (node (lf 13355786375) (lf 70927023841393) (lf 9445777909713082318918) (lf 13355786375)) (node (lf 97318121824421) (lf 7379481339386699038744) (lf 97318121824421) (lf 97318121824421)) (node (lf 1581121) (lf 6862999537914772619308) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 7674512142180183867400) (lf 1908841) (lf 1908841))) (node (node (lf 99516071190661) (lf 3277083) (lf 99516071190661) (lf 99516071190661)) (node (lf 34637904994347) (lf 711654509742637084) (lf 34637904994347) (lf 34637904994347)) (node (lf 1925339) (lf 837768493448773684) (lf 1925339) (lf 1925339)) (node (lf 138554573168812) (lf 140747824168986) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 33537051025429) (lf 3211601) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916265447589) (lf 1080949679992897564) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287234073) (lf 9298239987019668127816) (lf 53332287234073) (lf 53332287234073)) (node (lf 141303419117745) (lf 13959364688) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805813401) (lf 3441023) (lf 10805813401) (lf 10805813401)) (node (lf 1548349) (lf 9150359772062875484200) (lf 1548349) (lf 1548349)) (node (lf 70925010329689) (lf 13959618640) (lf 70925010329689) (lf 70925010329689)) (node (lf 8523849851) (lf 8560136014899087638560) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 92919001325703) (lf 70926621089857) (lf 999920069864292440) (lf 92919001325703)) (node (lf 1400875) (lf 837753100285984792) (lf 1400875) (lf 1400875)) (node (lf 141300197695665) (lf 9298023798844391161900) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731139051561) (lf 891787498916200456) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10268893319) (lf 3309861) (lf 10268893319) (lf 10268893319)) (node (lf 16040452263) (lf 9150341751067296202780) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 9150666023434607001652) (lf 14698586323) (lf 14698586323)) (node (lf 140203773485231) (lf 103365099356196) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 121508719763613) (lf 3162463) (lf 121508719763613) (lf 121508719763613)) (node (lf 2023609) (lf 8264898036627138740254) (lf 2023609) (lf 2023609)) (node (lf 9224371956933029675162) (lf 1144037459110953056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2007219) (lf 130856648556636) (lf 2007219) (lf 2007219))) (node (node (lf 8338730055520019054755) (lf 7895909108658213191704) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723839311901) (lf 8264979106917989695528) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025212113) (lf 17181335680) (lf 123710025212113) (lf 123710025212113)) (node (lf 70926889361469) (lf 9445723845626832846880) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1712265) (lf 141303419248833) (lf 1712265) (lf 1712265)) (node (lf 1053937981860438178) (lf 9150485864056349065240) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 56630687899719) (lf 9150593961442522431532) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835670185) (lf 8781650052977196253192) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 84628054252200188107210772) (lf 3391797) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11216124835161333661736) (lf 7896017197248293535772) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14832803989) (lf 8486403099391829803072) (lf 14832803989) (lf 14832803989)) (node (lf 70926084202545) (lf 122057199960106) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10805829783) (lf 3228009) (lf 10805829783) (lf 10805829783)) (node (lf 8120705081) (lf 8264952079822667284510) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232520860) (lf 9372063014101892137072) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8389566565) (lf 8707583860102396117012) (lf 8389566565) (lf 8389566565))) (node (node (lf 99517413499013) (lf 8486213926217247342616) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557138605) (lf 900812291162308648) (lf 106115557138605) (lf 106115557138605)) (node (lf 6913040483) (lf 936857586157355078) (lf 6913040483) (lf 6913040483)) (node (lf 139104664527037) (lf 1071946878650351652) (lf 139104664527037) (lf 139104664527037)))))))
set_option maxRecDepth 524288 in
private def p34598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47de41482e10dcd47d644f8052a3e70e3c8e2810487730cac21a83b8a3e303ec02951efa3de04ec0a48eb4a3df3b3c0a18ea4a2531e8c89451ed86560ee27d9c39f1f65146e3d1851a917322e405689ad115547ae34e8774a3cf1c848f351e98f620dca8f3c7b11105479611c90b8a3c70ae415a82dd23c31a648b1499d933a1d528efc6990dcd477600b8204a3470b7434c91a2919325ac46451db82763ac28ecc6df0981475e25d914ea3ab262c45151d389aa134468051d18472473e07d8058a39b170407d81aaa39702b48e4c89f115b26bc456405b913e015a02cc05b000201628e3c4b7236147161b48464a37f46fc2bd51c389fa13dc8d451c1887a20d28dfc4fd237b13dc8d5512b8f4644aa8ddc72309ad46e64d088ae92d3269c4b451b783ae081a8dac69b098146ce34e869b0ee946c639c84d6835306a48d7c8b9135a233289bc54d226d46b64a388d79246235a8d5c4c123531a5c34a8774a34f060c3fa51a5888206b28d1c285002e01e28d0c20706820dca87dc2b515c9252687d8948a33f022c055510b8a9a45f488585aca33b077414247f58bd21fd28cdc82f0b5946663939197904e1b9a8cac5710981464e3c78774a3231f2c1db518f8b8203ec0d8518d83ae08028c5c39f07d1462647a891b935e246a8c3c38f08c946164c588d291c7238c4d688f292af26bc4ab51838d3213028c0c54d0b5945fe01c8086a2fb153441385e10b5945ee16e869921c145e63c78806a2ef024c40751758d320a128b9c09322e31564097516f91f625128b6c7a30f3e16c28b5c7a30f3e16a28b4c3630ee218da45fc98b117d459e0eb82b8a2cb1ca4373516383ae0a123fac8270b591fa63f487f50ee9458601f84b10921457e15181d704094576197832d0035456e8a58078a2b33d642e48f4ea2af189c2578490a2ab222c36c888491f7259447d5153830616aa8a8d15122a616f42e49070a2a7454482585b520a145462df85d50b9641228a7c02d09fe11d28a6c6930981452e0bf818106e545260148476a28f083c0fe5145872604328a1c4bf0b55450636884c0a27f039428c50f78f3e10dc87b48358f3e20d21dac3fb0f96201a1a5c32b07e60d341a583b5005607e489ec093003544ee1ca825aa26b0cac89a513989f61dd289bc5e30afd44d621a83b4a26710c423347b78f3a1eda887c0551143268445047bb8f3a1eea4dcd10f1371260e4d78982a1471e748514927924e0cea898c39721450e9e1918113074d44be1b4846ca25b070c235512b81ce44a626e851aa24f257c4d6893c925b24b449789b6922726ec48951258f3e19c436a825ca247086431c5121934a0cea87ac79d072a43d288fc7130e161bfc82c511d8f3a43d2864c3230846044c3ca838301a6432288dc42f08d944163ca837b220944663b58808a22f10ec3724317871a10c418b8466a22b1e441a750c982e60d5486488c6920b052c75a48999132241219dc3210675444e3cf87c5106144461948401070a1e441a6490786aa1eb4483910f9376268a494c929134f26a44d3435186520d42886c4d30e95442e3e28806a2130ca41c2834ca20f1e7c2188832a20b1eb419c89a591fe2692881c1411d4944063c88808a1ff2264496497b933225ea87ec79d0f1a0e2c3da50f9a1f203fa87dc9b3116d43e647f88b6924f249c47fc9b311fd43de3e888349137226c483835492ef26ec4bb50f58f121ed24cbc999132d43ce3e28774a1e303ac1b950ef86561e7c3e88774a1db0ca41a5434f86520d3a875c15f100d43a677990e785223c5a1d2c323074943963e28832a1c71a4c870c1d704fd437e51a853314514376070810a844b075411248b1931622c2407c553025d0d2619483489017203c3ac880aa1b70cac3e583baa1af1e8c07084dd0a3142fe19583b4a13b1e7486b4a6d94de29b43518a7097eb1e3c406444d883e11341aa909d12492fb63ce90be97d71e8410e86050c6d11be5fa8bed0a422faa087c7590ed61412083c10f06ba041a235c46f06b211aa86ccbf917de211c5fa50d7872a1e2c3dc50d59a2235ac42f8d6ea1a7345c6be88431afd26061c9825a88a7117c2298372912b22544c050d1871a096c867c36708cd43361c887baa19730643ce8a1321823062477c2c906aa23bc864c9a91215431e3ce83950f75430e8618369106d23c64cc88f0a18b209c2f286e7097e16a2861c79f0a321dac418425d843218ea12bc25706b6097285ec3950f712a2e85e8a8b1526147c54e50c1872e1eea85fc3970f7142f65428a8d0a422a1a542c5270a662a1285dc0e70b4e10f428c876b106942e625190a6a16f26b447148e5859a1b92448c89111ca099285ac4df0ee942ce010823500a923a644a88e8a1631a3426048df92ca237a857c5550ee942b638e868d0d7142ae4d788e4a153156426050a7806e0152852c2c104c9428e3c487b6926326b449850a191b226bc44f509f86aa23f484ec9bb120d426e3138490a133004c23b5097935a22e246dc9a111b542563d0821906e5424e21b87d1077142461c781c70219423e110863ca11b42346bd86591851423632086471855422e32086451a79422610c8636a10f06fc0b5508586ee0c840f683d50671420e0708518a10309441238372a0ff011c24a507d86ee0f0422441fd8bfe18820fac1f503fa006a3d4c7950f51) (ReplayFast.packedGroup 6 0x4c6e2ab84c0a63312ec8a45317904e1b8a98ac69921514c4e0058264a6230dec3d5530da61a02b2987c57f0afa1e3c3e38774a61b001c029530b81164b8a21bc7d1086e20ca984c16d02354c1e4858590a60b254c49b530389ba1412469c8d303554c0601b801f0946441491e92c0a5ff142463b495d81ce147245ac8b512b94bf616f82e106e54bee27c92aca5f3075c1528204a5ef05b41cd8118a3f30b5c8fc52f5831a063c1b952f389ca146a978c2eb176d490692092aca5df055c0498132a45f482401b8509245d4bb609987d3076d4bae2a6857aa5d3025428784e8a5cf153426052e586b20642971c16f02354b865f58494a5bf01040218372a42b062490a52dd8266062449752db8556080a96cc4370fa20eda96bd1af03554b5600b8206a5a7209c2fe52cd89de4b32968c04906e54b3e04580aca59b03d405652cb8ffa14042c052c98d1a42a2963c1dd0c114b1611a90b8a58712c401684ff018e033406e838902194b060798052a57f085417152bda16e099295dc78d07161eda95cc509255d4ade3e583b8a56b4ab426052b38bde15fa958c38721d94abe30e8480a55b1a44955c68f0ee94aa63c990eca54f243c4ac52a58aa61302951c8fb05f14a862848482a53f1e9c2df8d50a53b1e4435e529b808a1244312847309ee13f494cd1db0eea1a44260528d8e321a3494652978cb62b7a94ac2dd05094a4e35c86bd0fee1d224e4c68d0e322722948c1d90c4a1822947c019040900f601e834c819f141c24140c9819e0044064528d938e4a0a945c693054209fa944c17900f14a1e2ad8774a50b0b7487152838d6e4a063fe925ea327137c8c9527f805e487a92bc68d0556495a93ec693054248b293dc8e9116549e62ab8774a4ef002424252758fe21dd2939c7f70d6d49c62589148a4df0e1c3c9834ca3271f248c9526d856249ae017847aa4d3222c44492678f8a20e2932c7c90ee9498e0da807892f710dc3e88838921325ec484526185760be292fd1db098149760208372a4b7137428c52598d1a495e38f86b8a4ab1a3438c86b8a4a7075c1415251886647b2927c591249b258c49b524b8d7a1e3c23d52498d7a491e3c78808a48b15348a6524389d602b2920c4f708f548fe242923d92622272916c7310d711fd639087f5104e48b291dc8270b5148e63ea83b8a46f022c08d523583a20992919c627091948c68f6919c8163008c05884eb08f548be44e8931090548b625f86e2a45720e444149c783b2271a913c2d1076d481602282bb00f147f60ea801a922f245c4e25191805a11ea8b4c827110d459e0159226a28f022c08f51058c3a1212873c48521931b2c4c68938a187024c097508b9022141c2d7507d805a13fc23d4a85895e453a4e4c6270dc90406080810306e5271e31186089377011403c49b38d3245d48b382809363178c8c049af808a455a4d6c299240926a60ca90c893431df4882499f8f32451a4cec28921cd26663cf90c29317150454241fd8f3207f2310c7990c4114363cd850c8f571e543d547ad8f2a1eb240fc797103d20863cb8820903b1e5c40e49858c86422a19cc32106710cf6190833c92e7107483e496b829e47f2497c32b2321245e4978916919724bc46548a9935222a2491c9a912e5225e49188969243248c49048eb924623aa461c923118522d649188b48c0326bc300400d935e003246cc9af11b123164b588c492eb26644ba497f93662672047c9b3011d25c64d989b092db26cc4b848ed937623b24b2c9651391247e4b2891e92bf262c4e349539316254a449c9a1112525464d0897e926b26844a8490f934224d2446c9ad111924364d68984921726b44af4755933e1d52300c96d0c010d564878354921324341aa48a992160d52447c90906a9023e454808e801b223c0064897912e0032449c89300192236446800ca2631e7489851238f42448a89fc4e5227d43963cf90e4862f21cc18b50bb8f3e42ea860c79d218143363ce90cca17b1e7485e425d8f420972418c79f10610ef619583bc87770cac1dd48398f3e20e2419c79f10650ede19583b68f731e743dc47b58f3a1ed23d9c79d0f6520de3cf883681370cbc04d434d86520d3231cc7a10c71423e3d0908e8c7b1e8431e46358f4218d2842c785210942263d090888c6f1e8431b463b8f4218ea0efc32d03bd420e3d190828a2f1e8c28b45198f46146228ec7a30a391d9e3b39168a1c70a9487149639316258a914c29d21c1489e1b9810306820312912c24b0409488e01784fd08f5476e2a891daa443009c0eb801a915f13ac4d088af015908961678224931b25944c6521f897a11da90ec8150d99454e2a685e322a500f60158204807700ec01e8372a437007c07b8052914f248c453521981f617340d85209806e4822105c24f06e5080e10580130405485e26f855ea42b061c1b951db8a9e1dd2849d0931f5a42fc1dd869723ed47568ed8eca92230d544978910917726bc45d4fad85ba477a469d1d511a53e8e7d6814302923e8a7d6cfc702763eb2909c38d08c9467634d919ca4231ebc445520f841646dc15a520d9d8e3ab409e8f22a41708e402c520981f612840295207805e11da902c287052e0a3476f917b1de9480e1959092a40315342be51ff9eb2050c75b51fd82f245da8fdc7cf106930c66188c1b108e30ca8fcc2d906e5)) (q (ReplayFast.packedGroup 6 0xfcc62f8c49078231421f9c3f318960f3462043f3878e0f6461f437186420f2c4d042dba4061b9a0e0c8f11255037e0608d2880bf2fec02f83f3097e037c2b684fd05b60d7c1c781c123b50b6e06f82db001e017c2b684ff09fa01ec5fd83f3097e042c1b6837123b64b1c545915a85b7037c27f84fd0ada01ec02f83f305b64554230810b06e2334406d42db97f6037c27e805f0ada15442a984bf2056350c8ed93af08ba070644588850daa4b1a06fc2db0381036e06f80db00350b6e910847b0fe61fdc2a88553097e004c01784630f420b6c6a1827f2406459415c42db859a0b6c15c91ed0505118e23186e30dca480c9e244638e5221ac15c86eb05060b6c8f641c1a442017c1f985510aa6160c23193af0382222c8aa871b13652fee195875f05ba2fea033c15d09fe00b4066405f87e60e5c033805f02ba1ee49e384ff0b054f1e39088691f5948860af87fb0b0543be0af845d0ff61052226c2311841017e03383f3072e1e742a784bf0f721c8402f815f08ba1fec4438ca523b643bc194841480bf019c1f983970f721e741a68cd1097e32948ed832f06560d945fd828302160b3402f844d0571329631192c680cf0fcc1cb87f30f16160c9df815f02ba019a02fd22100be3292033c5510aa612fc911847308f6004c033810b06d247b48ba93c585060b3415c4943898a3c5a45fc8bf12854ebe9019093a7062212231c4630e52222a3cdc71b26f10fce25f85530aa20fcc0af815d0f353546072801a9a9300bc1034cd1865a07748ed4ca583ae009c1034bfba056350a3cdc2dd24c602040078017008a00e4021827f22ea0cac90191ed21261bac1ac871b0e420ae431c825b040e1d6c1a643f387e64ebc226c7f7277d0fce6a8819308ba1fec0e68583010601ec039817f09fa0a7c15182a705ba40ac2a7854d1076350c19583f323b614649e493cb04ae12f49e38d49279a11347978f431dc63cfc284823517f511369e7844d0a1713147a9444d94ea16f49e287b9194a2ff46688cfb0f36142c1ba832108994f3e2628f64a79b38cc7158e2d1c5e16f42848d24a79712fc39086230dc94f263168494a78f12f47b18e351ea23cdc2848f45278b16f42538d24a76f1314786502b897e1e843cf86ea9aa30b742a78553097e09fc1408017065a077403c81bb24721fec20d85830f26476c877879d110934a63c9834e952740ac7844a7f852a3bb253aca9314ea34a453b852714fd34a629785291a5929d65498d2514ea15046944a93a76e3544546853d152535462a1853f1aa14ede292852b0a5a2a72226c2eb041a113283fc62d20fd33a61f283cb19d130169db8c0495d72bb457586a315e14f0e14b82991dbd4f0651b8a330d4628ba9dfc4bf26231c6c35b49b78efa4c4244cc78107ca0cec3f28899136d4ef64d38994a77712fc9dcc7a10f3e1b8a815c29b1db9397e02384909cbb00ac0624d499a92397424f84a31cc539766a4902b095639726a4c49b0952129472f4d458ce61ee26a1d175233a0cb48ed4a8b8dc21b5c440498b9516262c6a185290a4635226a1cd450a6a35424c5c53b131614bc6a1532b80560324063832926554ede9db93b90cca195c61153b9a76e30ac32f8d76a76f1984333865b18414ed601d8070980b30149da8d350cba34f29dac6590cc634da602cc03180a19545ff53b39e26142478753b18022003c07553af8aa2154c16e8081275e48e44d953af839a4e0c8d153ad8e4e135a9d5c82722c94ea625f812905094e9e2848546a74b054c40753a38d260a0a9d0c133273f0064141539d806e120a9cdc3ad02651ea63bd87a8a7331b5c9cbc2210c6d4e56243912906da18e29c9c55902614e4600d915d04360dca9c7c7c70f9213029c6c39702194e2e007801704114e261608266a70f22244438789217948a634c9228a70b1df43d645138ede0db4289863ca70710ac8f653818f221f2c8f690db06b210cc87190eca6ff4504419537d82420ee29bdd37b180a30043218bfea6f74dec32e86511a654dee69d86471a6d4de634686baa6ef1f1441a53758e5e135a912c02f03ae48929b9c71f0dc94dc641386e8a6df10f441c536d89d24d529b5d1430b5210f441941d383a6084413253698d1a1ada9b3c54d0b554d9625f86b8a6bf154c2be48e192da23829a7c4bf0af948be9178e28a687178491d52c1803e4b0289cc50322714ad627e84f70a9a4ad2917cf1f269e064c25e8497098613149af8f091e3a3c847918f292686041c01b85d701f61cc4904922f113a228479289311282153424284cd09821a3479586fd0d863cb49b1c7f70bc21afc1818a40a6c3154c099535f898641f4791535d829e05f4861535ba6aa4d663ce8682a6af1cc49aac6bf0d721f1c955535386b224ba920c02f244649029a7d34f1e114d463fb85ef0afe12fc35b534f81023b1a9a6c6910d1e4d2e27e934989ee1dd29a3c1d100194d1679080f71d214d0e00f8e90a683229c4a3533f8a9a16a299ec08f111d4cee3fb857aa67324bc09a5337913e227446c893103e21904242533583a207c2999c90f12814cc62f0857ea5db4bb4260532f8d1a1b9a8b9c18b22e54a5634c9294a65b093412081f5265702441b9532980120152993c3b70fa61302992c4a1245d4c8e3d38d0ca643001c028469d8aae1a74260531f922226aa98ec21b03bd) (ReplayFast.packedGroup 6 0x53a60228494a9cf05e409853e58d7e4f9435e54e590061afaa71c69305421ae27f1c5b70b9e3f8aa70c7a10929537e1569132a9bb1adc25f857aa5bb024c96e90c2a9b70c6410154d981e64b0400380aaa9af1cc435f54c38492530a08ec16f0239535634982cb0501534e194832b08315346197832b0265533e07180dd1cb941c62e285db20e153360c5830300f1532e049815500560d0c06652878aba4a1a928c28324a209faa64c20927021af29cfc693273d531e25f86bca5db45dc0ab92eca98b187486454c3867e080aa60c093026952fe2098121083552f63fc9376a6b31e849ac5487a90e07baa5dc401040551563139454a923200c0af9136a5870d0c1014c3fa586453a225c85508950f1661f83c4934b0dec4d247e38efe1f8a0c2c5e90309017e2f7805ea8ab0b549b94327855648b2047c327011d268619089a0a18b1c9c862427b8c0e09eaa22c2a7292110862109454a7e71094a2252258efa4fca6a2c78b1a89329634d8ca4a44317bc910429d853a48929c0c3f727014e161bd9384a97303849c654b78282451a4cfc647133d52d60c7843b00f151862009460a4a71a4c92954b390ea44c2963c69b258d037e1c480dea963038489449c78d2a271a89fc7a3227d0c96191832504d152be446889d00a900f601e8202a95b1fdc2bf54ab888e0beaa54c38508d9529e4019494a94b1bd4365427b8fa609ec34f539f875a4e7c09654a382020312a50c2cd27d5445e88b86e2a93f1534a4ec5e30af94ff601593fca93703cc0555499894e486a8bbc15722ed12e625c9148a92f12749f154958aa605642c0549382fa15640a8812ea9231a4c1d48280a91f17042848590a91b18f4342548b8bae522607a81aaa90f236c47340b5816a006aa42c5690981520e34986b88a93141c2a45481a36a1dd2985c139261551fe34c8280a59f04e4967547d8f161ecaa3dc4f70ace46aaa3cc4b7240d51de016921ea6bb15649ae547590221b8aa39c4b726e951c625b8476a8df4d04a0f546da71e2022a35c69304fd51a62b384c0a53712bc94d5467895e11ca91cc1292471519626e8516a8c7128c882522987f609b44dbc433125d2696a3189a5136d4836049812ca3fb01248fe51ef859a48a2496c7850675244e8f7920c91fb1dec32e83810f551f8e1f181ed06711f0648988fc88970dfc3bc83c70f82112c49687e28cf719ec86354638efa0ce2a30c38521db1e44876545f90ee0e44851545d8f4e3daaa2dc15f288d51663c487b2a8af10ec41b54559086207e3df881ea8a71054a28c4330779513e21986e6a89b3d4ca25c4c71e99099e85b8266a893178c0e654478ff615faa22c7c3103d30e638f8c38a8871c7426b544187fe0ad284dc4b3213550f63c6943ca87f10bc234543d87161ee2a1dc38b0f1a43b2a1cc1d103dd50de39a94358ff21aeaa19c4c31e9944ce40186ba90e30504759448981d21224894482b872221c48994185905606142d65431880611aaa17d16f05f550b60e890a4a737154c9cd480190021dd2a12c54d2849508e2a981592845507e07b941ea8570eb41d582e29de700cc7795429808a006aa13c33f049e0802a12c5df0b59508e1d68130a8430744134524f852a493aa0fc4ab00b150768d492e6a5db062404992ec87d3110c1f4541b8c3a0b048645419828e234c0285237827248daa0bc389069122460e882f9112223d2367c0450d9d50561cf8268a3bb003c8ee5413894618749f194119272263436452c580424b12864d0c927c5503e31a863b0ed246748da83670ab247b2a06c6cb131f23ac4c7540b807e1242875c57b0afa1d743b590eaa813015c8e480aaa80f48f402b540584fa00640995403883e23baa00c037094642e491e910487d31f7c1f44177812e05dc09753ff870e0d229fec3430401438615190e0a7f7011484d53f982aa45ca9f3c2af0d264f9a367c945127a263448585930b1e05b42838079092a0aec30d86cea7ef06f403c53f588ba11643a44479805211e29f9c37b06794fc6191842312214fbe0ea9166a7db1c4426653eb875a0a02919c4b309ae166c9195253854a494a9f4c68d25ce47ec2604345840a080c0ec83450ee9493e22082fe8907128401b8509249e120a0fec4ad08e5074e0e981fca7cf075c1d68282a7cb12fc3578580a7c700dc24253e1888e17640d8537f8f9a4dfa9efc4ad08e94f7604c84e8a7b7179439984d6a7b31e3c28253d78bae129c07d93b309994f5622a831ca5a31fe435f474f8a9a178499d44f58b3a29da278c4f50e9e13c2023c04725a14f4e0c58134a7a3003c03c53cd873e2c3a8dbc5d509993bce01a889a9997006400980ca89e70ad48db82b889b313642794a679de6299c0528ccaa78f4d042664ccb8146332a9e2c7130999299e53389d8920f0cdc4ea422d8cba08b44834a67948e02a453353b3a68201629d7c045091d4de6070851aa5ab0da41ac810ca42300dc9505165801e4b528adc31108d5455621a83b6a1df0064103502b805211ea779c9d915f6029c58b4d4382c20322694c57318a31e3c4024c4b8922146a61fc3db07c20f3c65c4bfb97f60f1457083c115c90f165fd83c50796310261cc2ab26f12fee5718c3f07ae312a5b5c32b065243ba545cf0905263bca495cb6b1872162461d48f1a7663c2a231c7f3242111860af841687e7))) (q (q (ReplayFast.packedGroup 6 0x5082047c4db011e252c447850d103616ecaae56598ab2062c097565783165302a03c021280d595677d92111dfd501e11a9400a20b128c01b8235280e4412b29c9d1282e2b8211ec381047950162a98159280949de3c8835093131b2c4c389892156243c93b8264aca322ec91b564fa55a57d2b26c8950cd1259e4b3930aac9700a48ae54d585425352b24c4c31eb1358e8608d62ac8f130c76756458a0a11eab21c73529c554362618f5a92cf54344618966ac83130c799563f866e3c8295cc49f25715036a069234ac7b19640f7563b898a3b8a59fcb3f15ba07ac58256398ed6201ab05c1632c1558de0118145066e02aab1ac0e10a3907ce19b81f2ac670b449c856318c3a1bbc365411985260462b17cd991b2e0dca945c2cb251536ae6d68dab06e558b677b828f1e3958ae77e828f1e4558a677c828f1e3d589e45d89610b2558966d5828f1b654e9e7b393a71e75588e2e885b71da158863868f74ac3f3c9c09d8ed2ac3b1acc26051198eba4462915c7b107320d443ac87912455586e2848480ac33138c28c56178d2220cab0ac0dd03214e063e5938123da0ff4062561390065442400c7fb2a211fbe3f78800a0e3174483856118ba64122b07cb191672210c59d560d853e09fab05d0bf17f558261ec8af082130e3c08444f989f20254063560787de04d2b02c90f11cd310e5d881eb1885087e9c8821f06e501360f78007009a02aab01c7f70bde5372a02c3ad2809580629d853518fd57fe00c8013199606fc06655fd823e002c134541583a25052afdc2ad0d7e1ffc9aa549d8a9a0574a4e52d1855a4b42afcc4bf0b0125264a480fea403177c90055f784421a0a9b6d36526d90fde1fb80ccabeb200c35e54e58e625392af9c8150b1d4f9640193e4abe310c437355a1865e5682861c15521851a263d0879d0d1157be194832d0401239634c88e4a73705649cd55eda3621edc34555eb826602643ba5335846a4cd2af4c6030981579e85187b70f1616028d0c02b2a7a005c02091a0ab1f0ca4ac755e58966135a112c045047e18cc11251df859a477aaf1c5e126cd04661cf826900160462af0c8752575577e22d831cabbb1f7422283eaabb724c49ce55d986560cb41425269a4d24e1c85e87591071459e0a79166ab9f20ecae7870320a9530e15494c2abaf0d9c31e5115a22a1042aeac62d258d574e16695d1853e0c72ae7c6ef0de2415aae6c03f0925572e3b588049b2318949634d8f9b22363c1b955c98f3e1ba28b3c09322cd571e3ce879f111157163c58becab874a1c09a55c1925e4b6444342d385a620a437455bf8f4a152aadec4c10dce4b9c2a891c0ab7717ac9d655b994fa135453b55118aa605642bf55078686541a8d8c5eb236147ae0ab9510a33b0a148ce91eaa5d7177c97555b786620802ac0d5810a31033e49880cf22a556d62e095328feb060c3fa55b3873e099aa79c55929e556c60ab9172a5ef26ec97b827cab5f10cc13682e2ab5b05742c155ab82a6154ca7355a984725002ad3d2151375569622381b0ab47076400d55a18652032aa55c70b2955567e16e8078ab3b197459f559b8fc225c44475599844218eaacbc55302690cfe19f8398ab2b0b7434c86e4ab2724c4a4b559182be160a26cc0ff12921362ac7c38506e556363388744ab17176c266558981ee05040565587873e4e22ac2d2d90b59560e0c18078a11716cc845558189ba031aabfc341019155f63d1879f0b5d55ee0c1917ca56f01e495b8284aaf321b4872557782f24e92abac26d056555ce2168466a33f04ec0798337233d55c64989210aa5b110c7e7411d827604748d7952ca5c722ec971554da14a238caa641a982de06a4985556f81f603cc7c7550f81ea543aab6c431106d55ae26095698fa60eeaab3d2c70ee955963198494aac704ec08ec39f02394ca699481eeaac31fec998555f83b21822aaec1710b25556e1c68412aab31104aa655578582542aaaac39f02762c2aaa9c13b03614cc62a69330aaa301dc374554f8c4e1252902c5e10af506b690281acaa9b0b0414582faaa9716742fd554992ee551e4d187ac92df25dc4b744098812081aaa2c36906da0b8aaa1c3d9134955061ad82e2aa7f025c00d553d86520cb4103553b8c3a5402a9cd16f05f154de38994aa857f0d9c0c84241849a09041b942bd857a0afc447553582aa04caa99c5092a190ba617882e9179554c606e8372a7fb075c9fe552f803602448fc412781c6049a9fec2a327f954b60b791a4aa570a8c8bd5529852248d22a2c4eb0a89549e21982e2aa4b039c92d550b8516542aa91c5d7099954862eb8f4ea40b05b490254238316508a8d2c13b2349547e17089baaa3b111c433551b904e3eb2a8cc8e911be4cd41769234aa2f0b840c78078aa2b111c2e381ac84870cc4059420b8486082aa89c097026954462a98580aa1f05140d848b981e64c2c09c808b117154360b78590aa1711041cf82fb04ce23caa84c8151a35541e04981551cb953062ac94c0aa0b4c3c260550382b204c2a80c2c10d95049e21a8127032153fe22382fea9fb1b2c48688f2a8ab1a34a2a52ed8aa64bb2977c55325dd53ee01c802722b94a3e008928ea9ef5344a7b8132a9f304d419794f781324ab2a7ac16b2982059aa79c18b29e301e400a8134a9df116420d54ed897e1aeaa75c7a10f46) (ReplayFast.packedGroup 6 0x13dc1988137028a04e478f8eb105520d141d88553251e04ca198d207092e00bc23d84f709d601f40838e2d1d2a3b2c07983310552224c2a684c11236062ca668015091204d448ed2d90b61246e78f8ef91d62058c1cf956913ad224e79f847d1e86145c2e0850913be15d4546433186623a520f1c39d1e821b0423e805b1b7a37040f186aa8663007c0798203066202cc45888a3112523f60c5807890cf125c903424389d6090a3bfc559031616aa1cec05b08fa01f41ce927e899711f493f439d80b611f4360807d073a36246c381e32b350e761ce805b099601f4083877f093a00dc07992c1113a22844988941292e4e7428388668eff131474f44cb849611f436082ab0e62080c9ac832903c50e7602d847d00fa49fc6d08d9d08fa1b0411581e3805e092c03e82ab0e6249ac96d94d7245a08148ee928f0f264444083868f255a075418e863d09ba01dc34180eb071658ca02dc05b1dc601f4711807d093a041c7458ec11dca03cc00f93010bae482499284c51dd622744508ee91dda24c44a08731292e130caae84cd0d863b9c9b18ef080b729ec0f1805a8457131476a41e3804201f408381e304563a2476680f7220a3b4c2628ed50e6249f4761828f1d8e53949688ecf1db217f42e49660845701f408380211d123b3407b91051da6131476a873104560ab49688a330dfa3b62115c0211d1203dc8828ed31daa1cc423e86c11d8e597c19b822b02d63b3c0a589d4845703dc01091051da63b54398833714a61bf476c8a4f144249f476181d11b36367c01b85610fee295c35b877f0d1e132c49988d9215600340f79421011208ac119839c8997294c37e8ed91b42367424e8037292e4a843618ed11476178418084630a41078e03e8107093a0084a0381e3050e224c44f889d114222b449889410986557426284cb1d3e3a647518e9d0e62225e3fb86be899712749ce8507098a55742619497280e00dc23e807d01e6219c2658f5b1ea212f47b785d7254229dc2f08f628997132ca72873125a23d82433c4c52aba130c7ae8f531ee6175c95084cd1eca1b0c2f0936700ee2902265c28709961cc493e86bf10ce1fdcb1548679e5a0a3c78344cb912e3d720f1d40700fa041c24e8021006e11f4449889f113a228485589311282525c26284cb01e6078c4338f6b097a0ab45134867898a557426188671ec23d7439d92d090cf1314aae94e51ea63dcc2eb92a1099a3d9436185e1246a28b414f8f028997131474f8e9d1d2e49f42eb8e8d10ce13320f1c49d280e01f4083847d01e6078c25e8f27066e596a0f1c0f3093a008444988a112825574261807d020e11f436084cb02d63c8c7b08145066e1cec0f144cb80421274449889f215622844a0889d1262525c07984c5273a141caae88ad08fa1b0444b873124fa597c26584cd11fa1b0c91a8f068997132c2eb963f14a523f6a4b849d099a1b0c91a96551dea178419b8a4c912f008401b8f291ea63dcc8cf92a11d76578c7b24893806e48249608e9690cf1b0c91a47e1806e518a02dc05b1d951c5e2a692048d57131c7a346a9860a01e20f2c16f2c4e4c2a02dca7b004201f4083956f220a016c74a8f3f1e8a3d040a385cd03ca1a9c15687310d7e4b442fe89e1145a2a5c20681ed14991a9e7a38673898e3d020f2ce951e82051c01091051e8a11f43608f1f02d6079419b873103c5079e2e98a2c83c7597c4ea405b94f60084ab7910500fa041c23e86c105ca016c74a8f4524fa1cc4a72965f2c523c7c19b8a2114a6293c0f18f4b088a0c4452341e38d42158441d87f70e2e295c4ca89930efe248c4b886130ea21f8202dd56f00fa041c0108f471d2a3cfc0f2805b026e04e475881e3264a3d0a0f1c0210316508c9c992091df20e6c44f82912156508202dcf3f094200848828f45006e19cc39d8f4b0bb2016c3538eb103c63be414f89d1145a15dc51786a9146d078e045802110cd016e010828705223be416594051d62022c0f181e703d2003402d41e3804202aca0488ab03c62232353c15906262742339c4a1006e1aac35386728d57279c0ac8eb10116224c3558aa491270084519829f1df2219e0e8800d23e919ce3788f4b0ff64f0414f8ef90ce6022c758815913d61a8c4f1467383a2008401b800d112624cc47393e30d8654a2290d1db0bc215ec44384f7104a1dd20f2c4a1004244147a28e951b7e36ec7a38f1f028a0a6c19b81e50dda1cec7a595dd0bb211143ee8921123a24ec4e591b9273a219c29080b283cb0cdc14d8021006e11f4360965f1492294c51086f1056e0b2c51d86c314a24f8c33b8673149e24cc49d8a0714aa079447e86a31236225c115823313460fac044841f113529ee1d08a7b2ccb01f4b31c4c31c61598637e8a9a94f70e8403e8e1d1c42597423e86c1020e38bc24c80f52cc20ab440194e51c6a12f430e8a7b0c6a1a3c35e566180fa38747108e2f01ea175c24c81072cba11f43608e29028a0cdcb2d84bd24fa1cc4712828f2cbe294c4ea8a4d14421bf42ba8e3b08f61784181800f1c6601e4284895d1495597ea1d835106920e1c341875b06b618f2b2ec07d2b37131471b43a180fa38b21cec39d0742566aa72c2ad29c9596e52483510f2611caaf1c18b2bc5490e9218472aabb176c37e84cc92c714249088815129724dc4b1858e911f022c1cf889311ce)) (q (ReplayFast.packedGroup 6 0x13d619683290411078e6ce8daf00fa078c6c3807d06ca0d5c196832f12e6011400d802d020a00bc194891b1b96272c6d289991b86175c6e784af14f213d452486a903d628324ccc02f0ebe0d8c1ab83290c7e1ee412c82351331272e07980fb1bcd266650d8a07142a19540f68a190626280a4b9c973133212746db497392e600b403e835706ca0434ad084ff132525ce6db8999006e3654960889d126213144b9499980fa361a4cac80329a5078e6d781e309860d841b28585032201f46cb8d8702de17146e389951b6e120c6e149958b0a13243b683610a9226ec16a83031072376c13d8dd5132a225c6ef4995902a1bf45d341e39b5e078c4c9c4c31b8d25ce2648db71baa014ca4b8ddb0c36249e16a868d26e5078e03e832b065e4bbc2a98819026a04dc0ac816d03c601f46c3891b894e370a0f1c5c51b2a361c6d9801f01e606ac46788d1115a2284a6c8059066e089c2628da503c6375246ac3770782249c4b948d3963e0f3458548af82b22062032c4c9010d017602e806522b921ae08680c49033154ca6847878072592a3aad3550ffa1afa13dc4c504f51cee25391f08de312a42538f508d9308d402c46c391a6016211fc04529d608fc12486c284f71a9c13d43b181260ec4a9a46c3a5ea1aa2305c303137509ee262827a8c0312bc9034549861626ea27ac4f5275d145630d86510a921252231c0e70a3109ee74a807d1c5a016c797827b0ce50c962dd84da85874c4c056427b81e60b0c360807d1e8a1bbc08383250a9a1304231818b1d6204e4161807d0d821a840798f450dde041c192854d0982118c0c58eb102da3cfc022827b092a2fac30182c521120b3c28a81ab2ca2233a28ac045092a180c758808b0a9a007c07985b30bb216a47a587cd0d3e1454189886b25ee15ec45788bc8a2b279c0b1845b2ba1118e02289bb0d520b3c1858a19058a2aa41d0c647154909ee28785150a9a13047a2807d1e7e12ac083804529d6062c2ce85a701360e84248846304f61d047a585d9153509ee260804508b609ea231cdbd1236058c34d930e84f71fec2bd8885110e11c4a1e8313003609ec20943a19e8a2fac2438603003642240178a0d046a3b8a192cf450dde36f402294eb01e61a843608463026e051409c8f1f1d62035c2a984c1064a125430182c50d3e0d6c3b58759271e1f343e987b9261e17ec22d88830626105a192cf431e7e1704360913f064a0e843fd80e709db496c2c044639e863cfc7a28dbf1b7601143608463092a186c30084ed239918060b6816f13763ac416785530a430b1426044ed89561bbc00f80f3119e235446888ad131a228498686cb0d92016496094d90f0e13b4106881b103208ec004803312221d54305860088c73d0c79f86ef01e61a84360913f08c60e8602289bb0d520c2c50c8a01046a0e84771802f2b45118e28385c102da118c8e642c58c0618da161c07d1c5a3a54350805b0d8237046de8f2f095e01149d784910c4a0b0c09b8147028a04e47a08f1f1d62154c26080d70d3e1dac9c787d3261e160409981310b3a025c92d42c3803e03cc339807d00b63cbc02284af275e0b0c24886250c5636f46e086a10a42145428781070d863d2c39d85e105891b0e2a684c1008a12bc24886250d421b0437886c313760b2c18583070d3e29bc9c787cd155e210c55846c382da062c0d58eb1119e022c45692428a431b0402d8f2f008a12bc9d782c3092218942838f43227e0e8426dc1ab08c74c1c46643a182da05bc4dd8eb10596154c09a84c10fa61a7a192cf430d823d2c2fd8999102a2a82161c2c31e82173479f42c38b6612bc24886250c5636f46e082c31e8614542878f3f0bb23d2c39d82c588a6118c3ba938f0a410b0e2e08f3e853b29043618a9884cb412c2dd905081f30c1cae040d785960a7ca02408f88fa51da02dc0531d96016c83e964680a7014c02d808f20fa5992047c3a100a70b1402d847d00fa136ca3b802d093a00dc04e847d05ca1cc493e907d08f611dc27d8503053a014c91782ad25a2023c01080d7127a250449888a1292e482402a861b1b86089c9ad40d7898655747b0408f9b523694afd4053864e014c2618efc80a7008424e81d1051e014c2618f4d0bae4824266889f113a42ac49882650d86525a029c49d006e24fc49e894121560034498890b114209a41328325292e4e749048053073e0b0c3cc80d71e9a03e4047432789863b9a14ec7310c7e0aac1258327053a25c69ac92ac924713147b544db858a136c447492189863d72447c4c3098a3d72198c4c51dd90b1602d82c5111e0cc2449c8152821223e03e847d28ee49f477c488d897a453a26dd07d00b50b16198807d00b6223c6e08dbd1dc6008416284db1e8a441407d8f3e89b700b4398847b09f657ea162c07d00b60cc44478ee303a200846de8dbf1b763704016825f006e027423e8f1f2c5241f423b947708f63d0424b873109d613ec28181491e7e4ab407d85cd0d6e1f5c2b2895b12aa25644748931111a228491a9421273a015c16182c5073e035c26d82332679223e23e82ab1b8236f493584fb0a064d5ca3b46a7a0fa19ca1cec38f02190cc602d907d0d4d0a76af7824b1b9d090e0e8888e80b701f41ce8ecb1c5a3a5402d93011e89078e935824325b5016e1ce805b03c6092c74a8dbd1d963704017829d08f6) (q (ReplayFast.packedGroup 6 0x428499a535b8ede1d6c2825357a8fa46428ddc4b723754cf627f9331805a4f7a989c4b7229d4c362569206a60f039c09a5303891a397c92d4d4b853e5282691cd231512150c6a552f79ee63c6c37a8f74a57b14bc53e440988120812959c6d9249b10ec4195243883609b420a522f83d640164209004a44b360486992059b0248128fad22521a636048fa5225908a213441f8d1ca40b21646c14d8190be21246c051f5908a20f468c4d8190aa36028f8c83d108e343a8d7c3650ee614628cfc5c1291145fe2508037242248f490d516f8dba088416243b18aba0ec28b4d2a1249a523a895c16f133246bc9854c3f812630fa1fbc3f7292944163fb92b2a16753d49c950a5a69a1302835c4ff293941460be93a4a08f1e2c3dc504388b6221a820c18b0b593bce2f491689beb1c6c35c4df1a3864b9a6f3c7f90f3537862f293ac9b3f16943734d9b8bbe1534b0e857e9b2f0eec3ea956a9b0b00e403c4cb5843a181431c43f782c2024c1fb92ee9207075ca9748c58f164c0a0a6c33b029a23144814c9f814648925fdc27503bd2c2e42a9542878b2fec1e28b0b15f20f0c57d4b0b87aa0f245854c9b9936327c686884d1add327e42588631a3d326e42f885d108a344264ac02b06860822648cf231d22050475645b7992241942db9046992316e42e1904098ab454483590430b9e417a5eec68f0c112f561b6835b02152f3e2a6923b225645f25d2ced31eb6051c74e47c38f860e925c2c59709812de601782048077009c1028387048200eca9f4b778ba65692475c78b0f6d230e46188eb2bf92b0e262806694f701142484a79865212244dac2ab0496080a4c9c8032b2125ce0538acc924b0cb4197942890331a3497347e59de62492244c36306ae13d4a9e82ab04b5078e1448daa80cf25cc0f18dd50fca0cb4197801b008a00c43c3805d0ebe1dcc6c38db71b4a127493592070912370c0338d950a0a486c8a9889d2ae2372a033c05d06520cbc03347e5865a0cbc00d804500621e1c02e84c906c60d841ab836500ea20646c38db71b5e36ac24e8021045e07441448055113e227446c90ab126207bc85294970fca376c30d8d9528ee1a3438c86e48fcb0d8c1b0835706ca0cdc6d987e513aa365c6d5808b268d25ce040805c80cf019c4c948e3895e11da026c0090099226625490b290331a4caec41e38052078c6c347e586560cbc0bc81510259078e0f1802d1b290e8e3fc82b083c700bc014805d06c60d5c196832b065237546d281e32516272c4ea80ef04a636bc6d98ddb0e0208bc19b8bd917a61ad45ee83c707a62f540e18acc83c700bc6d281e3005201741b1836106ae0d946d583a31bb602041298daf045e1f946d28329056236cc19b8baa8fcb017400780811b5e1a34260802f1b4a078c3b6877306560ca43f282bb2b0601e4931817903761054401855e8fcb1a340178da5045e074495e88f305f21bb43898a551bbd0e8e6d2836106ae0d941b18dab03a2078c02e80811b5e1c04117831fa14a0b04114c8e305f1078e02e836306c20d5c1b2832b06520a1c4e58dab2c4a0a246d784590822057c4c941a9865a0ca414382971b4a00bc10440ef865a0cac94a405d80ba13146ea406390722202030d17f00f101764b981e318aa264c0f182e506c20d5c02e846d1b3a377c223881906ca25cc4ea83631b5629ec53c832b0652200c45784151b2e05846ca80610582376c346806303524b9c6e5406386c20d940798d87007201e4973819080c3111c2ed95371922328447c8575230a327c05381b080bb20641b0835706ca25cc4ea83631b56361453d83bf14f2367435081e305ca132418f832b065220ec3fc805d132615844578d9711322bdc64a8c9b196a30f40b08781010e0e8c3f282af1b2a00e44da8da5066a45740318061179e290c11480ef115122664b98993115e365c02e881906c20d5c1b289d506c636ac53d8d9d03c60b046ed868d0dce20444138dcb032217140b781e5158605846ca405d93260d841ab836512e627541b18dab03c61c6c6ed82c114f629e46ce82e5099222bc02e85d71b8501763968dcf0e361d9c6ed805d0a9a178461d86b1098101766cb836106ca372c0c8816f0ee60d945bc861d010e017428c95cd1b6d20661b0835706ca25cc4ea83631b5629ec6ce86a103c60b941958329026e264c2b08803103210546cb846d02724cc46e581910b8a05bc6cd88990e3621fc6ed82c116ed226641d8b8517322e9444c887d06f62e8a6cdc1e312e631564c988030dda1c049b48dda94f729ec0f14b1fa2de13324b9c1e3065a25cc349832b050a29ee17284c9010e01d4b25497383c60b944b982b129f6078c172806492e736cc26481e31b3a29e453d82e506c20d5c232832d06560ca4197844117f60fcc043805d0072314c00d8061004a2894b05816b12e6154c2bc857700ee062c62a8c57186a130429c85c505821a348344a7b85ca0d841ab8465065a0ca41978df508823104043803929f6006c6f88025066e378253cc1e3050e272c53c836306c20d5c1b28dab051636ca53cc2871396078c1b1836106ae0d946d582891492369252ac7f90d6d292601782af09e9275615389cb865a0cac9d149998272522a4cac49d258106764ca819d032a2c624caca6b033227624b9c32b065e565a0f9c1d1004607ca48dc1611329) (ReplayFast.packedGroup 6 0x11b46ce8447194230d62ec8dc2979336bc6fd8d8f06c60d841ab836505c601fc26980831bb636ac6ce82c117921ce42368ddf088e30d4a3c82b29793361c1b183570ece096c6e78a7b047236dc2518bc8accf12b453d5665a9f6096a6fdcac31b79363e6c78dfb0e5636ba6fdcd8f2cca1a8438f80671bf5363e6c786a10e3a59860338dbc9b1f3754b30966706ae1d7c39387b505ca03bc1b183610f0e096c6c7802f1b160acc5dc8bbf09aa020c2698bb708da2ec45d7865b10c238626c7d66706c60d5c172878704b61c9c6e789250f0e0b941b083570106134c2368d870472377c6db8d9d0946111c5f44d8ba73e0d8c1b0835706ca363c1188d8aaccf1c6439196659c2259862628dbc9137109c069889aacbf16848fd565b897611d2122c367048a11b2b2ad5f92265594641f8b4eac9b10b4183846cac9704f4762563f9dce3c441448efcac57522c2d4496992d23ad474c81391d9d440e3e790ae96e33c6c3ed8f168ecb1d94282496992d2440c7444969828e04f474347a996e20a5cb1545dd8f5225a42ee563390a62104646562b851a3b6a84ac68b212a1a02b14c42d2721589e2a9854f013513b627184ecac4b53fc236561f9eb63ae4b0ec13d1da558567138f15046a3b72acbc68d0d7921c674b88711e990e9e21183a6958f55945638b40aacb559456c864315b55596328865d16794a5e9c791009647214c4208b4e8cc31984591865f252d2c8e5a0866715b12b4e7948f1705163c0a330cad31645195e32b86609deb0a3477a4b2b96563ca29bdc1d90ee947fe8ff8f24a4cf3cb479285c31e3d06e60dc842f885e064262ac5b718a92d464238b50a3ab2cdc59c883d167501260249564a11b308c428883d169532462a9857a920b241464850279dae016c7644d3ba3aa3c7a69bd61f1d7134ce3ce879f1101308e5a48b4d108a2d425ffd1fd0c6d26162d7858b1e49195e4c286571a76195469c4b2f82d6565c0b14b2b9d7604ec76a4b27a3b615f2482c9051d0e050c74c4905827e2412569cad30cba2c9a327d37b0c9e191432f865b1851193e595864f0ca6308a595cc1f0cce35d2330cb2b165e35cc3308d74965f193c3258d76965734dc69986491a69195e32b865b1af5173e2e785d5204d2b1e5a2864715bd265e4cb908d1aee499c6ba4abb9576309c3228c029577191c32f8d388ccb2aec563864d0cca34ca563cabb17fe192c60f4abb8c82196432b8c008b172aec2c58b2b0b1a2cea2c5c58b0b122cba55dcabd1576161c56355a1890e146a05fc66f0e8902d605f80b4842f085cad05589803e13bcac4560ba12e23348cf5143897e16c48a186df0876179441955fd8d2e1302afdc9350a8d578e2f291c6abbb3c7c2628f28aba31e9c6bd55cfa22e4dda971c5c125c557363d987890d6d5696166947eab43084c00d55918ef619543d555718362233c4ab8564925b0f2c051892caad71f3441853e582c24f927f6c72d1fd9550e93587750f260822a9fc5ef0fee160aa99c3912bcd4ca601088f511ee23644509328a4a31a4c1404fed8d724ab43f886be9cb700840284e598faa4942726ce591fda396c7264e599cb2406c1178e789cb308c411a8e58a82b558c46088e928294b8e0b7849f2a6645a44b0800725c5336666c83c11a1d4cd63b787690abd3ece01093349f4b3ca47d98fa4aa6f174c2ec85c720bd54d643e85f697e319343208bf0a4cf19346114997932e499c6108643184d499e32e86511ae5270693387aa932f198c3248655183d122e89f801b091603a428e481d903a1c544cb89c0aa5f012c0865529843a18140ef551983d63baaa7fc36706b2094aa0dc6fb2835536635784c0a9a71b9c37182210c714ef601688e2a6674b54b0a52cfa6661332624c5df09ad0f9e07a92ce87bf0b8403c413389c2137c09943db87b60f7c1f383e1199d0f7e1ed8c5f07ca31021edc3db07be0f5c6245267a77a1c528a8c1eb161543a6243863b06da44a2869c329070e0dca663c43b24cd32e64268d7087c732e41e483e307c22c5265cccb915f20f9c6634cb987a20f3c5844c7b87c60f4465c4c77839611925b9c849109a30aa2dbc58522a216da5b8d0e91db92dbe5b78c7716e216346414b6f98f62dbc2c38b7298f716242c58c7a87ab0f0c1ee83d5198d36068f890d31b02346aa68c35b06da0432a66cf2927863c228ded1db237952be01b849d295d50b6b268938a74b0114ac18086a14f008411790a680e300a4258803f00e1391e723939f845e396e11c8eea9c8f396c1188e46a5af05bc96b51f584724e928f8c81123e93f8e42491f094f300bc53c4489805e1222029c19300a51c2638495ce9173007c45c45d1854e4e7a225c5d11fc5107620e844a97f70a24a1647c3805e54f227ac02f09e9109621287c28437086c5fd52e98aaa4ba2968c73525a1352e34c8d4aa5e70aaca6b40e581ca4bca708c0671c2108b63ca822c868b54f41a2530f897e4c3a449c7e10c3a224aa50c55129171f342605489912a2292908c4a12421518e05d801aa8530a24a8c52d7a616171409c80f325ad508e223870f23a5504634981d728d6009c01c8b7924d6492c00d824d252613844818504a81300841178054a80b07643168bdca74b1c4425480fb2766548a18fc6fb063d4e8e371911723f54dce2238f2ca6c71c3ca7f50a180ae))))) (q (q (q (ReplayFast.packedGroup 6 0x260c3568f290d6a309219cc339156a2d9c5ab8b5f13de0f2c19e864316c10ce619c8b81173e19445ca8abf079627f419ec77d0a82028c89093848673191c4cf897912ee23fc4d1833913e62e1c5bf877b0a821eb219cc78503d60ce41e58abd158a27342a0938481ff20cc36a88352726161495980ff067a2e844ff8b63172e2e0c5608b9d0cba15040f58370867b0cf460a8adb17ae30a450b8c1f0a82028c49680d321f10cf63c087951aea2a8c657833d16791e5621183230f2a32c45a28aab041a0f2c089892d01a637a484f479583d619743ca8a9913ca0f2c0898f2d13423ea42ea87231e3d1e563ca84230646034c45b8b3315ea15041068a51a63e4e1245bc3cb135226841068541194d1e066498cdd1606294419ec20d135103fe3c08cc114c233e45888be319da034c2a0877d014603fc45b88ff067a07ac67a47d18fa243dc90188330ab245023c0cb8b0fa243dc96c9203262a20ca1f2c38507fe119a0a6c0a30f020f940a65685828e052474854818d3a5202b41ccb500355a0634687190dc506e606e81b8aa9b00dc07b8056933b110c145954c912f1cb444b474d8e5a1f9c35b46158c2a1d3430c47a98f523c0c4ce8eec98c30f345704c5d98ba3182b3fc68d277259f68ed90b0acf70abc35f565585824872899c8032265593e157964ea26744cc8ca9654abb3060c0e6537b8fda1ffc93584fb26f65762b3cc503100959de6b38d6910aa342aa23c5ef288d4d463969350aceb51f423d4ef388ba3bcab39d4c70afd59c634982a7226554168ed9504891b1e8c3d0848c9c330a9470c55e58e5e5792b37c257141959b623984fd097e476c3128609002e1242b35cd6f1ae2215468856658c5a557ab17c02f191f488c4e391bd08f5322e20983f31e1131766458c5f107a3172645c8491086322a630cc8f18c2215464643f7805a13fc1fb479b8ff20a9c3cd56178a9a17845e7857aac1b0e141c68206abb30abc64a41db83b60b5ca355531a4724532a64c791069937e61448df88d9312a43645179a71e45e2a55c36706b2096a231c5a308c508f610682ed047917460a885d0a8f71a3438e95cca8b71534a2d543f81165622a10c2971e1150369a6927288d3100c23453fd8eea0264ae1424182b24d82048d3fd012209029f3c239283d4f4e2878494a713155426052cba7ce3862912d225169e213c59b52259092218459d5195897e4b2c97d50d989be130270cc69324a6075c01794c89c2b1e9c6154e118e3a1b9a707c61d1bf30b04a064df78c3a262616089889be71e3c6f7c4df0a09164628485bd0b2108a61148bfa9bbf13046edd38f0abd373e25d92069b9715d42b78579237d36de346871f29bd36ce27e947a9b57263490e4d9da2ea58349014d95ab461dd2337c02d0d26492c23b847b0d721af427d866f0fda559a6c7c71b232d240e02c852f0cd11366015890281ab148c06a85fb0be6064c2b084d89aa310ec3e2937721ca202440c880699ff21a49bb4c4b87221ed261ac39110fa23aa618c7d5024a4e0a600c43123f52f0e40c961717092eee234943f085604c25d4c4392a611e363bc86670f550e2e3c6838b069d2b0e0748d5094f309b41de49cb89ba312a4b1d56b22261aea3afc28f28411cfe14593888d5f16fc357472b859626ea357c4a112c50cb61968dae8c9f0cac197855927a50cb656180851b79079640a81e48613165492d4201a3e2489469041e38f72265a082c105061236ba082c1e3020a0a1c19686a11396019c10082891bf21cbc6fb4201865a1a84033820103c63bac3978df2865b08040828dd5052e3692100c105050e13d20f1c63f06120414143836306ae078c6d296650401078e0828287065a272c184810506c60d841ab836503c636ba196cdd50612041414b8dae861337ec39e8dcf1bf61cf41ab875f0e7e1ed439587670632134c3274201865a0ca40178200820b041403e8cff186a384453c8c3519fe019c0828e110e6a385439883570ebe1ed41b0876d1b1e20cc70787670d5e3c7c156807d186230041b182591be608d45dd8bc3177e1b1c4248ba906122eba357c3bf19fe04143b6875f06560ca4189831b010a0f141f98e110e6a1abc8ca88089b27178c0c191809b1b01146c5d3af0cde125267fc4c51b7a30d604281049863363439b8d929803363c6ed410586c21db46c78dfb020a1ccc419872f1b5e0d8c1ab8bc908da135403f825b186230043e18d8a98630d5c1b18dfb020a1cbc03f825b09a61ccc3af87b51b1e1d9c3274c0186ae1d7c3da8def1c32111c86c4bc9810637ea151d0d91862210c42a885b1add04166ea81051b1e37ec39c87671b5e376c6e7836306ae01fc2698d8704b629ec11c8db70c3a128c60041059b1e0d843b688331bbe041415d8d8f1bb636bc6fd86ed09aa01dc0418d9d295658bc479890d098e48746e3854d1b9504166ef8d8f1bb61d0c1b0876d10662f246d78dfb0ebe0d5c1968365065601fcaec827d1b0e12fc6d584d509a6020c2368d9d088e58bc039915d186a36dc53d866d0ce243641178da5054600ac6d98807020a36543ee80f314e130d66c38ddb06c21db4419877106c611f431e8c350d8e33fc2508dc2986b36746ef8c351a2158be1b1836106ae0d94195832f026a16b4b178dcb2cd305bc40a85c7173536ae6ef83611b5e37ec1ab84d50106) (ReplayFast.packedGroup 6 0x10dc40c90f68c2f217c30b422389ee15f210ec21d0446006a5f1c86921c92f868fd948b10692f6e24e90a697af12a49f64bd39d0208c47274bd185ba1a6414291a3196a1b943758727179f16943e791c097971c9c8fd4bc7904e23c214fc29f178b012c5d4d39f2c292e8625693ae973f24b49004b9da73e408411c82351fdd26e611095ae8ef311744454421880a1192201c1c308050a6e14d942086ff1de41bf87ab13721082201c40302d52e5e5cb9073203a1bec83c4b97972e406c377901e972f1bd43839074972b0d748e24b8d9faa03cc7cc4b8b8b7617047a64b898b763d3a5c3c06d062a096a3e0c4c320050e9e1f2816286770cec3e083a6970710148ad4b819f463c7a5bfc35b06ce31da5bece9f1d1a0a347474b6786d611b25b1c2ef062d2d863bd86430f552d7e3e5842b07e20eda5acceef051e3c125abc42b076d2d16b4186e2967b09b496c4a7f9e5229fc78b4b3986ba0db412d4b2d8a36039c2d64b1593721eaa588c4bf26d5242634989088e9b1a443a64b038516561a3c6c15f288d08f6331823c87030e043c64b01855a50da57fc5e128b509161ad824495eb0a6477a4adb807e123a566c4a328350f761ee8c7a956f213455b41a983520cb2562c2af25950e5e1cb90dc94f310cc53c47d18f121f42560c3ef1861118e2718462957f10c4abc4653a2f6504228ac359245500ee194803a846f194c28a422d846e08b2026c0010099090e14782429577010c8d04ab78dda481255ac14725992a3e2f08bce94c7007ca4d427b832609ea530c4bf29f1297e25f94f694bb1c8c9194a51899e17f2525c1cb08d919e633c947c947b10b4af849ff885a0b8a4fec1bb00f127d61ad90ce93e722ec855811893cb086431e49ab871a58924d4c79306a1002e00581ee934707444d0c22f295d267e388870120f5260e29a853b183125f61778f1a92f3155cafe41ffa3f20c8a0fcc1f903fe006a4bbc35d225d25b6982854682833ac474a81411e81234e46983c107b22c524afcc5d1e5a0f6c57296092ca5253e570960915c925362a990b0925b153427e84f7290124a63ae9638922b151caed894e92230fe409a4909875a0a9c9d048b78d1a384244dd1852a1d219696c83e4905742a428c450d8e1a3c6a211c50d084605240a28e98901b1fe40b547d190ee312a3d6c7ad0fa2320c4228c7e8fa3212c42e8c8c8f5b3214644884718f91e66434911d06b243923cac7a70bb234b23c0cf611d7e04f476c4753881e18823a8cabb1a6a30843298d728da30ae4356c2b10d261ada328c069228918862bc92468c2f0dfcac88929062d158e0e391868a1b108c744814b1d9d115e3e5880c8893437c29a854118e9109e761828d1d89108e76396851e450f962ac9040874b038406e85b086e30e3c2168ba906e603842d843558f1611ca19ec57917e90ce61c6830d08c90c5e20f8448841f0e141ff846481ff15342bf40d981b2083c22b831710e61f3c07f92b30671011e0238494867310c43cf810506474b7c03c4317a28210c4439948b1065083e218887301fe0c8c3e792b327a20c6c218887301b203fc236831706461f3c419871d25660fb403c8017041d0c8e9bf84c0862f10c418d887308da0d6c07f80d9010e0c5c3a38d85054e0b8a18bc6d900c1083e8ba960d056503fe218887301fe20d441985a5228105ce1c888ea829b1f3c26040d981b203fe3e7948a81b30c6c218887307ca0c5c896915b038e06ec3e8846706ea072c0c9882b01fe0c6c218887307ca0c5c896915b038e06ec3e892b3106620d42338375039620ac0a686c1064603645be8b8d17122adc4fa899f03d625e447f8c9e81b305cc10787990d82036467b8cc514c632744cf832101a60cf206cc6c101b232f45228cbf0a82267c3bd954881b3083c3cc86c106420364069833919d6325c4cf833d884e242206cc20f0f321b0452f8a3d133e109c8a0897d0b42244406c8a5c86730c8410787990a824e144d189771136267c64c43238f322d645048bdf17ce2f845e98bc70efa150432183210422226caa341738ca2191c67b414d863610c443983e5062e44b48ad81c703761f4495988330da21b54360883527261614233837506b6072c0c9882b0f3e2044082843f0672053419181732282440caaf92c7056105ce41a87d1256620cc35a913703261b0419c86d127260d54158828500261d6c35a820f0daa1b042c2801903be03148a0825f120a1684563833d06e205ca1aad16500f10c8e18d887308624acc41987d113660ad20b9ca4f08460c8c3cc80d312220d544be894d119218840b9875302262bfc58085290a190dc621183230f320dc4069891106aa22a44be89ab1192245431081730ea2044c1d283cd16722d34596852727090dc621183230f322a3c06c891106aa22a44be88c9122a18840b9875102260e941e689ea867b083c3cc899f12fa4fc406980d91496267c4bc896d0bfe191c0f587850c2d053621183230f320cf40a6837115be2f4450d821101a6427c496437188460c8c3cc864306e2273c5658ad701a615041088a5086e30f2c0898fa90e321c8caee433d959a281c5ed86ad1789053614386ed06e23cb478482ff11f20cf44af8adf1832286c43281130ac6053219ec33d15ae284c5e586ad842226a21b8c3cb15b10cf614386ed1e5a3c2442982ff11ea)) (q (ReplayFast.packedGroup 6 0x111444d88a29b5312646d490df0e02548c49f90ab17f64c6478050dfa6323db26d4c4990bae36a43809523127e250485588a117f62f6c7124da99bba38e49a680371fbe25be3a78f748c2713247a98f552006491402d8e2f1df6437c78745ff80ba13247768eeb1dde016c76e87010bfe3ba47728ced006e4c6471145ff9dde1c049228edb05823b942ff90af1d16250445093191c4600dca4c45ffa48a3b6c2a684c11b5256c4753950b1dbe200c0b091950b01074e0e88021045e0a24a1481ef0bfe1e14309896f03a54706413955122f94686346927298eb1a3438c93b918e9462e220950e823b171408e512fa2d64d32890cfef1e36111478451038d624d341af836f04a64d6287cc2c117f6263c90e50e5a8121c049e34fdf9fbe502286fc7010451433e9a0955c9f4713147d18920a15f1264a9150a785aa08aa84fd3bb22d541ee22095529f47130c7d19079a6323d6a7d1cfa300ca13247738f4d1c620084904889d1262525c30d805b124e3d7a839d38f1f513e8e2618fa2a0074c647a84fa3a0061a340328f5b1dce3c447a68719263238c40108bdb045e4c9444e93d71eb224c438994971f463d82820c0212649400e03284c3200519be153866ea03f13ac277901da322387280dc3370005400e7ad8ee71e223bd47a693191c6208bc9eb43e780460f9a5eec62317b93fbe22093729fbf4d049e24fdd85ba09fa7d4d3b9215e13021f5c295066e1f7c1f54fa38c364c5a7ccc13b23153bd678887011ebd3b1e15086ba80cb01947644e8d90061ada70ad2d30b6137a6155926b09ee4d3435e87eb0d550ea615495de80cb019403e83a880cb01947104da1855e4dec35e4cf98f421e7434343a9898a33e2140c3a905b20a0267cced51bd201947108cf924d61a3498c80291b42017485884df1c2a0abc92595f50d7a4dec2824e15a4d61a3470a871b24e6591a70acec71d9a3b4c7628da100ba132476c846b28fa110c2ea87a71d1a343267ccde91d8a3b0470a8cf89cb30a9c925879b854e1e6c34690b105ba5114a3f946b075e077465a87750dd615545f04e1580ca388498c8ed30462019471093191da61c448588e590d1a0194710931900523bd470a87f9277d38567668ed31db2573470a4ef59d9a3b4c6d0805d09921c6c76c847b0baa1e9ca3e8c191d1b36cc2fe4cf980ca388498c8de919f22f3e346803921620b74acf923922ea32d437286eb0e362f3a67ccec500ca388498c8ed30e2237a476082311d8e33e41588e8d1cb300a472c4e8d9d8e3b145de871b1db211ac2218bae9c9f4c643294de99b4201746f48e4f24d6591c91184f72c9d393e6f48ec51dae019471093191da6187438880291d8208c46fc8ec30d260a9c0ed863b1c9e396603684769c9f4c647698ed70c3a3b1438884c9184e384665787488ca70a943294de99d8e019471093191da63b5c7628ecd0e22126c30e89891d8637a49f696470b7a49147684de98e22126c30e89891d8624f449892b91da24914b234d758ab2581c8b84d7388963f7a4c4c28b1311334630d864724c21b92644c7190d1a42c464493650eb6188c3048cd1056133e614a8ec499ef01dca7a41f3ac7a07ca67ac21d0c712a3e547857c99db12642de92cf254133ae72c828299bb46fc6d98580998b1f541dd4cc189863f7265fd34d19631cb49394caf8ff21af263ac68d0e32206464486230d6e49ccae7968080cb13140324c298ff6585a115c7a12b91019676a8c29045601947648c751da63b5c9628927113a186cac94c299daa017403296471852329e3468731124e4ee43118c88993f588c7674c9d886221b49bb422b80ca3b046149257045530a6614806499334bd41914c978a9e13dc9ee4c938a9a4d0a032c04b00c9323622182fe96cb2d9403b86e499131a349414c7b8eba157a63bc7e724e917262e484a7099931d63608c298992409a114c2c1045e0a2411446ab840a080c0ec87930ee9151e049802d003503360bc807b1c5a033435589bb00f23cbc00780310082010c0408f0d0aa63d042ac8f430aba156c6de8dc108ee11ec24b84eb1e7e48442da850922fe24cc49b893b1d2a42ac4a988a71896140c2a3940907361dd40768ee32796541c8b38f491e3e0ecc39f8ef88d57154c7a086ab019a156c25f8dbd1b8205e43968fed0d6e48a46148c4b829e4832357c4a10b6a142427780f7122903362a98f410d561abc0668f2e8d5f01148ab85530ab23d0c7a58f410b7205e44dd80811e1a17cc2ae855b1e9220c440a86ff1ad61d1c6c6851906ba55142e88f1f2ae6110c68840cd8ab23d0c7a584bf00f638b406686b70e321aba066cf4b0ab23d0c03d8e2d019a4954357cf490d5e3cfa066c179019a05441fd920d189503362ae855302f244049238c4b029e024c90680cd24524f42614c55b1b7a37042ae8e950ab23d0c25f807b1c5a02043968fed0d6e1fc43fc877518ea30a47974c75a52236441584c4b9d2a15647a18c3180f638b4614d17f1e7d3096349828498431e4c1c3834e97ff1c34ac54b9189ba4e54ad0860508e22b0a5bdc79322112dd634784c096b713745aac477005a1412272c4e516b62dd41768b9089cb13945aa82ef16c9139617582f516f506760ce819f0336065c4f040b389c613948588bfe815f15d42b9841a800702cc00180ae983f10dc98a90f697cf) (q (ReplayFast.packedGroup 6 0x133449e890b00f6371c032816d291d15160e98dd900ce08c438881f11eca37c481541f1893616f46768509099a0024000893f127a250446c8931126a07c424086430a8a40aa058c1d304621c44285863f099211f43a284c500ce38dc6ec8f710c3a00a46fc8f0321ca3d942a6892d236a11d431a80b0a1cb126c2de92cf25714146a48815320a1400eb2b82751b09371e01c959e9b5f52647724da989863d7a64cc4c51ee11bce37986fd1ee516de6768f5283a716dc23e808103a5091e12382511931329e408932e933b3c844848efa8feb1cb4b0145b788fa16dc3fa81d31e2a26749b54bdba47a01524cecedd1e324c64713849d006e3c3c2628f1720fa26747478ced01ee5264789889f113a2284a4888ad12622504784939d099a0cdc28f85d500063c6c09b9350933b36bc37686fd1e36225cb019103196124863f388828ba305e42e847f59b8e248423e81d30b6e400c65384c5133a1fd43808499006e4dec676850722a63d8a4cec70108fa074c5ed807b1c6e43946d49245292238941588e2903a2225c4ce8e3aa1cb38dc38084990a1216f4266893f127a42ac4858bfb1c4a1a4caf98e37196238ea5edc701093200dc8728bdb26f608a467685d5113a141c498915326e23da477f86931961329e8018499194e4dec283850922a63d9a801cf55200613147a887011c5e127401b90e526f608a428391531ea63bec7a786930b86407e6588f569b8f24842db94330932130c77a8f5f1b8e37247ad84c51eba4c64718803721ca2f6c1148ced0baa227477e8f591ec224c4349872d0e9a4f8c26086b70c3615543f895669b4b1e4c282492188fa074c2db8eef0e023b9424c84c31dce01ec711803719da3ba483e91531d16141c9b9921a8b6f16dc78a84c31e2236944a145b788fa074c2db8eeb1ea212642618f5b12423d8c8a9807b0a0e4dec71a49219ea21264284937b0feb01ec71a45b788fa074c03d85b70fea369449093cf22a6364c2a6957b0bc64764ac18041225243ac28d4da58d42019c3094921ab361274262937b0a123d4a3facda50c260cc22dbc47d03a601ec19385b70fea223c346871924aa0a1cb31849d045e2f6c452889d11f624c49f1861b0dca0aec17c871309863d823fad6490e421fd48d384c50c4612fc2ab806712423ea4652c7f10d6d16de2648585194a17cc2db84c512421c6480f87131eae38ec24c850926f5407e2c2847d23da38bc7188509203e353ca328d46a3db12749e38bda994b1c84262806712421a3492a86b709824ee48fb874d0fe21fe415882dd194a1dd426f855b08f647b40098c24a6f72f6c9b9d23d273949966e4926521614dc67a992a11ec9363e3468d8ea57b4af469e536b89863c429a3c477191e12f29a1c5730d6d4cae2e184cca63f11ac3a58b1ca0a341442f1817d2726039496c85aea62f026409a53058d2a182296fc54d22d637c245fc5c5261622fc2664e3d847238f2969c5d7215e46b48c5507b81ea175c85791ad20f54b2e2e292cb26154b3695188a4a59722fc9f640b180da309a005c02302960a5419b800b066e02c2959c023268d38f61188e3c859b1a6416693aa9187230c4a34c03897a300a948c10124f355fc99550738c3651d2650c97920e62024311931685cf0b9c65052618e524dc248ed3f92cae15640c5891ca4570abc96145ff898617fa133c94711ae24f47888f2305163ad41cf91a504ce05b490ec2bb00c117fe0e985ff00ba13147ad89c723af37247ae91938d1a1c6493590df8982464c35b45ff898617fa7d1cabb2b4536a67b193191c65329e86f8e388bff17fc2648f5f1eb2016c77a8f5b263238c401b8ced1e9917fe26281d300ca130c2ff499583aa549a2ffc05d09923d6c6e48f5f1eba016c77a931924d638c401b8f4d215e24f44a089311142525c4ca861b1d3213ec28192ad2abe49e426041d380ca3e8c2ff8ca7098a074c7b590b11032154c7b18eb920fa44ac74e41d380ba184c77681d31eca410498c8e3683a737646f881d31b5232220e9cdd91be215348c18f0303a212642eb86c1006e0084904889f114a227445088d9215600344988941292e13340e991d705aa3c5a8ebd07d08f63a7c007808b00f2062c75d4ca79f4617fc262805d194d47160798e96994f329c7a84e8da5ae3a72653cf530c271a3438c8ca72772184a644c8191c6d184e7468c888bff13147d18065099217fc30991c50bae126490e8f711ed63d9402d850920823c5c71b8701005212ec8eb952308ea3a7c4a084eb01ea57ea90ec4c9243a48ac02d8f131e2a410498c8e26a45712642eb87012a4624fc49e8941128e42ac48588a111ae2fec5ed922b26323d8c78095b51d7241f444d8e9d2467462c793489b8aa6226a915ce2520fa3874484918b1c51487686f8f67208238e28e2c0651f46184c2ff91c5093a48168018e2ea38b13247aa805b1e1e01947aa8f4f20061714717803721c9433e2ed85c51ed1242634982a72be9226e0ac89088c2717fc309849900ba132444d8f711bb23dac02d8f170e02548c49f8941215622845fd8bdb1e0638dc4968da98052596a44dc54d00ba49142608da9113601f498c8f1491371534260849900ba132444d805b1c4e36c483e934d006e3a3c3a79499219e3c6a44dc5d71bba3db478c8e3920fa4d34a7280371d421d3c79594991eea) (ReplayFast.packedGroup 6 0x1b362628f172b52007c2a2d07d1d3d0f9e27b926a86631a84033847d00ca0f9c24e80370d9a0cc46ee8f550a8a3d9c2a691530982141c9ce893b114e5264750815d232a52722a2cf5522fe41f475043318d9a11f4032833107ce02c40408545093a1a84033922324d641f44c78b65178e133438086fd1b6232fc78d4bc789ee1a8403385b30baa2f1c0c1854d13461304abe92aa978f373465f8f6896cb3d3c6e292b4931f00dc24e893d128224c4450939d0a0e454c7a794991d3515160588037093a49ac83e888d0a8a263c3808f0f22fe3a3a4c7c0b124d61a840338ced099a37142e1934d203d15162c2849d0d42019c23e8945127a2634498939d242223c46e28701269a32c42a247f5802243ba366cda908fa019419883e7131e02043fa80b1010200dc24e86a100ce49ac44684c31b923c447a68efd1eb20b040c190c91346186c4d091391d32486c452889d1142263449889410d9a4e7484584cc93471a4498d49a18d1e557a4c7c47d00ca02041f38037098650cc77a8cec911b481c01781d7054a1a4c102867d0d711fd62618ef486630cc41f344cb84122ce4869433180960cc21f3c47d00ca0f9c26545459eae595477d44cb80f6132c058847d1c72020471387010fea15147199491248a364c7148e2520a2204470f86cd131e2c0a2a2c0b11c6a020471387f50e0211f443385851c5e14242de84cd0a8a25146d58e3a8feb0aec16090e31c4915162f7872d0fea51946a744cbacc6130c83c43e788fa019403d863f066302c426484ca83a711f4032807b2cc502c605883310162074c2618ee7111a3bbc34683e70dda1c349398ef087cf11f42a280650162223477789a31dd217141f380370096074c24d863f099213344a088a1258251dc745488d87ce012c23e854500ca02c42618ee703a618fc2649301111a3a2a1f3c0b107ce268c4d08ee8934702c426188191dcd26861f380b11c4611f42a2806509863b9c0e9849b216201f42a98edd1d4e4b2c83e8e8a87cf02c471183e71dd2074c77786f90c3a11f42a2806509863b9c24d8ee50bae13344a2898d00fa491476e95011db50f9e0e980b11dde1be41f345458162074c2a2871101023b722a2c0b100f6388c01b85451dde130c77388191dd233b4772454583a61be405884c31dce01ec71194131022364c77483e7a1ca3b920f8c4e30a2d02c605881d309364b1444e8931273a141c9f1861b11422504262803703e20f9c261896f0a8a249c9b88f5d19263dca2a2c1d3093602c496288a112820f9c4b7804b08fa132431f84c3113a24c490881f1273a141c9f1861b098a08d401b8257010e15149b891531eb915162a2859092df1c348db45458d1a132431f871b0a8a1b8c3888bc687cf0f9c0f881d301624b1424d889d12624f8c30d84c5124e3d4a44dc70d26550f9e2628f530162012c26483e7010d16467b488191ec10f9e26180b103a64b1424d889d12624e7428383e70b221c4478891531e2516461f384c303e23d3c0e980b1258a22844a0849b259213342d980210d1a2274498939d0a0e012c31f84c908fa20640c185af1e223ad4a3b8e99011626844d181cf1dfa0b748d1827f054e480a2a2c71b18050f9e0e990eb03e21a34058804b03a618fc12b849b258a227449893e30c364e744508941046a13342e1858916ca1c6c7ab41f183a602c4962849b113a24c49ce8507114225042628067280e11f47b88ddd1eaa48442618f671ebe15348a984c100ca4d345ff896e8163130c0f8847d0992074c31f84bd1c5e02c471886a109360f9c8588c890a9e38cc28b85bd0a1234942b3847287cf07c423e84c903a618fc25e8e2f016238c46c486a100ce38e437c90e51c661534260934d08e50bf60368c1883e302c42a2807d03a607c437686f90e221c347888f1923423c6a0f8c1d3093611f403d80650bae133449e890b03e21a3426082fd1e224b9c2a98f132b6a3aaa17ec47d00ca07c434681d30936175c26684c10052251447d893f115a1a84033863f0462493c17e83e71b923d6479184812c7e0be417f82bb088e363c7b044818d1a39621f3c68d25ce154c75b907d20563a6c27583e685fb074c118847d00ca07c4346849b0bae133449e890b1262251447d84c90b0a1424ada85910902163c0b6861b102201846e386e305761c6c17c82fd0bf60a24b1f8fef2c263aa20f8c1d30d42019c31f84c908fa07c47888db11e32187487280291e261534260868f269a18d43a78f1b0e9259d4ae841f183a6126c2eb84cd128a225447d893f215608c492781f111363d7c791861d17f619a477e87a70d260a9c6578f60913700a43508067113637747b3854d098237e69a6847a91371a840338bfb2056226c2a69245098236b49a6489b9e4a242477f41f183a6126c2eb84cd128a23ec118924f127a242c87295b51ebe3cac75e81f111360a2478245918b7a164489384cc8a8b01f405881d30a8a37e4875c7111e1d37e634681d3093611f403d806521623d3497385531e9e3acc45f907d1d2d15160e98545133b1be43888f188a8b02c40e9847d00f601947aa8f0f0c3a37e42a28f4d1df649147a7454583a618746fc823109361714266894511f6493c4ce8f4c8163130cb2e80b08a17154c8c140b1928613147ae81d30a16131471b8711093611f405885450f521a649738f650b7a)))) (q (q (ReplayFast.packedGroup 6 0x228c498918501063a7c01b804b1daa03cc0a38b771ee61c9c0838f5326e248642e685e505e62a6a382c04b00ba0a1c8bd802f1e1a37047a38dbd1df249ac346924b09820a2c35e84df1e3e4e3c1a28775167252ac0ec86090c5e434c10445ff80ba0a1c2ff807f215a38da2ffc28701233d1c017926b0d1a492c04845b78d1a0abc35c4581a58e44e2125d22305ca0cb493f83e70556092c398897124590bee04982e5065a00bc154834305f64e2cad14571a5b22222280c0c1040d11460af8451039913a68709202893b076498242fb876244e4a65413ba4d6140c27d92ad1b41033e935850300721a34013938f101244e438d91f703b2568c35c932d0176081a058d2251631024628284df2161017626280b1005e04ec04880cf03260174264847d05f6016c03e8ddd1ee249fc1258de885f704ec04880cf0326017405882fb133a127438086fd1e2e36c478a8f1b197e49aa24ec99d1bba3dc478c8f6d24d61c4c9a68cb11ee90bee04880cf03260174058849d05f63d4c8578945127a25044c68931114213a46e7907d1c6e3a7c00f920889d33c5c6ec8f6b257254ec7b28f03125a49aa17dc49d019e064c2648087263213a417d8f131e1e439478a42fba63213a40589207092e024483e83e7244604ec067819300ba132428085c5099a251449e8947131a24c446b82fb1ba23d4474e964f24650bee95c8dc51c9e0bea280d319240e125c1f392231ec6373430e964f1c9e3c944c48efe89d302c4903849724d60244067819300ba16142a6924516ca13042eb934d099a36b46e88db1128a2634a9d449d812202c4911813b019e064c02e8ddd1ee23c641f3907d2c9e3a847aa92d31e55126e401967a87a3140497d42fb9eaa3c3ca9d8efa8277024405882fb0276033c0c9805d098a00bc6ec8c8f1ed50bee17d807d016204ec04880cf03260174264847d077613146ec43bb805e4d1a17dc13b1286024409d84c90e0a0bec24d80cf032602c41dd83d1098a3ca47b28f030b8a04749f68ebb128e4bb446b8e9f23163d4a1e8c5b7010d0eee04880b1244604ec38282fb0936033c0c9805d08fa13146ec8f6507763aec96585448777154c0ac84c10d2a46a48de809909d2257409742fb82760bec4a1813b012215348c182b50162488c4bc849b0c7e033c0c9805d09921274ad883bb07a215c409b84c51ea63c0c75d8f292a460e7c14588c287a3064c403874b224211ac68c8ce518b626b41e88f28893b04ec04880b1244618fc067819300ba132424e81630ae2448498f84c5165515c62a68c930bc21e8c6f8857c893b25e42a69183031645f48b68061100e37c4a0e82e10b0202641db8b2e85f704ec4a180cf0326017404884990162488c17d813b093613147b98ebb20fa176c2238bff1d3e251c09c88d7036203d47a944998a9a324c2f087fb0f4646fa17dc54d031605648b6880f01325072133c57324d504ee3468091019e02c417d84990dda1adc92b819306621a34133846b224201748588819290a154c2b885ff0276171458c449981220bec40c907d093104ee45f868d04ce064c09d8d371b6a4a3224cc0b101221a341339257019e064c02e85ff0b8a22fc4b284cd093a1264902496582de24fc4a388bb11ae4c2c74791a51d2122fe85885531d72366494645ff9b9a4a347b142fb8162495c048907d01220bec388870d06623c6a17dc0b1019e024424d88190326017417d85c5099a24f44a3890b11ae42c42a785530bfe22fc7558d992446593c759918b1d5917fe74395b51d2d0bee04880cf032601740588e9b1e263734858922307ce154cb278f4f1d6e41ec7924267855e57d2048c47d019e064c2ff849b00ba02c426484c31b923d342eb82671ebe1be402d90e5099a3c447ac8945128e47d44c688d71c6254ec01380391dfa075c00d8e4f1eba58c415d8d8502da062c0c78eb51332469474c80911e45099e067847d032617fc31f80b1099249fc447847d019e064c2ff84c31e9a175c24d807d1e224fb449e890b0e2200e405880271b920174264868d178e099c7ac95b51d6a024cad1926b0982157489c4267a50a3bf4346894512ca01f47888f4d04ce4fe41578eb505f63d843d3951d0fae531c2604bc78d1a11f406781930bfe130c7a685d7093601f478893ed128e235c058802700ba3a648c58f2324d61304157935b0d7a137c9259264931f1a3438d86e28e0b1c143888f1685f7363c15d950b131e3c8a133c94511f63c440c982671e46062c220828b243a0bea2dbc07d0072009c0eb8dc72a5645ec2db801a931f0abc6f345b7824e478a01dc03b04110cc638d91a083a7488c017847b2abe4d22067c4c503a602c4911833108fa01942648067131e12642db804b20fa033c93f89c7178d16de198847d00ca16dc0584bc78e3259fa4c7c06701620cc423e8065099216dc025898f24fd16de26485b700f649fa0e9c1d3098a0cc405889c700ce130c8eb498f938e3d4c6e291928b6f271c03385b700f61a3438c926b1b12437a0e9c0b1099211f40e98923809649fa366c49b09323d422dbc07b1c6d0cc61988c990b6e0cc423e80650162219c44780b1240e12ec83e84c5019f3d4c71b8e9f006e45fc90d8f65019e22722dbc33108fa019444786cd124601f437c84c51c6e00dca0988111b2616dc7b246cd9246223c366807b2b35) (ReplayFast.packedGroup 6 0x24c49088f6323221adc96484eb0fae1fe475c8f6f010658742e58564811b02dc107868d0e3a295405b820f08fa01fc01690ad04ae1c74346935723221adc23b89970a06103c1fd8405081632d4046808301423c44b2584e71d55028612b82fd1c9a3b3c0508f6085fb125c12b82fd04621344273878106721c3c09e8c170b963b32273c54700e6483219cc7811d661c3c2e58c1685fb0bf419c434b85622f447d68c1f24050ce612b8ef11d82388c38785d31752305a17ecef128463b02126c70f1779083e23e820f28ee1a3402e8f451e1a3b8c118847d1e7e127c126871b14aa2b82126cf4526ae01ec79f8f411e96172c3d38ecb0bfa0bf43ca420f88fa51dc3468df500ba0094925807b1e7e3d0476585cd1e8a3d2c2fe87b30f4e31fa067d1212a5a3eda05bd2850d1a033c38e93b92162083c03f90ad240e49ac24486b709d613ec28187d7271e20243ba808323ee0764304861b0c5e2e4405a81fb067226041a593350126397405b8e311d9e3c447918f4d1eb2110407d850914d102de09b849708fa02dc1268e271e1e23c42e680fb12290d2e41385e5270d02de24b813702ce151c48e8031049a02dc2d985650bfe2552126ce211d9a3b4490885b5069502de05b824d08820d1c7a785bb27c60d2e9538564868f173407d8a6a849b3c8479285cd01f6142454640b79c5238cc71784410b76142468340b583b200ac55d95a3040e02d405b80bb24f1083e15790ac819f1a3402e847d1b823c346de8f451e821304903926b28ee04ec03d84971e7e033c1078f1f1d9617349df8a510cf211047a5846b2645083e02e8f1f1e823d146de8f0d1b824a14015868d08fa00e403d8ecb0292110412684e723ee4cb41078347040e32d437286e3132e2cf4413886f10d23d0c9df85bb19ee2c621a3cef9068e0d040fc834b016e024caaa8eb0841f083c2328391040e32d44cb44e79e1a3c7c76584411e8205247a5846b0e1e174c58e8d0b02ce4b242fc424d80ba3c3478f807b1d9611047a2868d08fa18448fb879b049a1194273479b8056080c1028341196a119462d8bf118b118467868f1f1d9611047a5846b0e1e316a306c06d0405139e0368c5280170d0c00588c308fa249c65a928b010a01f402e8e2d1d2a3d1477c801f1dc64b1411a81d1113e23640f78337117e0ab478f448195ba2b6432a8ade857b26b472a82311c910226273809a80171a341a1847d00161c74858809f215a1adc04482b117a23eb491c92032b3e156c60f800f0fe25912044c68d0e3a1adc856807f2162027c12b87f9080a103c0448eeb1e2a38d47b7822f01063b4c5d2844715a10226041871d0d1a01fc858809f0d6e1ffc3fc90ad0816103c046840507f6095c23e82bd01121b8c30d8481006e007c2518ba9247e42e22ffc9310909120671881471c41023612b808d17522b6456e86550f662b7a046ce271c46023471d40898ff24e3c346871d00fe42c419a848106ce20bc044911689031fe43ff868d297a597c9c48b85020e1ecc282898b14ce3c3c76684471ead0cd6964883503120f7c00a812c857b3a3c71e8e891d460286387844717e5027e93580919be61ada046c70f167d022699a863880171a3402e8e951e1a3d147a084c101223b8c11884810f3638b4962889f114a22b446c88fb01123be415382dd1e3e021c005800f002617fc94492b681134b1444e8931114a23ec44f88d912ae128c01b8023046201746df8dbb0d1a07447d992b303de18343088089011a022c19a809f01423ac49648f4327c64cdc66882f90e360af47a5897f0b721f642b2479b890201747a2847d0f362b865e782b08f3700a434684c11d2a11dc81584df1e7e14143ff878b277e3d2c3d3807b1e7e3d047a585cb1d9617f407a806b1539120602e8f451e1a3b8c118868d1e823a542408f1f02960cdc3cd825717564a741a8479b8052492c1a88ae100f605aa240c05d1d2a3b8c0118f451e1a08c46de8dc10d1a11f42408e2d04ae00dc962889f010e236435e87ff0f363be40e892b303de022c04f8eb102a22b22240c68d098200a49258def08f5024602e8f0d08fa481c04882af1e3e120425e45ff8d1a1adc9df86ed191a3d2a240cf411d2a052c34684c124d6137c275807b1e7e141476580f50b9a1e3c22093bf2ae21f7c7a5434386860a1c02e88be868717fc02e847d09020d0c14387a91e8e29fc34c82dd1fba460c1408017196a567c37286eb0b4a2f2a1a1c28722f6120402e8dd51e8e3764569807f068646441018c9509f6140c59c94ab03b207548d4877506e613043e487d52ab52cae0418ed489eb209c2f285ac89030a1c02e8481005a1a3492586b9215a13d435e871b271e20246e0813a935b4e7c80982351fd125c61ab836304b657ba4b2c6d917c210f403045ff850e01742ff88bfa4b222fa461c05d24ae22fe0428f468bff17fc45f84811e2e1204143805d08fa3d1c7768f6b1d3e3d7453f87a90042479434c82dd23062f4444f93eb073622eca5b8eba89030a1c240805d215a3c32240c05d08fa0a1c856868d050e37046de8ee3052a0a2478f8ef91fba004c24048bf8bfe017423e88c3117e3c3403f8e2691873d1c03f8e36917f0a1c8568e2d1b8236f47718029052a0a2478f84811df11c161448e248bff17fc1438705215a3d7478b8f6b1d3e128c00f91e5113a)) (q (ReplayFast.packedGroup 6 0x18b423d80130c11230e499832712de1a8403383e9175229a412b80450d1a0cc483e850d15be2b8444d85c3128a24f447d889512160be415d88c295c33d5c75185bd283e4d045eb4adf9e363a3c7878ad9a8de226a534cf15066241f47b78e9d1ea2170c07b93b3278925be19386a100ce24cc1f4881917523d8c254833120fa3da474d8f4f283e4d044b749c99006531a481c6b7100653ac34686b92506575415843e98d1a1c7c9dc89270c5a4a0a193c3e9064d18463fc88868b23169c24a43e989860fa42c889af1eb516462c884c30c2222462de8f4c8c2324cc2618e31046a12a431f859100420fa4346861104ae3c443888bd7128a250426088fb112a22840438f4d12060aec16e963f05f118462c280450d1a1c7c16a8927010226ec9978ecf087a2f8458086111e4626b44b08efd2a5222ec46c81d1051e558c0f78eb5066e151c74c459189860fa47ac859111223d6c3138f4d2d0217544138f609123130c7ac89331c620fa411a8ad91e224e9438882bb05ba58fc4488efc8b23130c7ac89331c620fa456f8f5b14d251544e486271e220aec16e9681045e58fc41385910e2654e49e24adf89863d644998e3107d208d456c8f11274a1c4415d8bd705ba2514b1f92a295b33d642d2c71f05aa26ec99785a52161184638f82d50c2226ea534c497094e4fec7a84903808a26ec9fb8463092a302c30d890294a31b5c24a49ad8e3e538a461c593010d1d4615d82dd11860be22c9c58500f24fdc0b681810376164c5f08bef0dd621243a84933a4e224cc0058f2e92ff4c648074933a4e2002c499807b00ca3abc4bf8f35103259024bfc4c31e6641f4749912b1e6124ce938800b129a590248acf451e7e1e9c7a548f1851e5052012c0252279230e78582891ded20d6b208f2e905b58b47704781894a25ba286c7110a191d4630d866887d3002cb2043358562139a17bc39f0516050c1f495b3123109c622182f684c70bf471a41f383a20a3c19b802303e5033638d87f91de5027e3a8809e811f1afc9b293388017023c92b808f0d1a1c7c06694df00160ab492a40cd84e2002c131808f05ca0cb438f868d019a49f435b82d5124e42c4115932f271e188c2ad92d90eea1fc43c78335232205aa138c94d04c70174758808f0e3e1a3413193b90f0209c400582e5065a0b54493932f0c4620b4417c02d0765098e3c0826304e3023c417805d1e3e3b8c74a8ef9004601f41388e2c905f1c7c15095a52406477a3c0c68d25ce023c317c71f05aa4cbc858868d06621adc5f0856d087a17fe9e8847a819b0204047c08f00ba033483e8780819b17fc34692e7019917fe02e808f0bfe18bc3c0c00b138e1c646de8dc10d1a1d42317d07d0bff017406685ff129a3ac22ffc05d1d2a03342ff8ecb1e863c340b7930b0272425c4668331105d17fe02e8f431b7a3704047868d0bfe18bc716883500161e0438c89c71e7e48442da89330906255c0b686b724d616dc89c87d70f9613ac78f8c4b0aca22fe0a18eb0906b01747a1907d0bfd18be02e8f430bfe41f431745ff80ba30c474a426380161c6434686b7232242c427d8dda811f20d4047800b0e321e04066805d0d1a37047868ee31c5a36f401b80211e7e1284a04889f113a255c855893124223d0c92a86b721520a1c8c887d71d6213ac2818ca10bfe19bc3fc862317ba3be47a586e5039e172c15d800d0aca045413148358c5e023e4a6805d1e1a20d4047486b865e0ca41b2835710d5023e02e8ee31c5a36f475880370042184c7a284a323ca227c44e893127c6186c45f8ef903a20034047808b1d2922fe34682dd0dd61b9438d8be727d210f48d1483580ba11f43468dc11b7a42c430992e70a9e3d147a18f3f0a2e40ac19885091b6651f494f8f4a905f54547a547d998021b9a3cdce091c0e1dd23cad1f71575199633291908f0301747a047518d6e49ac332d38f227117fe4bc8fa8819b01747a0862f019a17fc02e8f0d1d2a3b8c7168eb1045e3cfc04580f72b1212848e48058819b002c317868d00ba021c06684c08c5f4c64005461182da01dc65385928bff002c38c868d013f027c26044e78d1a492c35c86bd0e3651b21d9d13908f50d2e22385d31a15002e350800a86871b642d28d84867316dc923926a85fb2ea41188e22812b0254049855e857b4cd426041978462052c0cb844323120faa01dc0291c320a940eb9253076600ea138c0370485083e9c78c7b10110156332875080170d0c005820f00aa3c5c7ae807f1c6e2cac7a98f6b0472128c01b847d0b9a03ec02c88a5113a228c47d8931230a4d8c9b88f73104e179439383e51d7604f40d581b102da10fc2d685af270e15549bc8a12841f021402a4199846a3fc20cbc70f1919015602e8f4680170d0c005805500fa021404740cf9c8e3c2205bc0cf1e3d02364d682bd1cd1015605b868d08fa083c38e90b100fe00b4856805505620d2c16e8bd11f5a020c8fb8d8f0dca48e41389203024a1b4423b84d119fe122c436808d1dd638d47a88ed320823d8a046c257011a3c447848ec52c2a0524240408d84ae13940468e4d1d9e0284240408d84ae0234118848101423b4476685b50a12302a050c199032e2fba046c2571d82388c76f81491752120202ac0b7041e01fc38e868d011a3bac7ad8e351ea200dc5d480210942015444f889d12ae) (q (ReplayFast.packedGroup 6 0xbb458e8add05d62bda176c9ad05de0bb456849ad95960bd457940d9a5b2513c85f40c9816215ac04694050d1a021c02294eb26d2041438d893324d61304a3e810f09be1dd43c980d902d244b493192c9024a1b6406440d9811a49ac9b481050ad653ac34684c109be5014058810f0eea1e4c38d947d005e139c0438933250a26b40dd90d101b22d5c4dd87f50dae04b44828ac7029e41dc26190568287050cb074089811242c24d6c1cd030606040bc8905226a20ac796926717c2583a499c71b008a1a349fb86d7092a17cc2ca84c090bf59dc4998d6d10be343a499c85910ae21446864927907e215c68848d396522c341e68afc9057234c57c8b09078e2bea33cc1b72a3d173e21e8be0816302c4046802b008a49ac27380bb03f102c693880b0883b320462283cd18990c2678d8a551e59053e8ea814396462d445a641019e3e3cb42e78a50819324cc62a8a511e5902c62b58101011a52ac8b2940510561c6c4d6802b118653ac058820704061ad40a790b1198a0324aff4101935a02c40a7808d0056230c85f882b09ce15ac022871b29d60234a0286b524d60326082912d038a498c36b86d914f619e489c897918aa29444938f2c816302c4a8f80b10ad6023401594eb135a20ac38d81050286081c59c90d1020a011485889bb0dae0b7c24a810101920c240e64143805600640ea94a2816326b40c0808d299e15ac01588c329d626b4415871b020a29e485f8ab70412081c35a90d10cf6023408294cf14f21c6c3508193028606f40c18be114a202c42d285c323fd02c620e80b0956f00649f74a798056024c8fe916687bf06241ef4a5585163c1a528d66b1fc635b44218d0c93df1e8ca7040b181623c7a4d6d2710ad6021a4b7d207011924864909275110524f62218d0a926731543108927924e33646784927924e0f641e68ce2924f32f41e38ccc9207137424a48f59a2e190c68a48c383ae0a9410448bf8872547a2d2c5a51e3d20ae0469271091220aa0a1cf2d0286107221cc43d08721b9a415c68d27725014332414382863d8238fc78f21e510764698b0715f62c2420e8af88c5f3d040a58e948b4b22fc7a04593a50e04ba1f1c3e315e231845714481993643546b388491a15050e0a18ebe87bb0f7424043f3966e211459d43dd87ba198cace43dd968e19645a043c3961e2ba41e18b1881633c9479685c301610f561ea83f307ba333c1e48ce6840347c41008d81156e214468f43d5887e0f541f9456ba4ae02321f4d0711ae50cd63ff86bc864f1f541db42fd8882171456f42598ffe1dd2126c4430e262b7a0cbd2d9289e0eda089d31d0035013646f91b90099023617e808d1dc5033621e9376811b0bf40058f2f135e0bf4499808d1c5a3d1411a80cd126636dc12b8803129a0bf47588e2d1b7a0114858881920fa15442a794c71e863a5419885931e963cfc48a85bf01ee432c2b585fb27ee29e436b84952106118c50489cf022627ba066c2fd1e3e24cc7168f45046a02344a68eb1008a033412b8f0d052a41f41938e95027e0cd20adc33726510336172832d07d1023617e82591266023412b8f45032e01147868f41010e033414382891bce3be47a582dd2b3e4e949fb81bb1e8616e41748bee819b021c2d28eb1216201147a080cd0e363d2c0ad814126ae3cfc48a85cb18324fdc2f9859514a1056e38d8f4b0dda021c85880451e1a3d04716824d274a3cfc15d86d70b960be424a88f50b2a22b456b943f02b63a52126c71b1e9601147a08f430b7217cc56b8bb70386498c35a8bef0db2306c4218c1c819b021c2d290b11e1a3d146e08dbd0d1a09340a0871f019a19949ab862e8e3f37046de93350cc909367a2868d0e3e4da43fc840f049a3d2a38fcf4515ba1c3c52a8f4a8b4b42c40228f451e8236f434692c90ab6226c38f8f430e361b5c7a584950b7217cc415891506ba1eec60c419785fa3c3478f82951e8201140cb8eb102860c9c19ac2fd1e3e3c344998087037606d4568833508861c6c7a543279d623c7c1ef959f064e3be219acadd15920ac416e959f159606ec2d2419785fa3c3478f82951e8224cc346889b05ba0cd4158802d0d723a5438d81971e95199633286b69137011494480868e3f1a34a7590b10d6e1ffc3fc92872b9a18be31689968c27498c9fb8ad68b4b0bbc568432784be0e7c15890bf175909662d282fd126638b47a2823505fa3d04346871f27720b941968933008a249c16a90b1010201e4319862d265e3b2c21e8be116023c7c4d6923902923be41938eb10322059c1cf835d04b22b3a193cca5250d0bf600582fd1dc226bc19382fd1266388c77588c3175212a440c8ee9066241f47788ee515b23a2a2c9c68d12050bf6499800b0c5e38ac19386a100ce184c499862f1c6a29a4499862f064e230c12b8e271c6a0bf45958e33129a387c346804512de41f470e83311c76170c38892cb113638844a2893d11f6225448582f90576164a595c6a119112b8622185c315bf2c7c17f4a69894a38ba461c6a100ce0fa4193462f864e1a8403386130c5d1d462538f308c5f230c00583271e6e08d425489330d1a253440c8eaf1e6a18bc7858257066251dc3888f3d1d26226c2e192d7128a24f47ef806511f6225448580310ea2164a461c9af0de2230c4b7c32721621a8403394eb0d1a0a1ca6392810ada) (ReplayFast.packedGroup 6 0x66c03b8b9a87e7259441d85f900160ab44b189330e1a1bf415685c300ba3b5c7b6922d0d7e0fcc7af8f3b028e4ef475043f392de101ca2f83f292df1ffc156883b09022c643ce87b707fa0e545308077063924ce4b2883b0bf21bf400589330dfa20ec156896300ba25bc4d686bf080e517c1f98969277a3cea4d6c70d0dfa3db24b7c6fd10760ab44b185c309021f9c62b8d0f21464aec1ae835929863334684819103da2e3c0b78fa692cb1bf44afc00b03261124499493d907617ca499c00b010233020b9c2ad100653b441d857b019205cc084492799e60f2466d491b9076258c6b5491392c6320a469d4eb1c05218eb26842d2a810536ab5814d1061217649e8fc0909711ac8908d0a82c30ab40b0445985ca0b0422c94571a3627d4172825f058227fc65b42438dfa170c40a86ce809b0cdc1478243073e04fc8a388c1009a22f222cccb72ada328a224c83b1006537c0af82ad08b253bcab592bb04010c9e5f98b73185d02ce05983271096404a132c44904c90f8693586b90f8e491a1e7cd6b173216346a743cb879e2bb462383cb189d0f3e42e83e1079e330a42ecb1307922c1242bcc9b0902215c430884f1afd215e2408c9b1a36211c68b484b8dfe4152424cbd5130104c60a881308f6b34ac67d884d1a611c661af89ef29924e2a1f9c3f310ba212c5a7450d85561afa1f4cd3d1a8220f469f43278dee1c3c80a40b38e26143437e9022813f0c9c993408d906e20c41ac87590f6901a6a3e926a804f21641f4400b804e01a4350800b01661c6434693b918ea02344e3809e906b53acad340d9aad203623ecc4bf0fb120ae37d953a8fdb4e7c5e94161923605822edc28d0bb5139e14484e68fcf2164493471f8f3e1c7a09dca4902751f2625f8cea86ff21241bf4791871a2e1a30bc2ef0c2d0ba625082e88e3751ec01342d38e520b4a36cc6991fb91ad620d895e8cdf00bcaa14621ab32503a116c77b045905860b091328bb71bd46fb44e78df6383a1a1c02725250ce6257966c85d3007caa642e793aa19ba127c5e1178507ee3d2908c83f34aec851824f040501b610a86e8804f002c03486a10166009c03687f71069074e3ad8769101104761af836f04b501b6046811d00d2481c036927e823b1a8400580690166009c046868d023a1ad41018b79196a07e43f5880320fa074c1af94c883f30234350800b00d202cc013811d0d6a00bc273800b00d2023435080b3004e047435a926b04061e44346922b21b214120a1c2e905ce2fba08ec6a1001601a40598027011a49ac858938f0ada0ce2059c0671bfd009e34693110d1a009c310808d18721af4157807b08d5009e3469311023a0234346862126d200e4942807b1032545c2fe8027218e4b2435e897921620ef415781fb0686059c48980b2804f047440c862100f617f401c9517011a4a149b4868d004e01a400592c90d7a25e485883bd055e15541a18167122649aca3e844b03f2050c70241f983f2568cb419139120a05a44158ac72049112e3fa80bb1b4904760cb86d9011a1884013844b2b2e0abc152894d216249acb3a85670d1a1adc034800b00f63c2c23589650bb640d481e90071e5a3eac08e8fc48bb7176c52846d98c42112c034808d00161a34acb82af00f617e40fa846b24d61adc4b2947d14a23cf233cc7f51cb918be78e8f0b05163bda310c069097a25ba2edcf350b863cba2b5c2391e15158e6988d2f107a34b2225cc39011901a64d78068865f070c0e5857e80d31a84b30808d00d253ac911808d00d25014b3e4069a4e201a2132ca2d2c0231c20fac26503ea0cbcb088fc887d30bcc78d42f1831635d2064cd67019235a2035cd0b18fa0bc460b406980d6023403482af280a1a3435c86bd020a1ffc3f6938929d61dd21cbd0fd218e080a19ac85710c501ae19a806a84cb0fa41328fce866b023403482af280a1a3485894eb09120cd4943406b811a01a4157868d0d7a1fb403590b0865f171c2dc8fc683eb176c22585c31fb504266b58d691086342a080c3c51e3d032641e8d6a816318bc78f4089972a0422035c55f09be49aa034c08900d202c40359271210e15ac046868d010e19e40e381c9036e011494289bb0dae1b6424a839721ba49ac1c490d7021e42a492383b7120a02ce415810080d74da403481f5011901a6044856b011a5014346871b277203240cb87f10fce0cbc013803f00d201aca9e940b091e02cc3ba432f832e1f9c3f8868d0e364ee40469405010e12240e481b7008a26ec3ba8bed1112130437084e30929065e3469310819347dc2b14089811a03240448197271e1884935420f989a31141e08c5683eb4e3c19c4197816202240b580c90fe21f9c03d816b038a070c38d95c7036a05a404694050d1a4a1445f95c109124ff2044c0c911a60224938871b0ad6021c8688933216207340c18179041d022693880c911a6065c058856b011a1a340438b39008a022404692850ad652ac49794e70f920ce20cbd27101921a3446980b10ad60234a02808729562ce40229285125e065c044c6b9011207d20cbc19702f20cbc09648d381920234469871b0d6a4a5c10148d3a4e2234a0cbc68d27721fc43f39287032e57aa469c0c9271e1a34260808d280a4ee419c87f1091242d493540c9a4e203221e9c8d319d232ec1e98cd290c721744318d1c85db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x764a1e909d040d071e46f88a500b105ce5fa847a82130b9419682ab2446071a069c0a31076002c0b993191236034c0e4907d021220540f488031e3e07ac0fc85bf20223e3c37f844308b2346c8049111111a338419b8ff483f335ac55086ff1caa404407b8f8483d720ec8988857071e119c1b4810a83d3205435b94dd0d221a3c27e84f70f3616fc6b586ff065a37f40e9c6b7269a53720e4c83b18aa034c005883b1236028c08488151ad61bfc78640d3814607240e980a302e607a43fe94e51e3e41f493e800b1076246c98c863f0d42034c155835103f220546b58d5f19b608b46b78857061a0c0460e8cad03d608f44708614845b517c8518d1106b20f044978cf283f320ec73690451f263fec07b8337149a336c66a9131108a335a069c1d3014605cc0f494e51e3e41f493e800b1076246c31f86a101a620546af891303f2215c5af9111124d07a6172832d0d6e1afca6e86910d1e13f427b934d0f361e749ac85bf061a217a0e9c83b18aa028c0b980d3102a002c41d891b03a6357c0f482ad05563c7c116830d28c2307466d81eb1dc508b641d88571a221e24a1d880919b61f2c1e08cf283d3028c0b9800b1076246c0e980d3102a48b4489869103d2357c41d8245220208b2122cd5f0c7e20ec35081f910ae1004116ccdb03da3b8a0fcd45f2576344466d90850f0a07b448089750c3107a641d89b507c207e4200885683a74bcc35f82ad1e3e034c40a8d6b1abe35c41f988510fbe0c346b78ff7183a50ec0f58cda82e7028c069881502e607262df8f3e82e7002c0b98948838f0f9c9aa41738dee3d12084c0a301a7002c7a440a39076042405180d30bf6002c88981d300ba05cc40a81c5039607245a58d1b156224f4401907d0ffa15cc93594671a9a0d440528ce107ae3e220b9c05d0212028c069800b04c2271a051c0d3263205cc04385c303a6002c41d8109222635ac40a80d302e6028c02e86a100ce002c469929b1e7506ee85294668147002c2e18d6b102a3c6402e88131076028c88c884d277a4f64a3340a39076028ca2f90a31a160d6c1ac8395182e01ac17582a705c632a2069c1bb107617ec0dd800b1076042488981d3038e20540e581c5039206f468d8b4b15622e9c1be80d30be6064c27841c780f606ec0de81cb00ba002c41d81092226074c0b989c70ffa15cc3d9926b04ae3cec19389bb0fda5214811916f132d06ee00585c303a6252440a883b0212444c0b981bb010e071c425846b10ba3ef20e3c83b0ffe1ecc42b8401080a335463e81c71dde07a460b838d048a09520e3c60d240d06ee00585c303a6252440a8817102620ec084911302e60c5419d807b107651646b388570376071c8688d5b20fa2e6454d8c170cba034c8118e171d023e8407b822c8677002c2e181d3129220546d4431590761ffc3d980a3877e359c42b840708020fc40dd81c7166a33546778b991536028c1bc877d0675042618a86b7001620ec48d81d302e61a8403381090bf627fc2f9879d269a49acafc815f0891042602e93190b8620ec0058109019235ac2618815010e0e4435b84bf065e40e447594668903017478544498d5a1afa18ac1d30b8620ec00583150bf6002c2e181d3062a20ec4b1814d13fd0c5641d8d691292259441e90cd1acd074e0b9800b0e261bf478c41738b861a84033883b001605cc04081d324fa246c2fd83151ad6205402e84490fa2234c3da8b8309011ed663e875507ce24ca224c9d50d7d0c5641d808103a617ec005891b02e6170c22486fd24fa170c3e887e70f6a215c3d6831512de24ca3e8d27d10761f4442b831107c224cc3d647d190764c64a2f91311dae3cac7af8e391eaa11141a34449801620ec48d86bf0bf611220e9c0810b8620ec00589ad03a620542fd894883a726b404081731076002c4af91130bf6170c0e987d11ace215c188831518fa305c4b7946119aa07a477587a71ffd25be935907d16f6080a3e8c7fd0f8320ec3d941d38b861a84033883b03a6215c188831518fa0f8460b94610f81074e0e991190f3a43f43c487d10eea335468587cb19de0f04261902892bf002c04089ad0b8620ec2fd883b1292259440880c9072225bc4af49ad801626b24b1c83b001651f4ae687bb0f6659d4815847306ba0d6c3ae800f097a14641628494929320ec6b5956d2226258a278c5610ffa15cc3d98d4d1afe029429d894909e127fe0e58200809b0084026496590762592240c7b5090127561888108938f002c6d4496f90760c444b2c10912c7023442f493396b23caa3f3c4490fce1ed698c805d28be3d5471c8f3b094e12bc3da491baad6444c35b47e78622215a224c31107e71f9c65c8d0e84c315cca338f3a82e7170c41d800b055a0fcc2248173102a17ec48d417388920fcc41d800b055a258c2e182610bf605ca130c05d08920fcc41d800b055a258c2e185f904c24c6426190391cf612bc83184a71a5509862e182ad18fa20ec4998455060e0c546548c1712be032420083f119aa4b6c677925103d209847f2495fa23a1afa499c5c310760424240806921ea43f460b87c199aa07a43e0444987e620ec00582ad0b8611244af88150be6246a1f9c00b0dfa1c341f994e51ed92136261903887e7259441d85f90dfa002c15689630b860fcc21f8859109a12046b88ed7214644c41ca8aa1063a) (ReplayFast.packedGroup 6 0x271e2a684c129d601142a489bb060645bc24a89b58a1e1d524d6cec11d9a3b4c7448ed912cb08d42a248918a1e167494c87fd0af51516a0f93410f010c1637880451ee23b547b587ed1ea61be42eb84cd128a25044a3898d114224d446b8059046e1b2c15d89bb02da062c0d58ebb0272151206bc30501ad1bce5418a3f0d8a29f206bc4af14f61894a75833909824ebc94d8081150a3d944268ed501ae1a7c3b587d309b744fc983851881af2a14a75929b1d3e03cc2e284af275e141c39580d702da3ca40a284da860b53ac257929b01022a141228107275e3d4c76a84a70bae29dc2f0859d0de6152453e4263a78e1b22128c32d098a13247af8f5d060a3d6412889651eb612a41318ee724d613ac7a6889101023b3c2fa80fb099a250412188a1126a3d8402c854b0e6a197632e8d5a84c70c141288f5b0952259411a808104c63b3c26689411142016407d8f4c860b53ac022808113463b3c7a685d7094e03ec12889651eb613344a388a700b21b241138ee7005e0aac9358b790d562fac9e94251895e4ef439893af04a2212418289ba932b12bc24689748367178c2a6892d0d3a5204a4f857b0a1e057c40385ab267e06140d98be3131525d6257892d08e5124e3d184928de71bcc7b84719a0fa0aac08487190a1925be37680a30df25882051c4c91ec6028c7b749659ebe1be47ad49639da63ae47468f6292bf1af44f792ac8efb17bc3fb877c927b22442664933925e13322e1d0cf1da2170c76c426384c63d62497cf530b7a3d92448c89122b1226644c8daf1d15249e34982a12c86492248dd12924d50c069358503060244e222cc0451376498c0bf81b708b1244e78c82431e2518669219452847b157c28c914d0479183630c860d01ee3dda10fd545008a53ac171835b0442087a483c693054e453470893649203112cad1484ba9564afa22cc02d08b109ae8a6923908c64b846124113808a53ac13595450226130499a93972c321252089c02d0d221a3c8b79139092a49ac89f811284d700b40228693229a0b5c99a8637092a44fc271801b0abe09ac9c786bc843f125489f821e8ab744fc28c855b025d0af6425872a83bf131c71b4103820600b4471835b06ba077c15e48e188260d641a748d3855a1fe439a841b287a220a45fc7350bf921763498ec68fbf1f4c3ef47ed8fda3b52122cb8d01f609120efc02d227e146400d876f09f6077c1a08cca909b3aec76a8e9f25ae3d92128c4af275e039c53d862b29d6519c398884909ba094497a8518857b125431b82c50579212ea9894d4909312bca3388c50d152116094914c902f268c8c88b752271204e3b492309013043c34f47ff83ba09fa39dc4fb25d1046e07d81ab119e234445d88a10e76046a3f6c0fb1ea51f9e2648f2d01463c9239dc0070e751d7e9479170835b0a3c3af9235078e06b22c8c7250c4e164437447df8faa1302012c0390316595c01289951b091f4601c818b200600923e5c55921651ed602e8f328f37002c447477d89fe56b23bcc05d0ecb131479c475795ea2b4a024c049227e47f23a5c74b00161d22126c29504991b3602e96408a5b15cc42b43f1a8ba3d4a1e0c3f10d9a3cc218ac3150a5a0f02356c4870dc50b6e34c82db13651a9e20a8417055e0d3a031c1e900c5185603786151e2d19ce25384a92031186607d860c8c2b01bc9db460d9f72395c0798f8689271e8424945f3898a19ca2c7c5c1231515c65ab857089e341cc2c74459a27e56020f4c88b08622202037c1e908b201bc02e8f3884ab390473a80f51c85091607b8f7e83d349c4043845900de07a41228701135e3dc2122c5f303d22a1430084591c6e3dcc7768e9f0bde09541178f29057229fc12241e980de11642f981e91c6e3dac2548f530b7a4fb44a088a120fa13c22f9c88f00dd13c671b8f6b1ea64f9c74f4459898a01ba226c7570ec9104679e85ef1e650fc636684a51e6d0f5e6958a9b0a86359a186c5bd0b8a3b32131c5c5193d098661f9176848b2ef419b826083934e7c131417b89ba2b6a037cf47048a0fc41eb817b048a49fc33983d702f601bc12281c91e3e0a647a28f4b1c5a3cfc11c907d1d2a03dc22682b501ee17bc11c830d082201144fe89bb036e06049348a18889b2ef44248a32839336f47a58dc10391104615d83f384724b34a0f43d7848a0fc4122817b04ae3d141eb8ee287e31c1c7a243e18bde1fec3bc417b80f601ba098c17b075604c21ebc60f08990f062958aac80df021c9388087048a07a4339902b28ca13fc7a28ecb1e5e3cfc74a8707093e142407a8d27152257140378d531aae19746084101882204020f5c33903d50ee60a28906848b0ee430083c1077212bc6de8f4b1b823cfc2638f410672091437a93fb1e910f0698c808687734c640f48e2d1e5e3cfc8bf86a71d290e3e34089e50d150df607a956f1cc50cee0738dc6862b349c54885431aad04ae095801a861b011434c8fad061a460c45f91fa861b45eca958fad05ba567c8f1882325120ee2180d1a92cc909869ff8c4684ab2dac3c6845d2b8e0ce2122c5ef0f1a4f0c15c8c7d18d209142988c72848b17bc3c682b9278631a463e853f0a4a28cc86b8c78847b0d741b4817f045b551419141f98c3653f20f4c1e91ec907ae8d984c083d313147a141c98ff6488c017845d0f1a48842f791db1116)) (q (ReplayFast.packedGroup 6 0xaec135c26b1375096635e874903ba49d2095d25303ae00bc0958e188487095c5db4169935e019c0b48259006653ac7b88701057a3d942618f5d06722a144718011273621347a9892f0f1a129c26682431ee50af6033816904b253ac4ba888e84c7090c03742598d260a9c12c84af11c6519c0078d9112121af424982bc84b30a9c34984af098212346c8869d0d7a155412c4169935e00cc1318169055a0c042538f5286030b942648601095e29fc15c8eed14f631a4117958d176105a60b48067057f53ac94d426382d2019c4ca4169911e05a40338263094e50ca131c693111a12bc4719467001e364424982630dda0af435b4263895e238c007849328ce00cc15e86b70d7a1cb414384c31e463d8477382631eb10af63c793af09824e3c26e92870abd05a6033888f057e125c24684a7229a238c9de94670aaa15642ab800f02d224146c88775091e1e3c3c582bd0b2a1684396814f1ead0afe34990a90d2600cc17282bd0e5a453425788e3277a519c2aa800f02d224146c584910b4616842ca89bb0a0a1e4c9ec878b0d7a053c4dc83d31e590af6349914d277a519c35b855527b10ab617284c90dda1c4c0374263845e2b820edc2a524a6438c97c88c303b610cc86942618fe65202128c7f70e6a2172125ce1f027e38720dec5bd17f906b601590e311860d0426c40d785aa01142c889ba806700cc71380d7006606b202fc0450d320b748c1959f010e017c3a595bc81af00cc24084c9065a00cc06b81bd128608b630094eb008a488c017907d24d60f9c9a6929906861304ad182a52c4e0d741b480e3045906f606b80330902092c0de84c51e3219cc76e8f171e2a3c3c789899d0b7a094426680f701f6244c7478ec50efa3c6a125c1bd098a13241968f17047701149d2854d098245bc24a850f29d64d3495680870e9e1ff4a488749089106f6a7584c5065a4a6c78b41b5913626ec043817f037a06d42e2857c83d74e94257899514f618ac04382e30876364a0e9c4af091a07aa0d6c4c90016250a084c15f293d035e9b580338066035c02e8e2a81af00cc06b84c90016566a06bc32d098600cc7188d89098a38dc94d8e351c5e129483e8e1d1c72020471080f50bae041c37c81091c460af47128045099a251c46b81d31c66035c89582431c3e38eca5387f70e6a1f9471481370359074e6c4929b138e05b40c589991c3d046e0ab8260809b25e439d830080670134264800b03a600cc3bc4035866e2882019c08129d61324005832d0236131483e8107109a154c26086950066488c8de926a806713240058081065a046c42685531d3e26bc7b58ed51ea624bc3f686f105aa26ec0b694eb1dda00cc11a870d0d863dcc09b81451e521fec66e40338102098c2668941114222640198035128e235c16a89bb02da1b0426480fb08be01640d78da71b4608eca018a410496290a155c4ff0aa6055c1fb91eb23064b72131c30d2a41046e16a89bb02da0204264800b031613147a98ed51d76175c83e8e9f003e04e408d4119a12e42dc08c424b8e5217ea0e9c4c90f350136261804d065a1ed43bc80810992092c032805d1dc23cec79884a70bae03ec0e98f3704a31be413141d38992092c02e8ee11e7636e4032927d20fa5394398882d020e3a4c78e833704a23cf43fb889719621d340e9934d0bc211ec007830f06060c4428a807906924dbc5298a590d8a28ea128c6fd088a28cc1888a6e84930d543d94237a42214244b6404d89860944262804c83e70db415f40d789fa13dc9a684c10ada257c18986b6809b0cb418280d729d608dc040804d0213488c83e83e702120aac12494db2c9e0d32026c0d70de253ac18282ad057a41f4083804d1dae3d547b38eef1e0a3db4750823508be44ac2a2889f11423af47ba88d912821f94266815903e63caa156c5b30b861fdc39a940d29b90136378804d1d9a3d4474b8ee50df203cc131404da9d61324026855309824d3415685fb12de3244a6c94591536351c29d8d66855b0134a75855309824d34a5386910de20af43fb87350fca04dc15686f90d9e133449f8941128e22b445088d71132001c22f8ec11d163b7c07d918f14c60f64557445f846a1b24a0f80fb1d110ab609b86f11dd63b4c74e8f011e4e03ec19b828f035a0ab41ac845f013e20e4441943d14ae291c1e38a44855b0d245108a5706220c0c52389bb14760f1c9be936f0d8a33220d6c4cd155e24fc4a390ab11ae06b2026c6f129d613244b1804d055a200ca6384c1269a15ec96885fa809b1be436782bd29d6058c3f2804d04861e023f2c7f70e6a5034afc92728d9f3b4477480fb04c50af68a682bd05422722026cef11e0e3a8c75f804d1e59171602284f70136146400d8471275d092601782491bd10c5e7a885bd1ec508de7b88f6b0df23d9425480811daa17142668243128e235c4a08935114225144c68dd71ba601147a987ed00b208ec11b86cf10361b2c15d89bb02da41f48e681af1d3e051418b87e525810c1606b8304912308dc54c43058a9a130404094eb0de20c144d1868f269a49ac8c8874f135a271c0b6818f031620cc448933f0b6627944ea8eef1eda3a844b28f7493cb3b947a88e971d6608d407981390d85275607d89d50df213344a089471142235c36481ab1d4e04e474549d59d723a747b78999235a5572448c54d1121) (ReplayFast.packedGroup 6 0x8c40514223a4e200ca10fc07d0065078e48d85ae837b14642318222836b007c8e580588067131401941b383c630ea0b4c10f0a0a1a7c86c41138e421852024c405056900ce02e8033009238aa019c03300ba012479c40338992002c02e80491e7601740248169006612a479b4033809205a408981b50066132493f81b30d260b9412b939f0e02158402e834312120a1c78e8f3505fa2b840328411099212f40de8f30836b00cc264927f036905a6019870102260174024806705ca05a41f39223240e223424b8db92c9e4ab43178cb11e623c7479e8ef70baa4f1422182c1285d05a602e81b50ea20174770870100ba05a4117805d0d2624246588f311e3a3cf479a85bd049906d6380805d248a05a20d9c05d0e0205a677b82291dc1044e02486cc81470744144831e809301240338e3701461324005803305ca08b4b3140a38226598c83e8169099200cc17280a3010e200ca75929b008a057c0d989bb27ee15fc4c98463057a12520d9c00b008a5514131849509da1462051c4c900660b94043811300660b94158966329d64a6c0b4821f008a13240518a7b057a06d2051c4c9001600cc172849701460aec93193f706864d349a740a3814606ca10fc7051c45078e9788c568227132400594eb00660b943499663248a4a6c484834302260a1c15d84c90016028c0d98a691c6906ce0198e351c4638bc71982310b7a2c7c17c4113808a09aa051c0330e021c44740405f904e465c37484bf090e48ea024c03305ca132404380a3006606cc156804529d6019c17281e322ae044c02f802f08ee012424b8f6b047208f4a55821f1ea624bc74f946f099908f6022915700ce3dac11c82e5099208f43a585ef20fa09644dd81b71ea624bc74f80f7142509660179223008a53ac36b86d3092a130489f95a323b508f611c802f055a0b942648615107659d41f88c2a843f13fc0ae929080bf044c02281e322ae028c01981b3055a017c17284c90f520acc9cf825703d61d2c2f7892f176d078e051803303660ab4022805f05ca13240f187450c2a20ec0a681eb005e59d411d884b043d08ee9fb89fd10ad087e26482e50e8a18541568067043e10b47b58239064d07ae17287a905664e7c12b8bbc83c7028ca75805f00ce00cc17284af14f61894089914f240e0ce426082b30d3e1f4c3ac87c7065e1184794835107a906ce01982e50992021c0d984c900660b949d281131b261b7c97341b3899200cc17293a50146011402f8067010e044c0f5854d1b26212c3a284c1296a1f347b5916f05c61a7c1ad875b03c5044e051888e8207040c07d80f71f01040e7cd80f31fad028e0d984c900160114a75805f00ce00cc17280a3045a49ac3008087047613ec2818103255a2fac0ec84c1092a4a1c089423b899200cc172800b005e1804043926b045a0114a75810f26b608f424a84dd047508f65f590890c6e081c102835b0f260abc1a640a38366017c033823d098600cc17284c9010e1324005804529d600cc17282591ebe0c0405142598992002c02294eb00660b9438082590147028c9a684f70982159c2b6856f2ce61adc15893f5057a1254841846303990af6a75934d0982154c27e91db20fa54a413186310b8a26ec1ae914a814700cc1728257273e01140da8495227e55dc05189bb24c64fdc231857c814741f4264800b2a8a14643ae876b0a9e514426082bd0bde1d243d9899701450af62bd89930fee536435983510fce2f945de83c917b106d6a75907d0992002c022803305ca54a423d801104c626ec93193f7036a54fc2c1899308c61d243fe82b126d9098e005916f272e08843ad834305c6549c1588359085a200c0af86a684b30b94b1f82631dfa074477341038a0613ec022854729d64ab4260800b008a040c089855f266a1ee424a938f0f9e19949cc874927ee27f444241138226116211ec1b300be019ca3384af275e1374264803305ca002c04394eb25364ef4087823b8a3208f4aa2889a8367268c264800b008a53ac02f803300ce0b949d282bb036600bc116926b0c02212c11d935b272e125428788c50d56112c14391fd00360b8c0e794b5085a096426182631f3e418c1f9907484c73bf47ad8239063d0966264800b0dda1c4c490899e847700bc02294eb0e76240489c41b38992002c02f806702d236a40b480330e02130c77e82291dcd05a6264800b29d600cc172929b0475056e8b5892c82570a5417e405f806605a40958f6b047212a43888dd900ce056c02f8f5327ae3b540d98259126506ce01982e509924e94496854d0d3a178c6c981b305b215ec3f9883284b33d9417284c90e8a098c7b8415b8256223a02fc03305ca132402f412b82d2019c01984c900160c0434982e5008a13040958259248a41f44848343050e0af4378939f05f223dc47d88a1128a01642669345062e056c1f985bd1d35056e772815b1d2d096601984c900160b944838033008a1a4c260812b273e0964186830509863c8c14a8ee6861b12a4a86430580661324005804506020af417c88fb0986251449e42598066011434984c102564e7ca7584c900160c0417293a50d3a42a42aa82bb0de20c1417c828726ca09643e443058992002c47988f711f62434450894500b20c147af85c91ea90c16a75869d09861b2c7a6861b01ee4b1c4178e9886031c043888f6c857b))) (q (q (ReplayFast.packedGroup 6 0x133414a822f229a4ef413a822d04ae13642d286fb0956076c0e28459274a464434e82bb22720be40fc92c6838b08bc14a80450b0a16d40e288f705f20aec30941c5845e0a5401088a111b65024004919103de13ac90b85650faa0f3456781c517bd076e117895b12aa256447d909711420be40ed9408854b519c396809084eb011403d81791136312c13a854683b70aec0039309137506b6935802f158a0a940eb8209005700ac0d6804103b5258e8c18473213209fa1d7c4c720bd09fe34c827f22ea0ae41d783ad242d257e2dc8a50929f189c52e968088734e7c73982311c950a6e263906485330eac21c812c80bb017453f41c983925852131c5c305360a641314949926638da3e9c4c71f291d7e2638f528ea305ac211846b16391be692d862b0ea21f4a280d13927c6186c4d0420ba45243dc3e3417d930214020bbc4ef011612ac37c413182fa05dc098820b0ebd251e376870b0c29044e41d8112861b45fc18649458a52304240ec011103a03920dac4d908f20f240a081b492871d74ae5441180f6104236bc6270dad2506a3e81fc927f183c11a8291214124f68e192a49277305c8638d669267131c718492fa2724cc20dac4ef036924ae6318a270a5e31aa0dac0f70369249e72280f71f051ab66368c5318d230dc42c897c8b431684356492182ce246e38e868d0f36103c35b40ed833a27340768ab8922f1a3438e86b6922b002c38e868d0d964d0ca39491386520cac1ab836114961052482d3d90d6d01960328f0a82d34d6c0b44901828e3d7a076c0ed034e06823abc2e50eae43ea46cc4ab2415235e14c8e2891a70a3426648c38a9a178454741a193f62e3c0d08abc916f1734400445f8b82173422f48b58c1e0a447d948a781ea03ec70e43b38d2e1a541d948998042007c7454897846a1b0a447c01128e120269ad8808829f13540a7488d950e1354544462193461a4c31093892acd22160169470909b04f426c4849abea0f449f2482f895a1234239934d28d120b654e84d515592076256847690371564ac294c09003200453e84d11535200637684d32b711fb675b85e51d7d1f9e2f985a280df1bb488f806e8fcb13bca1f88b50ac9129626384a48ca74c6432947d3a77a212222dc45b11a505ce017817287b70f6c4a74255848a095238cc49b0e311836025860c862b125c18a47cf860e218a0a5c44302951b5e25686d680df0b94037475785ca1d5a069c58501a51f2625f93a2823725ac08d45b78e3a16da3e3c8b700151ed6042800a8f3742b40054781a886002a38ec71d0015194e3c386528d5713f48de43ebaa7a1aaa05ac7630169052e0a583ea8897138422545818b0249aa3bec54d225e49ca0adc54d02b51de69c788048413081493782088ecb04cc1d684228eb31874a16475186ba094a3a4c503232106ce40a81b28e7b2224663888a8e771cec25584a1206d1cee73c849f1cc11c5634e892723211c4e058901b0b851c4626385a28e1b3eec7d894071f691c1604c87ee8b9313dc8d943d393ce134c4ed437d8b920df41e943c7946e28941e38a22877303d41dc47019486134c51f46fd847206d604581b48df308e40da45db893e176a378c021280100d607a80348daf1244981800f27bd18de1b686371cbd1b3e10083d51e591b362f588008d9712dc23946c98e7a12dc62446c58d8a38ac2558f368d8b128424f8e348ce719cc71346a79256515c5b7410182024842339cf0b1d1e45fc78941019276229c1744033806604021bec03306f9169601985a4816300cc05840b7806602da332c033122918c60198b80828300cc0a0462f806634ea2eec0330bb9175e019881c8bab00cc4e045c9806655ba2e2c03320b1170e0198f1e8b7b00cc7a445a380663d1a2c8c0331c15160e0198f3e8aff00cc6ff455f80663f322a7c0331bc515160198dea8a2b00cc6f6450f806638b2276c0331d9513660198eb0899b00cc77c44c980663d2a262c0331c25130e0198e0c895300cc38a44a78066414a252c0331cd5124e0199030891700cc82644818066416a23cc0331e811186019904a88bf00cc824445980663d0a219c0331f9110460198e6687ef00cc7c843f180663e4a1e9c0331c7d0f260198e94878300cc6f2435580663dea1a4c033209d0d0e019905c868300cc7e7433b80663f1a19cc03320250c9e0198fca862f00cc82b4313806640ca188c03320590c3e0198f8c861b00cc7f94305806640ba180c0331e5d0bf60198e00857b00cc73242ad806639ba135c0331ff1098e0198fe884b300cc771424d80663fea11ec0331e1908b60198f44844700cc6e0421f902a25220d9c14d1add00963e8802482f721fc3a54143828606ca032c4471e7901769e18a92806700cc02e9271098a1324032800b1e7100fe8b08029007e12c4247848b02f6146419d952882f712c40bd84788257062c70a877e80cf245c9f940658446017479d805d047a41f41268223043e08b411e80670256481c24b803300f6019479885d7099a251c46b8f0b1d26462c78e412b843e0934111823d04b2019c019822d26323b84922803300f601947858f3707823c7479a82310255096601993190446087c12c40678d42019c131922307ce36e4b27426380664c6448482599dc23c2c79b80a31ded09361118764847b088c366422d80661c0437c897e8147) (ReplayFast.packedGroup 6 0x10a42d487770eb61e3c69a83e91a7e207c4df89a716c21eac69c863f224630122d4d4650b3644a40738b930b5217442b985750bc60fa459281950681174621494650b361614894836501a213743d185050bfa001401681930d8246a456181750dc618144658775138a1ef441045a9a8ca169626e8c4916a90c5618a92bd1a4d166628e96350a2e51941ae875d0f6e14ee69185991a7a14ec53e45998a6e14e455645579afe35042a18ab08a5f05346ac45018a12252c950421f8d8216142e3821e893f38c4360807f0009116e39c87b10d150e6e1cd84c0879b2bd454540ad81e602b21d8c6ef28250e6eb158b10868b1dac2ab831f165a16a218fc55729150c467cb80f31ce50bfe40a85b9185e135460e42f78dfe08a2174cb771ee50b9e26a8c2e811b095c0e48c1d011a444cab68c19183621545f742c38dfe5422152c693054e50d2150d1b30ffe1dd2141c66d2132182213ac5592186206a138c5f71fa23f644af8fd28463208ca6941f9910a241436541e582ca19820edcb5d17fa067c5f441c5838a2a9c32f8a1a838b196c3338a14836b171c0f241b38e8a18520bdc6ef1125054611c82351fd505069a694de82631b0437d800509a6305a002c00508f1049e1df839f1b2e275a047c5c500b6124a023c4ed0b4609ec2de4005800a160c388808100ae011c040807d008a023c27683c9114e173427781470262050447e82d1024d05062de807d020e17d422c8a87021e05049b78aa1102a132439a87f92085050622c85491376034c1688307099220e4308413180fa041c022816b13c227742fa810f031623f43e580dd244d049e09392d10bf9049e4d183e525a220ca047c047010213b42de85cd024e17d422c808f02aa0ec4098936f277a116c264866526ae06ca098c5492186034c25f8b010991049ea7582e5065a156440b408f8b86052403e850f01f6011422c93bd0a8e2fac24a8507011e05b4192408f81ba024c305854913760b4404740dda9aa211439540478102011c02bc5bd00b60c02023c081008e25a40b2807d020e13b41e4850f114e13642e6943f0fca278445587d7117e425c42e9237228e13340b6839b073e182c4dd85c3060e105a023c08105ca0cb403e804709da16f4111850f0b9a213407d805b06024ef440b919101ba015c968866526ae2cdc05e8a9c80af136438a80570999037645f85990c164d92023c08105ca0cb403e85f509da16f4111850f09b211642e6884d01f605bc02d8301277a011c11684cd0956015c09d889704b1015e2e181671b2e4f32029c4330692014c1884047a9d60a84a6a928b0e56049c009843503220d7406e80e72702011ca6b8bea804b0a3c12c400588f2160c0028711047a009402b84ed010e49c498c83c90b7a0c04116861d0df6127c48384cd058220ac87389870002001c4568ab480af009404393190b7a088c116813b04b2015c05184cc80af4c6448340258e2208f42768025010e170c22081490b9a16f40b583c909de03d4098935b263249c431a822d06021bec30e8056826327740448b16816349ec5fd405796862c6c0bd8b32804b170c27681490b9a021c2de9319045a1bec02b84cd01465564aab825911e61364938802512620c0495c845880af16f498c822d0df6088c22092710ca60c0412c849f0c3a0a5411882ff11e623dc47c893112a2461495786690a5e06c2002c479000a1c42004d17f08b10016002858300ae002403d850f055e0f24935935b021e481c24b802f047a088c6fd80b102f205440a08301097a45fc22c855902610506562802f24d60abc02288e31376212c9cb8903068902c61e484d9036a50fc11c88b1045a228c471921b006e0c0202bc009044604ea004c23d00f6143c2de8259045e00241e480f700ae13345fd88e7114246e4174943f060213640bc815111365514a0f8059045a125c47193af0022524c2ad405787921a4c2e882a709b20504a1f88ab1162425c451914705d20e6c18082830026238ca0f822c801301ec287823d04b216f400484cd005a2fec4738477092e22840519409045a00dc9de83008013088c1738906800b1f9c2e1807b0b06015c2de8dfb08f2143c111823d00120f2405880f709de007c90381ad092e1334160828b000a0c0401b814b113e486a0a5c8ad21560b0a002c2231bf606b42669207092e00bc11e807b0a1e16f44718004801308f4111807b0a1e37ec2de920724d606b424b84cd05820a2c004830128ee052c26c8b0305ee239c264890f0e9a14020a5c17926ba312c0a584588013088c6fd81ad099a481c24b823d00f6143c2de93bd000b08b411c8009000a0c7a0a5c39b2422581439f400985821bec11c82f9063e23dc004910e80af16f42c1825908f2015c03d814b0a1e08f41e48301045e03dc27782e923921c4a0a5c0570b8601ec6fd850f044608f41808021052a08bc3a49477232213ec0a592ad099a0ac45fd82c11fda1ae485b84c90dda23cc138414b806e12841118dfb029611645ed92108297464401b869d22724b1c30d8bdb27c5015e12c847900f6143c2e18057029607441478021047a0f241178bfb066e521a0a5d3bd047a028c11640578042170c0e2823d099a0f2414a822f0d2603dc2778337229a1c4c45988b111be247c45181ef029600242648057054a12ac11641c5a9d6170c03d8dfb047a)) (q (ReplayFast.packedGroup 6 0x12b427193af05fe1304347863724b607f230fc68f0d2212b4082872f125e18260fe84dd0c3d0bfe271821f095a4ebc98684bf03fa182437687370e5e1ccc0a68e3304ae38e40e482ff1c75187e28c935b0c6d182635b878f16b5138e38e868d2162182430f84ad275e1e0427186211bbe1ada310d4850d6d187e38e868d0c3e49cc105c91521621a343da871d0f921e6c35b8cb5100615b4105929524d9187e30490b10106388430f8e1f1c5e38c471a8e2b1c6604f4971461f8d962214308c10f242d18260418e210a8e003c018804500ea1f1c4088477092e38bc7158e330b8214022a3c94d0e3a1a349dc90b10c1211ec04881dd8c1211ec8ae871d0d1a1adc3cd83df216215743da91390126151cad1859903ba0ac2304c71d0d1a1adc3cd83df21621ed40088013005e166415882dd2752567a2ccc79b12360feca5e812d00ee1f1a2c7c73327b6112425687f10c4114be16e82da89eb20545fc44e79c42000c25b84d68963062c854869304e912961788b94893f056404f445f8ab2062c27a44578b0a11f428485990a5d10ee5a48d192862321a1f1c07f095a4c340e4966e878753ac85243839f76408480c9169201d0ce621d8be085fb51441de843500f10a3e6178c2b107a30b2145d2bf2bed087e24f8e7a80d74e7c0358bb705e62fba056cbf910822fda01dc3370c0a00ea011c023045e03cc99080ac84374e3c69442098f1e1de20d3c5170a3a1d741ae87b881775164a3e92ea81131f6c2e9870b06962cd42038d6880770a3ca1c40039bf600ec2de850f00fa08f411180052056000c2e184f709fa02ec25d84b1045a0c04044964f1212096427384cc81774524287403b8a1e002c3c3803b20560f242c182230b4602ec22c85c10be649c427b84fd060246a428492a512ce136205dc00b0b46143c1118787205637c42f9403b8a1e40ac27f837a8007143c001902b00fa0dec12c94fb070600ec911931924e202ea0cac2b5041102ee27b84ff03260f241118583028a0c040448df123524a9425240898b4608b438385830446064c3a285bd0bb6133449681b308b220ec2fd821e80770964433838324e24c6400582230b7a08b4180803b0df618744c484cc80e353ac17e403f847a0a2c266400380060654038807d03c21824002800b00fa0efc15c902b007e51940c985f508bd01c60028193034e17f4413800b005200e403e902b03c20efc30882b9078601c43c7887917ea115c7d6810f0d2e595c37181672a52518c1e240718016078403e83bf0572182430888270072545c0c9802920560224281821b02ce0f6c57280c128764aa495880bb08822bbc8f380712d06559419c421b807244f4b2b87d111fa0edc3b4821a8787209c01c951700fa0efc5ca8465230e21fc43d8385071a3eb40389129013e0f8c0b5891d02cd069e00280392a2e064c005802900fa40ac1df81a708d611948c38827070a0e341f280710c620d14279816717ea4e0c1f141a783260014005807d205607841df858f10161e3c5fa882308ae043c1f286310c120ae40b383c315ca069c1e2458f8326002c03e902b077e022430f83bf032618c40f086090572059c2c7461facae1f44432458f87b62b9457481a78182069c4e8408980fa40ac0f083bf135205ac30482b907b5000e287902b09fe01f411e861f03c201f41df8089057249142c1902b09d60f240a2833701ea000c8dc88d10b1e1162044c3bf03c240ac4d4807d0111187e03e83bf03c240ac4d482b1011318241df8193079208f42c18337006a11040448c408c2700b4b414611829211e2304c2950479181607988dd11be22c44529637000e396a2f3c6a1128d178634c8d9c8ba3167424745a98792055c26c45a5a37223449f044938dfe43e2089c8270225117e2c185f31daa124c245845f25fd155e3ea94508a83262c2c1453f852a0962252c4ed060208b422c92e309b111a63fd94950e2e0642059c0b3001611a4253870b067111a638787031e2d0fa627684d902720f221ebc54d09824d9c2d885e10dbe0c7c419438380fa08f217ac2ef05ea28121c0d60b26150dee002837980161f9a166c5bd08b20b34264430f9d3e0c3c005805b07e10c16219827b06910af600a800f0189065600282bd001612920bac00b000902b600f80ac81d314ec18a912928ca039c1c1830506f20f5c2cd81750aae03a42a185a506f651942ca912906ca13743d185d10aea178c2608b47235206541a0902712ee47c2074c3150a7644a40738383060a51941bc83d70b36155c21481750b0a03a41b483650f462ab41bd8aaf07d2207c4df89a7070228642d285d100f21aa44968df1257d0deea32859522520d9426e87a30ae61304956877886f314f429f8aac860b2e8c2a18a0082eb14ec18a94650b36155c3cb87930f1e1d6c3bb83830b0a44a41b6836906ba0344214837b23e20fa42a18cdf1aee35f419083790f7e11a441086c10c7a1a0432b8d7b0d8e32cc2a08175118e22a430f83050bce3f0a2a0c1932c9911a61bc89bd138623fc46487e302ea32140c9819508d22d1a1f4caaf107a2ab21bdc42907d2294c5578aad154a207c1bd865b16290fa6214854319be35dc6be8379103e26f44e188ff11921f8c0ba8c85032606540cd8b4708d2345a1c1c53b062a51942c2912901ce34f453e8b93070615041eb859b0aae) (q (ReplayFast.packedGroup 6 0x41412b8e270a1e092c1478e2103721a4c7128849051238bc4538107140506e67108e3b088e07840e4825725ce4a94260814d1c66387c24988150b8e06d40b78e25011a2fe470e8b690502159c23681b9070a350a157c2950a1e092406486bf100638a214ac0850a1d0a3e041850e84c737e495242498a1e0924125c7b503fd09260428e391c6a361c6c480831c420efc0f08e2704ae072414a84410df6092c71982490e66163c1588bbc849311ac5d7824901fd092e71a8e391c4e1bec0e48257010616141258e2b0c3a098c3998e3b029a11ac27a4263977a2fcc613863b08920d6c1b3842081ff03a40ff80c901fe38ec710828f1cfe3a042e384d509a6098c9038256851f03240ff80ff1c7638cc40a8e210b8e0534147943109aa2cea147c4d51a2103fe0198e2101921ac40ff80e909a6135497390a9043e38ec2e980ff055e095c71a826384c650c467d8d090cbe2fba131cad71662197c59040ff88d6059c58c40c99c4e03a40ff828f019200cc7108263049203fa147c28f1d061bec7424263888e3fbc74182631d09092609b8d9b0386087a07fc0c90066092426b828703fe03a4192854d25ce02ec1cd86b3062a537421d80ff21d250c46858d1310a623d47414325819200cc1248e2103fe03a4713821f065e3a0c742832504c62c743a884b102cd0cbe1a585d328622cd2124c0c9006638840ff80e91c4e177c10f8e2f1c6a38ec38787a7088e070c1248314838700cc71081470386387218acd1728622d1a147c6ff0e1e3a02064ce3b03fe03a471380831c42111c18a8e7f1cee3a042e0870f0f4e0534064828e862b389c0418e21088e07fc07486ff029a03241618e711cfa17643d3828f9a16345c124c4d104910326866846b12ee0abc2028257051e424421c85d90192134429d925b06290c96713819308d6098e15382af1ca6028c7284261a59200cc346871d0bca37844138d8f122e01dc85892e70ff216bc9c481670b42146c9bc8b9501d907fe27180331c424b2470f871d0d1a38bc26088191c62173409e81ff0bca209c6c789171f5a155c3fc8e2512424f3471441ff89c600cc71092c91c3e2064718813d01d238d4717868d0e3a389c38d8e3b088e1c3c3d38d17168e11ac20394310d7503a607495e509661cbc7138e2f010601149d78a7b27f638843158e3903fe17940c185951c7626ec8a684470dfe1f3c1718d0106b24b5453785390a8634144758d1683ff092c074d4731c5638bc0748e330a12389c0ff8e31010638842fb88850d96387408388a728ca051c4ef832502da2034a388011110a51e439786b708921afc25f8911070107e618a94650a7503a67138e2b03fe020c7108e2f0e5e51cc26885e51c76111c0fc8e390dfe098c235897721220984b3d80e90d6e26ac1c8868f0d0a575c52542638e5e221408388a714dd09864bb909128be03a20fcc72f0d1a4e240fc41ff81061cbc0ff8e330bbe139a0ffcd8718ea020c39784e71c7238bc26885eb1c761bfc40a8456838704dc09e91731c3d06fe0418e2082630b942b080050c7e125c25684d11e623cec2e686fb0262200459c914480ab134426a8054830b42a48b788fc830713442e8415d846a08e47f3415b9142473a084c8270e4e466486286e90d2a039467a40df8a9a45ac90084dd261d00ce04180df00660424388854d22a613043e6883306d252d4007804501c344a423d40df8212364c00240339792056c0c185e92afa042404184e9000a160c2a681850102181c06f92450572098c0df803328760384aec826502ba26a2070c0e1071207fa019c1bf02b6020c0c18109000a020430380df248a098c15c85c30a9a06142f491812afa00cc901957702a6026413083da806700140198582837f020c0c18109000a15342f49181157e0cba06fc083021200142f481832302037c0e18abf226d037e0848083000a15340c280810306181c2e1803f0bd2460496c815b0562160c01981bf01be26a40ae95d8837f0204303815b2876042404180050b8600fc15885830bd209948359416806700cc1ea81bf17c615e4132460783060424041800509d2056c0af87fb08ba4884a48944901be52c420d84152aea26ea131c26314fd0a2e14582e283331c7c4454195a73e06620adc08309d249ac26e81830bd255f401787110a9a2bfc8c0922320d613044128713010224943ba83c302b6181c0ca471389ba0394894836500823652388c10900091be6042800489d3060c2f4810926ce020c002428589d20a12084c08302120de22f1c7730a3504268a985e31032153437c8041008a060c28d91290eba0424885857a8df3060cac186f90a9a47644d846f981060de2377c3d50826170a354c7891009132e26582048ccf10ac1f78ac12306027a329cea3028a3b6231bc04b0c6203cc07d8f9c8c63249c7ec46218c721ba2156c2ad000601ec1a040ad815a216c4278c32869f0d3c717461f897e450c18f85b085b71c9c16e952b05b5118e70f81391c390e060418e211c3e0bfc70e434fa5c638aa17fc16f0701092e0418e21008a12b498694eb275e0bfc99e861f020a1cdc399882f03fa13f427b934d0786435c28c92a50aa2118c2b7856d06ba25dc03c834f01da18641258e288c3f12b49d784d7235e20ba17fc4ad275e53ac986966709c60bfc260861f010a188437c86ca8c43) (ReplayFast.packedGroup 6 0x3d6019855901c2062c8ec806081c3156401980f5023e003c0228041010a0014070812a81eb021409f807d031603d403c89bb001e487a07ac559031645b432782cb05a20c0c185819d256a529c04f80f50ea9067601982d5008d05be1aa8e9f04f60fc209fc559031604fc47e82d102de04bc00883d711c603920b7c13f11fa0b2c16881590ab2062c04f83d701ea04d4a89851b0022238a09fc6c90ab2062c8b6864f006600540079659026a04fc0b79245008d05be0ac92d907ca15d423d413f927a11ea08fc8fd05aa1be2076c5091262242c278961a81d316d428040d9846a071a064c0ed033a06840d181a513ed02a6246848f092246bc31686aa81472a8c3248aa680931e243dc4035a92a05643f78c970132257440740018a1e06fc70e80d9000238ec0648e310d9a087a000c0011c6e24cc06c81bf1c3a000471b82951c4e00d4712828d01d2028c09b828f1c42118c22394951c5e041c4538049144a28a420080a914410126024840b14cd028e28780d9000238dc14a8e27006a389414680a31c6603a408f85ed02be38bc2df8ae924d60aca08fc0d9037e387401a82951c4e028c7198e21088e047c70f930b02de425c4669514823f38840008e37052a389c712828d01d252540ac8e2f020e229c4e8804913b103660df8e1d000238dc14a8e27006a389414680a31c66143c15a8e2901b238ec3ee8443023e020c710846b0b8e05143ab8c5f0aee315a06cc11f01b2387c7148035052a000415a81bf1c3a38dc7128e27051a028c719850f01d217ac0418c911c421fcc220813f0b8238ba09fc0e9052a31c462b91f3221228b40538c44823f00044a440d99c5200d414a8001056a06fc70e8e371c4e3894146850f0222022c1cf813f023e23044748b031c721c9c06c8ae30106058a0dfc0e9232100d60008e37006a24ca0d4c2dd230626cc91c959f001e11ea01ac03501d2407201ac001006a06fc2a991b51c6e06a407482951b12389c17388d6837f00d428780a3052a09247198e2711ae0a5c71194792a5638d49868e2f1c7206fc71588bd121e4ae201ac001006a38da173d4950e0a4e6a01ac21f0a160a547138e390dea028c719850f0106388404e80e9052a00047178107114e17044468801092e14dc23a882d002200bc1c5939b1c4638a415c8034843f387c28780e9037e22ec4b081fd014638cc715828f1c4256d471741bf9c3e028c719850f261606fa074ce2f0a1e03a40df41df8ade1302074c0a31c6617040c980e903be143c6c3829509fe13dc70e88a7020e087c71584ad275e141c28c896706ba0db470f88350aa64a94aa2827909b5087e0ef850f01d238e40518e3308fa1424a328a8d0bd638ec0a688151529077e074800103be087a157d42b02590a9e1af836f04a61a22152cbf52426222a118d3350462485a140c2dd12c503a60008e3701d224ca09dd47923060b7413f801328e103a628780a31c66361c6c48db31b9624f427f91bb1c5e38d40748e3b28fa16fc3d38b3708c606fa074c50f237638d470f80a31c664eb404184ad1c42118c1a740a3806638840018d87019238c42ef80a325be028c0198e210006032471885df25d646ec7178e3501d238ec83e94590bb21e9c08388a71539028e09d8e25014638e414a8e27049200cc710800328f24c347178e350bb638aa09dcd87019238c46c4892d24d6028a07ac18b262d028e12482951c4e38e40648e310066388400180011c460a5c07a8e350392095c30780a31c4a04ec14092eb0ff60ae45dc4281819238c46c38d89125904ee0648e310a9a00cc7108003052a389c71c8e2301ea38d40518e25236a095c0e48249052e1bd497385df1b0e000471d839b0e86111c06f8bbd28622fca07ac2951c4e092471182970066388400180c91c62177c6c38d89000204ec71d8447262638740838e2f01ea17645358a2d28622e7c15942678e4e546a125c165020e229c4f040e98066388400185df0e4e56ec8be807700be03a44614249800238da0ffca6b13c220b4550846b080e070e41e8a9e827700cc71095e3000503a60198c9322fa117c61491c101ca01cc3098162819300040ef408d8fbe0ef2000c08d1c4600046c48d87035a3892003c18b07ca4b643e5400180020234711400190ce0a3c71080c900060a540ff821f1c4e070c0748e351c5e00049868e2a80031bec6c482c1051e388430e882b1312439c4c38e290002001c4568ab5027638720e1c28f1c42000c14a81ff1c71032614a80c88373099c28640ff98b6218c61e40c9811a388c07f828f1c42000c90384d3051e388400180e909120f9c91180c91b124d5207fc28f1c42000c074808d0e6617ac3fb8d331c4649ac244940c811b143c046808501d10236287808d0e66092471482a51c4a092c71c8e35010a028c713408d8372143c12481e11c5238ec718808d006638840e185d3010a389c12b81c9088e03fc14084d5176e2b5c5f78289080e389434986bc850302140198e3b1c42389c22380ff1c6a092c71c86f715ba2fcc20386be811b143c0428e3b037238c471985b90a1e092c71c8815029a38d437b81e104ae0724173808c8373143c1258e39052a389c287824903721ccc71a8e29014659c471241b9855e0a5471382491c5238ec0dc82a70d62389497384931c6506e61248e29052a07840e48d89055e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c425f85550a0a4f643c589eb13c627a429e83d313b61bb43518655096e02447b540f5806601444b4816500fe041c00080b100c2460c07a8267024e27842e685d91ec1049e26a8126827f460c8dd8723024f165c7d64061806601fc00080b1020e01440b2896900c203d40938e990b9a092c26889db098e12ac2508e9f1d3a253c74941278066014403f80010162018407a8107010a05944b4813f02963bf475a8f5b024e12ac79183d31e223d6c0008239139e1c1c12b85b71eb9052e019807f000202c4083805102ca25a42e684ef049627742f284d109aa51f44ed89e713d212ac75c8f6f10a21f9209fc4b72bc64fec4ed84a11e663abc785813f1e7903d603f80010162041c042816512d23a947448ecf1d8a50fc45888a311b23b4c25b93fb0346276a058c0fb01ee3a22030c061006601fc0838001010a01440b289690b0a032c25b95e328f2276c25080f50b9a092c26a89e701623aac7478f1b1e161f9441f8045091e166c4f640b180fe00040588ea11eea3af409fc5a5287d02c637f8ea30fda3bc478380b1287d03d676b8ec51d863b6417b8ec0819700cc03f81070002021406589e10b9a3a947448ec502ee3b4a065c07f000202142f284d109aa276c4f384ab1e2a3db437f8f6e80c300cc03f810700020214028816512d23b3c7888f5f1dfa067416089d300c2578c7ad884b0472273a030cf5f1dfa0b044e98ecf1ec21f3c22389d880a300cc0c5855901c2001c03f80550002041c283881d2cb204d409b816b07ea0eb41d583fd07de0fe4065819d01ea3a6400f806100a23ccc2509373241101860038f5f01c23c4424b84b700c204ae37d8f5a81eb01fc000803301c2001c02a81070ab22074b2c813702d6062c09a83f5075a0eac1fe83ef07f2032c0ce85cd025613ac2778e8f022649ac26884b701ea2f14121412b800e015440e9659006605ac0c58559026a0fe41fe83ad00fe041c260811309a2134c54386bf1011044e019800700aa2074b2c816b0316156409a83ad00a2001c02a80e108ee11cc894800f2a8a23f207ac49709a201841798a6a81973b5c7448ecf1d8a13bc76182c10196044c1448ec1240e134c35f40cb81ee007c51b8a25144228a40a58a1f118a227c95f8a35145e23648a88a02811301fc0004051831626ec2ac84c1000e038402880890ab2062c4478134811309e40c58a7b00a226ec315952680c3001c02a818b100216cc1f2831f00c2134c2568a0101ca067c1788a6e80c327e453e819f14ca21cc88340558ab213040c5877f0b62187c2f2843729e10146022818514f5009e1e68ad2800f00cc07092c900c201fc0658007011201440c5855905c20b74260861f01ca04d404f90c32cb2015408383f90cce047c8ec83e50b0a1344013863f025628dc5128a3906fe28d4462847280ab03d400040278ab2001c8ec83e500c2134403f803303160b8416e80890982187c0728135013e430c083965907ea0fe4333811f0dba1b4c028800108be4b2436080e1004e04ac09f825700aa066c07d8310833728cc4f88a37144a28e450184290f7e21649cf85d6827f07841cb82010c6e28cc51b8a311442289451a864b161504ae90387a8804f04ac3d48397040218dc5328a7d004e2a02095cb6d18a6066c51340898ab2022453d84d123b20f92044c04521360612028c06100fe000401981a3000e0b8416e806100fe117c96480e10ab2062c01984c123b21b4c30f83e501ca596409a809f21860fe408984d1020e00045138c690c1a09543858630800f4c540c58079002a59640308041001e26ec065803300a205ac003891d09a244a423a4051a9e6062c03c80152cb2199c09b80610062005c00780cb00fe000422f92c901c215648b6864f0066430c1d583f907fa041c19180890efe16cc0d087a90226509c1cb833f044e2df40ce801f00a2227c4518957230a04ac09f81b1051a111c78341a180c21564260818b0b621b6c3bf84d509a201fc01994f300f20054b2c86671376000422f80e10d5a06840d1cecd09423b220d0c107137600040ce8a2b146628c450f8a2508fe0bbc785419d81f6471207ac0fb01e61f4c12a40898316018403c8041001e26ec894808907ca134423a4089831601e402089bb0a361d74894864f0ab245b4a7983ab06460054b2c83f507f2430c0308667026e00c4065807f08be4b2407080330b36450426b8497096e041c00087b30732089c07a81130112091402c88a3230a04fe7ae82e91e2d02265be92c1113e255c095828d1dfa0224783412b9e223c6c7878b710ba613bc2b24113884e3b5207ac1070002099407a8ecd020e000408980f30c1a18dc1888f950e0e0d2a089ca2d13e2067c51240f59faa091483681e720c1032e2ac864f0316177ca1292e70a161dfc8cd91d90d2a53cc24f80de80c303842ac818b22da193c0198061127a044a030d2c901c2062c0198061047a032c27685830b460aec16e88d3045a000c383823909564b348e840cba5920384019818b00c20b742ac812b22da193c06580f50bfa09d44628113a056021a07ac2e10066044c39087b10f5e4bf41d28511010e46a401484bb0dc619d49da40cb806603840c5806105ba156409589af01ca596409a811f05be0b848b6864f01ea0f942fe872111060dc46ba8465070a12940b59129005a032a08fc3fd136d) (ReplayFast.packedGroup 6 0x344012808501c217ec06687310a92061c28c925b0eba1dac07e880702b206f2066c0e1227e009404285fb01a2033416582d1021a03f408885190eba1dac9af80d1004a021404c81e70aa60b9419681590376201a088c553030e092408f880e821b44fc2a9925b030e092424f880e819b038489f8025010a17ec04c81e701a20b94196824b1376146492d818921020434315883502220334648411181a2021404c81e70aa60b9419681ba819b1dac3ae8025100e03349ea410d895e29ea07ec025010a03842fd8c90819b1dac3ae8807076a090204cc02505aa1c9404c80450c4e26ecaa790bb0dd102661728085065a0b54392822b049603440058553004a01f407080fd019a1ba4314809902224bbca7892150a3a17ec086810708aa45e42a0411181321c9416a802501a2154c07080fd019a3eb40428b5f021b17ec42b84c881331c9416a802501a2154c07080fd019a1b9c34b86e90456021400582e5065a1e2433a91a9100e02640ac82412a660ed418e40cda1ee0334a7840fd8e4a0b5401280e101a2021411585fb0aa60b9419691be81f3217c19a80f910b6214c68b40f9866a34644308d7c81a30384042800501a2021401281f50bf20b94196800b05aa1c94115824b0fb203e43748fad0c52043422a915b01f9043601282e5065a48541b9844f085653d45dd40fd804a02141ac8455070a202c2e1809f083a133414985a281f300942188be081e3016c79e40d1810a03442c140d984f61202068c085004a07d42fc863f05ca0cb403e80050d82002c16a87250456092c07c92bb01b203c49c680d081e30094042800500160b5439280f901b201f42fc81f505ca0cb4115824b257603f4360800101f603c42a2851506760d0476a87db1956343ca01820d0422306c33a8d6481a32a6c5208a6b149a034454f40d98d521f1406c40d1883e0f6442c80d081fb00041ba80fd021a29ac1bb8a4c81f30b94042832d000a1c9416a822b0496002c01281f50bf201f407c885f10ae250c9bb87c50a324b54402878f131503e604280050016009423084c7090103ae41180d98d2e1b9a068c4a91322266c47690ff05920d4c5b14025810a0094020c243000900d625585a3099a13b412c88b501f60362012c085006a160c020855301020384172832d00fa000483e810701a203ac35087350372009410f8575078605044d48053061e170c1dc830c81d702140408035008d0096020808504a21cd4a5381b90b8603ac01284cc81d70214a5385c300821cd40dc825101a201f483e8035010200042de83c9099a096444c805b066e07441809467045a08d430281ee81a3021404084ec806b020404284ed010a01f483e837d0102041c172832d0e520b54115893d049601042d980e10002160c1e48035008a26bc4dd83df045a05b423484ab0b860514361823524d6096201ac5532306133400585a308b2160c2608695127a14741dd8301006a096428482b7052228aa020c2e5010a0cb4020872905aa08ac125855301020384088807d000241f449e91bf0982041c2be87f3235204dc64b851d008a26bc4dd816d09da0df42c185a908b208b42e0919f095629dc46886c3090e24d44484041810a02042a98041295a011a047c30509150106042855301020384020808f24b64cec023408f810a03840408157008203449d7849709da021407080810aa6055c02080d10b060b94196808f0b820c1424587f707863242047c0850b0601f400080fb011e05b404081370356234449a8047010a160c2a980e10e6a1fdc2608c910d2213acadf806281a301f4083858300021474813805301f6170454685090601023e020808502b201f40408157020e160c2a980e105ca0cb400080eb026a004400a913f01f2409c02980d101f617043cf8a8d0a120c4c13d8263011d03e6172832d0a9226ec24a82d1059e0c1c0d8852081d725ec068854913761cac16880f881a3160c03e80010a3a409c02980fb0b8227ec550858d1519010604281590b8601f40408157020e160c2a980e100020b94068835d06d20db40208187012e03ac124897b04ce409c029851701f617043ae876b0a2627ec5508a99069a0edc0b88797149a0b2c8a68321148205bc3638211066623ba133c2e5065a152441a872b01f1092e1ae8369030e0c8a124c1872a25090e0428378843f01c402d90a70989079e038805b0989071e7458ee11dce1abc77441bf838e06fc50b86591545071e55483a1143106fe320864d142906c639e95c723d1068e7678ed11d921abc74441a1894653120cfc29b20d9062e6b18a98830b190432a8aaa82ef265c6e8414b9d9a3acc0ce86fd1e1d04ae800906f04524032093caa1153e210c53540f58a3e2842065ca1b0a66284a030cec504723b4a028c03300a205944b4807f010a000408380b101ea01844ee806513c214c41e989db096e032c788812b1ebd0196268847280c303d4019805112d2059403f8107000202c4030869d010a049c2f284d109aa276c4f384a100ca27a429589df029616548a6414b9a5227ac42892f680cb276c4628c35275e276403281a2824f00cc028896902ca01fc0838001016201844f08127229a052c37683d30a7a14944f488c513bd052e07a803300a225a40b2807f020e0004058808513ce135c25b80cb172d049e019805112d2059403f81070002)) (q (ReplayFast.packedGroup 6 0xefc0c991d300a62c74685816b02ce16ec2588f4e80a7134c3998cfb0ba63d5a026c1490472110438e879b009a00140c98f570e1e474c197404d800a1c741308b890fe2013402984d123a621d432a8d0280a718fc6858bef0caa42f4686404d9a12134467e404780fe00047a88005008e3c3c77d8f311b8a3d3c6e18239035a128c7a98707009a3d543f0861d28960ec40bd81a1127220447ab82bb112a17ac33487a524d60104260916321c215442b69092809b00140eb8dc31b8a06b47a7918305ba1a64a9582db23c20a140d4852f01063d5c88680690fbe45e490b8db31d9a171c2b14047800a01fc041800104ae3d440a88efb1e623b9476680370946501c9628f55113a460c16e86991262121430d86e50dd6135439384d31802173c0ed404189fa172201ac5df0a9a0e6a002c085000900960fd8c232ca22d1a010c6950c41003601089a5001900865538a350d4a2ab2006ca21149e1a945294005800a00d4006825900fa00040108725045a08d400285a30c1e1ca4376808109da08b42c18665095603ec335948900b100360108005004a13642d1800d00821ca48f784c9099a011c1808549010205b402984ec808f001402085a300fa088c172832d08fa0132020c005006b0204023400d81020104006907d079100360108005008e0104006854902da1ca426484ed004a136403e8001027203cc91b9097119a06ac2ec8582801b01f400080050042011c392822d0602128c01b84ed0552009426c802f20fa0f241f4801f01e6022c01a92c1113e22b400680ab039e56da01ac3190043008401a808100ae00142d1822305ca0cb403e804d877617ca010c04d099a00d404080570b0601f40008301000a168c01284d905ca0cb412c829103a2008427680fb006e41049048459113e228c855800d230a09a41cf8117022a170c0d585cd0bb211e424c84c8809b00d4040805705aa160c03e800109da03ec180805b04460b94196802523de477c02682590bc20084820801724121164166951700f2228c2ec824702da46140d781ab087e574c31740538c5e170c22287dd05263e6408c8918809b0b5401288e523be32d42f04035800a020402382d5137613b42d1802500fa00042c180fb00a613242ec8035266617ec54d8703045a189c2e786e8806b160c04084ed00a613242ec807d000203ec002804705aa26ec2d1822305ca0cb406b822d0cca1c0c02f859f23be00d4034804d020e2ab202fcd6721822a6a029c08109da01f4000858301f6001402382d5137605b42d1827b008a009426c822305ca0cb441d80eb00a61164166882701ae063493093ab099a0bf41168633097e12ac01a8453047e0ea431785c3073e27cc46781ab0b6648ec02f88892972296a029c025010216142c18053011a41f42fa408f86ba4b92029c4ed00a61362046c07d0102001402382d5137600942c293330b0613b42e0800101f6168c11182e5065a2a6c047808d0be5023e16a89bb004a06442178359087a0b4c44388890c4e0122046c04506ba039c83f954f0d56262c0248a9f0d462a5a002c081000900eea508838800b0b94005832d00ae00ec264800502ea15341e1874e800b00ec264800b000a0944266858308b21cd402b84ed004a1364111871904b223c42e1816100a70f241f482fe8077002c276802509b216f401d8459036a0f2483e80048077002c172805704460cb4002854d037600ec0c7800b1076015c00289a310664b9c3478025248a023427685830bb201f400080fb0a9a0114116866500a60c6ca6c86b10dde43f4528954b092a2fac162908916f2534450d823504b1014e00585bd045a1bdc41d866509da160c2ec807d000203ec00292e70076015c02982c506b653443dd8aac80a71994116800b000a011403e8001092a1c642ce8259046a24ea01dc00b05ca015c111832d1376152430582d1007600144da83d6807720ec066402581020b94042832d00fa036406e8025007641f4029808f04460eea047c085008d014e04284ed010a0f24029808500fa000400f80f3045a168c1808259099a00dc251893e80770094042800b00ad009606e80d90aa6021404b805305ca0cb403e811b004a0f0c276926b00020f2400f85c3045a0964266823500750096022808f05aa23f41728085065a53ac12580d9127a046c2a9809700a6009403e85fb020e46fc49494590a321502047c0d90236014c012808500fa00043a080d102de026407085830bf6041c04785bf01ee2a6a06ec0d90aa602148c180f101ba011a078c0d90aa6460c042805681b302140204097810a014c11680970016168c03e800101b20c0425180371a96133404084ed01e20964010893f0be603cc15583c881e3021407880e108b103c6042822305f60f2404084ed01b20c0403e8001003e4c942c140d9812e352c042808100a601f4000822d01b2002c01a858281b3025c16a82e5065a0894a618834819b11642fd80d2812f021404b8179008e021404b81790df2038401285fb2c25025e37c8159101e025c00a802501c2154ca8190f700a6021403c80810616160c2fd855b2c26034404780990b7e0f3a04cc7090b8a1bdc25340538102021404c80530e62011a029c099019a0364042802501c217ec02980d3008d0366012808501e20d0a068c025010a0d0406c8342819b033425793ae819b) (q (ReplayFast.packedGroup 6 0x8e47b7401981ae0062032cecf1da23b242b280ed12a90066041801900da15d4032406d800a12e40838019000e17dc0b581650e4e246c06880b9096e51e4a3886d7054e11cc1598011001e51941ef806d0d161a1422d95350f5e21d41c586290a0a52fc3b990f080db0014a3285f7020e0004036944d000a1ea4159892b016228d42958a2a8173001425c80b901fa095a006cf5101e600347b540b9800a00640b5816501a2246c00385f70e4e12e408386c1000202e4a9a943d10ea21bc084812107f2080c3d4810d1ea203cc0cd410d800a1ea40838001021a4f040ca8a02821b0014000860d048a1c1c0f54109800a05aca9a943d0bee21d420982b301fb134490340d1875a460c09191a2817312e40838019000e17dc393816b1236019441d86c100020344002802f08e20acc3d48c051ea23bac0798a03146a28bc519939f0466042200cc065000a006439385f1097202e407e802d10d651c41d987a10f3a04740bb40fd800a02e43468699003217ac39385f1000e12e4000810701fa12dca3c86d705661ea4086868b010a54d41c588750836108a086c00528ca0434036c053072a21bc0368252821b001434686990f520acc31f810710761b0400086810dba18a41298375071a04343068a35145e0424519410d820e04345128a3305de287a086c1070002043407d80f7125612847bc410d81ba000207ec01901721a3434c8727000e134407e41098ef6175207ec0050be212e408385eb0002481c15987a904ae02142118ba5180a54d41c58875083502e600280190bd61c9c2f884b90982137c268920708ee00b448293d90a0a1e4c3c580b901fa095c6028f6a81fb001425c8477005a02e412a8107240e1c9c003813b0d021a2c15987a90c52094c1c6841b0846274205cc00508ee00b49038727000e12e405c813b0d021a2c15987a90c52094c1c6841b08462baa05cc005020e000412b8c051ea22e9405c80f381f603dc7be40e5800a1e6c1d181968147028c5548aad0c862a92051c1850145038605880dd833a3b3205cc9e313ce1a8c4f5401989aa006403240a78ed21a5ca694019800e029c3b0876d0ed21aac00c40a7800a029c00384b9010617dc27e80b9096e51e41538db306ae0d8c12995ec817300142b39183043651f40668db306520cac1ab836108da2f841b1825b0f8602e2066c00506be04745b380cc81b3001406c40a7800e42c42b38019810617da003c4b9000200cc00389790032177c2f28065014e51e4a388723027e003c016951705fa041c028887102ca3a5c06e9369000a0acc3d4807f15c6274457580f31f49037669493d90aaa42c206cc35704b654f2053c019000e029c06bc02d01a3134423b40cd8f421e7c4cb82011c3502e60028d290566105436740a7800a1794032947d0bbe00cc25c805110e205947a880a704ae035c90340a78cc2133c1ee4019800a001c01984b9000246ec066801924d6464412b8107014e05944b480511ea23a5c0a880d1139e2b541c58972814f0014003803325ce480497588190d32058c3fd9459081e10343d482651ea23a5c0a88a031756029c5d94019819a12b48dd84710172006496f854d06ca178c8ae80730b5502e63938827021201d403b85ad0b5e12fc0728b448033001425c80072376033423880d70a0613eca3e849712f200cc00080b901b211ac4bb839d01e21de407080dd0032001407792c30391038614380e081e31e6c38e868d080a1ada00cd43107da0ffc33c80c50566006494a40ef976e2f044298bbe81c30014269909f07d61ea407782dd0541036600280b90972001c8dd80cd095a11c406b947d0066000407080d91da63b347678ec50f4e172c11c8c1881b3001425c800101e23d447a68f0f0ba6111c06c40f1800a12e400085d901f603c4b0f8f151eb6111c1a380bd163103c6002947d09721e9c60c8d5d153a072432394d102fa32d40c540e1800a3c6c7ab8f6f1db23d8475f80fb047204f42e68ad7017a284a06cc23917dd02e600284b9000e46ec06684ad08e2035c28184fb28fa125c4bc80330002095c59c811d228a036405c8921042e1de412d8357071a0ecc3ba955f01c2449405580dc81c303e406ecf731db23d847b780051e363d5c38380fb116d03660028033097246ec59c9145023a52ac12b80cd095a25e443583b30eea1304aaf821921a60af426980d900ee1b840f140d99b3e01e206bc00509d6125c019800100a221c47a8814b1d2d03460028f5104ae134c1ee40cd800a46ec00380330972481c23b84731bc2135c12b802d28fa041496f80511ea221c40f240ab94a202ac429884710c23482055c0ab109e216c6c140ab9a3a210468f405780ae025c0558a5080af00141518f1b00ae0be204cd3a900f1013e04c963318da013c51b40ab8b72171c7674099800a319402781fe812f001478d822f1de1022e027808a811b319c6218c6f18da318c63285872009022e5168a2f1472288451b8a2b0b0e48ba042cac915ce013c4e84081977e2ec432d8bb880ff001420b94a9083101f63ef81292bd21dd202fc00500ee0884157405b828e3d8202bc0051e3623cc4868f73294a3dd2029c005043219d489d404d800a05242b082390c7e012c22083bf0326013424b920708ee095c016816b15a10136029870f0df63d5c7aa804d032d014e0a485610882) (ReplayFast.packedGroup 6 0xbc4b8926b1672451408e94ab000200342658215042e03ac37284e10d2a19ba006c1e11076084c0fb81d90f224e1c411913901c2028c006404d800a012400c8017275a12b439391bb009a32d403695950f5101b600c91bb002e1c9c01093ad095a01240268cb5132e004c23d84eb092e001c25c800100d20242026c005050e1b645bc87a88063089c0108019002e4eb42568727237612e4000804d006201a40844031806e3cdc00280370062089c4cb815d196a00bc935844b00350196002856b1e6d013600282270092008400c8017275a12b424b87272376001c25c8001039200bc93587c309d601a4225804d00da34cc0f4806501233d447ad8ed31ec63cdc2e680fb046d01b69c78173080a52ea026c005044e07243e1926b005e222cae38889271e05cc026882900da13ec26f810709820cfc36d8323132e05b47a88ed31ec645a479b406d8f1e112c9ec8fa30ee901a63e1926b0042005c3938019244613dc034888b2b8e15b48d54069800a41f40178049002e01a43fd9111241d01a6002926b09ee1f0c01780490042005c39380191a66220449e86ab10460b6c0ec83eb2882081a032c997196a583410e925d2d05013611386e123b21b7c084926b0f8605ccaaf84df0fd1012600280210032005c9d684ad092e1c9c8dd8007097242c43468331032e1fe4024825701ca0b747d686e5102221b465a9295240648e4092854700620724026806509ca02847648ecf1d9a03a47684065800a3c4478481491d89013600283dd05da3c52024c005002e065c9c787d70e4e1a348fb90b127761fe4198802100324eb425684972376001c25c8001005e49ac942848909d6024426f82310ae231dc04a81dd03b2557c10e803100ea01cc55d817d0f8e04b41138791102204dc0248f4f1eb23c947898ed108820d1a024c68d008e0124026850102b63ccc4ac8564809b00147a88f0f1e9a0134790404980ca3b32023cb8b1d9e16d476640218032005c9d684ad0e4e46eca1e8021032e1fc443490bd1f5a263c0728cb51a91008600280070032005c9d684ad2376069ca1e879d0e4e12e4000802120fa00b48c88503213a5714823835706b60d641c883b3098208c404992870aba031405a812302aa049415c833d07aa3c2479280cf299a01ac5da858916a5008600280070032005c9d684ad2376069ca1e87270972000408380e100421e2443490bd1f5a011c159926b000a1e2485e804910d221dc0d3943d08e213cc20787fb07f6081c2828cb5026606fc047961f0192162c7f04047800a080c3d48a2d140628ac51c85871739008625c8001003246ec00b93ad095a0384083943d0e4e011c84e80690406008465a81bf1dd604245038a1503da280a034c005002e006439391bb008e411c1c8888710460dd41ab878b213a4eb423884b9000212b40708107000e50f43ce8497107613cc03482070fea4594ad18cb50eea06fc26f8f6b23b23cdc5368079006e05b41c182f514320bac3804069800a0efc36082b304be0b7414f8a051432282c20f8b6305ea07041634047800a12e400080192376005c9d684ad01c2041c00381a7287a1c9c935847b04ae003c009802105661b4412f82dd23060a7c04c8a0f1426284428f80468043001412b81070db21ea40868a21140654645174017800a00648dd80070d8212e4000801726ae51f44a090c100d2431c86687bb0f66516438d80e108e60d6c1ac875b09a62f8431c8fad0dd206fc3d482b300ee066a00bc019000e12e401080a7002e01b4858871d0d1a082c0f88f570152041c048898a81531a3438e90b10f364e3c8c880950ea6485c92382990b3101b6010938f00da41f4b3c919080db008405380d7002e01b425c8001020e18dc05c40a7a71e00640038045095a07f4054878118a1005e0538021003246ec00384b9002e134c06b4017800a4e3c42b879f0b9e43dc19c8be1234601e41b0835929564b54007801708f602c4103820508160ad4105924681630014007847b271e02c415987530562102c858868d04160af404840b18f1e1e6c8bc877920fa372c88a40a7800a008400c91bb000e11ac4bb840101e2101464e80fd004a035c26987910f5a3eb410187a8804b12b40fe925b275d00860028019000e02c401084ad14f607f49d784d70daa496c4bb80aa804300140588917003246ec00384b901ae134c07c80cd01fa1e440108be11f5a00943d482b30f59009600280fd004211b41ab80a712ee563c017926b2c1a080c0ec8cb528621aac89c8997174a0092010c42d0862008451e4109800a072207ec00506b60d9c23640ed84321e4206bc005003246ec00384b90002481c23b847304ae00b4a32810701c229d47a8815101ad02c60028019237612e400080b120fa041c31b806d0172481c12b8f6f01af071450640b9800e3da400c91bb0972000424b84ad09a6016444e89310172028c30d93e31e7902e67a89211207d01b60028f1b003246ec25c806d000102c600c91bb097200040588917000e035c05c85cf067213ac2ff40d7800a00648dd84b9017213ac93584732322095c7b784d31f5a0acc08640b9800a001c7b48019237612e47b780b9095a481c140825705661ea404040b980023dbc76c80b901f63d5a05cc0010172419439d903b01a3170411b40b98b763d5c79e84ab046d02c60028f1b00db)))) (q (q (ReplayFast.packedGroup 6 0x549425c808328f200440168007029a008400684fd09ee016c08384eb21320004023804d06561f7c21a804105424d2c26092a51026159c1f68a7501563f647ce8faf11723da2026c005184a09f48ce82b906ca0d844578190808f001425b847328e2003c02b8079006a549425c808328f200440168007029a008400684fd09ee016c0838001009e013402387a90e5e1afa026c32b0099016e1b78066809f001425b8473004213f427b947909720acc15893750e5e1adc2ba82a712264ab2026c7df05fa01f421a809f01321354a884047800a011c235911b0482023a023c00518ba3c6c31b8a25078e28ac51a8a2f144e287c295861702550036002810700021e7495d88eb072a0e441ae835706b2023c92d92a500824d343d482b3001a09049b091790aea02341ea8c8b01163cb40568142801b4a940208107013e02bc0138a25145628e4516884f0019009e07080008043001c01a814d28e2003c02b8079010612e40168107096e11cca3c800126b611342fb937509ae082408280470cf623ac3c588c50722023c28281690042097c260804d02660eb4139802708460212026c5f7020e00040b58121077e01340708127009e2acc42d8a72809f21044278a70809b17dc31b80970099011e25b8035010617dc26b86ed08e64dd41048007029a51c4007805700f212e4016810721320004027804702ca04840c3812324b6130453a880904fa100c0558f56809f17dc4b4818724b629d406e8ecd009e54dc55081c31059013e02d8f9c808f12dc2398035010617dc9ba820909ae001c0a684b928e200b40838001029e3da431b804713c100d6a38800f00ae01e401684b708e6020c003818d11fa063c01a810f26b601440b2896910663d5c02784d50306026431e836306b623ac84a404f889a4d6c9ba84d7020a08240a7878b118a00841cd4035800a51c4007805700f2063404184b9005a041c25b847328f2001c00084f709fa00d42ef8c4925ce1e8c2d3912913964dd4376810523661894338866d01be1ea415981370af2013c78d8637025628d4513853d1459013e05580ef087e013a02bc4b7000e01dc02b91b100ba509418f924c80bb12dc02b91b108e6017c02e807f09aa159caf4809880ff001402f805d0ee21d8c03b9471010612e40168107096e11cca3293b100ae46c4003945728f200049ba84d70dda01fc1ad835905c646d434d8553050629d47a78ecd1eaa3d5cb348eb280ff001415d88eb23f229d43d482b30d4e402c80b8ffd045241a202ec4b700ae46c42398007211e0264082872f09aa01741ad821511d61a1a02ec005096e015c8d8847309fa13dc03b9471005a0044a3c8083000e12e403387752a0a01743ef938f165e0acc3e788e105c5019e002835f04a633e202ec4fd09ee0174a82405f800a12dc239805709fa13dc00393af004a46bc0e9954480af0014a38802d096e11cca3c8083000e12e49ad806700ae13542fb805f211e08849d78025118a0d74129868a80bf00143428681042a1ec4129405780ce51c401684b708e611349ad810f00ee0044a3c8083000e12e48e3937509ae515c0828057257623ac3c588c50d520e440108169098209e413795c307aa104c0b289691309015e00281050dda515c226935b00ee041c03f805f02d6015c6c68a75211e1a1ca7f89ab257e0eb4ae1878f0156067a02bc00528ae0aec000925b09ba51941ae836d12ee55149ec850514f6094c05583ad0f26186c7b48413050e015a02fc005020a515c226935b00ee041c0008593025a04bc3c9878f014207c492d8a7b12ee017c4dc80ab004e18dc35a40a1800a515c6c68a75211e1a1c4d580c904e101fea2b935b021e041c0b289690c22130434f82d705b209bc13c807f14ea162c1d7906680ff0014083800124b613741ae93d904a601fc013808480cf51c401684b708e611349ad810f00ee51e404180070972044c02895e302ca25a492680a126ea135c2d685af020a019c462814f033d0286002810f249a020c0b2935b09aa026484793af0b2a231426e84c10d164f64a7f8c2113564afc30c826f04f21b3a04cc6850d020e544754095868a44e402840938eb21f82033c4df22724f6202ec04103bd013650e8a13142228242c38067084900c60188a12809314d42948c06806303d45074027800a0172010c4df23b6141200cca1b002f284c2938a10800f020c003400d8b0e3da2003c0192376001c25c8001002e1c9c9d68497095a00840248031001a009c02680932322041c0708a0f142a286c50c80cb0129024e0009465012641f408380e1142a284450d8a131432149c04ac6551ea1024e00284eb0122265c65a806905660b7413f918280d32ee45df86551779013601380210032005c9d684ad092e1c9c8dd800709720004017926b00d213ac2258091132e1e84b41821d0c721a543ca935a804f001402480210032005c9d684ad092e1c9c8dd80070972000412b8b39295604748a2802f24d613ac013849d009a01b435580930d2e44e2049c0e101460242036c36301b101360028257093a4eb439384c10dca1b8c26f82df0f2203640cc4027800a4eb4393912301da1da434a888b098215b411882a52a0e4d6a006c0050092008400c8017275a12b439391bb09720a1c026825729560474017917b004e0efc0068cb50432132a006c00504ae) (ReplayFast.packedGroup 6 0x39c0de40a787e60032051c18108a102160429400814319dc076409d8a7e0032037c06f00190266a7d8488800b001400640978066104202ac83b00a9025602293c8812701b41fb409180da0fc2046c06d0791022e036854e810f01b41e0408584720036003800c81032fac00d407f832601ca03ec665185501de2768073800600c6025803080db41f41bd4005800a179a033c00501fd0196002828a80c30014907403f800a00fa02fc00503650176002844880b7001430a4057800a0c2202ac0050165014e00280b680a30014890404f800a2dfa026c00513e9012600280be808f00147844037800a3c6a01ac0052a8900c60028086805b00143a5402b800a1d12013c0050e8d009600282e2804700142354021800a119a00ec00505610066002825a80230014129400f800a095a006c0050479001e041800f1d9a0014006800f1ea2020c00384b9000200447878f550df6006483e810701c23a5c9808f3103fa4c341f182571dca071450c8a150c1e51f43998f528033001400780071eaa3c3c008800d1ea2020c25c80011e9a00740708e9700324c04098401d800a003c6e180071eaa3714787800d1ea212e4000802d08ee12b47988acd280e3bec772802b0ebd006600280830972041c006800f1ea2001c903847304ae4d6c50a8a0d038a19144628a17174218d2008c005001a003c7a884b9000208e4787400f800a0034041800709720004007907d005a4644281847709d6125c25684d109a60044113801901f601940e4844b00da00747ad80911eda37442e68345012a1c4c0ec95a30efe081c02180752c3e0304061863b053a2cd200ec00501f608e47888f190b9a1f8449b89530a96198c32e4019800a0182008c005001e00b423b84d309a212b424b9191001a020c00384b90002004412e8b39213a19448948019014603ec7648ed71d8a1bec30e80931ac2149c6aa4019801a00440418ed3000a12e400080fb001a003c016825700da2ce40418651023a11dc256800704ba134424b919109d641f47ad80911eda17341a288010b02212c14e4011801e00b423b84d309a212b424b919109d641f40068083000e12e4000801129a25714a5880bd0c7600644cb8f5b0122173402a961f15ad0046007802d08ee134c26884ad232241f40068083000e12e40008011003203ec5098a151432286c2e686551eb5006676989970c7608742258ec91d821bc476b4011800a003c016847709a61344256919120fa02740068083000e12e4000879d287a51f4823883b06ba0d5c1ad8359072244a431d8011068a025402a92c7016a0ef4171801901f600740108ed30046251460b402397e219041778bcc804330542948c0e803b00143868fbc8033285450c8a07141628243c282f511a9004600e8a13037e28440088018803b03ec00e85291822303460786411da500766058c13182e305432080199f8614247f0400f800a003404180070972041c00784eb24d611cc0fe825709a2006400e8021034e00c402485231815008602892eb240202ec3cc87fb074d00764c180ca8033001425c800f09d649ac00681c8801f001404184b9020e00340038001001e49ac239825709a607240028a0f181203cc30686fb0205003e0028021001e00742ef854d22d6020c25c8107001a001c0008023004a095c013836506ae04143b385e3208e00644cb80f2804f001449692b50f520acc0708a02804b13f427b85df068a15348b5800d000e12e4017806d0e264d2c02a936700e6063404d95a28047001427e84f7068a15348b592e7044e042401787c307d61c4c49692b526960ad458881d908125582010c005001e00742ef854d22d64b9c04184b9020e00340038001095a29ec0fe930d0ece0b14020934d04ae0d6c3d482b3208e0724010808101e50076002800f010612e4083800d000e000400e84ad14f607f4012930d06ba0db459c9047058a13042b380e10392008650d8a0d0a7a284a00ec083097200340038005020e0004362867301c200747688ec922fe3a2200ec01d1e6e03447b1401da3a22274498801d1e6a3cec2e086fb1001007690887e11ecd003e00280830972041c00680070002014400786c50ce603840d1809111b20044451880112a61bec9d340118b8217347ac400f801a001c25686091741003604180070972000425b947928e211cc007801d005a13ac02b807902da0034af191c723621ce4a9285b3021e4d6c9d7936f071e1ebc43e80110d0a089c0108005020e00040e3867301c2068c01180271d36120c74940279202051c37984a11e65008e0d586c3119e234425088ad1142008a010c16d01c23b347a68f311d2e00dca0c40118a0a137ca9293af26b605b408384eb000218f402981f3002245340108027000a3c3c77280e11eaa3d4c11786f51431009e0028001034603ec0d588cf11a222b44509209038e19cc011c0231d25008609b87648023041c00080110346001400080fb038e19cc1178a1905ea282a008c0051e1e3b940708f551df608bc1608a04801b001425c84b728f2016ca38800f00ae01e4041802d020e0044239863f000e00d40a680210ac213dc27e800d2a4a011c9c785790ada15cc260937509ae29d440381050fde010430182b30f521a1c01389ab144a28e451a8a2f13a228b442781a50bb9011e25b847328e2003c02b8079006a)) (q (ReplayFast.packedGroup 6 0x4a9404d93912c5206040e6401189ee00bc8ae800700da488c019800103ae0b6400d8011254a026c1ae80e3039a1304a82803b0ada4b1c23b80491a8a0284440915f004100460eb80db23f2026c1c483932b5609b48c6400d80ea003a005c007000a00cc0048011008a02cc006800a8023001401780070012457400880b30017000c0054011800a00bc8ae800f244600cca758011227e568c355847a802353aca7480950dba497a007c005244600bc007804529d62494931801127ee004c04a86ab164d004e00789bb0302001430080452446001c01980010056017c01d87c10475003e003803301660234003800908b245fc18040038066000c043400b800e002c004400d811616448bf857e801758bc49140058166001c0468007001600240068005045e58ea002c00f000e00cc00580050012003412c8063052e011453d93af0c36004415d80a705f208b447993fb121a52942de4011806601e49fb92630151003e00580070012003412c8033045e018c257822d0c1e003c0228297092e03dc0028059014e229415d889524c601e49fb866b036e02a400b400b8002001c2d1400980f602e2001c07122fe130a000c007000201ec00140018002002c39780110b0602fc180800901190046000800b020a0afa005c0130016001c0468001005a1fdc03681050dda00c42f7858300220aec0538287298e0f0c2bd401180021c742f78033008a498c4dd953f220a02a40bf93af29d2589c23880808017002c00f80070119002e000871d000e16f411680850601000600380770022002c00096710066126c00684c908b216f4266849304b1004600580011006004403b803307c2057c910878d0bde4d44ae28551110e028c41c401180021174276800108ba01ca000c00700220004903805c8003000411180110d6e017400a926a8003004400086b70f3a19fc02e87c32481005604c934c8027001c116401180221fdc0038013004600cc26480d308b1004e3fb800700161fac0088013000244c42c185c3001a005406984430032025c03b4019801a00c4019834901261bfc07b8a6e802b1fdc26440138b06170ca2c84c9001a110c02a88571a16345c41885d90f4e00cc19340118fee15a42bb80b700263cb426480830982453401186b30022578485193530789004e2b4914d002602dc2b490b10aee1ff43fb801501061304011868f0d660044851945906b60d641ca809f009a26ec268948c802b1fac3fb8569216202dc41885770ae61ff403685c324d60d4400e80c528be2d5c00080550795004e2b490b10aee1fdc15d8015248a004c05a95e7000100562b490b10aee1fdc00a80830982453401186b3016a579c00840158ffa1fdc6a88569216215dc2b9806d001a170c221926b06a200540009467296654cc8518a6706ba0dd404980910a3a029200ad26b002a00a423d401580aa5164006800f273e01f2009c56921621fdc01985df25ce491402985c300aa1acc01f8066802300dc008857924d50046000803700721fdc3cd814d29061ae43fe87eb002a0064009801122aa01e2009c0b5006a004a00cc14d009d004ea978019040600f494794c90026075401280c709f20dac1f54019842a006201cc04300724e2c8ee83870031004600087f70f361ae4a41814d006e005434787fd00f2013402b85c3008e3cb479280890182215c2b98069299202bc00880bd00a2422432b8fbe80d34bbc0f98019180a34dc1764057878a01dc04494c925de07cc1628019132e34dc176800c809b0d7c52f808e802b020c03685c3002a0f14a64835b070e02d416291dd132e08ec18b40378fee1e6c0a694830d721ff40008037010601b42e1858306a201341e28015a1b626dcabb80152511013604185c3013a00340a985770af255a4026820f001e4e7c05d40378fee1e6c0a69483000201fc0558857009a00dc035939f015a15e402b806901763d42056c7f71e5a520c9b286b90afa02b41e2832921da49dc1af83d0815b1fdc796803721b626dc976865305d902ae3fb80070bf501fe0a6800f009f013404485fa809b215c04482ac8003001c0004011808e0b0c5338f8a80030004019807680030004008802908ed0046000868b0b060004903847300ba1a042b9821900220d741c9925b14e900060268007009e00cc00084af0b061a0c1138063811a11640808300809f00c4000404d800e01fc005804d0fee1d3402780ad006202fc2f78062809f1fdc005863d01562204027888281570d8c1b3800b1072093c055404d801601fc257863d009a0d9c41989a3106d0136005863d009a1324062c5c3001a110c2de80b70586116203fc68f24e6001c26486230d1e4b9c9398769106219dc3b786250d6e001c03f80c50b86003422180010a2e160c06484590396034a052c00d102a1bfc6a68b4b156235e46ac8783014a0352064c00d10ae15cc935846f045e0934161826a818b003401180530866157c1618340818745bca7440c189a6134442b40bf806600c205ec6b3040502ee5df85331765009613b8024816f00cc05c8033016d02e60038003800613b205bc007006102d61ad8359004902ce00385828097012c25e40b18096042a057c04b020d006602580188023012c008400f8096003a000c4bb000102b625a8000805300a4000407b80f6000201cc039000102ae3be874e8153) (q (ReplayFast.packedGroup 2 0x12fc00984f7008202d401a85190162005400b92070032009c33e878d069a018200cc0b50002016c41d945711d60194216852d0401005e2c1800100de0024025802b208e07e200ac6010185004e935800480230014017847b03be51a427b800d0012001c00585830006003c0368005005e004405a80350162) (ReplayFast.packedGroup 1 0x3837b000e01dc002803300120004003802f244601b4007800b0b06000c006915d0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34598 : (runProg 6 (evenMask 217) (s34598,get4 s34598 0) p34598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h38 h70 h71 h72 h98 h103 h108 h114
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s34598 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3203,(R Z7551 u108 108),(R u1 Z3 1)⟩,⟨Z930,Z4933,Z930,Z930⟩,⟨Z1539,Z5377,Z1539,Z1539⟩,⟨(R (R Z2511 u33 33) u53 53),Z6572,(R (R Z2511 u33 33) u53 53),(R (R Z2511 u33 33) u53 53)⟩⟩,⟨⟨(R u72 (R u71 Z387 71) 72),Z3311,(R u72 (R u71 Z387 71) 72),(R u72 (R u71 Z387 71) 72)⟩,⟨(R Z1092 u69 69),Z5019,(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨(R (R Z1786 u33 33) u39 39),Z5492,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R Z2694 u114 114),Z6879,(R Z2694 u114 114),(R Z2694 u114 114)⟩⟩,⟨⟨Z592,Z3568,Z592,Z592⟩,⟨Z1229,Z5120,Z1229,Z1229⟩,⟨Z2162,Z5713,Z2162,Z2162⟩,⟨Z2869,(R (R Z6967 u6 6) u70 70),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z758 71),Z3799,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u27 Z1403 27),(R Z5241 u114 114),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2380 u102 102),Z5871,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u57 Z2953 57),Z7200,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3237,Z7678,(R u1 Z38 1)⟩,⟨(R u91 Z980 91),Z4953,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u27 Z1560 27),(R Z5404 u114 114),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2616,(R (R Z6716 u6 6) u70 70),Z2616,Z2616⟩⟩,⟨⟨Z469,Z3353,Z469,Z469⟩,⟨Z1125,Z5041,Z1125,Z1125⟩,⟨Z1827,Z5535,Z1827,Z1827⟩,⟨Z2753,(R (R Z6915 u6 6) u70 70),Z2753,Z2753⟩⟩,⟨⟨Z647,Z3604,Z647,Z647⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5150,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2226,Z5752,Z2226,Z2226⟩,⟨Z2890,(R (R (R Z6985 u6 6) u70 70) u108 108),Z2890,Z2890⟩⟩,⟨⟨Z789,Z3854,Z789,Z789⟩,⟨Z1456,Z5304,Z1456,Z1456⟩,⟨Z2420,(R (R Z6044 u6 6) u70 70),Z2420,Z2420⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7288,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3267,(R Z7797 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1018,Z4972,Z1018,Z1018⟩,⟨Z1620,Z5432,Z1620,Z1620⟩,⟨Z2648,Z6761,Z2648,Z2648⟩⟩,⟨⟨Z501,Z3447,Z501,Z501⟩,⟨Z1152,Z5068,Z1152,Z1152⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z5593,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨Z2806,(R (R Z6932 u6 6) u70 70),Z2806,Z2806⟩⟩,⟨⟨Z678,Z3691,Z678,Z678⟩,⟨Z1347,(R Z5180 u114 114),Z1347,Z1347⟩,⟨Z2242,Z5785,Z2242,Z2242⟩,⟨Z2906,(R (R Z7010 u6 6) u70 70),Z2906,Z2906⟩⟩,⟨⟨Z815,Z3884,Z815,Z815⟩,⟨Z1501,Z5325,Z1501,Z1501⟩,⟨Z2442,(R (R Z6072 u6 6) u70 70),Z2442,Z2442⟩,⟨(R u57 Z3112 57),Z7442,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3283,(R Z7820 u108 108),(R u72 Z178 72)⟩,⟨Z1044,Z4997,Z1044,Z1044⟩,⟨Z1651,Z5463,Z1651,Z1651⟩,⟨Z2664,Z6850,Z2664,Z2664⟩⟩,⟨⟨(R u91 Z548 91),Z3509,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u71 Z1194 71),Z5089,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u121 Z2100 121),Z5649,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2850,(R (R Z6950 u6 6) u70 70),Z2850,Z2850⟩⟩,⟨⟨Z716,Z3752,Z716,Z716⟩,⟨(R u91 Z1383 91),(R Z5202 u114 114),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2329,Z5843,Z2329,Z2329⟩,⟨(R u121 Z2935 121),(R (R Z7026 u6 6) u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z883,Z4914,Z883,Z883⟩,⟨Z1517,(R Z5357 u114 114),Z1517,Z1517⟩,⟨Z2464,Z6182,Z2464,Z2464⟩,⟨Z3179,Z7479,Z3179,Z3179⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3207,(R Z7605 u108 108),(R u1 Z10 1)⟩,⟨(R Z934 u114 114),Z4940,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1543,Z5386,Z1543,Z1543⟩,⟨(R (R Z2537 u97 97) u114 114),(R Z6604 u108 108),(R (R Z2537 u97 97) u114 114),(R (R Z2537 u97 97) u114 114)⟩⟩,⟨⟨(R u1 Z408 1),Z3315,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1096,Z5025,Z1096,Z1096⟩,⟨Z1800,Z5505,Z1800,Z1800⟩,⟨Z2698,(R (R Z6902 u6 6) u70 70),Z2698,Z2698⟩⟩,⟨⟨(R Z614 u108 108),Z3574,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1236,Z5125,Z1236,Z1236⟩,⟨Z2175,(R Z5732 u114 114),Z2175,Z2175⟩,⟨Z2873,(R (R Z6971 u6 6) u70 70),Z2873,Z2873⟩⟩,⟨⟨(R u71 Z764 71),Z3821,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u91 Z1423 91),(R Z5252 u114 114),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2389,(R (R Z5956 u6 6) u70 70),Z2389,Z2389⟩,⟨(R u121 Z2973 121),Z7239,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3246,Z7721,(R u98 (R u65 Z65 65) 98)⟩,⟨Z990,Z4957,Z990,Z990⟩,⟨(R u27 Z1572 27),Z5409,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2627,(R (R Z6720 u6 6) u70 70),Z2627,Z2627⟩⟩,⟨⟨Z478,Z3403,Z478,Z478⟩,⟨Z1132,Z5047,Z1132,Z1132⟩,⟨Z1837,Z5568,Z1837,Z1837⟩,⟨(R u38 Z2770 38),(R (R Z6919 u6 6) u70 70),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨Z660,Z3616,Z660,Z660⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5155,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2230,Z5765,Z2230,Z2230⟩,⟨Z2894,(R (R Z6989 u6 6) u70 70),Z2894,Z2894⟩⟩,⟨⟨(R Z798 u8 8),Z3861,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1475,Z5313,Z1475,Z1475⟩,⟨(R Z2429 u103 103),(R (R Z6048 u6 6) u70 70),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3073,Z7349,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3271,Z7803,(R u65 Z130 65)⟩,⟨Z1026,Z4981,Z1026,Z1026⟩,⟨Z1628,Z5441,Z1628,Z1628⟩,⟨Z2652,Z6798,Z2652,Z2652⟩⟩,⟨⟨Z508,Z3465,Z508,Z508⟩,⟨(R Z1173 u7 7),Z5073,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2011,Z5597,Z2011,Z2011⟩,⟨(R (R Z2827 u39 39) u53 53),(R (R Z6937 u6 6) u70 70),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z687,Z3708,Z687,Z687⟩,⟨Z1354,Z5188,Z1354,Z1354⟩,⟨Z2248,Z5799,Z2248,Z2248⟩,⟨Z2910,(R (R Z7014 u6 6) u70 70),Z2910,Z2910⟩⟩,⟨⟨(R u72 Z821 72),Z3891,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1505,Z5330,Z1505,Z1505⟩,⟨Z2446,(R (R Z6080 u6 6) u70 70),Z2446,Z2446⟩,⟨(R u121 Z3137 121),Z7463,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3291,(R Z7825 u108 108),(R u72 Z184 72)⟩,⟨(R (R Z1067 u5 5) u53 53),Z5004,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z1655,Z5469,Z1655,Z1655⟩,⟨Z2672,Z6859,Z2672,Z2672⟩⟩,⟨⟨(R u91 Z558 91),Z3524,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1203,Z5095,Z1203,Z1203⟩,⟨(R Z2112 u97 97),Z5670,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R Z2857 u103 103),(R (R Z6954 u6 6) u70 70),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z722 u70 70),Z3760,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u91 Z1388 91),Z5207,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2358,Z5848,Z2358,Z2358⟩,⟨(R u121 Z2939 121),(R (R Z7030 u6 6) u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z894,Z4918,Z894,Z894⟩,⟨Z1524,Z5363,Z1524,Z1524⟩,⟨Z2471,Z6251,Z2471,Z2471⟩,⟨Z3188,Z7504,Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3211,(R Z7660 u108 108),(R u65 Z21 65)⟩,⟨(R u27 Z954 27),Z4944,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1547,Z5393,Z1547,Z1547⟩,⟨Z2556,Z6618,Z2556,Z2556⟩⟩,⟨⟨(R u65 Z434 65),Z3320,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1102,Z5032,Z1102,Z1102⟩,⟨(R (R Z1814 u97 97) u103 103),Z5510,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u101 Z2734 101),(R (R Z6906 u6 6) u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z618,Z3579,Z618,Z618⟩,⟨(R u72 Z1241 72),Z5133,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2209,Z5737,Z2209,Z2209⟩,⟨Z2878,(R (R Z6976 u6 6) u70 70),Z2878,Z2878⟩⟩,⟨⟨Z773,Z3826,Z773,Z773⟩,⟨(R u91 Z1427 91),Z5264,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2404 u39 39) u45 45),Z6016,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨(R u121 Z2979 121),Z7267,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨Z88,Z3258,Z7773,Z88⟩,⟨Z1002,Z4961,Z1002,Z1002⟩,⟨(R u91 Z1586 91),Z5415,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2636,(R (R Z6725 u6 6) u70 70),Z2636,Z2636⟩⟩,⟨⟨Z484,Z3417,Z484,Z484⟩,⟨(R Z1142 u70 70),Z5053,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R u98 Z1848 98),Z5578,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2783,(R (R Z6924 u6 6) u70 70),Z2783,Z2783⟩⟩,⟨⟨(R Z668 u69 69),Z3642,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1307,(R Z5172 u114 114),Z1307,Z1307⟩,⟨Z2234,Z5773,Z2234,Z2234⟩,⟨Z2898,(R (R (R Z7002 u6 6) u70 70) u108 108),Z2898,Z2898⟩⟩,⟨⟨(R Z803 u8 8),Z3874,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1483,Z5317,Z1483,Z1483⟩,⟨(R Z2434 u103 103),(R (R Z6056 u6 6) u70 70),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3096,Z7399,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3275,Z7811,(R Z162 u8 8)⟩,⟨Z1033,Z4986,Z1033,Z1033⟩,⟨Z1635,Z5452,Z1635,Z1635⟩,⟨Z2656,Z6805,Z2656,Z2656⟩⟩,⟨⟨Z512,Z3471,Z512,Z512⟩,⟨(R u71 Z1182 71),Z5077,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u72 Z2055 72),Z5610,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2834,(R (R Z6941 u6 6) u70 70),Z2834,Z2834⟩⟩,⟨⟨Z700,Z3727,Z700,Z700⟩,⟨Z1358,Z5192,Z1358,Z1358⟩,⟨(R u101 Z2310 101),Z5820,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2923 57),(R (R (R Z7018 u6 6) u70 70) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u1 Z836 1),Z4906,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1509,Z5337,Z1509,Z1509⟩,⟨Z2450,(R (R Z6088 u6 6) u70 70),Z2450,Z2450⟩,⟨(R u121 Z3144 121),(R Z7468 u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨Z191,Z3297,Z7836,Z191⟩,⟨Z1073,Z5010,Z1073,Z1073⟩,⟨(R u98 Z1753 98),Z5474,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2680,(R Z6864 u108 108),Z2680,Z2680⟩⟩,⟨⟨Z574,Z3540,Z574,Z574⟩,⟨Z1212,Z5100,Z1212,Z1212⟩,⟨(R Z2139 u34 34),Z5691,(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨Z2861,(R (R Z6958 u6 6) u70 70),Z2861,Z2861⟩⟩,⟨⟨Z734,Z3776,Z734,Z734⟩,⟨(R u91 Z1392 91),Z5215,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2365,Z5852,Z2365,Z2365⟩,⟨(R u121 Z2943 121),(R (R Z7034 u6 6) u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z906,Z4922,Z906,Z906⟩,⟨Z1530,(R Z5367 u114 114),Z1530,Z1530⟩,⟨Z2481,Z6350,Z2481,Z2481⟩,⟨Z3195,Z7509,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3225,(R Z7669 u108 108),(R u65 Z31 65)⟩,⟨(R u91 Z971 91),Z4948,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1551,Z5400,Z1551,Z1551⟩,⟨(R Z2567 u34 34),Z6698,(R Z2567 u34 34),(R Z2567 u34 34)⟩⟩,⟨⟨(R u65 Z450 65),Z3339,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1110,Z5037,Z1110,Z1110⟩,⟨Z1823,(R Z5526 u114 114),Z1823,Z1823⟩,⟨(R u101 Z2742 101),(R (R Z6911 u6 6) u70 70),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R Z639 u5 5),Z3598,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u72 Z1246 72),Z5141,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R Z2219 u108 108),Z5748,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2886,(R (R Z6980 u6 6) u70 70),Z2886,Z2886⟩⟩,⟨⟨Z781,Z3830,Z781,Z781⟩,⟨Z1446,Z5294,Z1446,Z1446⟩,⟨Z2412,(R (R Z6040 u6 6) u70 70),Z2412,Z2412⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7275 u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3263,Z7785,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1008,Z4965,Z1008,Z1008⟩,⟨(R u91 Z1596 91),Z5423,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2644,(R (R Z6729 u6 6) u70 70),Z2644,Z2644⟩⟩,⟨⟨Z492,Z3441,Z492,Z492⟩,⟨(R Z1147 u70 70),Z5062,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u98 Z1857 98),Z5587,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R Z2802 u102 102) u114 114),(R (R Z6928 u6 6) u70 70),(R (R Z2802 u102 102) u114 114),(R (R Z2802 u102 102) u114 114)⟩⟩,⟨⟨Z672,Z3649,Z672,Z672⟩,⟨Z1329,Z5176,Z1329,Z1329⟩,⟨Z2238,Z5779,Z2238,Z2238⟩,⟨Z2902,(R (R Z7006 u6 6) u70 70),Z2902,Z2902⟩⟩,⟨⟨Z809,Z3880,Z809,Z809⟩,⟨Z1496,(R Z5321 u114 114),Z1496,Z1496⟩,⟨Z2438,(R (R Z6068 u6 6) u70 70),Z2438,Z2438⟩,⟨(R Z3102 u108 108),(R Z7427 u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3279,Z7815,(R Z166 u8 8)⟩,⟨Z1039,Z4990,Z1039,Z1039⟩,⟨Z1646,Z5459,Z1646,Z1646⟩,⟨Z2660,Z6823,Z2660,Z2660⟩⟩,⟨⟨(R u27 Z531 27),Z3489,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u71 Z1188 71),(R Z5082 u114 114),(R u71 Z1188 71),(R u71 Z1188 71)⟩,⟨(R u57 Z2067 57),Z5636,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2841,(R (R Z6945 u6 6) u70 70),Z2841,Z2841⟩⟩,⟨⟨Z707,Z3745,Z707,Z707⟩,⟨(R u91 Z1379 91),Z5196,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2317 101),Z5834,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2931 121),(R (R Z7022 u6 6) u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4910,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1513,Z5348,Z1513,Z1513⟩,⟨Z2454,(R (R Z6092 u6 6) u70 70),Z2454,Z2454⟩,⟨Z3161,(R Z7473 u108 108),Z3161,Z3161⟩⟩⟩,⟨⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3304,Z7840,(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1083,(R Z5015 u114 114),Z1083,Z1083⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u114 114),Z5484,(R (R u98 (R Z1762 u97 97) 98) u114 114),(R (R u98 (R Z1762 u97 97) 98) u114 114)⟩,⟨Z2690,Z6870,Z2690,Z2690⟩⟩,⟨⟨Z582,Z3548,Z582,Z582⟩,⟨(R Z1224 u8 8),Z5115,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2150,Z5699,Z2150,Z2150⟩,⟨Z2865,(R (R Z6963 u6 6) u70 70),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z752 71),Z3786,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u27 Z1397 27),Z5230,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2374,(R Z5859 u114 114),Z2374,Z2374⟩,⟨(R u57 Z2947 57),Z7193,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z914,Z4927,Z914,Z914⟩,⟨Z1534,Z5372,Z1534,Z1534⟩,⟨Z2485,Z6434,Z2485,Z2485⟩,⟨Z3199,Z7541,Z3199,Z3199⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3204,Z7555,(R u1 Z5 1)⟩,⟨(R Z931 u114 114),Z4937,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1540,Z5378,Z1540,Z1540⟩,⟨(R u121 Z2525 121),Z6596,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u72 (R u71 Z388 71) 72),Z3312,(R u72 (R u71 Z388 71) 72),(R u72 (R u71 Z388 71) 72)⟩,⟨(R Z1093 u69 69),Z5020,(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨(R (R Z1787 u33 33) u39 39),Z5493,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R Z2695 u114 114),Z6880,(R Z2695 u114 114),(R Z2695 u114 114)⟩⟩,⟨⟨Z603,Z3569,Z603,Z603⟩,⟨(R u72 Z1230 72),Z5122,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u98 Z2163 98),Z5714,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z2870,(R (R Z6968 u6 6) u70 70),Z2870,Z2870⟩⟩,⟨⟨(R u71 Z759 71),Z3811,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u27 Z1404 27),Z5242,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2381 u102 102),Z5872,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u57 Z2954 57),Z7201,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3239,Z7683,(R u1 Z43 1)⟩,⟨(R u91 Z982 91),Z4954,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u27 Z1565 27),(R Z5405 u114 114),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2621,(R (R Z6717 u6 6) u70 70),Z2621,Z2621⟩⟩,⟨⟨Z471,Z3355,Z471,Z471⟩,⟨Z1126,(R Z5042 u114 114),Z1126,Z1126⟩,⟨Z1828,Z5538,Z1828,Z1828⟩,⟨Z2764,(R (R Z6916 u6 6) u70 70),Z2764,Z2764⟩⟩,⟨⟨Z648,Z3613,Z648,Z648⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5151 u114 114),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2227,Z5757,Z2227,Z2227⟩,⟨Z2891,(R (R Z6986 u6 6) u70 70),Z2891,Z2891⟩⟩,⟨⟨Z790,Z3858,Z790,Z790⟩,⟨Z1461,Z5307,Z1461,Z1461⟩,⟨Z2421,(R (R Z6045 u6 6) u70 70),Z2421,Z2421⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7299,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3268,(R Z7798 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1019,Z4975,Z1019,Z1019⟩,⟨Z1621,Z5433,Z1621,Z1621⟩,⟨Z2649,Z6790,Z2649,Z2649⟩⟩,⟨⟨Z504,Z3449,Z504,Z504⟩,⟨Z1161,Z5069,Z1161,Z1161⟩,⟨(R u38 (R u37 Z1907 37) 38),Z5594,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2813,(R (R Z6933 u6 6) u70 70),Z2813,Z2813⟩⟩,⟨⟨Z681,Z3692,Z681,Z681⟩,⟨Z1350,Z5183,Z1350,Z1350⟩,⟨Z2243,Z5789,Z2243,Z2243⟩,⟨Z2907,(R (R Z7011 u6 6) u70 70),Z2907,Z2907⟩⟩,⟨⟨(R u72 Z817 72),Z3885,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1502,Z5326,Z1502,Z1502⟩,⟨Z2443,(R (R (R Z6074 u6 6) u70 70) u108 108),Z2443,Z2443⟩,⟨(R u57 Z3118 57),Z7457,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3284,(R Z7821 u108 108),(R u72 Z179 72)⟩,⟨(R Z1063 u5 5),Z4999,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z1652,Z5465,Z1652,Z1652⟩,⟨Z2665,(R Z6856 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u91 Z550 91),Z3517,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1196,Z5090,Z1196,Z1196⟩,⟨(R u121 Z2102 121),Z5656,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2853 u103 103),(R (R Z6951 u6 6) u70 70),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R Z718 u70 70),Z3754,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u91 Z1384 91),Z5203,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2345,Z5844,Z2345,Z2345⟩,⟨(R u121 Z2936 121),(R (R Z7027 u6 6) u70 70),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z884,(R Z4915 u114 114),Z884,Z884⟩,⟨Z1518,Z5358,Z1518,Z1518⟩,⟨Z2465,Z6202,Z2465,Z2465⟩,⟨Z3180,Z7482,Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3208,(R Z7613 u108 108),(R u1 Z15 1)⟩,⟨(R Z935 u114 114),Z4941,(R Z935 u114 114),(R Z935 u114 114)⟩,⟨Z1544,Z5390,Z1544,Z1544⟩,⟨Z2542,Z6610,Z2542,Z2542⟩⟩,⟨⟨(R u1 Z411 1),Z3316,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1097,Z5026,Z1097,Z1097⟩,⟨Z1811,Z5506,Z1811,Z1811⟩,⟨(R Z2699 u114 114),(R (R Z6903 u6 6) u70 70),(R Z2699 u114 114),(R Z2699 u114 114)⟩⟩,⟨⟨(R Z615 u108 108),Z3575,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u72 Z1237 72),Z5127,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2177,Z5734,Z2177,Z2177⟩,⟨Z2874,(R (R Z6973 u6 6) u70 70),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z765 71),Z3823,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u91 Z1424 91),Z5253,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2392,Z5974,Z2392,Z2392⟩,⟨(R u121 Z2975 121),Z7246,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3247,(R Z7769 u108 108),(R u65 Z69 65)⟩,⟨Z992,Z4958,Z992,Z992⟩,⟨(R u91 Z1580 91),Z5412,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2630,(R (R Z6722 u6 6) u70 70),Z2630,Z2630⟩⟩,⟨⟨Z480,Z3412,Z480,Z480⟩,⟨Z1134,Z5048,Z1134,Z1134⟩,⟨Z1838,Z5570,Z1838,Z1838⟩,⟨(R u38 Z2772 38),(R (R Z6920 u6 6) u70 70),(R u38 Z2772 38),(R u38 Z2772 38)⟩⟩,⟨⟨Z663,Z3617,Z663,Z663⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5165,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2231,Z5770,Z2231,Z2231⟩,⟨Z2895,(R (R Z6990 u6 6) u70 70),Z2895,Z2895⟩⟩,⟨⟨(R Z799 u8 8),Z3864,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1476,Z5314,Z1476,Z1476⟩,⟨(R Z2430 u103 103),(R (R Z6050 u6 6) u70 70),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3074,Z7369,Z3074,Z3074⟩⟩⟩,⟨⟨⟨Z141,Z3272,Z7807,Z141⟩,⟨Z1028,Z4983,Z1028,Z1028⟩,⟨Z1629,Z5443,Z1629,Z1629⟩,⟨Z2653,(R Z6799 u108 108),Z2653,Z2653⟩⟩,⟨⟨Z509,Z3467,Z509,Z509⟩,⟨(R u71 Z1177 71),Z5074,(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨(R u38 Z2025 38),Z5599,(R u38 Z2025 38),(R u38 Z2025 38)⟩,⟨(R (R Z2829 u39 39) u53 53),(R (R Z6938 u6 6) u70 70),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z690,Z3718,Z690,Z690⟩,⟨Z1355,Z5189,Z1355,Z1355⟩,⟨Z2249,Z5811,Z2249,Z2249⟩,⟨Z2911,(R (R Z7015 u6 6) u70 70),Z2911,Z2911⟩⟩,⟨⟨(R u72 Z823 72),Z3892,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1506,Z5333,Z1506,Z1506⟩,⟨Z2447,(R (R Z6082 u6 6) u70 70),Z2447,Z2447⟩,⟨(R u121 Z3138 121),Z7464,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3292,(R Z7826 u108 108),(R u72 Z185 72)⟩,⟨Z1069,Z5005,Z1069,Z1069⟩,⟨Z1656,Z5470,Z1656,Z1656⟩,⟨Z2673,Z6860,Z2673,Z2673⟩⟩,⟨⟨Z560,Z3525,Z560,Z560⟩,⟨Z1206,(R Z5096 u114 114),Z1206,Z1206⟩,⟨Z2117,(R Z5687 u114 114),Z2117,Z2117⟩,⟨(R Z2858 u103 103),(R (R Z6955 u6 6) u70 70),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R Z723 u70 70),Z3763,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u91 Z1389 91),Z5208,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2359,Z5849,Z2359,Z2359⟩,⟨(R u121 Z2940 121),(R (R Z7031 u6 6) u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z898,Z4919,Z898,Z898⟩,⟨Z1526,Z5364,Z1526,Z1526⟩,⟨Z2475,Z6317,Z2475,Z2475⟩,⟨Z3192,(R Z7505 u108 108),Z3192,Z3192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3214,Z7663,(R u65 Z22 65)⟩,⟨(R u91 Z964 91),Z4945,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1548,(R Z5397 u114 114),Z1548,Z1548⟩,⟨(R Z2562 u34 34),Z6624,(R Z2562 u34 34),(R Z2562 u34 34)⟩⟩,⟨⟨(R u65 Z437 65),Z3321,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1104,Z5033,Z1104,Z1104⟩,⟨(R Z1815 u97 97),Z5516,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u101 Z2736 101),(R (R Z6908 u6 6) u70 70),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z621,Z3589,Z621,Z621⟩,⟨(R u72 Z1243 72),Z5134,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2211,(R Z5739 u114 114),Z2211,Z2211⟩,⟨Z2879,(R (R Z6977 u6 6) u70 70),Z2879,Z2879⟩⟩,⟨⟨Z777,Z3827,Z777,Z777⟩,⟨(R u91 Z1428 91),Z5273,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2406 u39 39) u45 45),Z6018,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨(R u121 Z2982 121),Z7270,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3259,Z7774,(R u1 Z90 1)⟩,⟨Z1003,Z4962,Z1003,Z1003⟩,⟨(R u91 Z1590 91),Z5417,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2639,(R (R Z6726 u6 6) u70 70),Z2639,Z2639⟩⟩,⟨⟨Z485,Z3418,Z485,Z485⟩,⟨(R Z1144 u70 70),Z5056,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1850,Z5581,Z1850,Z1850⟩,⟨Z2788,(R (R (R Z6925 u6 6) u70 70) u108 108),Z2788,Z2788⟩⟩,⟨⟨(R Z669 u69 69),Z3644,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1319,Z5173,Z1319,Z1319⟩,⟨Z2235,(R Z5774 u114 114),Z2235,Z2235⟩,⟨Z2899,(R (R Z7003 u6 6) u70 70),Z2899,Z2899⟩⟩,⟨⟨Z804,Z3875,Z804,Z804⟩,⟨Z1487,Z5318,Z1487,Z1487⟩,⟨Z2435,(R (R Z6058 u6 6) u70 70),Z2435,Z2435⟩,⟨(R Z3099 u108 108),Z7420,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3276,Z7812,(R Z163 u8 8)⟩,⟨Z1036,Z4987,Z1036,Z1036⟩,⟨Z1641,Z5454,Z1641,Z1641⟩,⟨Z2657,Z6817,Z2657,Z2657⟩⟩,⟨⟨(R u27 Z518 27),Z3472,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1183,Z5078,Z1183,Z1183⟩,⟨(R u72 Z2056 72),Z5615,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2836,(R (R Z6942 u6 6) u70 70),Z2836,Z2836⟩⟩,⟨⟨Z701,Z3729,Z701,Z701⟩,⟨(R u27 Z1364 27),Z5193,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2311 101),(R Z5824 u114 114),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2926 57),(R (R (R Z7019 u6 6) u70 70) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z842 1),Z4907,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1510,Z5340,Z1510,Z1510⟩,⟨Z2451,(R (R Z6089 u6 6) u70 70),Z2451,Z2451⟩,⟨(R u121 Z3149 121),(R Z7469 u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z331 71) 72),Z3299,Z7837,(R u72 (R u71 Z331 71) 72)⟩,⟨Z1077,Z5011,Z1077,Z1077⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u114 114),Z5477,(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u114 114),(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u114 114)⟩,⟨Z2681,(R Z6865 u108 108),Z2681,Z2681⟩⟩,⟨⟨Z576,Z3545,Z576,Z576⟩,⟨Z1216,Z5104,Z1216,Z1216⟩,⟨Z2140,Z5692,Z2140,Z2140⟩,⟨Z2862,(R (R Z6959 u6 6) u70 70),Z2862,Z2862⟩⟩,⟨⟨Z747,Z3778,Z747,Z747⟩,⟨(R u91 Z1393 91),Z5221,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2367,(R Z5853 u114 114),Z2367,Z2367⟩,⟨(R u121 Z2944 121),(R (R Z7035 u6 6) u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z908,Z4924,Z908,Z908⟩,⟨Z1531,Z5369,Z1531,Z1531⟩,⟨(R Z2482 u108 108),Z6370,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3196,Z7531,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3231,Z7674,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u91 Z973 91),Z4949,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1552,Z5401,Z1552,Z1552⟩,⟨Z2594,Z6700,Z2594,Z2594⟩⟩,⟨⟨Z455,Z3341,Z455,Z455⟩,⟨Z1113,Z5038,Z1113,Z1113⟩,⟨Z1824,Z5528,Z1824,Z1824⟩,⟨(R u101 Z2745 101),(R (R Z6912 u6 6) u70 70),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3599,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u72 Z1247 72),Z5143,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R Z2220 u108 108),Z5749,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2887,(R (R Z6981 u6 6) u70 70),Z2887,Z2887⟩⟩,⟨⟨Z783,Z3832,Z783,Z783⟩,⟨Z1447,Z5297,Z1447,Z1447⟩,⟨Z2414,(R (R Z6041 u6 6) u70 70),Z2414,Z2414⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7276 u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3264,Z7786,(R u65 Z116 65)⟩,⟨Z1009,Z4966,Z1009,Z1009⟩,⟨(R u91 Z1597 91),Z5424,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2645,(R (R Z6730 u6 6) u70 70),Z2645,Z2645⟩⟩,⟨⟨Z495,Z3443,Z495,Z495⟩,⟨Z1148,Z5065,Z1148,Z1148⟩,⟨(R u98 Z1860 98),Z5588,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R Z2803 u102 102),(R (R Z6929 u6 6) u70 70),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z674,Z3651,Z674,Z674⟩,⟨Z1330,Z5177,Z1330,Z1330⟩,⟨Z2239,Z5780,Z2239,Z2239⟩,⟨Z2903,(R (R Z7007 u6 6) u70 70),Z2903,Z2903⟩⟩,⟨⟨(R u72 Z811 72),Z3881,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1498,Z5322,Z1498,Z1498⟩,⟨Z2439,(R (R Z6069 u6 6) u70 70),Z2439,Z2439⟩,⟨(R Z3103 u108 108),Z7430,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3280,Z7816,(R Z167 u8 8)⟩,⟨Z1040,Z4992,Z1040,Z1040⟩,⟨Z1647,Z5460,Z1647,Z1647⟩,⟨Z2661,Z6835,Z2661,Z2661⟩⟩,⟨⟨(R u91 Z541 91),Z3491,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1189,Z5083,Z1189,Z1189⟩,⟨(R u57 Z2080 57),Z5637,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2843,(R (R Z6946 u6 6) u70 70),Z2843,Z2843⟩⟩,⟨⟨Z709,Z3747,Z709,Z709⟩,⟨(R u91 Z1380 91),Z5197,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2320 101),(R Z5839 u114 114),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2932 121),(R (R Z7023 u6 6) u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z868 65),Z4911,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1514,Z5349,Z1514,Z1514⟩,⟨Z2455,(R (R Z6094 u6 6) u70 70),Z2455,Z2455⟩,⟨Z3172,Z7474,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z384 71) 72),Z3306,Z7851,(R u72 (R u71 Z384 71) 72)⟩,⟨Z1086,Z5016,Z1086,Z1086⟩,⟨(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114),Z5487,(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114)⟩,⟨Z2691,Z6872,Z2691,Z2691⟩⟩,⟨⟨Z583,Z3550,Z583,Z583⟩,⟨(R Z1225 u8 8),Z5116,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u98 Z2152 98),Z5710,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2866,(R (R (R Z6964 u6 6) u70 70) u108 108),Z2866,Z2866⟩⟩,⟨⟨Z753,Z3789,Z753,Z753⟩,⟨(R u27 Z1398 27),Z5231,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2376 u102 102),Z5863,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 Z2948 57),Z7194,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z920,Z4930,Z920,Z920⟩,⟨Z1535,Z5374,Z1535,Z1535⟩,⟨(R Z2486 u108 108),Z6462,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3200,Z7544,Z3200,Z3200⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3205,Z7560,(R u1 Z6 1)⟩,⟨(R Z932 u114 114),Z4938,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1541,Z5379,Z1541,Z1541⟩,⟨(R u121 Z2529 121),Z6600,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u72 (R u71 Z389 71) 72),Z3313,(R u72 (R u71 Z389 71) 72),(R u72 (R u71 Z389 71) 72)⟩,⟨(R Z1094 u69 69),Z5021,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5503,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R Z2696 u114 114),Z6883,(R Z2696 u114 114),(R Z2696 u114 114)⟩⟩,⟨⟨Z612,Z3570,Z612,Z612⟩,⟨(R u72 Z1233 72),Z5123,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R Z2166 u108 108),Z5721,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2871,(R (R Z6969 u6 6) u70 70),Z2871,Z2871⟩⟩,⟨⟨Z760,Z3818,Z760,Z760⟩,⟨(R u91 Z1421 91),Z5243,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2382,(R (R Z5879 u6 6) u70 70),Z2382,Z2382⟩,⟨(R u57 Z2955 57),Z7230,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3240,Z7701,(R u65 Z63 65)⟩,⟨Z985,Z4955,Z985,Z985⟩,⟨(R u27 Z1566 27),(R Z5406 u114 114),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2623,(R (R Z6718 u6 6) u70 70),Z2623,Z2623⟩⟩,⟨⟨Z472,Z3357,Z472,Z472⟩,⟨Z1128,(R Z5043 u114 114),Z1128,Z1128⟩,⟨Z1835,Z5544,Z1835,Z1835⟩,⟨Z2766,(R (R Z6917 u6 6) u70 70),Z2766,Z2766⟩⟩,⟨⟨Z654,Z3614,Z654,Z654⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5153,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2228,Z5761,Z2228,Z2228⟩,⟨Z2892,(R (R Z6987 u6 6) u70 70),Z2892,Z2892⟩⟩,⟨⟨Z793,Z3859,Z793,Z793⟩,⟨Z1469,Z5308,Z1469,Z1469⟩,⟨Z2424,(R (R Z6046 u6 6) u70 70),Z2424,Z2424⟩,⟨Z3052,Z7304,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3269,(R Z7801 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1021,Z4979,Z1021,Z1021⟩,⟨Z1622,Z5436,Z1622,Z1622⟩,⟨Z2650,Z6792,Z2650,Z2650⟩⟩,⟨⟨Z506,Z3456,Z506,Z506⟩,⟨Z1163,Z5070,Z1163,Z1163⟩,⟨(R u38 (R u37 Z1908 37) 38),Z5595,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2815,(R (R Z6934 u6 6) u70 70),Z2815,Z2815⟩⟩,⟨⟨Z683,Z3694,Z683,Z683⟩,⟨Z1351,Z5184,Z1351,Z1351⟩,⟨Z2244,Z5793,Z2244,Z2244⟩,⟨Z2908,(R (R Z7012 u6 6) u70 70),Z2908,Z2908⟩⟩,⟨⟨(R u72 Z818 72),Z3886,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1503,Z5327,Z1503,Z1503⟩,⟨Z2444,(R (R (R Z6076 u6 6) u70 70) u108 108),Z2444,Z2444⟩,⟨(R u121 Z3132 121),Z7460,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3286,(R Z7822 u108 108),(R u72 Z180 72)⟩,⟨(R (R Z1065 u5 5) u53 53),Z5002,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1653,Z5466,Z1653,Z1653⟩,⟨Z2666,Z6857,Z2666,Z2666⟩⟩,⟨⟨(R u91 Z554 91),Z3519,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1201,Z5091,Z1201,Z1201⟩,⟨(R u121 Z2106 121),Z5659,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2855 u103 103),(R (R (R Z6952 u6 6) u70 70) u108 108),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R Z719 u70 70),Z3756,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u91 Z1385 91),Z5204,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2352 u45 45),Z5845,(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨(R u121 Z2937 121),(R (R Z7028 u6 6) u70 70),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z887,Z4916,Z887,Z887⟩,⟨Z1519,Z5359,Z1519,Z1519⟩,⟨Z2469,Z6204,Z2469,Z2469⟩,⟨Z3184,Z7499,Z3184,Z3184⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3209,(R Z7617 u108 108),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u27 Z941 27),Z4942,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1545,(R Z5391 u114 114),Z1545,Z1545⟩,⟨Z2545,Z6612,Z2545,Z2545⟩⟩,⟨⟨(R u1 Z415 1),Z3317,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1099,Z5029,Z1099,Z1099⟩,⟨(R (R Z1812 u97 97) u103 103),Z5507,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u101 Z2729 101),(R (R Z6904 u6 6) u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z616 u108 108),Z3577,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1238,Z5128,Z1238,Z1238⟩,⟨Z2193,Z5735,Z2193,Z2193⟩,⟨Z2876,(R (R Z6974 u6 6) u70 70),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z768 71),Z3824,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u91 Z1425 91),Z5255,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2401,Z5998,Z2401,Z2401⟩,⟨(R u121 Z2976 121),Z7257,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3251,Z7771,(R u98 (R u65 Z70 65) 98)⟩,⟨Z995,Z4959,Z995,Z995⟩,⟨(R u91 Z1584 91),Z5413,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2632,(R (R Z6723 u6 6) u70 70),Z2632,Z2632⟩⟩,⟨⟨Z481,Z3413,Z481,Z481⟩,⟨Z1136,Z5051,Z1136,Z1136⟩,⟨(R u98 Z1845 98),Z5571,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2775 u53 53),(R (R Z6921 u6 6) u70 70),(R Z2775 u53 53),(R Z2775 u53 53)⟩⟩,⟨⟨(R Z665 u69 69),Z3619,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5170,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2232,Z5771,Z2232,Z2232⟩,⟨Z2896,(R (R Z6991 u6 6) u70 70),Z2896,Z2896⟩⟩,⟨⟨(R Z801 u8 8),Z3866,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1481,Z5315,Z1481,Z1481⟩,⟨(R Z2432 u103 103),(R (R Z6052 u6 6) u70 70),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3076,Z7371,Z3076,Z3076⟩⟩⟩,⟨⟨⟨Z149,Z3273,Z7809,Z149⟩,⟨Z1029,Z4984,Z1029,Z1029⟩,⟨Z1631,Z5447,Z1631,Z1631⟩,⟨Z2654,Z6800,Z2654,Z2654⟩⟩,⟨⟨Z510,Z3469,Z510,Z510⟩,⟨Z1178,Z5075,Z1178,Z1178⟩,⟨(R (R Z2036 u8 8) u39 39),Z5601,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨(R (R Z2830 u39 39) u53 53),(R (R (R Z6939 u6 6) u70 70) u108 108),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z694,Z3724,Z694,Z694⟩,⟨Z1356,Z5190,Z1356,Z1356⟩,⟨(R u101 Z2304 101),Z5813,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2916 57),(R (R (R Z7016 u6 6) u70 70) u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z826,Z4904,Z826,Z826⟩,⟨Z1507,(R Z5334 u114 114),Z1507,Z1507⟩,⟨Z2448,(R (R Z6084 u6 6) u70 70),Z2448,Z2448⟩,⟨(R u121 Z3142 121),Z7466,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3294,(R Z7831 u108 108),(R u72 Z186 72)⟩,⟨Z1070,(R Z5006 u114 114),Z1070,Z1070⟩,⟨Z1657,Z5471,Z1657,Z1657⟩,⟨Z2678,Z6861,Z2678,Z2678⟩⟩,⟨⟨Z565,Z3536,Z565,Z565⟩,⟨Z1208,Z5098,Z1208,Z1208⟩,⟨Z2121,Z5688,Z2121,Z2121⟩,⟨Z2859,(R (R Z6956 u6 6) u70 70),Z2859,Z2859⟩⟩,⟨⟨Z724,Z3767,Z724,Z724⟩,⟨(R u91 Z1390 91),Z5212,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2361,Z5850,Z2361,Z2361⟩,⟨(R u121 Z2941 121),(R (R Z7032 u6 6) u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z901,Z4920,Z901,Z901⟩,⟨Z1528,Z5365,Z1528,Z1528⟩,⟨Z2476,Z6319,Z2476,Z2476⟩,⟨Z3193,Z7506,Z3193,Z3193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3219,Z7665,(R u65 Z25 65)⟩,⟨(R u91 Z967 91),(R Z4946 u114 114),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1549,Z5398,Z1549,Z1549⟩,⟨(R Z2564 u34 34),Z6626,(R Z2564 u34 34),(R Z2564 u34 34)⟩⟩,⟨⟨(R u65 Z441 65),Z3326,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1106,Z5035,Z1106,Z1106⟩,⟨(R (R Z1817 u97 97) u103 103),Z5517,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u101 Z2738 101),(R (R Z6909 u6 6) u70 70),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z624,Z3593,Z624,Z624⟩,⟨(R u72 Z1244 72),Z5136,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2214,Z5743,Z2214,Z2214⟩,⟨Z2884,(R (R Z6978 u6 6) u70 70),Z2884,Z2884⟩⟩,⟨⟨Z778,Z3828,Z778,Z778⟩,⟨(R u91 Z1429 91),(R Z5292 u114 114),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2409,(R (R Z6034 u6 6) u70 70),Z2409,Z2409⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7272 u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3260,Z7775,(R u1 Z91 1)⟩,⟨Z1005,Z4963,Z1005,Z1005⟩,⟨(R u91 Z1591 91),Z5420,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2641,(R (R Z6727 u6 6) u70 70),Z2641,Z2641⟩⟩,⟨⟨Z488,Z3420,Z488,Z488⟩,⟨(R Z1145 u70 70),Z5057,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1854,Z5582,Z1854,Z1854⟩,⟨Z2794,(R (R Z6926 u6 6) u70 70),Z2794,Z2794⟩⟩,⟨⟨(R Z670 u69 69),Z3645,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1321,Z5174,Z1321,Z1321⟩,⟨Z2236,(R Z5775 u114 114),Z2236,Z2236⟩,⟨Z2900,(R (R Z7004 u6 6) u70 70),Z2900,Z2900⟩⟩,⟨⟨(R u72 Z805 72),Z3876,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1494,Z5319,Z1494,Z1494⟩,⟨Z2436,(R (R Z6060 u6 6) u70 70),Z2436,Z2436⟩,⟨Z3100,Z7425,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3277,Z7813,(R Z164 u8 8)⟩,⟨Z1037,Z4988,Z1037,Z1037⟩,⟨Z1643,Z5455,Z1643,Z1643⟩,⟨Z2658,Z6821,Z2658,Z2658⟩⟩,⟨⟨(R u27 Z522 27),Z3473,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u71 Z1184 71),Z5079,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u72 Z2057 72),Z5634,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2837,(R (R Z6943 u6 6) u70 70),Z2837,Z2837⟩⟩,⟨⟨Z703,Z3742,Z703,Z703⟩,⟨(R u27 Z1377 27),Z5194,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2313 101),Z5828,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2929 57),(R (R (R Z7020 u6 6) u70 70) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4908,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1511,Z5341,Z1511,Z1511⟩,⟨Z2452,(R (R Z6090 u6 6) u70 70),Z2452,Z2452⟩,⟨(R u121 Z3150 121),(R Z7471 u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z332 71) 72),Z3302,Z7838,(R u72 (R u71 Z332 71) 72)⟩,⟨Z1079,Z5013,Z1079,Z1079⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5478,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2682,(R Z6866 u108 108),Z2682,Z2682⟩⟩,⟨⟨Z578,Z3546,Z578,Z578⟩,⟨Z1219,Z5110,Z1219,Z1219⟩,⟨(R Z2143 u34 34),(R Z5693 u114 114),(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨Z2863,(R (R Z6960 u6 6) u70 70),Z2863,Z2863⟩⟩,⟨⟨(R Z749 u7 7),Z3780,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1394,Z5224,Z1394,Z1394⟩,⟨Z2368,(R Z5854 u114 114),Z2368,Z2368⟩,⟨(R u121 Z2945 121),(R (R Z7036 u6 6) u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z910,Z4925,Z910,Z910⟩,⟨Z1532,Z5370,Z1532,Z1532⟩,⟨(R Z2483 u108 108),Z6406,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3197,(R Z7539 u108 108),Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3233,Z7675,Z35⟩,⟨(R u91 Z977 91),Z4951,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u27 Z1554 27),Z5402,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2600,(R (R Z6714 u6 6) u70 70),Z2600,Z2600⟩⟩,⟨⟨Z459,Z3351,Z459,Z459⟩,⟨Z1122,Z5039,Z1122,Z1122⟩,⟨Z1825,Z5529,Z1825,Z1825⟩,⟨(R u101 Z2746 101),(R (R Z6913 u6 6) u70 70),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z3601,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1249,Z5144,Z1249,Z1249⟩,⟨(R Z2221 u108 108),Z5750,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2888,(R (R Z6983 u6 6) u70 70),Z2888,Z2888⟩⟩,⟨⟨Z784,Z3835,Z784,Z784⟩,⟨Z1449,(R Z5298 u114 114),Z1449,Z1449⟩,⟨Z2415,(R (R Z6042 u6 6) u70 70),Z2415,Z2415⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7277 u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3265,Z7790,(R u65 Z117 65)⟩,⟨Z1011,Z4967,Z1011,Z1011⟩,⟨(R u91 Z1598 91),Z5427,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2646,Z6750,Z2646,Z2646⟩⟩,⟨⟨Z498,Z3445,Z498,Z498⟩,⟨Z1149,Z5066,Z1149,Z1149⟩,⟨(R Z1869 u108 108),Z5591,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2804 u102 102) u114 114),(R (R Z6930 u6 6) u70 70),(R (R Z2804 u102 102) u114 114),(R (R Z2804 u102 102) u114 114)⟩⟩,⟨⟨Z675,Z3689,Z675,Z675⟩,⟨Z1331,(R Z5178 u114 114),Z1331,Z1331⟩,⟨Z2240,Z5783,Z2240,Z2240⟩,⟨Z2904,(R (R Z7008 u6 6) u70 70),Z2904,Z2904⟩⟩,⟨⟨(R u72 Z812 72),Z3882,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1499,Z5323,Z1499,Z1499⟩,⟨Z2440,(R (R Z6070 u6 6) u70 70),Z2440,Z2440⟩,⟨Z3105,Z7432,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3281,Z7817,(R u72 Z174 72)⟩,⟨Z1041,Z4994,Z1041,Z1041⟩,⟨Z1648,Z5461,Z1648,Z1648⟩,⟨Z2662,Z6848,Z2662,Z2662⟩⟩,⟨⟨(R u91 Z544 91),Z3493,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u71 Z1190 71),Z5084,(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨(R u121 Z2093 121),Z5644,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2845,(R (R Z6947 u6 6) u70 70),Z2845,Z2845⟩⟩,⟨⟨Z710,Z3749,Z710,Z710⟩,⟨(R u91 Z1381 91),Z5198,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2322 101),(R Z5840 u114 114),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2933 121),(R (R Z7024 u6 6) u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z875 65),Z4912,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1515,Z5350,Z1515,Z1515⟩,⟨Z2461,(R (R Z6096 u6 6) u70 70),Z2461,Z2461⟩,⟨Z3173,Z7477,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z385 71) 72),Z3309,(R u72 (R u71 Z385 71) 72),(R u72 (R u71 Z385 71) 72)⟩,⟨(R Z1089 u69 69),Z5017,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨Z1765,Z5490,Z1765,Z1765⟩,⟨Z2692,Z6874,Z2692,Z2692⟩⟩,⟨⟨Z585,Z3563,Z585,Z585⟩,⟨(R Z1226 u8 8),Z5117,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u98 Z2160 98),(R Z5711 u114 114),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2867,(R (R Z6965 u6 6) u70 70),Z2867,Z2867⟩⟩,⟨⟨Z754,Z3792,Z754,Z754⟩,⟨(R u27 Z1400 27),Z5235,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2377 u102 102),Z5869,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 Z2950 57),Z7198,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z921,(R Z4931 u114 114),Z921,Z921⟩,⟨Z1536,Z5375,Z1536,Z1536⟩,⟨(R Z2487 u108 108),Z6464,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3201,(R Z7547 u108 108),Z3201,Z3201⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3206,Z7604,(R u1 Z9 1)⟩,⟨(R Z933 u114 114),Z4939,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1542,Z5382,Z1542,Z1542⟩,⟨(R u121 Z2532 121),(R Z6602 u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u72 (R Z405 u70 70) 72),Z3314,(R u72 (R Z405 u70 70) 72),(R u72 (R Z405 u70 70) 72)⟩,⟨Z1095,Z5022,Z1095,Z1095⟩,⟨Z1799,Z5504,Z1799,Z1799⟩,⟨(R Z2697 u114 114),(R (R Z6901 u6 6) u70 70),(R Z2697 u114 114),(R Z2697 u114 114)⟩⟩,⟨⟨(R Z613 u108 108),Z3572,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u72 Z1235 72),Z5124,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2170,Z5725,Z2170,Z2170⟩,⟨Z2872,(R (R Z6970 u6 6) u70 70),Z2872,Z2872⟩⟩,⟨⟨(R u71 Z761 71),Z3820,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u91 Z1422 91),Z5244,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2388,(R (R Z5954 u6 6) u70 70),Z2388,Z2388⟩,⟨(R u57 Z2956 57),(R Z7231 u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3245,(R Z7712 u108 108),(R u65 Z64 65)⟩,⟨Z989,Z4956,Z989,Z989⟩,⟨(R u27 Z1570 27),Z5408,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2626,(R (R Z6719 u6 6) u70 70),Z2626,Z2626⟩⟩,⟨⟨Z475,Z3359,Z475,Z475⟩,⟨Z1130,(R Z5044 u114 114),Z1130,Z1130⟩,⟨Z1836,Z5567,Z1836,Z1836⟩,⟨(R u38 Z2769 38),(R (R Z6918 u6 6) u70 70),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z656,Z3615,Z656,Z656⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5154,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2229,Z5764,Z2229,Z2229⟩,⟨Z2893,(R (R Z6988 u6 6) u70 70),Z2893,Z2893⟩⟩,⟨⟨Z796,Z3860,Z796,Z796⟩,⟨Z1470,Z5309,Z1470,Z1470⟩,⟨Z2427,(R (R Z6047 u6 6) u70 70),Z2427,Z2427⟩,⟨Z3069,Z7318,Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3270,(R Z7802 u108 108),(R u65 Z129 65)⟩,⟨Z1022,Z4980,Z1022,Z1022⟩,⟨Z1626,Z5439,Z1626,Z1626⟩,⟨Z2651,Z6795,Z2651,Z2651⟩⟩,⟨⟨Z507,Z3463,Z507,Z507⟩,⟨(R Z1172 u7 7),Z5072,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨(R u38 (R u37 Z1913 37) 38),Z5596,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2824,(R (R Z6935 u6 6) u70 70),Z2824,Z2824⟩⟩,⟨⟨Z684,Z3696,Z684,Z684⟩,⟨Z1353,Z5187,Z1353,Z1353⟩,⟨Z2245,Z5798,Z2245,Z2245⟩,⟨Z2909,(R (R Z7013 u6 6) u70 70),Z2909,Z2909⟩⟩,⟨⟨(R u72 Z820 72),Z3890,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1504,Z5328,Z1504,Z1504⟩,⟨Z2445,(R (R Z6078 u6 6) u70 70),Z2445,Z2445⟩,⟨(R u121 Z3136 121),Z7462,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨Z182,Z3290,(R Z7824 u108 108),Z182⟩,⟨(R (R Z1066 u5 5) u53 53),Z5003,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z1654,(R Z5467 u114 114),Z1654,Z1654⟩,⟨Z2667,Z6858,Z2667,Z2667⟩⟩,⟨⟨(R u91 Z557 91),Z3521,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1202,Z5092,Z1202,Z1202⟩,⟨(R u121 Z2109 121),Z5661,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2856 u103 103),(R (R Z6953 u6 6) u70 70),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R Z721 u70 70),Z3757,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u91 Z1387 91),Z5205,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2356,Z5847,Z2356,Z2356⟩,⟨(R u121 Z2938 121),(R (R Z7029 u6 6) u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z888,Z4917,Z888,Z888⟩,⟨Z1520,Z5360,Z1520,Z1520⟩,⟨Z2470,(R Z6206 u108 108),Z2470,Z2470⟩,⟨Z3186,Z7503,Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3210,Z7656,(R u65 Z19 65)⟩,⟨(R u27 Z945 27),Z4943,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1546,Z5392,Z1546,Z1546⟩,⟨Z2554,Z6614,Z2554,Z2554⟩⟩,⟨⟨Z429,Z3319,Z429,Z429⟩,⟨Z1100,(R Z5030 u114 114),Z1100,Z1100⟩,⟨(R (R Z1813 u97 97) u103 103),Z5508,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u101 Z2732 101),(R (R Z6905 u6 6) u70 70),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z617 u108 108),Z3578,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u72 Z1239 72),Z5131,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2207,Z5736,Z2207,Z2207⟩,⟨Z2877,(R (R (R Z6975 u6 6) u70 70) u108 108),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z770 71),Z3825,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u91 Z1426 91),Z5261,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2403 u39 39) u45 45),Z6014,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨(R u121 Z2978 121),(R Z7265 u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3257,Z7772,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1001,(R Z4960 u114 114),Z1001,Z1001⟩,⟨(R u91 Z1585 91),Z5414,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2633,(R (R (R Z6724 u6 6) u70 70) u108 108),Z2633,Z2633⟩⟩,⟨⟨Z482,Z3415,Z482,Z482⟩,⟨Z1139,Z5052,Z1139,Z1139⟩,⟨(R u98 Z1847 98),(R Z5572 u114 114),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2781,(R (R Z6923 u6 6) u70 70),Z2781,Z2781⟩⟩,⟨⟨(R Z666 u69 69),Z3620,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5171,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2233,Z5772,Z2233,Z2233⟩,⟨Z2897,(R (R Z7001 u6 6) u70 70),Z2897,Z2897⟩⟩,⟨⟨(R Z802 u8 8),Z3868,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1482,Z5316,Z1482,Z1482⟩,⟨(R Z2433 u103 103),(R (R Z6054 u6 6) u70 70),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3089,(R Z7382 u108 108),Z3089,Z3089⟩⟩⟩,⟨⟨⟨Z161,Z3274,Z7810,Z161⟩,⟨Z1030,(R Z4985 u114 114),Z1030,Z1030⟩,⟨Z1634,Z5450,Z1634,Z1634⟩,⟨Z2655,Z6804,Z2655,Z2655⟩⟩,⟨⟨Z511,Z3470,Z511,Z511⟩,⟨(R u71 Z1180 71),Z5076,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2054,Z5606,Z2054,Z2054⟩,⟨(R Z2831 u39 39),(R (R Z6940 u6 6) u70 70),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z698,Z3725,Z698,Z698⟩,⟨Z1357,Z5191,Z1357,Z1357⟩,⟨(R u101 Z2307 101),Z5819,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2917 57),(R (R (R Z7017 u6 6) u70 70) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z830,Z4905,Z830,Z830⟩,⟨Z1508,Z5336,Z1508,Z1508⟩,⟨Z2449,(R (R Z6086 u6 6) u70 70),Z2449,Z2449⟩,⟨(R u121 Z3143 121),Z7467,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨Z187,Z3296,(R Z7832 u108 108),Z187⟩,⟨Z1072,Z5008,Z1072,Z1072⟩,⟨Z1658,Z5472,Z1658,Z1658⟩,⟨Z2679,Z6862,Z2679,Z2679⟩⟩,⟨⟨Z566,Z3539,Z566,Z566⟩,⟨Z1210,Z5099,Z1210,Z1210⟩,⟨Z2130,Z5689,Z2130,Z2130⟩,⟨Z2860,(R (R Z6957 u6 6) u70 70),Z2860,Z2860⟩⟩,⟨⟨Z728,Z3775,Z728,Z728⟩,⟨(R u91 Z1391 91),Z5214,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2362,Z5851,Z2362,Z2362⟩,⟨(R u121 Z2942 121),(R (R Z7033 u6 6) u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z904,Z4921,Z904,Z904⟩,⟨Z1529,Z5366,Z1529,Z1529⟩,⟨Z2477,Z6334,Z2477,Z2477⟩,⟨Z3194,Z7507,Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3221,(R Z7668 u108 108),(R u65 Z26 65)⟩,⟨(R u91 Z970 91),Z4947,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1550,Z5399,Z1550,Z1550⟩,⟨(R Z2565 u34 34),Z6693,(R Z2565 u34 34),(R Z2565 u34 34)⟩⟩,⟨⟨(R u65 Z443 65),Z3327,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1108,(R Z5036 u114 114),Z1108,Z1108⟩,⟨Z1818,Z5525,Z1818,Z1818⟩,⟨(R u101 Z2740 101),(R (R (R Z6910 u6 6) u70 70) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z630,Z3596,Z630,Z630⟩,⟨Z1245,Z5139,Z1245,Z1245⟩,⟨(R Z2217 u108 108),Z5747,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2885,(R (R Z6979 u6 6) u70 70),Z2885,Z2885⟩⟩,⟨⟨Z780,Z3829,Z780,Z780⟩,⟨(R u91 Z1430 91),Z5293,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2411,(R (R Z6038 u6 6) u70 70),Z2411,Z2411⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7274 u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3262,Z7783,(R u1 Z92 1)⟩,⟨Z1006,Z4964,Z1006,Z1006⟩,⟨(R u91 Z1592 91),Z5421,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2642,(R (R Z6728 u6 6) u70 70),Z2642,Z2642⟩⟩,⟨⟨Z491,Z3433,Z491,Z491⟩,⟨(R Z1146 u70 70),Z5061,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u98 Z1856 98),Z5583,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R Z2800 u102 102) u114 114),(R (R Z6927 u6 6) u70 70),(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩⟩,⟨⟨Z671,Z3647,Z671,Z671⟩,⟨Z1324,Z5175,Z1324,Z1324⟩,⟨Z2237,(R Z5776 u114 114),Z2237,Z2237⟩,⟨Z2901,(R (R Z7005 u6 6) u70 70),Z2901,Z2901⟩⟩,⟨⟨(R u72 Z808 72),Z3879,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1495,Z5320,Z1495,Z1495⟩,⟨Z2437,(R (R Z6066 u6 6) u70 70),Z2437,Z2437⟩,⟨(R Z3101 u108 108),Z7426,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨Z165,Z3278,Z7814,Z165⟩,⟨Z1038,Z4989,Z1038,Z1038⟩,⟨Z1644,Z5457,Z1644,Z1644⟩,⟨Z2659,(R Z6822 u108 108),Z2659,Z2659⟩⟩,⟨⟨(R u27 Z528 27),Z3475,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u71 Z1186 71),Z5081,(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨(R (R Z2058 u102 102) u103 103),Z5635,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨Z2839,(R (R Z6944 u6 6) u70 70),Z2839,Z2839⟩⟩,⟨⟨Z704,Z3743,Z704,Z704⟩,⟨(R u91 Z1378 91),Z5195,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2316 101),Z5832,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2930 121),(R (R (R Z7021 u6 6) u70 70) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z862 65),Z4909,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1512,Z5347,Z1512,Z1512⟩,⟨Z2453,(R (R Z6091 u6 6) u70 70),Z2453,Z2453⟩,⟨Z3158,(R Z7472 u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z334 71) 72),Z3303,Z7839,(R u72 (R u71 Z334 71) 72)⟩,⟨Z1081,Z5014,Z1081,Z1081⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u102 102) u114 114),Z5481,(R (R (R u98 (R Z1761 u97 97) 98) u102 102) u114 114),(R (R (R u98 (R Z1761 u97 97) 98) u102 102) u114 114)⟩,⟨Z2683,(R Z6867 u108 108),Z2683,Z2683⟩⟩,⟨⟨Z580,Z3547,Z580,Z580⟩,⟨Z1223,Z5111,Z1223,Z1223⟩,⟨(R u98 Z2148 98),(R Z5695 u114 114),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2864,(R (R Z6962 u6 6) u70 70),Z2864,Z2864⟩⟩,⟨⟨Z751,Z3784,Z751,Z751⟩,⟨(R u27 Z1395 27),Z5228,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2371,(R Z5857 u114 114),Z2371,Z2371⟩,⟨Z2946,Z7190,Z2946,Z2946⟩⟩,⟨⟨Z911,Z4926,Z911,Z911⟩,⟨Z1533,Z5371,Z1533,Z1533⟩,⟨(R Z2484 u108 108),Z6418,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3198,Z7540,Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3234,Z7676,(R u1 Z37 1)⟩,⟨(R u91 Z979 91),Z4952,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u27 Z1558 27),(R Z5403 u114 114),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2613,(R (R Z6715 u6 6) u70 70),Z2613,Z2613⟩⟩,⟨⟨Z465,Z3352,Z465,Z465⟩,⟨Z1123,Z5040,Z1123,Z1123⟩,⟨Z1826,Z5533,Z1826,Z1826⟩,⟨Z2748,(R (R Z6914 u6 6) u70 70),Z2748,Z2748⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z3603,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1254,Z5146,Z1254,Z1254⟩,⟨Z2224,Z5751,Z2224,Z2224⟩,⟨Z2889,(R (R Z6984 u6 6) u70 70),Z2889,Z2889⟩⟩,⟨⟨Z787,Z3841,Z787,Z787⟩,⟨Z1455,(R Z5300 u114 114),Z1455,Z1455⟩,⟨Z2418,(R (R Z6043 u6 6) u70 70),Z2418,Z2418⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7281,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3266,Z7793,(R u65 Z118 65)⟩,⟨Z1016,Z4969,Z1016,Z1016⟩,⟨Z1606,Z5431,Z1606,Z1606⟩,⟨Z2647,Z6756,Z2647,Z2647⟩⟩,⟨⟨Z499,Z3446,Z499,Z499⟩,⟨Z1150,(R Z5067 u114 114),Z1150,Z1150⟩,⟨(R u101 Z1901 101),(R Z5592 u114 114),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2805 u102 102) u114 114),(R (R Z6931 u6 6) u70 70),(R (R Z2805 u102 102) u114 114),(R (R Z2805 u102 102) u114 114)⟩⟩,⟨⟨Z677,Z3690,Z677,Z677⟩,⟨Z1344,(R Z5179 u114 114),Z1344,Z1344⟩,⟨Z2241,Z5784,Z2241,Z2241⟩,⟨Z2905,(R (R (R Z7009 u6 6) u70 70) u108 108),Z2905,Z2905⟩⟩,⟨⟨(R u72 Z814 72),Z3883,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1500,Z5324,Z1500,Z1500⟩,⟨Z2441,(R (R Z6071 u6 6) u70 70),Z2441,Z2441⟩,⟨(R u57 Z3106 57),Z7440,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨Z175,Z3282,(R Z7818 u108 108),Z175⟩,⟨Z1042,(R Z4996 u114 114),Z1042,Z1042⟩,⟨Z1650,Z5462,Z1650,Z1650⟩,⟨Z2663,(R Z6849 u108 108),Z2663,Z2663⟩⟩,⟨⟨(R u91 Z546 91),Z3495,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u71 Z1193 71),Z5085,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u121 Z2096 121),Z5647,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2847,(R (R Z6948 u6 6) u70 70),Z2847,Z2847⟩⟩,⟨⟨Z713,Z3750,Z713,Z713⟩,⟨(R u91 Z1382 91),Z5201,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2325,(R Z5842 u114 114),Z2325,Z2325⟩,⟨(R u121 Z2934 121),(R (R Z7025 u6 6) u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z878,Z4913,Z878,Z878⟩,⟨Z1516,Z5356,Z1516,Z1516⟩,⟨Z2463,(R (R Z6098 u6 6) u70 70),Z2463,Z2463⟩,⟨Z3174,Z7478,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z386 71) 72),Z3310,(R u72 (R u71 Z386 71) 72),(R u72 (R u71 Z386 71) 72)⟩,⟨(R Z1091 u69 69),Z5018,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨Z1773,Z5491,Z1773,Z1773⟩,⟨Z2693,Z6876,Z2693,Z2693⟩⟩,⟨⟨Z588,Z3564,Z588,Z588⟩,⟨(R Z1227 u8 8),Z5119,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u98 Z2161 98),Z5712,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2868,(R (R Z6966 u6 6) u70 70),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z755 71),Z3795,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u27 Z1401 27),Z5240,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2379 u102 102),Z5870,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u57 Z2951 57),Z7199,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z926,Z4932,Z926,Z926⟩,⟨Z1537,(R Z5376 u114 114),Z1537,Z1537⟩,⟨(R u57 Z2490 57),Z6570,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3202,(R Z7550 u108 108),Z3202,Z3202⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34598 ok34598)
