import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s17710 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 666607518889443336) (lf 57349) (lf 57349)) (node (lf 91276186993368266130636814) (lf 96762929217578) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 7315742763) (lf 756690506821730332)) (node (node (lf 3288457229) (lf 1044916484389896204) (lf 3288457229) (lf 3288457229)) (lf 12953526453) (lf 16443416757) (lf 8412499016312405999656)) (node (node (lf 1946378253) (lf 8559955861018387841038) (lf 1946378253) (lf 1946378253)) (lf 106115557171377) (lf 3383707) (lf 1135032458745348196)) (node (node (lf 11745419399) (lf 7305703368091958116372) (lf 11745419399) (lf 11745419399)) (lf 8389402709) (lf 3359079) (lf 135801497583658))) (node (node (node (lf 2483134469) (lf 738665112927502344) (lf 2483134469) (lf 2483134469)) (node (lf 3288719401) (lf 1153049056546455594) (lf 3288719401) (lf 3288719401)) (lf 110621361578709332567834702) (lf 8412499009715336232988)) (node (node (lf 99516071190675) (lf 891802890870751244) (lf 99516071190675) (lf 99516071190675)) (lf 105016045559963) (lf 1153058410315284664) (lf 6862999537914772619308)) (node (node (lf 12819095707) (lf 7305649321597894688782) (lf 12819095707) (lf 12819095707)) (lf 1468229558850871302) (lf 3162395) (lf 98416222961676)) (node (node (lf 101716705222821) (lf 8781695095570539806740) (lf 101716705222821) (lf 101716705222821)) (lf 15504023779) (lf 3482023) (lf 1044938479656304700))) (node (node (node (lf 11208302727) (lf 846751502642413576) (lf 11208302727) (lf 11208302727)) (node (lf 417811) (lf 1044931877821808688) (lf 417811) (lf 417811)) (lf 13577380161132323209264) (lf 9150539909450900865052)) (node (node (lf 14429642899) (lf 1044931877552914444) (lf 14429642899) (lf 14429642899)) (lf 95509714816837451367415836) (lf 139105000128700) (lf 1026915280557473836)) (node (node (lf 12886196380) (lf 8781442890692871716878) (lf 12886196380) (lf 12886196380)) (lf 1744981) (lf 3359035) (lf 130853897093132)) (node (node (lf 90068884478223274941366282) (lf 8560136011600552755226) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 134155989721252) (lf 3309953) (lf 1153052358504087662))) (node (node (node (lf 11342651529) (lf 78068144259084) (lf 11342651529) (lf 11342651529)) (node (lf 466983) (lf 127550597431384) (lf 466983) (lf 466983)) (lf 9224480056518695862450) (lf 9298194926834138529820)) (node (node (lf 32437673631771) (lf 7248478220) (lf 32437673631771) (lf 32437673631771)) (lf 12953575583) (lf 70926889590881) (lf 1135023662652194900)) (node (node (lf 6641602578041397330052) (lf 693635712381304852) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 48934106603545) (lf 3227975) (lf 98416223518740)) (node (node (lf 59927477755949) (lf 7305703376888051138596) (lf 59927477755949) (lf 59927477755949)) (lf 66527500754985) (lf 963853889584152600) (lf 5682236760618164142088)))) (node (node (node (node (lf 9518673074317735018500) (lf 6493947543058389352456) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 131404458762415) (lf 891816085010481194) (lf 131404458762415) (lf 131404458762415)) (lf 68727060930661) (lf 6862963500321660567580)) (node (node (lf 1204243) (lf 738675003700232204) (lf 1204243) (lf 1204243)) (lf 12953526441) (lf 2040055) (lf 9371729708147047514152)) (node (node (lf 4093878293) (lf 6051225688587089690638) (lf 4093878293) (lf 4093878293)) (lf 17248559293) (lf 3244301) (lf 98415417835528)) (node (node (lf 26940786647049) (lf 9445525680646158417940) (lf 26940786647049) (lf 26940786647049)) (lf 1567320846489043028) (lf 3309929) (lf 135802974158890))) (node (node (node (lf 303109) (lf 846751500763217928) (lf 303109) (lf 303109)) (node (lf 4362477609) (lf 846773492874969136) (lf 4362477609) (lf 4362477609)) (lf 140203773452463) (lf 7822257242551085383708)) (node (node (lf 7822122132367603810436) (lf 1153011673150554124) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1126004372998078618) (lf 8523833403) (lf 7084387488397454164012)) (node (node (lf 12819095695) (lf 8781388847497343172622) (lf 12819095695) (lf 12819095695)) (lf 1908935) (lf 3309861) (lf 12012830732)) (node (node (lf 128104447385737) (lf 738675008532152346) (lf 128104447385737) (lf 128104447385737)) (lf 7315726437) (lf 3252619) (lf 1071960077420576828))) (node (node (node (lf 13355901063) (lf 9445579717244617195528) (lf 13355901063) (lf 13355901063)) (node (lf 1466515) (lf 8560181066288524214332) (lf 1466515) (lf 1466515)) (lf 2023669) (lf 1026906483659112476)) (node (node (lf 1253401) (lf 891816085010481164) (lf 1253401) (lf 1253401)) (lf 139101174472885) (lf 14093889002893577470014) (lf 1035923578652721198)) (node (node (lf 2885984291) (lf 8781496933888400261134) (lf 2885984291) (lf 2885984291)) (lf 5973385237) (lf 3309885) (lf 806229005224329230)) (node (node (lf 33538393350187) (lf 1044919782925336602) (lf 33538393350187) (lf 33538393350187)) (lf 108203214755541699262988326) (lf 774702705234247704) (lf 693629111150673928))) (node (node (node (lf 221195) (lf 78071231266828) (lf 221195) (lf 221195)) (node (lf 1515687) (lf 9445804950002544263272) (lf 1515687) (lf 1515687)) (lf 8121131093) (lf 1144000075715706908)) (node (node (lf 85232590957989897477251082) (lf 1071984262045827084) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 17114325179) (lf 70926084087873) (lf 1135023662652325972)) (node (node (lf 8412526040113556504708) (lf 738671708655091732) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 66526963769429) (lf 3195211) (lf 98416626335770)) (node (node (lf 59926403915789) (lf 8560136017098110894116) (lf 59926403915789) (lf 59926403915789)) (lf 66528037642281) (lf 6198817663272125448220) (lf 7305550239107557474312)))) (node (node (node (node (lf 1204359) (lf 693629116653715464) (lf 1204359) (lf 1204359)) (node (lf 855780697969049742) (lf 1153024867290284074) (lf 855780697969049742) (lf 855780697969049742)) (lf 13429788193594314407980) (lf 8486276978811053899804)) (node (node (lf 14161191059) (lf 891797393312530444) (lf 14161191059) (lf 14161191059)) (lf 16711622825) (lf 2039929) (lf 1134999473396383784)) (node (node (lf 103914386186389) (lf 7305604285601620901902) (lf 103914386186389) (lf 103914386186389)) (lf 9445602264933595545776) (lf 3162383) (lf 1112516660436992008)) (node (node (lf 89464347826477860678582308) (lf 9445579723841686962196) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1567320846488993820) (lf 3309933) (lf 135805658841130))) (node (node (node (lf 1105927) (lf 1071931485487185928) (lf 1105927) (lf 1105927)) (node (lf 106114751783081) (lf 891809489148756016) (lf 106114751783081) (lf 106114751783081)) (lf 139654017630382) (lf 837755300114546716)) (node (node (lf 7822230220957885309060) (lf 5905924108) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 68723570860085) (lf 8658067565) (lf 864785693971841068)) (node (node (lf 10671546511) (lf 78071231496206) (lf 10671546511) (lf 10671546511)) (lf 745551) (lf 3244331) (lf 108863664209932)) (node (node (lf 8560081976655523119240) (lf 6936768489915630878746) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7315693605) (lf 3473785) (lf 16576774232))) (node (node (node (lf 2751668233) (lf 74774039166984) (lf 2751668233) (lf 2751668233)) (node (lf 101716973625493) (lf 103361341489212) (lf 101716973625493) (lf 101716973625493)) (lf 2007219) (lf 1144000075715575836)) (node (node (lf 84122774184073) (lf 1071960072789655564) (lf 84122774184073) (lf 84122774184073)) (lf 9298023808194401697948) (lf 17249067199) (lf 8412670166292385923136)) (node (node (lf 88255274378863047984037892) (lf 1044913185855569934) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 134154714497172) (lf 3178821) (lf 846775145766289422)) (node (node (lf 24741897609229) (lf 8781695098869074690074) (lf 24741897609229) (lf 24741897609229)) (lf 9076870068535266164902) (lf 7822230218754297856024) (lf 846751500762972168))) (node (node (node (lf 1171471) (lf 1152999578522468364) (lf 1171471) (lf 1171471)) (lf 1564839) (lf 16980582645) (lf 6420223629252828135454)) (node (node (lf 102265185861787) (lf 1153052355081388044) (lf 102265185861787) (lf 102265185861787)) (lf 1581121) (lf 141304358969537) (lf 125351842578528)) (node (node (lf 6912548903) (lf 792714901499232276) (lf 6912548903) (lf 6912548903)) (lf 12691900403601495457816) (lf 3342667) (lf 846775147242684452)) (node (node (lf 12617908397) (lf 1044925280483475492) (lf 12617908397) (lf 12617908397)) (lf 136904835916005) (lf 9150296715071022415900) (lf 8781289765007005958152)))) (node (node (node (node (lf 1409359877) (lf 6936714436824497684488) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176664227982) (lf 7248478250) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 62129856929895) (lf 9371720694350722990108)) (node (node (lf 83418980732527781374738436) (lf 1071941381091704844) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 33539064422427) (lf 113643749955258445950943288) (lf 1035920280788975656)) (node (node (lf 1288063580369010702) (lf 8781343811501069385742) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 178127595274244) (lf 3490065) (lf 78068748238860)) (node (node (lf 97318121824421) (lf 1044916484390453268) (lf 97318121824421) (lf 97318121824421)) (lf 17047404702) (lf 3285391) (lf 1112492473865175088))) (node (node (node (lf 4764917767) (lf 8560081958509419560968) (lf 4764917767) (lf 4764917767)) (node (lf 105564995944616) (lf 1044931877553242160) (lf 105564995944616) (lf 105564995944616)) (lf 62129856913457) (lf 954848889352650780)) (node (node (lf 10671562903) (lf 140746078633996) (lf 10671562903) (lf 10671562903)) (lf 68723839311925) (lf 114852675792889672658419772) (lf 9150539918246993887276)) (node (node (lf 12953297049) (lf 1152999578522697742) (lf 12953297049) (lf 12953297049)) (lf 5302181903) (lf 3309873) (lf 127555362160652)) (node (node (lf 32438747504683) (lf 792718204060696602) (lf 32438747504683) (lf 32438747504683)) (lf 134155989721314) (lf 3416479) (lf 1112519965414375528))) (node (node (node (lf 11342520455) (lf 9445777875628221857800) (lf 11342520455) (lf 11342520455)) (node (lf 9002857885867424759972) (lf 9445777904215524180028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 2056371) (lf 9298185919634883772444)) (node (node (lf 101715094446217) (lf 108858899480588) (lf 101715094446217) (lf 101715094446217)) (lf 8523341883) (lf 2105473) (lf 9150548947436481200212)) (node (node (lf 125906229436579) (lf 1044913186124136462) (lf 125906229436579) (lf 125906229436579)) (lf 14430036119) (lf 3293509) (lf 98415821029390)) (node (node (lf 59926403964941) (lf 1044925280483098660) (lf 59926403964941) (lf 59926403964941)) (lf 66527500755045) (lf 8486457120597125791768) (lf 74774038544392))) (node (node (node (lf 10604372102) (lf 792714901499052044) (lf 10604372102) (lf 10604372102)) (lf 9076653869361316282518) (lf 16980549845) (lf 8412490009113151242280)) (node (node (lf 15944730714125) (lf 6493920524759159963662) (lf 15944730714125) (lf 15944730714125)) (lf 12953575613) (lf 141304157634752) (lf 1135043453861691488)) (node (node (lf 11342766215) (lf 81371108556820) (lf 11342766215) (lf 11342766215)) (lf 745499) (lf 3277149) (lf 135800692768804)) (node (node (lf 26941189349391) (lf 9445777891021384646692) (lf 26941189349391) (lf 26941189349391)) (lf 136904835899561) (lf 7822176177757792567324) (lf 6493920521460625080328))))) (node (node (node (node (node (lf 286725) (lf 9445399573259522048008) (lf 286725) (lf 286725)) (node (lf 97318524477583) (lf 1044931877552914474) (lf 97318524477583) (lf 97318524477583)) (lf 7449960491) (lf 9150341751067296202780)) (node (node (lf 3288457225) (lf 81371108376588) (lf 3288457225) (lf 3288457225)) (lf 12416622761) (lf 991351) (lf 8486285992607378423848)) (node (node (lf 4093878299) (lf 666610817424326670) (lf 4093878299) (lf 4093878299)) (lf 12953559225) (lf 3211529) (lf 1117019159479058534)) (node (node (lf 15503581351) (lf 792714904183635988) (lf 15503581351) (lf 15503581351)) (lf 6510256157) (lf 3408231) (lf 103366105989162))) (node (node (node (lf 106501) (lf 8781388844198808289288) (lf 106501) (lf 106501)) (node (lf 62125695688745) (lf 130849266565162) (lf 62125695688745) (lf 62125695688745)) (lf 110620845065368920025317422) (lf 9150368772665060474908)) (node (node (lf 99516071190661) (lf 90165859352588) (lf 99516071190661) (lf 99516071190661)) (lf 855787295844221082) (lf 1121531563521933496) (lf 7084360466799689891884)) (node (node (lf 1302683) (lf 738668410120208398) (lf 1302683) (lf 1302683)) (lf 15503909063) (lf 3277083) (lf 98416625664012)) (node (node (lf 97318121808009) (lf 738675004102967322) (lf 97318121808009) (lf 97318121808009)) (lf 15504007331) (lf 3539313) (lf 1112516663926652988))) (node (node (node (lf 10134610055) (lf 8560136001704948105224) (lf 10134610055) (lf 10134610055)) (node (lf 1482931) (lf 8781695110963702595632) (lf 1482931) (lf 1482931)) (lf 13577380161132188991536) (lf 9298113862040845713436)) (node (node (lf 10671546503) (lf 96764271394828) (lf 10671546503) (lf 10671546503)) (lf 106115557187765) (lf 140754468896956) (lf 9298276000423524368428)) (node (node (lf 12886196376) (lf 846754801177296910) (lf 12886196376) (lf 12886196376)) (lf 696403) (lf 3440955) (lf 135805658841100)) (node (node (lf 90068884532267570048622602) (lf 846761399589240858) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 1892455) (lf 7822122132363240767512) (lf 1153057310265835630))) (node (node (node (lf 756688309476966532) (lf 792711602964119564) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 93696104730989123072213014) (lf 130849266565208) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 2007157) (lf 9371981903129110954012)) (node (node (lf 50031738707987) (lf 130849266401292) (lf 50031738707987) (lf 50031738707987)) (lf 17114341567) (lf 70926889590849) (lf 1026937270790029396)) (node (node (lf 8412526040113757855906) (lf 8781343814799604269076) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 66526963769431) (lf 3293511) (lf 98416223682580)) (node (node (lf 59926672416781) (lf 792723700276658212) (lf 59926672416781) (lf 59926672416781)) (lf 66528037642341) (lf 9150548914451132366872) (lf 6051171642093026263048)))) (node (node (node (node (lf 1106053) (lf 6936669400828223897608) (lf 1106053) (lf 1106053)) (node (lf 131403519221903) (lf 1044938474622779434) (lf 131403519221903) (lf 131403519221903)) (lf 68726792429613) (lf 7822194192156302082076)) (node (node (lf 1812111379) (lf 84665214124044) (lf 1812111379) (lf 1812111379)) (lf 12953526425) (lf 2089207) (lf 954855486422417448)) (node (node (lf 4093878285) (lf 693632410759413774) (lf 4093878285) (lf 4093878285)) (lf 12953526449) (lf 3260685) (lf 135798813179912)) (node (node (lf 57727649128485) (lf 7305757411287486660628) (lf 57727649128485) (lf 57727649128485)) (lf 1567305452923551772) (lf 3178861) (lf 127555362160682))) (node (node (node (lf 10000343173) (lf 74772696612872) (lf 10000343173) (lf 10000343173)) (node (lf 7583703081) (lf 8560136023695180660784) (lf 7583703081) (lf 7583703081)) (lf 17047609574) (lf 837755299040804892)) (node (node (lf 7822230220957885309074) (lf 96760244813836) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1548349) (lf 16980598971) (lf 8412553061706957799468)) (node (node (lf 1302671) (lf 9445471634152094990350) (lf 1302671) (lf 1302671)) (lf 1630345) (lf 3424553) (lf 98418102239244)) (node (node (lf 101716705222793) (lf 9445471640749164757018) (lf 101716705222793) (lf 101716705222793)) (lf 59930430971941) (lf 3375481) (lf 1112519962461585468))) (node (node (node (lf 13356032135) (lf 891787500258377736) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 891816087560699964) (lf 1482805) (lf 1482805)) (lf 2056437) (lf 85769423945756)) (node (node (lf 48929945329673) (lf 103359999082508) (lf 48929945329673) (lf 48929945329673)) (lf 139100905906333) (lf 17249067259) (lf 954865382027067450)) (node (node (lf 11208532131) (lf 9445579720543152078862) (lf 11208532131) (lf 11208532131)) (lf 696341) (lf 3350935) (lf 98415820488718)) (node (node (lf 26941055131661) (lf 84669643816986) (lf 26941055131661) (lf 26941055131661)) (lf 131407277777095) (lf 9150359763266782461976) (lf 738665108095467528))) (node (node (node (lf 352267) (lf 1044913185854963724) (lf 352267) (lf 352267)) (lf 1564851) (lf 8389566565) (lf 9298275991627431346204)) (node (node (lf 85232590957988797898440714) (lf 1153049056546455564) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 12819226783) (lf 116061638510497148122693696) (lf 9298276022413756923988)) (node (node (lf 8412526040113757855876) (lf 8560027921910960783380) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 53332287332377) (lf 3244363) (lf 98417296883748)) (node (node (lf 59927477723149) (lf 846766897147379748) (lf 59927477723149) (lf 59927477723149)) (lf 13282160193960349040680) (lf 6346391615862070296604) (lf 639585919782993928)))) (node (node (node (node (lf 1335431) (lf 9445426594857286320136) (lf 1335431) (lf 1335431)) (node (lf 1071961176731410598) (lf 108858899480618) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 13429788191944845590572) (lf 774704905331245084)) (node (node (lf 7748434236364146507923) (lf 84668301131788) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16711622809) (lf 70926621122649) (lf 8486529186987256873000)) (node (node (lf 12684861589) (lf 693632413846421518) (lf 12684861589) (lf 12684861589)) (lf 21744091220) (lf 3211535) (lf 98415418376200)) (node (node (lf 89464347790445215167578120) (lf 8560181044298291658772) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 2080982) (lf 3342701) (lf 140749501890602))) (node (node (node (lf 1006706695) (lf 1152996279987814408) (lf 1006706695) (lf 1006706695)) (node (lf 97318457409704) (lf 8560181059691454447664) (lf 97318457409704) (lf 97318457409704)) (lf 62129856946281) (lf 9150422815860589019164)) (node (node (lf 2080579607) (lf 127550328487948) (lf 2080579607) (lf 2080579607)) (lf 33539064438813) (lf 70926889492541) (lf 9298023798844391161900)) (node (node (lf 12819095695) (lf 1044913185855193102) (lf 12819095695) (lf 12819095695)) (lf 876635) (lf 3309867) (lf 135802974158860)) (node (node (lf 8560118005452542083208) (lf 7305703371390492999706) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 107598678076773038304280612) (lf 3187075) (lf 127555362193512))) (node (node (node (lf 9740061028098481635332) (lf 1152996279988191240) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103915996881045) (lf 1153024867290513468) (lf 103915996881045) (lf 103915996881045)) (lf 2023651) (lf 8486529180390187106332)) (node (node (lf 10268893321) (lf 1153024867290284044) (lf 10268893321) (lf 10268893321)) (lf 9298023808193998979228) (lf 17114816751) (lf 954868681635692608)) (node (node (lf 88255274414894044227608580) (lf 78072574050318) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 134154714497172) (lf 3195205) (lf 1112492471583473678)) (node (node (lf 59926403964965) (lf 792723697592254500) (lf 59926403964965) (lf 59926403964965)) (lf 9076870067985174806694) (lf 7822257240352062128152) (lf 891787497707765768))) (node (node (node (lf 3154370575) (lf 693635708220506124) (lf 3154370575) (lf 3154370575)) (lf 2023615) (lf 16712114405) (lf 954849988864278558)) (node (node (lf 102265051635858) (lf 5682263785514463297550) (lf 102265051635858) (lf 102265051635858)) (lf 70922862567473) (lf 141304224751809) (lf 1135032458745249888)) (node (node (lf 6912598055) (lf 846758097832984596) (lf 6912598055) (lf 6912598055)) (lf 12691900407449987481624) (lf 3277145) (lf 1044933530847346724)) (node (node (lf 12617883812) (lf 90167201955876) (lf 12617883812) (lf 12617883812)) (lf 16712016103) (lf 9297870667660967264284) (lf 9445372551661757775880)))) (node (node (node (node (lf 2483101701) (lf 7305649318299359805448) (lf 2483101701) (lf 2483101701)) (node (lf 1450033) (lf 140746079010858) (lf 1450033) (lf 1450033)) (lf 69826572574823) (lf 6862972507520915324956)) (node (node (lf 83418980840614172431630340) (lf 1153006175592333324) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 67624059232299) (lf 113643491687329514818043960) (lf 9150620980841263448104)) (node (node (lf 1288063580368977934) (lf 9445426598155821203470) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 178127595274244) (lf 3522833) (lf 98415820259340)) (node (node (lf 92919941079177) (lf 81371108933652) (lf 92919941079177) (lf 92919941079177)) (lf 17047404702) (lf 3309935) (lf 98418102566960))) (node (node (node (lf 4765048839) (lf 792708308456046600) (lf 4765048839) (lf 4765048839)) (node (lf 434227) (lf 96764271722544) (lf 434227) (lf 434227)) (lf 70926084186217) (lf 8412670146501176623132)) (node (node (lf 10268893319) (lf 846773490995822604) (lf 10268893319) (lf 10268893319)) (lf 35738221912093) (lf 141304224719037) (lf 9298113870836938735660)) (node (node (lf 105563720745112) (lf 6936768483318561112078) (lf 105563720745112) (lf 105563720745112)) (lf 7449731087) (lf 3424565) (lf 135805256138764)) (node (node (lf 32438613270563) (lf 8781442897289941483546) (lf 32438613270563) (lf 32438613270563)) (lf 127558718603428) (lf 3359103) (lf 1153049056546455603))) (node (node (node (lf 92919001325701) (lf 666610811518697484) (lf 92919001325701) (lf 92919001325701)) (node (lf 9002857885867424759956) (lf 1071960072790048828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1859795) (lf 9371972895929856196636)) (node (node (lf 12416393353) (lf 1071965570347876364) (lf 12416393353) (lf 12416393353)) (lf 8523341871) (lf 70927023841401) (lf 1026937269984690260)) (node (node (lf 125906229469349) (lf 9445777878926756741134) (lf 125906229469349) (lf 125906229469349)) (lf 1108003719927611542) (lf 3342661) (lf 98416223141908)) (node (node (lf 26941055082509) (lf 90167201579044) (lf 26941055082509) (lf 26941055082509)) (lf 57731273498665) (lf 954846691403137048) (lf 1071931485486940168))) (node (node (node (lf 11678113926) (lf 846758097832804364) (lf 11678113926) (lf 11678113926)) (lf 4362543157) (lf 16980549813) (lf 6862972514117985091624)) (node (node (lf 33537051025429) (lf 6936642382528994508814) (lf 33537051025429) (lf 33537051025429)) (lf 12953575601) (lf 3162371) (lf 1035953266137808996)) (node (node (lf 15503532199) (lf 1071938082556952596) (lf 15503532199) (lf 15503532199)) (lf 8389402715) (lf 3318163) (lf 1153019921904435236)) (node (node (lf 61026184060971) (lf 9445804912619148918820) (lf 61026184060971) (lf 61026184060971)) (lf 16712016041) (lf 756690505747988508) (lf 6936642379230459625480))))) (node (node (node (node (node (lf 286727) (lf 6051225685288554807304) (lf 286727) (lf 286727)) (node (lf 131403519221927) (lf 96764271394858) (lf 131403519221927) (lf 131403519221927)) (lf 59930565189677) (lf 9297915703657241051164)) (node (node (lf 3288440841) (lf 1071938082556772364) (lf 3288440841) (lf 3288440841)) (lf 12416622745) (lf 1040503) (lf 9150368779262130241576)) (node (node (lf 33537050976269) (lf 8781316789903305113614) (lf 33537050976269) (lf 33537050976269)) (lf 12953559217) (lf 3326217) (lf 98415417589768)) (node (node (lf 15503515783) (lf 8560081965106489327636) (lf 15503515783) (lf 15503515783)) (lf 8389402653) (lf 3424615) (lf 135802302988330))) (node (node (node (lf 2483200005) (lf 9445471630853560107016) (lf 2483200005) (lf 2483200005)) (node (lf 7583703087) (lf 1153052355081388074) (lf 7583703087) (lf 7583703087)) (lf 110621361578709332567638062) (lf 9297942725255005323292)) (node (node (lf 117110136316053) (lf 1044925280483049484) (lf 117110136316053) (lf 117110136316053)) (lf 1126004373065261234) (lf 1153058410315186360) (lf 8412526040109193527340)) (node (node (lf 10671546511) (lf 8560027918612425900046) (lf 10671546511) (lf 10671546511)) (lf 15503777927) (lf 3359007) (lf 135800021008396)) (node (node (lf 128104984289445) (lf 6493992588950267789338) (lf 128104984289445) (lf 128104984289445)) (lf 1876069) (lf 3391859) (lf 103366106382396))) (node (node (node (lf 11208351879) (lf 846751503984590856) (lf 11208351879) (lf 11208351879)) (node (lf 1532083) (lf 1071953475720282160) (lf 1532083) (lf 1532083)) (lf 958563) (lf 9371900838335818137628)) (node (node (lf 14429708439) (lf 1071953475719790604) (lf 14429708439) (lf 14429708439)) (lf 106115557138605) (lf 2089087) (lf 954858784957300782)) (node (node (lf 12886179992) (lf 8560136005003482988558) (lf 12886179992) (lf 12886179992)) (lf 729173) (lf 3506491) (lf 140749501890572)) (node (node (lf 90068884532266470469812234) (lf 8781496940485470027802) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 61029942616135) (lf 7822176175558769311768) (lf 639585914816921608))) (node (node (node (lf 106507) (lf 846754799297871884) (lf 106507) (lf 106507)) (node (lf 1515699) (lf 1153052355081388120) (lf 1515699) (lf 1515699)) (lf 8389599349) (lf 1116978477548830748)) (node (node (lf 85231410240267290920763402) (lf 140746079010828) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12819325103) (lf 70926889394241) (lf 9298185950421209350228)) (node (node (lf 8412490009117514285188) (lf 738671705568083988) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 53332287348761) (lf 3342663) (lf 135799619026964)) (node (node (lf 33538124849165) (lf 8560081973902582349860) (lf 33538124849165) (lf 33538124849165)) (lf 62129454227497) (lf 1116976278525444120) (lf 639585916695986184)))) (node (node (node (node (lf 1204357) (lf 693629115311538184) (lf 1204357) (lf 1204357)) (node (lf 131403384938639) (lf 103361341259818) (lf 131403384938639) (lf 131403384938639)) (lf 13429788193594314408036) (lf 774704904257503260)) (node (node (lf 10134659219) (lf 792718200033984524) (lf 10134659219) (lf 10134659219)) (lf 16711688377) (lf 2023655) (lf 954855487496159272)) (node (node (lf 10537361557) (lf 6493947546356924235790) (lf 10537361557) (lf 10537361557)) (lf 17248559289) (lf 3293453) (lf 806241099449761800)) (node (node (lf 57728185999397) (lf 8560136008302017871892) (lf 57728185999397) (lf 57728185999397)) (lf 1567320846489042972) (lf 3195245) (lf 135805256138794))) (node (node (node (lf 11074084997) (lf 1044909887320309768) (lf 11074084997) (lf 11074084997)) (node (lf 91882494649641645491191848) (lf 846773494217146416) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 16040902830) (lf 8412553052910864777244)) (node (node (lf 7822230218758660702340) (lf 103358119886860) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 35738222026805) (lf 17114816699) (lf 9297996777246626889772)) (node (node (lf 1564831) (lf 792711602964348942) (lf 1564831) (lf 1564831)) (lf 1908873) (lf 3457321) (lf 135801497583628)) (node (node (lf 128105521225897) (lf 84669643440154) (lf 128105521225897) (lf 128105521225897)) (lf 7047258149) (lf 3424633) (lf 135805256138840))) (node (node (node (lf 7305658333200028598407) (lf 8781541966586139164680) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93091568007182266614972436) (lf 9445624781828193304636) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 2007267) (lf 1116978477548699676)) (node (node (lf 10330573028832560988168) (lf 1044938474622779404) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 7084401006900703232156) (lf 17249067247) (lf 9298113878533520130106)) (node (node (lf 15235063971) (lf 891790797451083790) (lf 15235063971) (lf 15235063971)) (lf 16376307922) (lf 3506497) (lf 135799215833102)) (node (node (lf 59926672416811) (lf 1153006175592841242) (lf 59926672416811) (lf 59926672416811)) (lf 9076870068535266394278) (lf 9297933715856727310360) (lf 74769609359368))) (node (node (node (lf 3020136461) (lf 78072573444108) (lf 3020136461) (lf 3020136461)) (lf 1466535) (lf 8389566549) (lf 9372062967922403770396)) (node (node (lf 837756402579759250) (lf 130849266565132) (lf 837756402579759250) (lf 837756402579759250)) (lf 17114325167) (lf 116061638501487749844697152) (lf 1117010363385905238)) (node (node (lf 1368103) (lf 738671709997269012) (lf 1368103) (lf 1368103)) (lf 66526426865689) (lf 3260747) (lf 135800692228132)) (node (node (lf 103915728511141) (lf 8560181053094384680996) (lf 103915728511141) (lf 103915728511141)) (lf 13282196222757368004648) (lf 711654509474201628) (lf 8559928836122088685576)))) (node (node (node (node (lf 1335443) (lf 738665108498317320) (lf 1335443) (lf 1335443)) (node (lf 1071953480082833550) (lf 1153030364848504874) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 13429788193594314358828) (lf 9150359765465805717532)) (node (node (lf 1220629) (lf 1044919782924828684) (lf 1220629) (lf 1220629)) (lf 9150449853405299277976) (lf 70926621024345) (lf 1026913081534218280)) (node (node (lf 103364630364308) (lf 8559982882616152113166) (lf 103364630364308) (lf 103364630364308)) (lf 21743960068) (lf 3326223) (lf 1071955126732570632)) (node (node (lf 89464347826474012186542088) (lf 891794097328144404) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1753246) (lf 3211631) (lf 140754065293354))) (node (node (node (lf 4764803079) (lf 6936768480020026228744) (lf 4764803079) (lf 4764803079)) (node (lf 105564995961004) (lf 891809490490933296) (lf 105564995961004) (lf 105564995961004)) (lf 70926084202605) (lf 9297996768450533867548)) (node (node (lf 5838725143) (lf 7248101388) (lf 5838725143) (lf 5838725143)) (lf 68723570860077) (lf 8658067517) (lf 954857685445673004)) (node (node (lf 12953313437) (lf 78072573673486) (lf 12953313437) (lf 12953313437)) (lf 1486246157188972554) (lf 3326251) (lf 12013207564)) (node (node (lf 8560118009301034123400) (lf 792718202718519322) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 128108474425509) (lf 3219847) (lf 135805256171624))) (node (node (node (lf 92919001325703) (lf 1044909887589253128) (lf 92919001325703) (lf 92919001325703)) (node (lf 134702322458773) (lf 1044938474891575356) (lf 134702322458773) (lf 134702322458773)) (lf 2023635) (lf 1026906484464451612)) (node (node (lf 10268876937) (lf 108857557303308) (lf 10268876937) (lf 10268876937)) (lf 4228341807) (lf 17114718399) (lf 1026926275673751616)) (node (node (lf 99517145063587) (lf 1071934784022446094) (lf 99517145063587) (lf 99517145063587)) (lf 16376307860) (lf 3227973) (lf 1044933529370951694)) (node (node (lf 33538124898317) (lf 846766893926006820) (lf 33538124898317) (lf 33538124898317)) (lf 1908841) (lf 7896161310237346398232) (lf 74772696367112))) (node (node (node (lf 81605370723245044522893318) (lf 738671705165299724) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 1368215) (lf 16712114389) (lf 1134993975838244894)) (node (node (lf 102265185853586) (lf 6051198666989325418510) (lf 102265185853586) (lf 102265185853586)) (lf 11806492703664705601584) (lf 141304291885248) (lf 1135033558256894048)) (node (node (lf 11342766243) (lf 891794094777778196) (lf 11342766243) (lf 11342766243)) (lf 745555) (lf 3178845) (lf 1112516662316040228)) (node (node (lf 103365905588388) (lf 1044925280752042020) (lf 103365905588388) (lf 103365905588388)) (lf 136904835915945) (lf 6346436651858344083484) (lf 6051198663690790535176)))) (node (node (node (node (lf 73733) (lf 738665111585325064) (lf 73733) (lf 73733)) (node (lf 26941189365801) (lf 127550597431338) (lf 26941189365801) (lf 26941189365801)) (lf 62129856897071) (lf 7822203199355556839452)) (node (node (lf 83418980840616371454885892) (lf 90162772344844) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 94905178124558541550665770) (lf 141303956185273) (lf 1116985074618597416)) (node (node (lf 10671579287) (lf 738668407033200654) (lf 10671579287) (lf 10671579287)) (lf 1630279) (lf 3277077) (lf 78073311641612)) (node (node (lf 97318121824393) (lf 1153002877057957908) (lf 97318121824393) (lf 97318121824393)) (lf 8657838169) (lf 3441009) (lf 98418102730800))) (node (node (node (lf 9597689991) (lf 8781442887394336833544) (lf 9597689991) (lf 9597689991)) (node (lf 483379) (lf 1071953475720118320) (lf 483379) (lf 483379)) (lf 62129722695729) (lf 8486457122796149047324)) (node (node (lf 14429659287) (lf 891809487940616204) (lf 14429659287) (lf 14429659287)) (lf 68723570745373) (lf 140754468946164) (lf 1116987273641721900)) (node (node (lf 10604478616) (lf 792711605648752654) (lf 10604478616) (lf 10604478616)) (lf 14430150867) (lf 3359031) (lf 12013371404)) (node (node (lf 58827831877675) (lf 9445525683944693301274) (lf 58827831877675) (lf 58827831877675)) (lf 1099005867797004452) (lf 3383707) (lf 1153049056546578536))) (node (node (node (lf 10268778629) (lf 693632409685573644) (lf 10268778629) (lf 10268778629)) (node (lf 9002839869819446395028) (lf 1153024867290677308) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1859763) (lf 1035913683719208988)) (node (node (lf 828746454143238280) (lf 1153030364848504844) (lf 828746454143238280) (lf 828746454143238280)) (lf 12953575611) (lf 70927023841377) (lf 116555749523540)) (node (node (lf 125906229502117) (lf 1152999578523238414) (lf 125906229502117) (lf 125906229502117)) (lf 53332287348821) (lf 3162439) (lf 806241100255068180)) (node (node (lf 59926672416805) (lf 1071946878649974820) (lf 59926672416805) (lf 59926672416805)) (lf 66528037642343) (lf 9150539907251877609496) (lf 1152996279987568648))) (node (node (node (lf 11678236815) (lf 891794094777597964) (lf 11678236815) (lf 11678236815)) (lf 3825639449) (lf 16443547861) (lf 7822203205952626606120)) (node (node (lf 1946378261) (lf 7305577264003856629774) (lf 1946378261) (lf 1946378261)) (lf 141300197744817) (lf 3318163) (lf 9150621013826612281444)) (node (node (lf 11745419427) (lf 1153002877057581076) (lf 11745419427) (lf 11745419427)) (lf 8389353557) (lf 3514795) (lf 1153057305299779620)) (node (node (lf 61026184060943) (lf 846773490995822634) (lf 61026184060943) (lf 61026184060943)) (lf 1117020816129425576) (lf 8412471988117571960860) (lf 666607517547266056))))) (node (node (node (node (node (lf 286739) (lf 693629112224530440) (lf 286739) (lf 286739)) (node (lf 105015240155279) (lf 1153018270220419114) (lf 105015240155279) (lf 105015240155279)) (lf 68726792478765) (lf 6420241642551826022428)) (node (node (lf 149536802701320) (lf 1153002877057400844) (lf 149536802701320) (lf 149536802701320)) (lf 16711622837) (lf 974951) (lf 9297942731852075089960)) (node (node (lf 1946329101) (lf 9445399576558056931342) (lf 1946329101) (lf 1946329101)) (lf 141300197728433) (lf 3178765) (lf 135798812934152)) (node (node (lf 1384489) (lf 792714905525813268) (lf 1384489) (lf 1384489)) (lf 8389304349) (lf 3211625) (lf 108863664209962))) (node (node (node (lf 172037) (lf 792708304429465608) (lf 172037) (lf 172037)) (node (lf 3288703017) (lf 7305757426680649449520) (lf 3288703017) (lf 3288703017)) (lf 110621361574202983892762670) (lf 9371729701549977747484)) (node (node (lf 6641530511650192507012) (lf 90167201529868) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9224227824150620029082) (lf 8389615675) (lf 9297969755648862617644)) (node (node (lf 1302679) (lf 738668411462385678) (lf 1302679) (lf 1302679)) (lf 126458200121478) (lf 3490079) (lf 98417296834572)) (node (node (lf 101716168319113) (lf 8560027925209495666714) (lf 101716168319113) (lf 101716168319113)) (lf 7315693667) (lf 3424627) (lf 135802303381564))) (node (node (node (lf 13355835527) (lf 8781496930589865377800) (lf 13355835527) (lf 13355835527)) (node (lf 1466531) (lf 1153018270220910640) (lf 1466531) (lf 1466531)) (lf 111830139851395718072385586) (lf 963856088607408156)) (node (node (lf 7895918115861830975622) (lf 1153018270220419084) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115557138589) (lf 115457138711704186634747966) (lf 8412670156396781273134)) (node (node (lf 1335331) (lf 846754802519474190) (lf 1335331) (lf 1335331)) (lf 5973385237) (lf 3178813) (lf 1112470481350590478)) (node (node (lf 1417261) (lf 9445579727140221845530) (lf 1417261) (lf 1417261)) (lf 108203214782563847118798886) (lf 7822194189957278826520) (lf 666607512983797768))) (node (node (node (lf 122891) (lf 891790796242665484) (lf 122891) (lf 122891)) (node (lf 1564857) (lf 1153049056546488424) (lf 1564857) (lf 1564857)) (lf 8121131109) (lf 1134992876326748188)) (node (node (lf 85232590831888008332066826) (lf 127550597431308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12819325087) (lf 70926620958785) (lf 1035944470044786772)) (node (node (lf 8412526037914533249156) (lf 7305649324896429572116) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 66526426882073) (lf 3162443) (lf 1112516661644951578)) (node (node (lf 59927477723173) (lf 792723701618835492) (lf 59927477723173) (lf 59927477723173)) (lf 66527500738601) (lf 1026904285441196056) (lf 6936615357632695353352)))) (node (node (node (node (lf 1335429) (lf 8559982879317617229832) (lf 1335429) (lf 1335429)) (node (lf 131404458745999) (lf 1071960072789655594) (lf 131404458745999) (lf 131404458745999)) (lf 13429734148749317144620) (lf 8412490002516081475612)) (node (node (lf 10403094675) (lf 846761396367736844) (lf 10403094675) (lf 10403094675)) (lf 12416524441) (lf 2023639) (lf 9298113868637915480104)) (node (node (lf 12684861595) (lf 6936669404126758780942) (lf 12684861595) (lf 12684861595)) (lf 17248559281) (lf 3326221) (lf 1044933528968298504)) (node (node (lf 57727112224777) (lf 846758101054357524) (lf 57727112224777) (lf 57727112224777)) (lf 1567320846086340636) (lf 3244397) (lf 130853897093162))) (node (node (node (lf 11074183301) (lf 74774038790152) (lf 11074183301) (lf 11074183301)) (node (lf 106114751783085) (lf 8781496952580097933360) (lf 106114751783085) (lf 106114751783085)) (lf 17047609518) (lf 8486340029205837201436)) (node (node (lf 7822230220957683957892) (lf 108856349114380) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 68723839311931) (lf 2072701) (lf 8412580083304722071596)) (node (node (lf 10671579279) (lf 846754799298101262) (lf 10671579279) (lf 10671579279)) (lf 15570878600) (lf 3162411) (lf 103366105989132)) (node (node (lf 6789194545579406164104) (lf 1153006175592464410) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7852630117) (lf 3449251) (lf 12013371480))) (node (node (node (lf 1122313) (lf 1044909887320686600) (lf 1122313) (lf 1122313)) (node (lf 103916265447573) (lf 1044938474623008828) (lf 103916265447573) (lf 103916265447573)) (lf 2007251) (lf 1134992876326617116)) (node (node (lf 10268893333) (lf 103361341259788) (lf 10268893333) (lf 10268893333)) (lf 9298023808194401697964) (lf 141304358887615) (lf 1135009369001033786)) (node (node (lf 1351717) (lf 891790798793261070) (lf 1351717) (lf 1351717)) (lf 14295908500) (lf 3547567) (lf 806241099852414990)) (node (node (lf 33538124898341) (lf 1044919783193903130) (lf 33538124898341) (lf 33538124898341)) (lf 9076843046387410583718) (lf 8486285983811285401624) (lf 792708304429219848))) (node (node (node (lf 9887652997285959254020) (lf 1071934784021839884) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 1466519) (lf 7852564565) (lf 9372080982320913285148)) (node (node (lf 86871888846994) (lf 140746079174668) (lf 86871888846994) (lf 86871888846994)) (lf 17114325151) (lf 141304359002305) (lf 1135024762163822678)) (node (node (lf 3154452519) (lf 9445471637450629873684) (lf 3154452519) (lf 3154452519)) (lf 66526963769369) (lf 3293515) (lf 806241101328810020)) (node (node (lf 11812577444) (lf 891802893421166628) (lf 11812577444) (lf 11812577444)) (lf 13282196226605860028456) (lf 8412426952121298173980) (lf 639585921125171208)))) (node (node (node (node (lf 89070240841860) (lf 6493992579054663139336) (lf 89070240841860) (lf 89070240841860)) (node (lf 1071961176731410574) (lf 127550328864810) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 1957999) (lf 9297933718055750565916)) (node (node (lf 83417800140907063963435012) (lf 84669643309068) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1531963) (lf 113643749955258445950943320) (lf 9150611973642008690728)) (node (node (lf 1302559) (lf 693632415188598798) (lf 1302559) (lf 1302559)) (lf 21744091140) (lf 3440913) (lf 1112519958971924488)) (node (node (lf 89464347826477860678565896) (lf 8781541973183208931348) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 2080926) (lf 3244399) (lf 846775148047990832))) (node (node (node (lf 4764852231) (lf 792708307113869320) (lf 4764852231) (lf 4764852231)) (node (lf 105564995961000) (lf 8781541988576371720240) (lf 105564995961000) (lf 105564995961000)) (lf 62129856946225) (lf 9371783744745506291740)) (node (node (lf 10268893331) (lf 130849266024460) (lf 10268893331) (lf 10268893331)) (lf 68723570860061) (lf 8389500989) (lf 8412670155297269645356)) (node (node (lf 12953313433) (lf 1071934784022069262) (lf 12953313433) (lf 12953313433)) (lf 7449731143) (lf 3440943) (lf 16576610316)) (node (node (lf 8560118009301034107016) (lf 8560081968405024210970) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 134705812644005) (lf 3375485) (lf 1071984266676387944))) (node (node (node (lf 10268778631) (lf 8781695088973470040072) (lf 10268778631) (lf 10268778631)) (node (lf 6936804533563976614036) (lf 8781695117560772362300) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 2056403) (lf 9150611967044938924060)) (node (node (lf 12416393365) (lf 1044943972181000204) (lf 12416393365) (lf 12416393365)) (lf 4228341791) (lf 9445881521099734106302) (lf 963886874932985940)) (node (node (lf 99517413499043) (lf 1152999578523074574) (lf 99517413499043) (lf 99517413499043)) (lf 1761367) (lf 3260741) (lf 1112516660839645198)) (node (node (lf 59927477723179) (lf 891802890870800420) (lf 59927477723179) (lf 59927477723179)) (lf 62129454243941) (lf 954846690329395224) (lf 1044909887320064008))) (node (node (node (lf 95668115988614) (lf 81366679191564) (lf 95668115988614) (lf 95668115988614)) (lf 2023591) (lf 16712114357) (lf 774711501327269928)) (node (node (lf 1286173) (lf 666610812995141646) (lf 1286173) (lf 1286173)) (lf 11806492703664571351088) (lf 141304291852480) (lf 138546787516512)) (node (node (lf 11745435815) (lf 1044916484390076436) (lf 11745435815) (lf 11745435815)) (lf 1007707) (lf 3195229) (lf 98417297424420)) (node (node (lf 1433647) (lf 8781695104366632828964) (lf 1433647) (lf 1433647)) (lf 16712016101) (lf 6420223628153316507676) (lf 666607514460258312)))) (node (node (node (node (lf 1409392645) (lf 8560027915313891016712) (lf 1409392645) (lf 1409392645)) (node (lf 3288719405) (lf 1071984262045827114) (lf 3288719405) (lf 3288719405)) (lf 69826572574767) (lf 783712103512260636)) (node (node (lf 83418980840616371656237060) (lf 792723697592205324) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 94905178124558541550665754) (lf 1153058410315284712) (lf 783720899605282860)) (node (node (lf 10671579279) (lf 6936714440123032567822) (lf 10671579279) (lf 10671579279)) (lf 1468220762757849094) (lf 3424537) (lf 135799215603724)) (node (node (lf 128104984289447) (lf 1044916484659019796) (lf 128104984289447) (lf 128104984289447)) (lf 6913040483) (lf 3457393) (lf 135801498075184))) (node (node (node (lf 10134560903) (lf 7305757404690416893960) (lf 10134560903) (lf 10134560903)) (node (lf 417827) (lf 1153018270220746800) (lf 417827) (lf 417827)) (lf 70926084186161) (lf 954848890426392604)) (node (node (lf 10671546515) (lf 96762929217548) (lf 10671546515) (lf 10671546515)) (lf 95509714830349899919622172) (lf 140754468946108) (lf 1135001672419639340)) (node (node (lf 105563720745112) (lf 792711606990929934) (lf 105563720745112) (lf 105563720745112)) (lf 14430134419) (lf 3424567) (lf 16576774156)) (node (node (lf 90067113590792198824411146) (lf 7305757414586021543962) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 134155788370084) (lf 3473791) (lf 140749501890668))) (node (node (node (lf 11342520453) (lf 738668406630367244) (lf 11342520453) (lf 11342520453)) (node (lf 516153) (lf 108858899628102) (lf 516153) (lf 516153)) (lf 1728691) (lf 9150620974244193681436)) (node (node (lf 1269787) (lf 127550328864780) (lf 1269787) (lf 1269787)) (lf 12953575599) (lf 70927023808609) (lf 1117009263874277460)) (node (node (lf 125906229436549) (lf 6936669407425293664276) (lf 125906229436549) (lf 125906229436549)) (lf 66526426882133) (lf 3211591) (lf 846775146168942612)) (node (node (lf 33538393350157) (lf 1153011673150603300) (lf 33538393350157) (lf 33538393350157)) (lf 62129454243881) (lf 9298113859841822457880) (lf 5460875831733246869512))) (node (node (node (lf 1006739465) (lf 81369766199308) (lf 1006739465) (lf 1006739465)) (lf 8120639529) (lf 16443547829) (lf 783718700582027304)) (node (node (lf 33537051025421) (lf 666610816082149390) (lf 33537051025421) (lf 33537051025421)) (lf 17248559295) (lf 3326211) (lf 1117018059967430756)) (node (node (lf 15503515811) (lf 6936768486617095995412) (lf 15503515811) (lf 15503515811)) (lf 8389353501) (lf 3391845) (lf 98418102239274)) (node (node (lf 61026049810447) (lf 891809487940616234) (lf 61026049810447) (lf 61026049810447)) (lf 7449976939) (lf 8486258964412544385052) (lf 8559955857719852957704))))))
set_option maxRecDepth 524288 in
private def p17710 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcfc1ad4b2f82b2005a596c403038116d619b85b4965703d4594c2e9095a0a92593c01302cd2c96025827896470ffc20e840e9643130c28540b188ee02c20d4c02d035102a6053848101512c7e0958aa6963b2a6c18b4b1b814e02a424082589633005404481610496026a58bc1f7162b0f0c2164ae7880605245734b13880613fa581c4030acd15be19b8b0281630a1c25040ab81620034055420b8afa082c5678129024a29ac0cf830b046d0ece2c1856f07652c461a48314961f06740314b0d86960c52585c079008609e2536c0db14d92c2618f8b0706292c0e1d68b02960f15742a84b05875a0c5a581c317078a15442ae832095fb2bf406143cb899a0f2a0d4c1a900c5039e26683928187022c07e80e6817f02fc0618016960312c421f841495ff13fc1bf8412880b0d2c0138407080a0e3c2bc8ad695fb148456b4afb8292070257cc45b077d2bde2de855095eb12c421f841095e710042b34009801215c2578cad300c52bbe0f9823895db0c3c0a14aeb821a1692574c45706b52b9e0ff81c095cb0d1418a4ae38296005a570c37901d12b7e187823695bb041c00f806e8af704342bd4ad786960c6a557c4cd09e92aae0178adc8b83166c21145bd86f213fa2dcc379011603aa2dac3c5064116ce19085af8846158e2cd85628b4f00b42d345a9834608e22d3c1a300c5169604780ee8b330bec56b457f819e035c13c457d841601f22bdc08f015106ae0e38238833b06740d582788a9f011c03c44c9834a08e2263c0bd155507860f08ac882e3121c0b8436386de0d8a0dfc06b037d071603581c48793121c1e443c7890e0f1a0e1c06b0385126624184988937120c24d4485890a13221ebc485098d039603480e481d701a407540e980d203a2126c3d907ad039e03480e6847708ec126407580ce01d2037c06500dd152e1228aae8a37153c28d44478b5e111a131c5af04c500262a580088a6b152c29a45158a9614522b3c5b50acd14662be85188ae716e42d2456f8b7215fa292c5bd0a4915b62bd85c08a9315ec2a4456b8b3215ca2b0c5a90ac113fe2d984fe89f716cc27d44478b4e111a19ac56d066915a62b583348acf15a419a453f8ade0cd227fc5670669098e29f8262801313fc00444fb89f6002229ec48d0a792a162448a84894b122425245dd89121772154c2450551135e24584d689471224251449f8912127a049c2490125096e121825a879f12341e743d3891a0f4a1e6c48d07990f4624683d095bb09e406b8251014d2b6e2a9850295b3080c13c459b8af6166a282c0d50a092b5e1858ad3807e2b4a56ac2fb041208da569c04104f1141628280a895a30ffc21245058022018a0b5c3170bca103a0b1c54b0a09003e0b5800f02c52b3e022820d00f52ac627a8ab109ed2b3604287e69593078c5644acb83c6072c5064ac9839a22b22bcc5790b32155a563c34512a51fce04287f2957712dc208452f957614ba562c3a502cd2b0e0568114958300f40158062854f091417382a68bc312242f042a5848a0a921adc48f06b516162d785848b4b16942234abf8026059255ec01302c1149e2be8526956713345508ab30856049c0c1830c8a43148455dc5b30aa12aa6552839500f20cf45544ab982562a8255bc345156b0e741c444d589aa0e5a559c4cd085d2ac623884c0955f12ac1524aad9502162a555c0d704f2117c1ad450f8a96143a2bbc5b50aed2aa6021835a954f00f403c4aa5891e122c1cd4aa3891e122c1c943eb87d60c5a291c5990a452a86266839687970f2c215430d85fe0c3413c4a9f8492091c00b469d8d3a104229cc57b0a7129ae092812904f105c60b88a6a8b2315ec2c845718ae20cd22ddc2e30621128624484a08b4316842dd458d8b6a163214fc23d053d2a762de85ba8aa716d42a94a9b8a1e152c2ad453b8b5e14ea2a0c5bd0a812a66085898c952f090c164828108f6096a2d0c5bd0b5514b62d0852c8b5b16bc2d64a958a5a16842d8495f8202257a1d0c3a10771147e2d7851e8a7b0e841e745018a0214f4131452b8b5e14aa2c0c5bd0b01167e2d0859e952711fc12e4a91840a09e212cc24304b10976121825c951f2a3c50281e911552a3e0e881d3118527f60f589fc93cf129c14ec23d0539274e4f3889f03b2274a546c1d90802104210bc1d1105d085610a8271042d2a2e28e80988b970a3c54445c78b960da42e34a89817a037228ec5570987166428e42578486095a25fc4c3089612fa151c2450545175e24485d6878312340bf83a307990eee1dd844d07812a1e23e83b88b130a3c0da43eb8ab20fac27ec4fd0b1117962c785558b521552252c28d09490a4624482910949178e1d4843b0dfd0d56144828f02850d3e1a7844f06a906de2258457069906c60d88269036d177614884a28bab17542ee85e306ba17922f0c2930949175e14984a28bab0d8c2f0835f0bad0d8e1b183690ba92a16239849e950710f453e41c180d60702540c5b30a5d29fe1d4801d062d29f61d4840e94f7142c53cc5990af129de1d8831694eb0ec401483168a6713f42994a738ab214a62bd852894e312dc209455d8b661572537c401081d14462d9851094db034c13c47038b66148234ec5910af614320bdc48d02f609e234dc3d70e060f9434d43d787ae0f6c34e419f835a067c13c4a6b873e0f1a24bc483092d) (ReplayFast.packedGroup 6 0x16be1e285ae97430d6c1cd4b9f88fe0962585c2cf021e0aa2535ca6b16152d7e2468b5e9737094c0074a73805229ca5ccc337173114fe0f5853e95fb009c57e4b4780d216f2554c54f15512c0e0358b028adf00a42b7440586661012263c48f098d2c9e00e8ae485730aac15c46ed83c61bb213dc0c904f50abe0f582ae9643006c5824ad7804e2b5a57fc02d164d279619c89e4890b0b642424aa182462a822dcc0fd0b7105c61ed817081770a1405d4a81860a08e24c8c02f132129761a28b248af700ac06a857a94b300b45404a4d82420bec0a04a11805e2d1a4c8c253009615fc1b240979642025a150c10f05420484076494b8246043c07748d3878a108a424c9911092234c58f894a91a72644424832b11a6008c5298a5900ca293419c8b9b0ab215442ad85910a1e297450883a90802076457f84f0973b03542d34b9b94a629644698023062e0ea452e4b6595362b72529c991065a21224e3c5530b292646469807f129600744c889c70a1215545728a52938f297400e84f11421264607b8101020e271c5b28990893f028400b447588ea127a539ca73062d2e66033803716a92e5e04780ec972b0474575404b80962b8a5c9c46b094e102425c4b358902029459a4b9188ce0f9c5c7c27f09312e36039892c88f711ec12c4b8b892a239a5c4c1d912392a060d1816488e311c424f45bb8202246a172c2e5085d11ce23985d683870fcc21541bf95021c0c0e181bf0666001c075448589521212141c28308fe056c12e428788ee0a1c25141bd850e11dc12c41bb83ee08da004c1bb037a0022278c1d900dd0a3614684f10b752e1e23a85d696d71344096839685e70bcc5b54257850a095a5c2c0370b692e0e03484030b792afe0058abe8b5f0cdc2d7832096fb03240a14b75819204ea5b5c4b5057d2d060908b40968f094c0b04b278336052c0b0453f896e0ffc34e4523850a029406e43c9873e0f2219ac0690802075c14c83350a7e148c29980eb000e2dc2592c02306292bce1ab89f4864300d41904389862a15e41c44ad980f2050c021804506192a562ac859108192876095854e93fb155418943018602068411c404980922c9224dc191152a126a4fcc0bd06b5276e0058b26934f00bc056801502cd227659380628d6700ac5a380628d5b0ce44d346a988f212f2353c6a7124a0ea449346a7875a0ec44ac46a183d61a82351c6a3143a07ac50546a383b2075452a42b983aa077c3768a04855f07a40ec89d4839f0abc15c86a1114e073c45a46a183aa07944ed42b9855e079c0eb81eb11390abe15786b30d4e0ab435642af855e1aa415886a2855f0abc15c86a08ddb07644fe40bb814a1bb205bc0bb016e005a4fbca9b00dd229601980370fa51bb6240825c8db322941d888e68daf00dc19c80748cbb0f8432e45d58a8216da1b3c48d091610aa1b2c02f014d0d8e04680a686c3175413d82c185820d941b086de85831b641b586ec84f70db41b183670dad08ee16082bf04f608ea4fac117072927c608b814293db01ac57949e5806e0c824b5ca7907211a7634e806e80f7229403d896b003e2dd44fa8b0d0ab6143c5b5806e934f00dc18f4775863e1dce1ab857d82460e52144c5b9013a0ac41c740c386f2030a074c579071d01ee452807b16ea043408989a713d20de41448925010201fc4f2881f01aa27c45be8023068a0e7418a89f90aa2155c2ad8aed0e0629e4287811701d20e3c15a806e8513229414489e5010a2c7c40f4289914a01ec08689a706f2044c4f48065025615f42a7807d13ee27b40fb833713b2100c0ea82990ae214d40e141298a0e01ba03dc07b0eea1dcc0a0813d01aa207c03f8085124a279403e820305f615fa03dc7750ee62e0c4928125025201ec56c89e5010a207c06a8ac10512051256ccad901ae0c2c0a2412982521dd43b9803d008a207c535857f010a051418589e497071dd43b9808100fe279440f8b8196f22dfe06a814496fb008c1a28b7b862a15e41c5428982ee0a245354b7596ea2dec40f8b7f13ca229403f892516fa03dc3ba8773023e01e403e810b008a081c4f4857f060a04ea5bfcb7b103e02144524b7b914a2dd45bd89e501022494553811f16fb04044d34b7b81aa00ac07b87750ee62de409d81010216269c4f4808f02420474127c24f15a62c3a5bcc0d500560bec182830b16362b4c0468b0e96eb2dd44524b7784d203725bac10712d52dce08f8aa6849f036412780a696e310040e24b6f806a0c7a5b6c01d16212dae0ec89d896d3005c54f817d04f1033605980cc96cf0b6c1eb420f841e04a403e45dd89ee13d423885dc96cb047c2d24b638256050a5b0c10d024616925afc48907f92d7618f835d06ca02625adc12b00f12d66065809896af0c3c11c4b558b6a0ffc59f4151829205425a9c3790acd2d4607b8144969f04ac2be4b4d82560e5a5a5c8cd03b2282a53bc0290a5e29da5a4c3a9087a05aa0aec47f02b929ce5398150950707345414b03866e2c0a098c13100f12d1e00880ac968b00a41d8831a9687100427f4b41836e0a9259fc5610ad105760ae8258838310040e681c0967b07e420081c0967712b417484d696730bc411b4b0d804e2c321aec35d063d2cde287806e950710045414ad980f22b6403d4b35850a096a599cb1d00dd0836106820f04f12b661758ad89663)) (q (ReplayFast.packedGroup 6 0x1c2c3848716817302e40a2475580460c5c2ad850f061e01fc0378add01ee0404085814508e62f7c200875507fe20c23aac3670e1220a43fb8807011e0a844c8832e88e712bc3a5847309f11c3e38781d90e2301fc416470f80fe2d943ff870f0e22008c427832f068a0c542ad850f00de03dc080810b101e210c0478a4d13210bbe56a8a90800b0bbc0d5809105de008c35383170ab6058c2ac85290a66143c1bf806f061e03dc0a280c90eaa008c48e80050fc91d5618780f7028a1a9c1dd840117be1d2e2578387070a13e45c386da86ff24940f4881b126500160c7800485df1d2c17781d906fe0ffc49b437f861e0dfc1d48023062e15642c884fd0e960bbc0e38239030e07643aa8936817302e40a0475787fe1d5621983ef081a124425784f88e970bbc0f581d9038e0c3c3a6874b125e0c0411c82350332082438bc0bd04f10dfe04882ef03b224ca05ec127028602f41ca42ef81220c3c011837f07520c5c2ab855b0ad6143c03780f70e2e2f7c200874d0e9605140a080b916ca042c08088f7125e242c01780d7011e0a84177832e8e2f12bc07b810b070e0e141878145028213e40648293017212441b980dd12861c560f68bb686ff0c3c5b2890112a200bc3ab87ed0eaa008c593832f0ab6143c03780f7021604040a28945122a033c06b808f05420bbe0258278835707a45c44091865a06ac04887e3107e0bba032c0650ab215442ad859109fe143c209837f00dd0bbe0e1830f00461fa41d88a750ab215442ad85910a221574287806f01ee05140a08819022e02e44f286d703ee2c8c11b87150e2e0fec0cf82ef09ed20660118a750ab6143c037855107620194194884d07fe0cec5ef837f09fd1fa60e1830f10461fa440e806516ca297447e87f50aa220640898a7702820de40918804907f07a40ec88149037100457d815103ee061c56f47e98652206a3f1c1ab01221f8c1d881e9065229d43f481c318021fc22a5c54b165213d20d5c1a5061e06ac49481a501220c3c0118239046e0ca419681ed03ee20fc415884116ca03fc3fe8b61101920fe0fb8023068a0c542a8855b0a22143c03780f70216050441f81170dad070e18781c292530694048830f04720cb40e381ed0fcf1fac3f388fd804623f2490c10b13ed24665368af091fb0d143a9c10b17691d460f682388a7f042c29f411d81ee042c08088fb0ea61d444878aeb011e04745554461868a250a0dfcb27126104a62aa8bda800b00145eb40ff853203fc0df8128876f061c0dd4091861e02440e1c4cd038613da048c07f06520c3c01180650122071c0f48239030e06944908923006a2c9c2a8855b1252058c0a180c900a5024619483b7012225321dbc02300ca02444aa8b6511fe0edc283855100de0c5453a80f70202042c1a0892312262e9c4a143b794ee0de45b089128123024459343b583022da2048c3290046156c287806f0122041c08088fd16c22442048c30f0046156c287806f01ee0514064814102c615442ae8065006a014c0c3809112520ec4600810102462462048c30f01ee050411b82eb0472051405c804f03da086413b826d04d2052c0c0812301ba27140178baf06ae005c1c980a10122132c0b383b7076a1182600c0230ab6143c037855100ca0ffc53b837f17bd24a64948a7702460de44844bff868a214a088c2530221269e0118317164a0e944d34bfd820227da58ec06f074a2c725fdc299037d29f61ff843314f92fe601183a9062d04fe184810f027d2fde08384b10d3902b612180ac85030a0413c4bf58aaa2c125f9c1d913fd2bf61bc8afc97e30d140748b2697df15445934be7964e0de45f34b11804e2c425f6c0cb17d703f404c4be981220d325f3ca770aa115e6594839687172c342bc8379069603f41c54be5959e083c121828114d52c4e5898550968701ac5a14be3896e040c1c64be188021f325d4c02d01b62ea25efc31717bb17942094bdb86820c525eac555062900160028052979b00541b24a7787fe0cdc27f496b92d6155a4d3c341134d160e1ff84108ae7059c00a80ae87670e7c1d983c682e315cc2c181708b830ffc21b8bd4843b0cdc10e454f94ee0702001c43d000504be097854e81b303645e6421d878a0ea421b83ff062e05ac1f58559043a17025ecc5590b2210525ebc3b114e52f5601483b103ba05aa582c02916092f4e121824708a211741dc816697a303dc1c541a7834e066c13c4bcf880222aa5e6c25106c90b9e17382d0979700045e4c55d0b69031e068808d018d070620081d315f5000e1d48401039a0704001816a955b0ffc0b5433586f2040c19a41c195062ab40e04bc3805a069c5e14bc7802a05825e2c1dd0b2210045e28a6e975704bc5d580f494df07345374bc58a6614a40a8822315f52f0e1288160978316442094111811e04441b24bbf876207742074bbd807a011c1974b2f82be2cba5ddc243048e05a253dc02302022ee453d806e8263010c0984bb986f204041c6439b8916123c095839a976f094c08982d3860a0b4a4e2c10b0202271219ec33d06992ed60378a9b06292ece586852101852ec6182830f14a506b618581ad04711d861a583450ec12b0606a8ac096cb2d945864b2d82922cb25d7c33716dd2eb601a85b49757004403c4ba9834e018a5d3c08f005e094c0574ba5892a0dca5d1c12b00f9) (ReplayFast.packedGroup 6 0x54e00281ab057e008c3aa824f0eae0c5c2ad850f00de1fa400281ab057e0a840118755049e1d5c18b855b0a1e01bc2ac859100fe054c3fa830b05f603dc17780d500562c6c0088249011a018c5bc817b0462122c2184153800a06ac15f80230eaa093c3ab83170ab213f42c883bb02a610ec20a8aef0daa061c27183ee82a700140d582bf00461d541278757062e156c287806f01ee1564299852900fe01ec0e08aef030e12fc0a9824b05de0354015813b0156029c0db808f054e07cc0e78a0a85df042c42142a180461d541278757062e156c287806f00fe1fa401183170ab6143c03780f70ab2164417787fb054210ec20a84b30f56211c3d48b7885431edc3dc8b7910ad093e3aa8023060a044c3ab83170ab2156c03f85290a66143c0378805054207043ca8793106603540158101049e26ba150c1130ef61df441280d5005604044d5824f811e0a845ca824e900b008c3ab83170ab216443aa807f0fea008c18b85590a6614a4089830500f607045bf882c8ff71fb43fac43b096210523f6cb7f10ad1d5e1d883a900f51d560f481d903d627540ec81e907761d1c036807b13be044c21d86548e8f0ea40f4807a857f06ac00280230d4e0c5c2ac85910a5214cc15f83050eae1d1c3a987550fcf2d9448347558d4e10ec3aa4747857e1d5c01181ab0d4e0c5c2ac8591077600140f48747124a24ac47a80f7087612c43f2c40508190afe01181ab0d4e0c5c2ad850f0ab2164400282bf00de1f943f387e9821621223f3c023062e156c287806f0876042c4a247e5882a1f8e25884b710911d5e01181ab0d4e0c5c2ac85330a5216441dd8005060a044c3a387530eaa10ec49581c112711d5649281c112651d4e2078415080212c449c474783d22494495843b00da195215fc1e903d6247a0dfc253037d06ae00281ab057e0cb43aa81e9004601fc0368825103a1d4c3a34755865a07ac0d2809114a607ac011807f00da21041a28747873a12c44b5831488c3090c12282cc857f06ac0028461057d1c3e5b2897c8b072d944b742bf857e008c1968583076229d403f85590e8e14a42998bb1038220ca2c1c07f10490afe011832d057e02543aa83b114ea01fc2ac855b0a5214cc287806f0216160c18281c102021c3a3aac2bf065a008c3aa855b0a1e01fc037810116c220123aac023062a01fc3a9c34510390afe1968023057e0c143a983b114ea01fc2ac85290a6607045b287f68ea701fc5b287f48ea32d943fa8b2712d111860d58005034a02442308849065a01fc3a3c02317fe1d4a230c1ab065a069404882bf08c201fc2c1c84109620e7453d8b61101511860d28091065a0afc03f832d034a12cc011810b00de14242aa8315068a20ac5b080ff10190afe15f807f16ca1fea15fc07f16ca23f43fe41bf979a28420d5c1bf035606fc15f8023096211841d88a7517be155c199840114f22adc498446189622d9449188f5073a29ec5b08908876f0ec453a85590a5214cc0e0c1c1076e054215fc0050046255c5728b650ab6241c287806f02022d8448d41bf834a02440df81d903d624ba0dfc1a5012206fc19687e681ff01bc286854901fe0a640fb8b39057d06fe0d28091004606fc230806f0a12155452e8b6511fd11ce21a858288c3042c5b288fa837f0694048802308c2250c4908005034a02442398461128612cc011810b00de14342c8854916c2244c53d81bf09d32a3414c84e9057d11860d2809100461d1c23083150ab6143c037810116c2243a3a3c02312422c9a239c02310921d4c1a2895685df10d4556411d846e08cc18281f2817307b45cd4091860a1d42002c00501220c3c011832b023a02e40e381e903b216a411c823500c207dc576811700f60ea418b85510a221b5c4eb40b9861e0cac01184730e8e0ea418b85590aa2156c29985110a1e01bc07b80b9028a050406a80db00ae018402e8117046e0bbc0fb86d716ca259c4cb8ae712e91d1e239832b0e8e034c06a80db00ae018402e82ef00f62d941d88a75132630044d042ef861e08dc3a58a9f05dd1d2e244848b09ed1d1e1878023028a03dc38bc06f0a12155453a807a88e70cac1878023034616a411b81ed03ee2d9423983a9062e15442ad85110a1e01bc07b810b028a050406a81170dae262a239cb6503ee0dfc3d1898d08e603541758aec88e72d940d1802d00460dfc524898d14161e84527833901aa100452e85a715e20194009825115890dfe5b28023021601bc2848555062a0d041a28a17133203fc2bd89c8823b0014187811d038e07a40ec85a9123904760028091061e008c08e86a7062e15642ad85910a5214cc287806f01ee02e40a280d501b6015c030805d153e08dc0fb8b6508e60dfc47a8747082a10cc0e082ef126d04760028091061e008c0d185a9046e07b438b8945125e0ea42008bf902d6156c219850f129201bc1048205020e047238bc0910e17008c085806f0a12155418b831507520d144a846b7868a1ada384cb651201001604880050e1201fc41f83bb061e008c5b2870b07520c5c2ad850f00de03dc08081450e962f7c200870f900e2d843fb470b87760c3c011881f076229d42ad850f00de03dc0a2874b17be100441647098122001438783a9061e008c18b85590b2213f43aa81c703b208e403f81870eae20c40e382390332068411a81d90412))) (q (q (ReplayFast.packedGroup 6 0x71c54043b7876e0a6a24dc9ad03a226a2223c0630b3208e21dbc1a501210d0e002885500fe2562153c10110210a6e49381d11269080e1028202815b092405640b983da008c06b80b901ee2c720b0c243048e0582140c3070991080e1048278835b15e45d5414d831e0542072c2430501035e01782530172284400a814d150e02ba003c29916e2001c0724005800a2c7c0028b4f000a2e8c00280d7143a0cba06bc005040e0a6c0d6844701ae069404882a714ca23f442440d7800a008c22381ad05360d0c187832901ae0edc24d40d7861e1d2c10382030f1e29ac5b28b6301ae25ea1a1c20704061f043e189fb144a29ac18583b6853700145d1829b06860cba150c3ff075210cc0b5429b800a081c14d81a501220a84153c30f0652152c103820302562d8c5d583950282131c08a42a18542001214dc00503ee06b4223802306520a6c1d88a75054e156c287806f01ee138c18784e782560502271cc0114290a6e194829b061e126e1038203004604ac5b183950282131c07b89f70ea10a9e53a852f165906b622381c703b206b4153847314490a9e0f581d9038e00141018207054e1e443c7849b141d06b600281ad174511ce1878234835b0ffc0f581d903d2071c002802303ee080c10381ad068611cc27183a908660c5c2ac859b09ce0cdc46944e78f1228243c3849a89c7071c5a5878b0f1a126e1808a6a88e70ffc4ec881513ae10cc2d741ad800a081c10181eb03b207a40e38447176208e40d681a50ed61db45354447800a2d3c00284d9143a0a6a1d7c357074f04ac1ca4343943a0012177c27f09350a9e0f481d913b90a86194829b82562e8c0988207072e0e5457484d684a30ec45ef41c18aa62c420d5cadd15362b5a04fc5570986027a0a9c1a3012103fe53c838e8153115c25e4005800a008c07f815301520ea418b855b0a1e01bc3f48129804604a2054c15301fe02a40d58b6500462a6403785090aaa0c541a2899882a703fc0548153000a008c18281ed03820ea418b85590b2213f4128807f0b5202440c3829b08762d94401429b875205ac20a86b107de1004271883284a3008c0e083a9062e15642c880ff015200143a9843b0fcd07060a981ed060a16a40e0424f97b20c5a0e0c0ff049e01fc05481ab0381093e07f80a903561c220e0cb650ffd03fe05481ab000a008c0ec81eb01fe212435183a908760c5c2ac8591038225ca07fc00502a602a407f824f00460ea418b85590b220c140e3807f0b520ea40ec88330fee10ec0e0424f83b206ac0a980ff060a071c15041c595ee2c3207fc1d9000a24e401180ff07520c5c2ac859103b202a421d88f7038312c408387e4828f032404f40ff83b206ac49940a982a606ac00280230382071405483a9062e01fc2ad850f00de03dc12787e9060a07b412980ff059a0abc2578297028e20ca127c023015204a61d4824e81ff07b412982d28153053c01182a7025202a44248a21080203fc11dc4b717bd03fe51087bd0f76212420b80950436008c1d783a7021601bc28685090a92155418a8343096e100434e84410b3a14ec11d829b088d02a6258802302520a9c05480f7021a01bc2848555062a0d0403f82ef01aa068c5ce86b3008200fc121825108e62b5456987a301fe1d9a054c129054e00bc03f82ef01aa068c5ce85050022010401f83650152090c56a8aab09cb11541a644738f1a2b5413c42ef80460bbc03785090aaa0c541a2884e86ff068c55f8b9c82530a9c094884914d201fc42c8a2103fe0dfa094c4b1004604a407b810d00de14342c8854908e6295c4e88a7b09d2287a094c1290f721edc03f8857173a16643f64129805e008c23984e50b1e068c094850489cb008c1ff84350d3a01fc17742a7860a07b4089825305a60b3425584e5004607b4089825305a612bc18282cd052e051c15383a517be01fc1ff82af10ad0a9e05c81a30e2107160e080050046071415383a9062e15642ad85910a1e01bc3f4843b081e105420084b3125d0a9e0d581c1038a1c2c4a241c58382054c0d5800500460c140f6811304a60b4c16684af052e051c49983a9062e15642c88415087624e20a3c02f08022f7c1d28169002a051c05781c506822f5429841c182a6071c0ec81eb03820a9c3c2878300fe20a42d480d5057f16642d342a78382071c0a98005060a044c12982d3059a12ac15382bf09cb08d410484bd055211e45d342bf8752071c129811305a612bc01183170ab216440bd81d900fe20c4157c02f01aa068c55e85a6854f0c140e081d9038e054c0d582a18b521c420e7c3ff086a10320e0c1eb03b224bc01181ab02a6076449983a9062e15642c881c7005e0014182811304a60b4c16684af095609140bd89370e9a024418082350332082425e82790afe0234054417b87fe10cc206415383560014011815302f61d5c18b855b0a1e01bc0e781c1060a1fa4011824f862e15642c887f4838305ec3ab81cf00460c5c2ac85330a5216441dd824f03821c3c21d84150daa1394378424f80460c5c2ac85910fea160a0e7c02302f61d5c18b855b0a1e01bc0e7830516ca2a620e7c17b0eae01ec01183170ab214cc29481c116ca25da0bdc17b060a0aba0bdc2af0e8e07640f483bb00f6277c0368023062e156427e81d903d2071c21d8655021e08e436a818707de25944d184e70715) (ReplayFast.packedGroup 6 0x50c09e8305022903b61228249023e043407641e588a2117c1218249069a02ba0b4c2470486071c0f28169005e1d7c0ea875a8993091412484c889c7091c121802f02cd02b606a80ac859b0914121830503da0b32264c12301e9016e02d8055002d07960f2876b03aa1dc20f2c1d103ca1e0a255c45108be0d3224ec4f909ea12742688278894b074c457447d97062fba000c2a114fa00045e4858a81e70a94079416182c2069439c4461813e0c520a9c1530a110a060f68280876f0d5c5d7437f966e164a1beca7f160e2eb20e7c4b1039d0abe13f819082a3074c0a842a786fa0c4a14dc5950b2e154c2b08317000216d214bc7650ec609e2126c401116d085e2a7888a83331c94391827882a7155418d40ef81de01ba0a3c10b12bd03be5fa850881af03d4077810f0549031e23e834d08b60ef205cc14701ae02e406382bf000a008c0a98217076d054e0a9832b03460f54002802301aa2e74008819900de141c284855d0aaa0c5c4d38a5d050e297c12689e48333143409a4153800a008c0cc8153042f0d1418a855b0a1e01bc5b285488333008c52889f312422c120a9c0050046054c582855b0a1e01bc5b0813482a723f44f5414781ae02e4063800500fe2114011810b00de14242aa8531062904d608581011385035e05c80c7000a008c4a3810b0a5d02e609a8153018e2d9415f83d5018e04d40a380b9000a0aba05cc30503da0014011811304a62edc01780b908c201fc166819901ae12ac10b808f054d051e09a8153000a1fbc3ac813503da031c15f83d5060a2d94481811304a62edc282802f01720b3425581010332245c0478216826b051c09a82bf07aa0eec0638005060a0a5c14d837f076f2d944cd437f80462c142a8855d0ab214a41d68005069e0d14195837f02a22d944ca89e507be1b8a1bfcb6512f10a6e0118b050ab6143c03780f709910a5e5b2896d0343044c5bf4147826a0afc06380050046249c582855b0a1e01bc07b80c7000a0c145bf8b65120504d609a8005057e031c03f8821028e2d94157414780462c142ad850f00de001429d4135818e0afc1ea80050fde249c353818f14e6052449a40c7857e031c036829b076e138c09a832b0346071c016816107aa00141a785a904660c3c2528583052e06840a3834b040a14f41bf813906c2123c22341a1800a008c2c18147074a0c5c2a8855d034207545098b851445068652d8b851495051e0e3800500460a5c0d083490aae130c0a34135800a04d400286a113d506860028b05162206821dbc29b000a138c03f83b689c7001414d857889370e745d242af900201fc481429b80da031c0e382bf060a0a6c2d482ae86ff17e431e83e10c810abe271800506960c14157810f0936008c2a542af87aa0eec011837f075a152c15789a889c70c140e385a9000a25b40e88978897b00dc2b7429b853601fc182806d018e001401188010a962044239c10f055f048c0a0429b860a01b406381c7000a008c48182af053600b40d18b0d0696152c2ab89170986043c4a5812316ea2c620a3c1a3157e003c2d3824b028d0dfe1a7863a855f031c0028903060a01b401187ef161a0d2c2a58557122e130c4a980cb013202244a54297931e07544bc41a192da068c4bc81d50122263a075c1a1033209e2063c0c7005e16bc0e382bf07aa01fc03680eb03460dfc157816104aa0ee422984e881d7071c1ea800500460edc06bc713005e044c1828bb704a6035c166819910a20a5c2558217068a02240478315102215441bc870301d50ede42281d5105d085e05380af08f20d3425e845508e615fc1758140818f16bc002807f00da085c27180c7026b07440f28a0c818f035401580050ef21ddc19589ef0caa1a8c17d8599026a2c3c06383570b060edc35646a38caa04344d480d506f227ac2c18a5d068a15442ab81430e0629e408b8ae1056a0e3a32ac7770ef22e02271c6551041085e27185af00fe001410b465580fe079442245af838e00142d7829b055e094c2bc45af80da00140e387ef053615e4282cbb7095e254c1a28b270aae29e41c783790a090a6e002829a8a972c342ab84c306962ecc045811716fa026215fc54b057e00144ac899f00fe21545b28107038e1a8c182899f0f661ed4530834f0b5e0e745338a81017a1774268819c8b5f0d2c31c838b021e273a2c7cb69030209e22a5c32d0a95160e52881d5143115e64a381d51269152e15f854b000a01fc400885116221544381855d0652212c3568357072a045c09180c31021152e002802312061fbc4a98b6d01960d242ab84c3020e0264044808b122e048c4a5857901e91526085898e86db0db41b586bc8a1b15ec0868aeb168203ca1dbc55f0aa629721a1c113076d0afe1a180050a1a0cb45308005065a1ecc3da802301aa0d1418a855b0a1e01bc07b814501aa0afc5bc450d86860014011850d00fe14c418a855b0a1e01bc29dc10116c22042298c34510a114361a1800500461434297c06f0a12155456383148a1b0014080850596c2245a274c02b01aa111a1a1c34305561a8c196834303aa001449a800500fe20ba1a1c34309d200ac0e380d5065a1e8c3d08447034627a40e88a0a89d30d0c002894700fe21121a1c34309c7044c264c0d5076f0c140a2434386860edc00284c9034a01fc10bc21710410ede00283b68993)) (q (ReplayFast.packedGroup 6 0x233a116c22d04620cb44224231841628b404288ce845b2ef45ad420b8416233c50e80b88417082c4228b1f0459082e105822d8172233a105ca51164e15442ae8a4b119e082c52a8bad169e296a10ac35701cd082e105807f128d082e1948a5114961e9c3d2820b14b62c9c2a8855d075e2eba106cacf041e29aa0bbc6ed141a072c516416787fe16f209dc13d02820a2c06e412587520ffc2c685530ace0a9c0bd40ef804e152a06dc4011161026e06a81130275001e00380ef0656026c58f80b902ce008c0fb8a5d0aa2156c288855d0a1e036c0928081122e040403781cb12690496092893e81b7008c52e85510ab6143c2ae851103ee05dc037812501b6077c49f40db8aba14440fb81250246251c08780da82ef041c5b081251205059e51a8081129d026e58f800701de0cac04d800500460d14592855b0a1e059c278806f03c627fa0b3c0f70202036c09189b30102244206dcaa3072a0e5c09e82ed01b5026e0038005042a0cac19680ef000e29742ad850f0046156455181f70aa2157428881250136078c037810101ee2d942c8816702461d2448a88f3075203545808145156616ea0b3caa309aa0e5409e80db81a6036c02b805d16622da204dc00501360404083890d16c223e204dc005004613c4496405986b6116c1e7403d970a158c123400781de0cb419581f7068a001c118803d0776044418985590aa213f4288855d01360d3c06a8b1f00b204944314059824a21ac42f80590459026e1a286e3163e1574288812500b3218c435843d10d900f6195832d01de001c02c826904ce00f45d44059865a016419580ef000e08c41a281f702ee035428a85590b36059c04d83670e761cfc123874282cf0bac176839681370cb407783450656001c02c817701aa14542ab84c3069e018402b80d3019200b41188a6d16d2052c0448b3105e22dcc1068093089e116c1dc816502ce071c1258549004e026a178c183068a14542ab84c30aa214442ac859103ee111c276841505e221b2276c51109d9105604483a90a72009c58c8099038e105421d843d01ce231a20ac6dd070a105229cc879150621da28acb0d062614bc4414447868a145422385130aa62c34189852f8752220228ac8c311ce23b421c83c50dcd111e1a284ed0752111c4e3831289db0bc44354447848e21bc178c9f50dad05de551817680b300b454f805917a505de0db802d15e205dc5358210846307dc46b88d9117a000c457422d8bce1bc40c5820586de0fba003c34503ee2c7c00388d711b2219c1d483130ab216442cd820511b610cc1ff833b039e05ec21288dd095e131418784f4840b1cc439981f7040a082453688af0a9e1004450802d0346024422388c9038e29c2003cb1f068a07dc116871f10d621b438d83a9062615642a8859b0a6615b4123886f040a0824536823110ba0de4003424788660f141ff8337084508c658f812315da050c43882f1096212541ce843b09d9001e3818b1f0e361c7c0fb806901be29dc4378205041229b443082310a9e045c42f802d034602442238865038e040c003422d868a08b406f83790a2a091c06a80d301b6015c02e8aa30a5e0e541cb824905da2da2297c1f70a5d091e551824704de117c132845109560d6c2518360848f0d140fb852f0463091c0a1802b0b3208c4031452f8672045c36b85130aa627b418983a9116514561a281f70e7e1cf447385150d5a2e141ab88ed040a0824536873d0e7e0e540738117024e23bc36b8279073a144c185857717a2051228ac73d0e7e157c2b285530a2a2c3418986d71106044408b80d5173a16640a1422d8a5e225c5b08123045a220a298c55f024914be1a2852f112a2d840918881045b0e541168b108a5f07dc1d48313090f1544288855d024903be196832b01de2c7c0ee88d511c221a446f852f06f2121c449452f963e21a401b833900ce1cdc39a81f716aa238c102820914da22c42a789ed1146144c2d386d70b3227c2243cb61024621fc1ca8b0d045b0d5c2a8855d0d59077658f80b881df0cb419581f701de28e451d88bf14622fe42a885110aba2c7c49e81258dae2bcc35640ef865a03bc0928b7315822a9c08b81dd004608b44cd899912c2078c5fe8bf8845b2d945d981e3139507764498bb310fd04960fb853b03ee04940ee80d5036e00b403180410421077624381e316ca14c2092c48703c6049406a80810a5d04960f1808112a2248c0c5822c81df01840bb81b7042201840db805f00b22a7c19681f716e62a9c09281dd0ac214e43d88a611396069c011810101de27ca29cc1dd030e008c11687ad1392069c0808716845b008c21e83a9062e15642ad85390a1e08b403782f116a115860fb853b8a7623820eec5610e6e23840d381dd114515860f181db0f62069c4f94549910a21f44408001110500f601e82108a77237c00188b08a63020447f452f8d4e06ac47f44878102254a1d1c45f06b50e7e1d481aa836f0b7c175814282e30d2c4c141538046054a088c1110db1054e0a9806e82230ea41d688a681e705fc1d183ce81a3121c1cf8170811f0d3c04780d909ca12ac0168ad301e60344571827881e70d3c04781b7022203ca272c44909c9143604080850fc1141643d80fd111d13a62748677043e19fa274c221044e1a7a19fc27516ed0a76254829c84930cfc0608092848f) (ReplayFast.packedGroup 6 0x10bc14283cd078211341e7825a809b05e4082813900aa01240ad82e10422025c0268172812f0a140828139012e0152111c3e70cb20e0431d41d58c820e04335417382e60f6c32b417382e617f41ec85fe82e70f841f38652812f11fc04b8b9e82b70f540308588812f0f540ad83a1064901560bc827304860c3425f8b3505460b8c0828139050a01540ae8173012e18b432d863b0cae19242768154812f05cc09c810505c60a8c59a81d5012e0bdc111849f0a9219320eac46708de190204bc17303aa035404b42238cde088c321409782e6125c09c8b3500aa071c082817904220b8c02482a3050a0324125825b08c60bfc04b854109aa137433782238c9e05543354097939a23944ce808b003e025c56e41d582f2012417f829d03aa214c04288e483ab05e417f8139166a041410882e30092075426a84dd0cd5075609c8b35020a05e410882e300920bfc26a836909ba193a0b9c28502f209cc1218477061a1282056c61d0c4a0e0430f40558272041410882e300920a8c0ea8055015a2cd425c8505093a0e0431a8617037205dc45540ad85460844082813900920b8c0ea80550a0a087c056415586d2137c1cc40ad83aa0a8c082813900920b8c10880550a0a08943094055823e01540aa86170c321824303861509b602b42db8b930c25055628a811e80ab047c28a81bd029e0a1423b825b166a185c30586190c0e11b411085f502aa0f3c02a81b507ea1844309841b02e610241d941d58272041410882e300920a8c0ea811f056a06f429c815b0a2a088c30342b5823e2cd414282b50a73188410f860e856b2e7c0ad82b50a2b2b2410542b58c2e182c30c86090c0e18542fa846d09b602b42d58b8e83ab04e4082817905c60a8c59a84b905fe127405882b506d20e042a581d487ef0fdc14342b58c6619ac15a8614844717d411186128a0b186c31282b50c0d13b6234846d0cd50fa61f48b8e89bb02c41c086510c3e193426d829d044a192a26ac6390c3a190c32284dd053a089431f449f89c2137433642d9883e088c16c449d8c561584327449782f20b8415184ec890b082c46181c911690e6624b85a109090c9e326864907ce17ea17dc2fb07060e1437242fb8db60e1c379410582f20b8415182fb01ee03c408242fb82f203dc170821100920a8c5cb827981aa095413c82fb0202021440542fb8fa2020c03e886484f3042c08187c9010601f442e4255823e042c081888c845f1a2c1c3869084230b7c0bcc0e5026e2a920abc0790421012e16f818101c901260ab813705f601240bc8279091e0e62024c157050a015c18780b105f604dc24e80490096057429d404b826e012c17183968093090c5cf82590892039402481850a29055e24e850508960a1419f83cf04aa096429c815702960b8c11982df093e08bc215848f16be08641938b1f065d095624e82550892141422580a305f607cc26a444b850a02842254561856a18322a5c4df0cdd152626d8650845f0284051822f05be13522a0c6290c660da4315439985c60e6229dc0a101462a9426a453982aa0f3a025c0a10146012c16e851587fa0cba24ec28501ba1414142825b089e024c23f825700ba015c17d849d02ae005a282c2a3026e13b609c80f089ab0a140728279076a08ca268c895020623320b2c14b02c9051e0c083ce820b04140838146820b041428244b98c1618a415a864287bb17bc0398620864b0c9425c85ff07ba180225cc3e90cb90c96301866507be197a0eaca1b11ca07541f142e389160b8c072404d80ae0c9403e804c893f0b7c246818301c904160828109020621ca082c105028d1276142824304b603742248a6d02962962225c25b089e024a1edc65f07b6180a17bc62b0c66137c31b42dd82fe0b7217ac2f50d361bfc17b86fc85bb06141e742a3826e04e422582dd0b4a0a8a24cc04500f1112e14282dd04b6112c1524077808a01da223c0830fb5107620e83b2888b020c3ec43e38c1a185c1c0860a867f2cbc5cf4279850a090c13c819d067e05d60bc8175079f028c24f41fb82f20f3a056c4a90a822a7405681fb16cd06b600c834717d9047e1f18835117601fc49d8a29023e2d844d888bb02020de45ad8ba303022874513813107c620d400e87990f2e2c9c5f883c70aa212bc424855d15720c345178bad093a28aa08fc97f14520f8c45d883501960d2407c807f136224ec08f81ac87c70cac1f18a26882b0e742588bb887c70cb45158a29117629742a8855d163e001c49d8b8513ca2c5451743d7857e23321e7c175002d0f1e1a283af873a2dea0a9c3b102a50dfe011837f14f90e2e07e80ee85d71344175839686cf07fc01e414d80360532128c02904a10c062ee823685ef0f7c34b42f585ea0bdc34a83d90d310bde1f383e10df50bd61f483dd07c61a4a178c41f05b30f5c220859f0b7d0a9e20e84410b3a16142d683c7088a126214ec8c7053a14242aa8a5d147d0a7652388c7054e008c14e806e854f0a9c4c4810116c226f2160c2e1062103e6045802701f22a2c59242b981162d741c542a7854e231a0a9c1e902a50a9e5b28a47053b0764503427b894e12e42ea829e84cf0b5c4f3425f85ee097c17a4231951e274a0bbc2b902ed08b60f68300818309ec16040ad85b20a72015c02b015901ae0608b30801301ac004420b845a251c1058a2d0102)))) (q (q (q (ReplayFast.packedGroup 6 0x9ac132845f04de1cc41ad84c903320d340348379068a29dc36d80a3073a039c3a240a3812e00143a0400f834a003a050c1ff0a9d013604b804d03ba1cf2026c097163e1174228826d04d6099422f826f069a00ac2648005065a1d84390800703321c6c02683bd0eae1b1c0398bb2809b025c0d1804c812f025c386832b012e1c34050876f005a1144132845f04de0cb4251879b06b60d341b08057153d025e3ce80a10ede028c017875d0e56025c5b240a38e56013c050876f08be09bc056832906b6028a056c26d04ca06d45e940a18142053c0f740a380fe0e9c3a740a18f3a1dfc0e9814f08ba11441df83b108a2117c3cd834d0d6d025e0ec877e80db025c0ec806c812f1ca40f5878280ef01dc0f481eb0ee101de39381e70e5d01b60eb872e80c3008c150405d85960512026c02d17a5012e0718b7080930124182805d050a037405180a104a6038409b8aa500920b1c16282c900ba148c1828105012e02d4113828501ba094c02589e303a22802025c049058a0a1402e80dd0142028c16182f901ca0c1418482c70592148c09b8105012e02d4113829d00c201b4026839d009601dc0568b8d0175041602482c9058e0b14182805d0a460a1406e82530142028c18482c3020a025c05a8227053a1cb41ce804b068a22ac36581b90d89041645f88a30faa062405a40938f9e041c3fc404d8be617c42f685e9009a17aa02ec0d5069e090c142804905860b1c09b82f901aa0174549815902be01841828309058a04641648139020a024c14e8097073a051c0368879068e029437041478c72191c1af864c81270e94064824b130622fc08380928273012416380d500ba0a0c16480b48233123c569801701e20922082c049058a0b1c1648227012d02ee30f862509c2188a056c60d0c5606e430f409f865a0eea025c2df00962da2049c02715ae0d2c04f405d80ba024c29140a5918e12c4461409380920b1402e80bb012602942408105015a0392082c2f9009102b622a8350812700b4056406188ee0124142806080bb0124142805d08ee018618484a080bb017402482c5058e0b2404b405d81260124182810500c2017411882f9060a0b140b280e50f3e1cb40ec8780820b0124182828501ba094c118409380920b1416382c9050a086c04980dd014602841298097044e02d4070c1fb035d025e1f1809701c21afa04bc387070a1ad2049c04905f204dc10d82c5058e0b0c16482ab00c2017402b809302ca055c1718119043e089c04b867105ae19ea049c049058a035403082f9026e0b1c16182c9050a0974224844f0126089c05ac0b502720e1408240b58d1e1a441c186048127035402b805d00c202d40788092812f087c11386890cfa19c42fb86870d0219ec342846f09b6102c04b411987c604642744139845e17ea05ac3e3016a04661c280e187061aea05acb6909d102b60cd8164812f038413d40558f9e23040c7889e809b1384113829c80930a14026804902ea095c0cd80dc80930a14024804d0546015404b8a970146028409b8139172e09c413b83b504f1025e02a82850092013409c81370546025c23b81bd04b62e5c13c814b028d025e02a82a3012e02b405a83830d9d02d61c38054815b025c02a8387047a025c02a828500920134138831109b204dc0b680ad0df21a4433a848308d209fc16b80e102aa0b7437a83e1171e16ac2d885810a4a140429680b50dde056c12c814f032a0abc041811882b7113c23f835b0de60c741e4415584fe0a1412b825b029e11fc37983e7172216c42968195009e0372056c0550706025e02a828500920134138831109b205b41518b35012e1bac366868f04fe02b415986bb02ba1b941f38b910b6214b4374822b0322053c0fa40ad823e08ac3744097850a01240268271166a015418884d9026e0a8c04b868b0dbe19cc36582d701c20adc253829f023e150c11385ad0d6a2e440ae82fa812f0e1402ac28500920134138831109b204e41518b3500aa025c05684af02aa19042fc8465171e16c42cf863f0456047c22184b90812057431d4155850a01240268271027202b4257809700aa0c4426c82a309da0e0425782850c9a192c2fd83e9045616c408f859f093a05743248409088502b604b8055050a0124026827102720c441518b35015a199c277863f0cca18c432581550cd102b604b8055050a0124026827102720c4413b82a3166a02b40ad847b152e13bc0a583cf0096187430d861f0c460554313415b82da2cd431286430cd61814327818102fa13b41e783690456095c0a782ee815b04e409b8b3503ee01dc056815b0be6190c33586050c9e01cc1b482211279056e16e8a9682ab11a40aa40ad850a09c409b831109b204e40b680ad09de0e5a056c66b0c0a198413f8221054d025e02a828500920134138831109b204e409b816d04ee0a8c59a8477037a0a34279825b029e052c04b83cf009601141fb80ad02b618d433786050cce12a416a82d882b710c40ad863f0702192a0adc22502b6196c1ee841f1281056e204846b044a10743178663094e0b54178409787e60a1a02ac3d5050e025c0268139166a056c02a8a9682b70c9c0ea82230c0a04161c085f8812f0a14026813908fe096c02ac3d5050e0b74192404d80aa0f54143805507aa125c09c844b020a08441718049050a056c026833f02e6) (ReplayFast.packedGroup 6 0x15f213fc875068e229c1ea8433069e0eec13f4279914e09e4196832b00f622845cc829186f22d84444427984f20cb403d4279865609e2147c38f06ba0e32146c081107503ee14681e901f50a3625e8a3481f710cc01480fa848f2c443e341b994ea1f620c6cb3b037105be3eb84330fb100ee45e88a10b82236201cc3ad00520f1419b83ff086609ec01d82470ade0fac210853705b605bc01c818c83cf235c45088d9119200a40f382a0814322bc05088d8832b10dc0ca4289804e0d240458a8b063109e6450827910e90a0e22288c281f303e444f427f87521b8a13ecadb00a508060fe8b85007a157c44181c111c103e604187ca807709ec123833708660f141ff842105b60ea453a856f0ab200dc01d859101f2080213dc3a9053509e61218b1084ef00a45828315068a237a074c1e706960424074421994ea0864189419d833a08da10cc345114507ce0ff88ac83bb0a5457841b7836e0862036c1f303b90176182806d0442017425d85d680bb0774182805d00d9077618784cd03b909d60f18bf284e721740ff888a84e30c8c1c9426f8646039a136c7c907161f1a05dc0bb0fa109a615f87d680ef03dc03b418383062aba132c17909f1090612088b6835b122c0d6426390fe2d844494079929601e20cdc7d10f92066c3ec4261860a11ca04bc7d9012e1f320cdc3350f9901e60958079002204c45d580d71652115c0cd425d92022d8448a40e9896e0ec45a280e90ab20ccc5e040e981d22d120d3cb430a0e13c2031c02d034e018a0efc1df159507860f081770909096e5c588e0816317840588291150a227210ac49507561bfa0d4ca9515ad03fe08384b115ba007c285833301fd057e06a823d002206a2066c3a902bd030e10a86ac813b0de404580c30b720e3c04c809d04ce09f42a1851f019904fe091813e84b30c240d041eb896e0de40da84ff0abe15d40f54257804e2d22127c3a9030109260118118848b2c34121cb07170909065a18550832b0ffc0ca423f869603bc58641eb83d60d741c7423d81aa07d211dc23d0476221211ec10701fa2262118c2bd057613aa06cc0d9046103c608780f0847704044b1408d811a07d20e2c0690389042e11d810b0206224211dc8c9020226fa0cdc12b17410126016827504d2066c57f804915e108c62e4836d0d6908be00e802700461f1a086c305059e0ba42568305021900360068bc6844f04f41608144844b008c5da422389a2042c08089c08443133427b421f88f20cf2108cb2905ca0a920afc34b02bd048614c81208393082426782fd0601033e01782530226033c1b141218392040c1798bfb0a8d043658582d2811f15ec0868aeb0242023a0fdc345069621fa09bc101026d07d6129811306c905fe0bf83d283df0d141d4831283d70de45f141dd8bba2d5a0eac10d113107461a2893c81bb0f1406e41bd81da0e2c1878305109106e603580f4836b01a45a940dd806e07fc20180dc83671b8423a86f8809700a402541af86f202da0c2c23f048213ea025c401029229d42ac85510a6613fc02584fa82e30d140b8417f82fe061400b41ad85da163a0ccc3f10a7906360c68262832f0d2c1a2899a832b2d142f28bbe8327020441b4191810621e20c4c3ad076229020c1c309023d06060118b3282fb008c18b417985262a220bac02708c1007e00f8bf682e7065c130819281f70ffc3ab816a81db03ec01380ec82db043c0b4c12301e1029e0558be9014d05963ed8161810623120afc0e915ad057604087f282b7020456640dd866e16ca06cc5c706d60dbc35c40159786005406c40b793fa15a202dc28f016e016c06e41598856060c217415780d22f9a0aac0cb00a5051e0408a44826f04dc0028810826f202409b8813102210fc4068345073a1b74286813982562aa209bc80901ee042c405830909ce143208cc3a9049d04161dc82f481f310040e9840e81df155c53c85590b22042425b838f06661032076c08b06f20d2c58685510aae1c0c2618a7905110396293854481c70aa416840e1811606b205dc005041502d62dc852115ad02b60fc8002814712dc593834512d5025e20081d715750256011810106f22dea03bc253005e15ca036c30f155d003e036800f0e7901b6036800f009a025c136826b04ca09bc12287130f5e0a5c0658349017203e45d5876880db003c02680970e261ebc05c8095004611441328245048603b43b48b2702020de42ad8bf1078e143c25787bf00de0c3c0e382cf09f208e40b483f90945003e056809708ba1144136826b04ca09bc002800f07721ce41d48077177600bc390806d060a0b3407b810f01de0662036c72f00da091412186ab0d821a9421d82ad0e8a0c3c35740778e72114422e83b9009a1c1404b826d04ca06cc3938a81031e01dc33c400f812e00140568243016a003c05140b5812e00141ea80ad08ba11441df81a50122058401780b4815b025c22e8451015a0efc0f683a5038e013400287050e521cbc00e8401047502b60e3804d012e02b400287050e7229fc1d485590b2214a43948401029a104c39384b703da1cba056c097015a06940f684e3016b013404b845908a2099422f826f048a090c00287050e5e1c8439a80dd06a6032c1a485d10ba60ac426085de815b025c00280a38e4e0ec4194804d012e0014382801d0e6a0c5c2a8845104da)) (q (ReplayFast.packedGroup 6 0xa3a058c05905390276258843b0819025e138842a812708d411c820901d5023626680e7072e2ac40628ae880f71334137842a80f3222c056889480eb075c2598bde80d710ec08c406983a60532032c8b9115200a40a84059899a0e5c0ac80e7065610ac0628058804b10ec0124055836a09b200cc08102e1000e0388003010201c4001806500aa0d1400c8b250aa2156c287807f00460cec033883b07fe13fc1bc880916c2024c278882680cb01c40018019017201fc41d883900c20764413405587aa0afa00cc0710031012e07e809c8043074c010403d825e01e201dc02d016100ae10d81e0804301a40254019800602041968003065602e400c8b61068a008c0158a03148226dc0ec81010449006600c8021130a280c0ec8b64804310cc030802104e900ae1a2833b00ce0c542a8855d170a28d40b389b280432e1406e855f038225c200cca35148209144c34003803200ec0108003065207f404187d300562c443e38b610f920de43e68b0304d900ae0fe8486800700840fe80830fae1f3400187d880430cb41958021099212ac01580548043105c01e81230afa00841cb806b16d6132c06b403d80aa00f447388d900ea22d201ec0d50676019c1ff803d0e76235c01b8065047a068417c808d0022018a01ec1fd000600f44574055868a015203ac43901b9015603a805511ce080446c40558676019c1ff805480eb2254100889080ab0de40e2852f016d00ee00c807b00760ca401d833b00ce015446087cf00662c9c00e85590aa2156c2cd851102c622ac0ff840300ea13fc08b8379072e22342628b61084a109c43c83df02a9015602a8b61024615f41a2839706b2131409d80f7021e2ca407a8089045e0c542ac85570b22166c261809716b22204441833b075210cc0bd8ad1096e07ca04bc16f012e1f4202ac33b00ce01543ec8897116a2c9c1bc8b1280ab0d1419d806707fe031c1bc889511161f241d4843303de00740b5855900aa075c2c8834f111e05ec2578714818f0d1405b84ff07521544593826880ab0ffc19d8067062a15642a8859109fe0de444a83a9086605ec1bd86dc80770cbc02a88bd0f9e00ec43c8b61111a055c46140558676069404880a100aa066c06388b508fa225a063cb2702ae154c139826c8143048c13c407b86560064196833b00ce01ec46088bd170a157c09288c280f70cec03384170346031c5b080d5173a0d0c018804107a206dc02a807b0141015602a88d880f70f145c2855f0aa601ec0ff80dd0b9e1b24341836b07ca0c4a063c0c711ae22cc44081ff01d3121c58640c78676031c46c887d07fe0ea421981c5047e224413088c8818f2e142af855300f60d9c588888280f70cec03381251169019644a88cd044607aa02ac8c9115e0cd444840218246063200cc02100320cb4040834501061f2c0ca87d88033008400c832d00aa03a40328b61068a01fc41d813702a501961a2807f0126054c41d40558676019c3e78b270aa200ec0c88b61111a0de403284fe80772c9c2ab84c30aa21574070888d0afa0d5c35683291179008600c8021007602040d880f901060d143eb818b08720eb434680c70d2900ee04081fd00aa0cac01d8037068a06542b788e680ab01ec19588a1007a229a010c01900420154074807f107220ec0f4806080ab0cec03380551182227c3e783ad00520d1413b80330ab6058c02980cb03222d844468379016e01961ff88c280430474093832b00420cec07d8a4114ba06241ff81e900c9049e03d8023068a0c542a8855d170a0cac4f0411d9182227c13b85510aba2e1419588bc81d301fc40b401981720062012c4b1042a0eac23887008037001c0ce40198436003c012801901d2047419d806716c20ca400d88e7022222541a283ff035d006e1dd833b00ce049c3ec88970066006c0c7834502220de413f80b70a06161c02980c90686082c0818b7b06de0fbc20c83ec824f0cec03383ff076210cc12f80330036063c378827d0a06161c1028052823b0cec0338b6103ce085c08e88d911220ffc11b411d954609fc2af826d0d5a07dc1ab8395024e04b40cf811c84ff154c59381b884fb154c19d806707fe2c9c12f426d8a2614c212fc7c9046f0d141d881ae842f235c3eb88e702ae22520f3c3d5065d03a619580d5065a006419d806716c20d0c0f38037097a02864738895119a088c1ff81ea804b006410d800f0142009412f832901d21f6444188d9164e15442ab855d09862ebc07083570afa225a074c34f068a006419d821707fe08dc44381c501d2226c4248bb108e508de21a839d0db9085e187826d061e1d2c05e8b6b033e08dc0fb827d042e22441c5887c842f085c0ab8872842f0ffc19d81c5042d09f6091847304f315f41cb806b165509b63e3826d01d211cc05d425f8676239c44083ff01d223340e2830508e622520c6c57d031a0e5a012c019009e0d141a7832d0436239c44083bb02220094074831b119a156404383050b22146436881cf0a9a097a050c01901420d141a782790fb2220c019801b031e032c13e8b2084f30f541dd83ab08661b8a050c019097a0cac050401980ce229c13c87cb00320a4413f807b052a0ca4450429594ee2fba13fc29107fe0cec0338345075202da00cc279114e21d413f807b06521f2c00c834707fe0cec4508315038a1544444855d076e) (ReplayFast.packedGroup 6 0x1dcc44c40558012000c040807f107901461d88bdf06660e2201fc37902062fc201dc44f015100be18781c300ba01ec046401b88761bda00bc1a30465001e10d800f061e0724003874b00362b7c069805f0436003c1878aed0392001c00d842d01e602fa006c30503da033c0494009801201fc0048083001a005c01d889f118622f453a85510aae0d14017403b802e0034004804f065e2c9c2a885570aa6157453c81c3004a00ec46c40258672009201dc34511ba2284258802d06661294128402584da2c5c1904017801e00340048033004a23644618339002a082c0508017164e225c47785510aae0de408184b5016d00960068009004a22f41a28b270aa2155c017c55d14f21ab41ab857d111a0de401680c305390096007800d00120074019804f0006019c00a80a1065e069400b84bf0fc60d1459385510aae15740c2856b14f200941ce802d0d220e44198833306ea0de41bb80510216223c4458373064201d424980d0804b237442488b900ae226a00bc30f01190036004804f002e0a0c0068017114e002400e80330652239c1a28b27031e156c0b180530192032c4418b610686225c105806d06f2040c1d788ee802f003400483290776044404b807b09a60d1400b88eb073a12c436d86a90de5005e00b839d08761bc200bc01d062e156429488a9031e0192006c009001a0ca402782830e7a0d1400a820b00f623bc25f825b073a12d40d9400d86520024041800900e2003c00b88c114fe0ea41a285590aae13f4261856b14f200ec0e3800d053a10ec24a849b00a20fba006caa1099a009444680e106f221e41c7802f01ee095418482530442177400680af170e06fa01dc8c1003a00ec14e80a500d500ee46083a9003a00945e78bde804b12bc25b8182802f025c03d84c509a60054108802514fe0ea400b85590b2215b401d88b9115a0e7421d8231014500ee20081d7013a2122012c8eb07ae0e7405180f702d2088a00bc01d07521f8c08c8bdf0876100445c401595460c140f680bd0125002600b8009002a01c4012803a8057113c57c4025802e002400a802a802f002400a87d90f96005c3e988a5067206e42a8855d063e0d5c2be87c900421f3200bc329001200543ec8be1007d005600b8025065601c405c808100820052012c01706560cb43ab800502fa15442ab855d14f20204020829d004a0ce401b831f06ae15f402a8059082a26da02cc1e901020014094829c80ab10544d24025810200144f08a3303d204a200bc017114e0cb44738b050aa2157419588d913ca0f0c012402d89622ad2012c0070859005e1968041065604441dd82190aa21574003842d0786279445088d7004a2372004c017001200b4038803b81720a32016c009002e00ae0408005104e07641a28b65044a1fe45b081368013002400b4015804628d414e8339006e0d14572839d0aa202542ae87751371002600a832b00e202e40048049011e05dc09a8019868a0892004c345164a1544381855d010201c405c8023146a28144c38339006e0c7c5b283570afa26e40458379001216e200ac32d000a006406a804902ee07c402c803b01b20d0411280f700290066002834f00322c942a885570ab615742b58a790a1e0cac040805900760a740158339006e0c7c1ab857d0182105424d89b6805709d456e89808033001400c4017802e1f6445a802b005a230c0fc808f0092225c105812111de01061968058805722d4441802b118607e419580e911b100ae0d1832b0122082c07680a1112d005e00b804100561f3c3e680ad0fae1f3c3e681f908020ca43e9833916c201543e4402b86560354047804903e2018c196802b00b200ec25f87e30b9a1b0c1b786be80c722ac45e888d023e015e19c8334809303540178113019e094c0fa81e50156029c00884e508f2018c17c82e70135005600a82268083005c01687cd080200fc0d2809106521f4c19c8b61033500fe3eb83a903de15642c8809d0fba133404b832e805b086c007832d03462e7456a8057007d005e00b802d0f9e1f341238401015a07342ac85510fae16442ae8af50fba030c1e587d2805b0cb41a2834f005a009c58885590aa2155c2c8855d0986010419580590076012419c8037063e0d5c2be80c100f2022c5f5404991ae02b445740419156230420083a9013a02c2016c87710f202b444040178436021c06283450436000c28b851b0a56168c00b87cd048e08bc3e380bb0802075c2ac8557021212dc5ef859114f20e4420883a9073a110200bc32d03462b54062821b001e015c0168027002e03242d3803f8b3200fc00d402d90ee21ec440840103ae026200bc0c5009203dc0d1805706560d141a783150aae031c261801710ee075c044401783462b54016821b001e053c00b81750b4e176c2e2824b0b3201040b983df03ba276c0cc85d88093068c02b821b001e012406485a70b32051202bc48d0892114c24481050e7501260d18ad5005a086c0078057038e16a418580491231015e0628057004e21dc43d88810802026625b83a917ba07ba02bc0c5068a0d3c18a85570986031c02b808990ee220420084b707522f7a02bc0170212170a00bc21b001e068c56a802d14da015c0a580170112042404c40c78aae15ac03883d70936016442440c58436003c18281ed045a16a411a8707017a080a05bc55d14f2))) (q (q (ReplayFast.packedGroup 6 0xc1c0434029805200bc1948082805f018c0178079096200a4196807300f60d14593839d003a15441c4855d06620de405d8b6e805f00a4031832d00f600bc0398aa1155e024c184805d010d00be0178309010e12bc014832d00f601cc01f8aa1012500be03684af005e01d40028029065a01ec00e8063039a10045ef83a500e62c9c2ab84c31542088404983fb06f200fc07080e717e2021c056821f00ed00be0148005061e0a04194808c805301fc014807500c610f403983a903de15642c88a6f00d900a6039807f00c600a40178079092a10ec1d483450bc611d4371402980c601b4200807300fe0e940f785590b2202740178078800b018c0288081016e086c01b802900d2020c00280af00e62b9401c855100fe1574196807b02ae2ebc05dc7730125014601b80b700c600a40398345005e01e4258839d00a102de03a80370052018c1d88a750ab22f14036405180a2074c036406986520cac03d803700fe2c842ac8529075a018c034806c80b3078c0ec80588007000c12e40b180060742057c0030e3902b6001885a8157000c48940a980061fba053c0030fe10296001811a8147000c49f40a18006241a04fc0031205026e00188f88133000c47d40978006242a049c00310b9023e001890c8117000c3f0408980062452043c00310c9020e00188668103000c437407f800621aa03dc0030f8901e6001887080eb000c4314073800621a2038c003122d01b6001886080d7000c480406780062412032c00311fd018e001886c80bf000c4aa4059800624b202bc00311ed015600187de809b000c4a840418006256a01bc00310bd00ce0018926804b000c4a940218006257200dc0031269001e00187ea800b1c64001c0050006001c471833b11c20ffc033802511be10cc1d4801b004213fc1bc826311260d2c56b80ef04c2232a010c003000a238401288df0752001c471843307fe162c2a881cf081a2b5c53f88e5096e21fc3ea82591195006e0018005004a237c00388e311c20ffc45f80830faa0084131832b06f2006c46a4021800a000c45f88e1004a237c1d4800711c610cc1a58ad701de06544658021114500960018005000e238c19d88e107fe0ca446a803304da154c0124033800a000c0ff88b0804b06d458682628043001400188bf01061f54195804911aa091443f401b8676019c59f8b8480130ea40bd400580fe000c004801b000a214200dc0550013008400d832d000600240408a3b004a0cac518402584862fe2010c0070006020451e8003000e001453140158a3a0382006cba316b6081c008803c8013000c0408a38800f000c00488e1000e0cac03f885080130034040800706560024006c0070006003419580830fa900360038003065622fc3ea832911be29fc1d485590b22036c001809d005e2392004c005000601fc41b4007800e020400480070046020400a8003000a26d45188a01067204041bc81a68013001c001801b1475001e00188e1000622c4003800311aa00dc19c80151126019c2008379066a2d0c2b888cb0b1614d400688bf0106073454187d50012237c0af88a2801b1cd439b800d0042228a00acb61000f0054003800300fe238200ac007002a000c03f887e802b001c03f8025000e000c1a5834f11be020c1d4800f117e00bc47284b108761ba437184bf002a0eea012c00700fe001c001832911aa2c342a885530aba0092016c1e300ad001e003805f005a020401680070006001441b402d805a001e00380330082000c02c4041800600144cd4033800e006c00180330036000c0408107065a010451c829d0752093c258843b080a06a200dc0710171001e00d8007000622fc470832d11be02b445840078006086c026887f069e23840fd832d000e237c47283a9087608fc37188cb002a027a02fc00310a10166040898280af10fc07f40558006064a019c081147500b600187d480370ca4195801b00062144427882b0ffa07641cf401b80060cac3ea400982922cf2001c01b00ae006c004800300e202e40a3801b0656015200dc009000623b400d88c5005a236c02c8446805b000c004801b118a0cac223401b8012000c476801b11b60ce40168b6100b222643ed837904822c9a00dc00300120d14476801b095e0cac3ed8033003a2c9c2ac85570ab616442b58163065223a41d4805f0192032c4428343097e2344187803f03aa051202fc0530936061c4788b57038e0934209402d8012000c01b8339110a009c58885510aae157426186ad06ae15f444c823b0571006e00d802d0012000c03880b9028e015603880b900aa0024001832d068a2c942a885570aba29e40408a3714860ce401b831f06ae15f44dd810106f2093c5a38407051d00b600d8009000623b446d8339068a01643ed8b270aa2155c2a9855d14f22dbc1ab857d11320de401688f10012000c3ed88db065e058418784f904da0fec0dd4059868a00dc19c800900060cb447481ef075215442ab85530aba29e418f83570afa09b444c807306f22bf4016888511e2096446884b702060a3a00dc01b0656015e03880b900a9006e195800900060594004800311da0ca4474832b0fb6015c47884b1073a006a02bc8e903de155c2b584d916d60c3c27c84f509220a1c2658057110a2d8444c805911a2017625b803e80b30c3c08980e280af0d1406581bd06e2) (ReplayFast.packedGroup 5 0x2d84002800900220cb40068005069600b40ae4011800a2a841968085014d002601181e3000a105c1ff84370a7e00241968011020e1a74257815b0afa2d8409f830904c900465b08005001b021402a400982460e5c5b08005167600340b6801f0131001e002800700e200240458011065a0222008c005015607bc2ac85911506025a004c005009e14340004007800a00040428005000200240f181010026008c03785090aaa001c002800117f20042009c005000200240f181010031002600280090002040400e8001044a077c0ed8085006601240544009800a00040028009013e0d2c012838b012a2d941ce81df06120082004c009000a02140004009800a002402a806500260cb4035401383de15642c88a8300ad00260048013000a00041a380fd03c60892009c005000e0046196804c80130044004834b004e0ea418d85590aa2155c2c88703098629e4541804a801303f41bc80cd0012073420082568013004407e83a9016a2bf414482d704ce0394004401181fa0de425b80cc801f0014080810700e22d8404f400d90922cec078400b800a0052004c0b3014900160988a1d001600140958397072a2ba4004400b8016003c10d826b0051002e5d182eb025604c4552849915b22e8c5ad800b0022163c2bf8293074e2d6c00980110016016c0988a1d001a001458f835b08b605fc197802b07f900360958aa5074e28745ad849902622e8c008800b07462b641868141169a2dac0d6857f00520d54048800d022900a65d1812b0932084c002cb5b008601140238031001600445a78b1f02562ae41cd81391746083c1ca8b4d09a610a401e82a9074608341aa802905260a2c06484c7005e0cbc11781fb07fa0c541d285590ab616440b1803510f222fc3e78005111900d601a8053045208ac36940358fb21f343ee843f14dd00be263817913f2172c544813b022a0cbc01d828b050a03dc16783fd038e0e940c04029827a050c5f28303158500761a280248013135c0998008802f0214054401581720002004c2ed00f9001600a8b6c8003000403a80730012020c014808100c6001403f81ef043a2f2c2a84005800a0cb403d400580e6002404180290102018c01a801d02ae00bc049400180e600a4040800901060cdc0318345000201fc196807b006a00740ab80bb1611000601480810012020c19b806307fe001421983c506fa000413d842300f6071c0fb8016805f00a4040800901060cdc5b0857d015a0d5c1a58b0880130ca4031807f075200a404083ff00e607bc2ac8591013a01e400484b7010e29f40e384af00da2a0c03a802f060e13e4143810c805f018c25784b709ea)) (q (ReplayFast.packedGroup 2 0xc1a581ab005a0ea4020400383c6001400180a1087a12c4124400f800e2a84004800500022d8400681e3001e019402f804d020e0dfa007c0050002078c5508b6101be003c083800300c2019a007c0050002078c00c400d800a001c0008b61001e065c11281cb00350026002800100120cb400b4009800e) (q (ReplayFast.packedGroup 1 0x28c003808f0162000408080590449001e002800b000600045b0809b01462d94002800100160162001c005000e037c5b080010012003400781e3000a) (ReplayFast.packedGroup 0 0x580050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17710 : (runProg 6 (evenMask 217) (s17710,get4 s17710 0) p17710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 50] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h46 h80 h85 h98 h104 h108 h111 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u46 (R u37 (R u34 Z1910 34) 37) 46)
  have u103 := (R u111 (R u104 (R u101 Z1986 101) 104) 111)
  have u40 := (R u104 Z2011 104)
  have u110 := (R u46 Z2329 46)
  have u47 := (R u111 Z2382 111)
  have u112 := (R u111 (R u104 (R u80 Z2470 80) 104) 111)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u102 := (R (R (R u104 (R (R Z2061 u72 72) u103 103) 104) u112 112) u120 120)
  have u100 := (R (R (R u104 (R (R Z2062 u72 72) u103 103) 104) u112 112) u120 120)
  have u36 := (R u100 Z1818 100)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have good : Claims4 f s17710 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6761 u118 118),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1169,(R (R Z7571 u85 85) u108 108),Z1169,Z1169⟩,(R u37 Z2710 37),(R Z5084 u120 120)⟩,⟨⟨(R u8 Z356 8),(R Z6913 u70 70),(R u8 Z356 8),(R u8 Z356 8)⟩,(R u91 Z1421 91),(R u121 Z2982 121),Z5334⟩,⟨⟨(R u46 Z680 46),Z7049,(R u46 Z680 46),(R u46 Z680 46)⟩,Z1643,Z3341,(R Z5858 u120 120)⟩,⟨⟨(R u91 Z979 91),Z7229,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u46 Z2341 46),Z3784,(R Z6404 u85 85)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6803 u118 118),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u8 Z1207 8),(R Z7629 u85 85),(R u8 Z1207 8),(R u8 Z1207 8)⟩,Z2827,Z5109⟩,⟨⟨Z488,(R Z6950 u70 70),Z488,Z488⟩,Z1476,(R Z3101 u108 108),Z5431⟩,⟨⟨(R u80 Z753 80),Z7086,(R u80 Z753 80),(R u80 Z753 80)⟩,(R (R Z1788 u33 33) u36 36),Z3441,(R Z6034 u70 70)⟩,⟨⟨Z1026,Z7288,Z1026,Z1026⟩,(R u121 Z2516 121),Z3830,Z6518⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6832 u108 108),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7682 u118 118),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R Z2884 u40 40),Z5162⟩,⟨⟨(R u91 Z554 91),(R Z6978 u70 70),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1525,(R (R Z3209 u110 110) u118 118),(R Z5495 u120 120)⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),Z7116,(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,Z2117,Z3589,(R Z6094 u70 70)⟩,⟨⟨Z1065,Z7349,Z1065,Z1065⟩,(R (R Z2593 u98 98) u118 118),Z3891,Z6710⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z6888 u70 70) u85 85),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u27 Z1364 27),(R (R Z7827 u108 108) u118 118),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u121 Z2945 121),Z5185⟩,⟨⟨Z621,(R (R (R Z7019 u70 70) u108 108) u118 118),Z621,Z621⟩,(R u91 Z1585 91),Z3276,(R Z5800 u112 112)⟩,⟨⟨Z930,(R Z7181 u108 108),Z930,Z930⟩,Z2227,Z3645,(R Z6206 u108 108)⟩,⟨⟨Z1110,Z7503,Z1110,Z1110⟩,Z2656,(R Z5029 u112 112),Z6732⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z6767,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1183,(R Z7579 u85 85),Z1183,Z1183⟩,Z2764,Z5090⟩,⟨⟨Z406,(R Z6918 u70 70),Z406,Z406⟩,(R u91 Z1425 91),(R u121 (R u91 Z3029 91) 121),Z5339⟩,⟨⟨(R u46 Z690 46),Z7054,(R u46 Z690 46),(R u46 Z690 46)⟩,(R u80 Z1648 80),Z3375,(R Z5978 u85 85)⟩,⟨⟨Z1001,Z7237,Z1001,Z1001⟩,(R u46 (R Z2350 u38 38) 46),Z3799,(R Z6416 u85 85)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R Z6807 u85 85),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u8 Z1218 8),(R Z7636 u108 108),(R u8 Z1218 8),(R u8 Z1218 8)⟩,Z2850,Z5129⟩,⟨⟨Z507,(R Z6958 u70 70),Z507,Z507⟩,(R Z1499 u85 85),(R u57 Z3118 57),Z5443⟩,⟨⟨(R u80 Z758 80),Z7093,(R u80 Z758 80),(R u80 Z758 80)⟩,(R u104 (R u100 Z1850 100) 104),Z3495,(R (R Z6050 u70 70) u85 85)⟩,⟨⟨Z1031,(R Z7317 u118 118),Z1031,Z1031⟩,(R u34 Z2553 34),Z3854,Z6526⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6838,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7701,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u121 Z2930 121),(R Z5172 u112 112)⟩,⟨⟨Z565,(R Z6983 u70 70),Z565,Z565⟩,Z1539,(R Z3234 u47 47),(R Z5567 u112 112)⟩,⟨⟨(R u1 Z836 1),Z7126,(R u1 Z836 1),(R u1 Z836 1)⟩,(R u34 Z2132 34),Z3603,Z6106⟩,⟨⟨Z1097,(R Z7379 u108 108),Z1097,Z1097⟩,Z2618,(R Z4959 u112 112),(R Z6715 u70 70)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z6894 u70 70) u108 108),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1380 91),Z7851,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u57 Z2949 57),(R Z5189 u120 120)⟩,⟨⟨Z642,(R Z7032 u70 70),Z642,Z642⟩,(R u91 Z1592 91),Z3284,(R Z5812 u120 120)⟩,⟨⟨Z934,(R Z7208 u108 108),Z934,Z934⟩,Z2235,Z3663,(R Z6282 u118 118)⟩,⟨⟨Z1114,Z7518,Z1114,Z1114⟩,Z2665,Z5057,Z6739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6776 u118 118),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1195 u85 85),(R Z7587 u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R Z2777 u38 38),Z5097⟩,⟨⟨(R u65 Z441 65),(R Z6923 u70 70),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1429 91),Z3052,(R Z5401 u112 112)⟩,⟨⟨Z703,Z7059,Z703,Z703⟩,Z1654,Z3382,Z6016⟩,⟨⟨Z1011,Z7247,Z1011,Z1011⟩,(R u46 (R Z2355 u38 38) 46),Z3816,(R Z6444 u85 85)⟩⟩,⟨⟨⟨Z88,(R Z6816 u85 85),Z88,Z88⟩,⟨Z1232,(R Z7653 u108 108),Z1232,Z1232⟩,(R (R Z2857 u103 103) u120 120),(R Z5134 u120 120)⟩,⟨⟨Z511,(R (R (R Z6964 u70 70) u85 85) u108 108),Z511,Z511⟩,Z1507,(R u46 Z3172 46),(R Z5460 u120 120)⟩,⟨⟨(R u111 Z768 111),(R (R Z7100 u85 85) u108 108),(R u111 Z768 111),(R u111 Z768 111)⟩,(R u37 Z1879 37),Z3521,(R Z6066 u70 70)⟩,⟨⟨Z1038,Z7332,Z1038,Z1038⟩,(R u34 Z2560 34),Z3862,(R (R Z6644 u108 108) u118 118)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z6866 u108 108) u118 118),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1347,(R (R Z7715 u108 108) u118 118),Z1347,Z1347⟩,(R u121 Z2934 121),(R Z5177 u112 112)⟩,⟨⟨Z593,(R Z6990 u70 70),Z593,Z593⟩,Z1549,(R u111 Z3247 111),Z5719⟩,⟨⟨Z906,(R Z7154 u108 108),Z906,Z906⟩,(R (R Z2166 u108 108) u110 110),Z3632,Z6126⟩,⟨⟨Z1101,Z7393,Z1101,Z1101⟩,Z2645,Z4982,(R Z6720 u70 70)⟩⟩,⟨⟨⟨Z300,(R Z6900 u70 70),Z300,Z300⟩,(R u91 Z1387 91),(R u121 Z2973 121),Z5194⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z7036 u70 70),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,Z1606,Z3297,(R (R Z5839 u112 112) u120 120)⟩,⟨⟨(R u27 Z945 27),(R Z7215 u85 85),(R u27 Z945 27),(R u27 Z945 27)⟩,(R Z2247 u36 36),Z3670,Z6358⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R Z7548 u108 108),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,Z2675,Z5070,Z6746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6795,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1200 u85 85),(R (R (R Z7615 u85 85) u108 108) u118 118),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2807,Z5101⟩,⟨⟨Z481,(R Z6930 u70 70),Z481,Z481⟩,Z1455,Z3074,(R Z5408 u120 120)⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z7066,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,(R (R u34 (R Z1736 u33 33) 34) u36 36),Z3397,(R Z6029 u70 70)⟩,⟨⟨Z1016,(R Z7274 u108 108),Z1016,Z1016⟩,(R (R u111 (R Z2433 u103 103) 111) u112 112),Z3823,Z6452⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6825,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z7669 u108 108),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,Z2866,(R Z5158 u112 112)⟩,⟨⟨(R u91 Z544 91),(R (R Z6970 u70 70) u85 85),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1513,Z3180,Z5478⟩,⟨⟨(R u80 Z815 80),(R Z7106 u85 85),(R u80 Z815 80),(R u80 Z815 80)⟩,(R u37 Z1971 37),Z3550,(R Z6086 u70 70)⟩,⟨⟨Z1044,(R Z7340 u118 118),Z1044,Z1044⟩,(R (R Z2588 u98 98) u118 118),Z3875,Z6696⟩⟩,⟨⟨⟨(R u100 Z177 100),Z6880,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1355,Z7729,Z1355,Z1355⟩,(R u121 Z2941 121),Z5181⟩,⟨⟨Z605,(R (R Z7006 u70 70) u118 118),Z605,Z605⟩,(R u27 Z1566 27),Z3264,Z5793⟩,⟨⟨Z918,(R Z7167 u118 118),Z918,Z918⟩,(R u111 Z2214 111),Z3639,(R Z6158 u118 118)⟩,⟨⟨Z1105,(R Z7497 u85 85),Z1105,Z1105⟩,Z2649,Z5024,(R (R Z6728 u70 70) u118 118)⟩⟩,⟨⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R Z6905 u70 70),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,(R u91 Z1393 91),(R u121 Z2978 121),Z5321⟩,⟨⟨Z676,Z7041,Z676,Z676⟩,(R u80 Z1635 80),(R (R Z3316 u112 112) u120 120),(R Z5850 u112 112)⟩,⟨⟨(R u91 Z970 91),(R (R Z7224 u85 85) u118 118),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u46 (R u37 Z2285 37) 46),Z3746,(R Z6392 u118 118)⟩,⟨⟨Z1151,Z7563,Z1151,Z1151⟩,Z2688,Z5079,Z6752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6763,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1180,(R Z7574 u85 85),Z1180,Z1180⟩,(R u37 Z2716 37),Z5085⟩,⟨⟨(R u8 Z359 8),(R (R Z6914 u70 70) u118 118),(R u8 Z359 8),(R u8 Z359 8)⟩,(R u91 Z1422 91),(R u57 (R u27 Z3003 27) 57),Z5335⟩,⟨⟨(R u46 Z681 46),(R Z7050 u118 118),(R u46 Z681 46),(R u46 Z681 46)⟩,(R u80 Z1644 80),Z3352,(R Z5863 u120 120)⟩,⟨⟨(R u91 Z980 91),(R Z7231 u108 108),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u46 Z2342 46),Z3786,(R Z6406 u85 85)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z6804,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1208,(R (R Z7630 u85 85) u118 118),Z1208,Z1208⟩,Z2829,Z5112⟩,⟨⟨Z499,(R (R Z6952 u70 70) u108 108),Z499,Z499⟩,(R Z1494 u85 85),(R Z3102 u108 108),Z5432⟩,⟨⟨(R u111 (R u80 Z754 80) 111),(R Z7088 u108 108),(R u111 (R u80 Z754 80) 111),(R u111 (R u80 Z754 80) 111)⟩,(R u100 Z1799 100),Z3446,(R Z6038 u70 70)⟩,⟨⟨Z1027,(R Z7307 u85 85),Z1027,Z1027⟩,(R u121 Z2529 121),Z3832,Z6520⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6835,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7683,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R Z2885 u40 40),Z5163⟩,⟨⟨(R u91 Z555 91),(R (R Z6979 u70 70) u118 118),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1527,(R (R Z3210 u110 110) u118 118),Z5506⟩,⟨⟨(R (R u80 (R Z828 u72 72) 80) u112 112),(R Z7121 u108 108),(R (R u80 (R Z828 u72 72) 80) u112 112),(R (R u80 (R Z828 u72 72) 80) u112 112)⟩,(R u46 (R u34 Z2122 34) 46),Z3593,(R Z6096 u70 70)⟩,⟨⟨Z1066,(R Z7350 u118 118),Z1066,Z1066⟩,Z2594,Z4912,Z6712⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z6889 u70 70),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u27 Z1377 27),(R (R Z7830 u108 108) u118 118),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2946,Z5186⟩,⟨⟨Z637,(R (R Z7020 u70 70) u108 108),Z637,Z637⟩,(R u91 Z1586 91),Z3277,(R Z5803 u120 120)⟩,⟨⟨Z931,Z7186,Z931,Z931⟩,Z2229,Z3649,(R Z6222 u118 118)⟩,⟨⟨Z1111,(R Z7505 u108 108),Z1111,Z1111⟩,Z2658,Z5033,Z6734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6768,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1184,(R Z7584 u85 85),Z1184,Z1184⟩,Z2771,Z5093⟩,⟨⟨(R u1 Z411 1),(R (R Z6919 u70 70) u85 85),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u91 Z1426 91),(R u121 (R u91 Z3038 91) 121),(R Z5383 u112 112)⟩,⟨⟨(R u46 Z691 46),(R Z7055 u85 85),(R u46 Z691 46),(R u46 Z691 46)⟩,(R u80 Z1649 80),Z3376,(R Z5980 u85 85)⟩,⟨⟨Z1002,Z7239,Z1002,Z1002⟩,(R u46 (R Z2351 u38 38) 46),Z3810,(R Z6434 u85 85)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6811 u85 85) u108 108),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z1220 8),Z7639,(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R (R (R Z2853 u103 103) u117 117) u120 120),(R Z5131 u112 112)⟩,⟨⟨Z508,(R (R Z6959 u70 70) u85 85),Z508,Z508⟩,Z1500,(R u121 Z3138 121),Z5448⟩,⟨⟨(R u111 (R u80 Z759 80) 111),Z7094,(R u111 (R u80 Z759 80) 111),(R u111 (R u80 Z759 80) 111)⟩,(R u104 (R u100 Z1851 100) 104),Z3510,(R Z6054 u70 70)⟩,⟨⟨Z1032,Z7319,Z1032,Z1032⟩,Z2554,Z3858,Z6528⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6853 u118 118),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,(R Z7702 u118 118),Z1307,Z1307⟩,(R u121 Z2931 121),(R (R Z5174 u112 112) u120 120)⟩,⟨⟨Z580,(R (R Z6985 u70 70) u108 108),Z580,Z580⟩,Z1546,(R u111 Z3240 111),(R Z5673 u112 112)⟩,⟨⟨(R u65 Z859 65),Z7127,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u46 (R u34 Z2135 34) 46),Z3613,(R Z6118 u85 85)⟩,⟨⟨Z1098,(R (R Z7380 u108 108) u118 118),Z1098,Z1098⟩,Z2626,Z4963,(R Z6717 u70 70)⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R Z6897 u70 70),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,(R u91 Z1383 91),(R u57 Z2951 57),Z5190⟩,⟨⟨Z643,(R Z7033 u70 70),Z643,Z643⟩,(R u91 Z1596 91),Z3288,Z5814⟩,⟨⟨Z935,Z7211,Z935,Z935⟩,Z2236,Z3665,(R Z6350 u85 85)⟩,⟨⟨Z1115,(R Z7519 u118 118),Z1115,Z1115⟩,(R Z2670 u36 36),Z5058,(R Z6741 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6778,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1196 u85 85),(R (R Z7602 u85 85) u118 118),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R Z2778 u38 38),(R Z5098 u120 120)⟩,⟨⟨Z455,(R (R Z6925 u70 70) u108 108),Z455,Z455⟩,(R u91 Z1430 91),Z3064,Z5403⟩,⟨⟨(R u80 Z709 80),(R Z7061 u108 108),(R u80 Z709 80),(R u80 Z709 80)⟩,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z3384,(R Z6018 u118 118)⟩,⟨⟨Z1012,Z7261,Z1012,Z1012⟩,(R (R u111 (R (R Z2429 u103 103) u109 109) 111) u112 112),Z3817,(R Z6446 u85 85)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6817 u85 85),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1250 u72 72) u120 120),Z7656,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,Z2860,Z5135⟩,⟨⟨(R u27 Z518 27),(R (R Z6967 u70 70) u85 85),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1508,Z3173,Z5462⟩,⟨⟨(R u111 Z770 111),(R Z7103 u85 85),(R u111 Z770 111),(R u111 Z770 111)⟩,(R u37 Z1885 37),Z3524,(R Z6068 u70 70)⟩,⟨⟨Z1039,Z7334,Z1039,Z1039⟩,Z2563,Z3866,(R Z6690 u118 118)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z6868 u108 108),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1350,(R Z7717 u108 108),Z1350,Z1350⟩,(R u121 Z2936 121),Z5178⟩,⟨⟨(R u80 Z596 80),(R Z6991 u70 70),(R u80 Z596 80),(R u80 Z596 80)⟩,Z1552,(R u111 Z3251 111),(R Z5721 u120 120)⟩,⟨⟨Z909,(R (R Z7155 u108 108) u118 118),Z909,Z909⟩,(R (R Z2167 u98 98) u108 108),Z3633,Z6128⟩,⟨⟨Z1102,(R Z7489 u85 85),Z1102,Z1102⟩,Z2646,Z4993,(R Z6722 u70 70)⟩⟩,⟨⟨⟨(R u8 Z308 8),(R Z6901 u70 70),(R u8 Z308 8),(R u8 Z308 8)⟩,(R u91 Z1389 91),(R u121 Z2974 121),(R Z5278 u112 112)⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z7037,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z1621,Z3303,(R Z5841 u112 112)⟩,⟨⟨(R u27 Z954 27),(R Z7216 u85 85),(R u27 Z954 27),(R u27 Z954 27)⟩,(R Z2249 u36 36),Z3729,Z6386⟩,⟨⟨(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R Z7549 u108 108) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,(R u100 Z2681 100),Z5071,Z6747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6797,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1201,(R (R Z7617 u85 85) u108 108),Z1201,Z1201⟩,Z2811,Z5103⟩,⟨⟨Z483,(R Z6931 u70 70),Z483,Z483⟩,Z1456,Z3076,Z5409⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z7067,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,(R (R u34 (R Z1737 u33 33) 34) u38 38),Z3399,(R Z6030 u70 70)⟩,⟨⟨Z1018,(R (R Z7275 u108 108) u118 118),Z1018,Z1018⟩,(R u111 (R (R Z2434 u103 103) u109 109) 111),Z3824,(R Z6466 u108 108)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6826 u118 118),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7670 u108 108) u118 118),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2870,Z5159⟩,⟨⟨(R u91 Z546 91),(R Z6971 u70 70),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1514,Z3197,Z5479⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z7107,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,(R u37 Z1974 37),Z3566,(R Z6088 u70 70)⟩,⟨⟨Z1047,Z7341,Z1047,Z1047⟩,(R (R Z2590 u98 98) u118 118),Z3880,Z6697⟩⟩,⟨⟨⟨Z181,(R Z6884 u70 70),Z181,Z181⟩,⟨Z1356,(R Z7730 u118 118),Z1356,Z1356⟩,(R u121 Z2942 121),Z5182⟩,⟨⟨(R u80 Z608 80),(R Z7007 u70 70),(R u80 Z608 80),(R u80 Z608 80)⟩,(R u27 Z1571 27),Z3265,(R Z5796 u112 112)⟩,⟨⟨Z924,Z7169,Z924,Z924⟩,(R Z2220 u108 108),Z3641,(R Z6182 u85 85)⟩,⟨⟨Z1107,(R (R Z7498 u85 85) u118 118),Z1107,Z1107⟩,Z2651,(R Z5025 u120 120),(R Z6729 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R Z6906 u70 70),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,(R u27 Z1395 27),(R u121 Z2979 121),Z5328⟩,⟨⟨Z677,Z7042,Z677,Z677⟩,(R u80 Z1640 80),Z3317,(R Z5853 u120 120)⟩,⟨⟨(R u91 Z971 91),(R Z7225 u85 85),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u46 Z2332 46),Z3756,Z6398⟩,⟨⟨Z1152,Z7566,Z1152,Z1152⟩,(R u100 Z2693 100),(R Z5081 u112 112),Z6753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z6765,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1181,(R (R Z7575 u85 85) u118 118),Z1181,Z1181⟩,Z2760,Z5086⟩,⟨⟨(R u8 Z365 8),(R Z6915 u70 70),(R u8 Z365 8),(R u8 Z365 8)⟩,(R u91 Z1423 91),(R u57 (R u27 Z3012 27) 57),Z5337⟩,⟨⟨Z688,Z7051,Z688,Z688⟩,(R u80 Z1646 80),Z3359,(R Z5954 u70 70)⟩,⟨⟨(R u91 Z982 91),Z7234,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u46 Z2345 46),Z3787,(R Z6408 u85 85)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6805,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u8 Z1211 8),(R Z7632 u85 85),(R u8 Z1211 8),(R u8 Z1211 8)⟩,Z2830,Z5113⟩,⟨⟨Z501,(R Z6955 u70 70),Z501,Z501⟩,(R Z1495 u85 85),(R Z3103 u108 108),Z5437⟩,⟨⟨(R u80 Z755 80),Z7091,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u100 Z1801 100),Z3460,(R Z6040 u70 70)⟩,⟨⟨Z1028,Z7308,Z1028,Z1028⟩,Z2541,Z3835,(R Z6522 u118 118)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6836 u118 118),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7685 u118 118),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u57 Z2916 57),Z5164⟩,⟨⟨(R u91 Z557 91),(R Z6980 u70 70),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1537,Z3211,(R Z5552 u112 112)⟩,⟨⟨(R (R u80 (R Z829 u72 72) 80) u112 112),Z7124,(R (R u80 (R Z829 u72 72) 80) u112 112),(R (R u80 (R Z829 u72 72) 80) u112 112)⟩,(R u46 (R u34 Z2128 34) 46),Z3595,(R Z6098 u70 70)⟩,⟨⟨Z1067,Z7351,Z1067,Z1067⟩,Z2600,Z4943,(R Z6713 u70 70)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z6890 u70 70),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1378 91),(R Z7832 u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u57 Z2947 57),(R Z5187 u120 120)⟩,⟨⟨Z639,(R (R Z7021 u70 70) u108 108),Z639,Z639⟩,(R u91 Z1590 91),Z3280,Z5805⟩,⟨⟨Z932,(R Z7202 u85 85),Z932,Z932⟩,Z2230,Z3651,(R Z6224 u118 118)⟩,⟨⟨Z1112,Z7508,Z1112,Z1112⟩,Z2660,(R Z5039 u112 112),(R Z6735 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6772 u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1193,(R (R Z7585 u85 85) u118 118),Z1193,Z1193⟩,(R Z2774 u38 38),(R Z5095 u112 112)⟩,⟨⟨(R u65 Z434 65),(R Z6920 u70 70),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u91 Z1427 91),(R u121 (R u91 Z3040 91) 121),(R Z5386 u120 120)⟩,⟨⟨(R u80 Z698 80),Z7056,(R u80 Z698 80),(R u80 Z698 80)⟩,(R u80 Z1651 80),Z3378,Z5982⟩,⟨⟨Z1004,Z7244,Z1004,Z1004⟩,(R u46 (R Z2353 u38 38) 46),Z3811,(R Z6436 u85 85)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6814 u85 85),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1223,(R Z7640 u118 118),Z1223,Z1223⟩,(R (R (R Z2855 u103 103) u117 117) u120 120),Z5132⟩,⟨⟨Z509,(R (R Z6960 u70 70) u85 85),Z509,Z509⟩,Z1501,(R u121 Z3144 121),Z5452⟩,⟨⟨(R u111 (R u80 Z760 80) 111),(R Z7095 u85 85),(R u111 (R u80 Z760 80) 111),(R u111 (R u80 Z760 80) 111)⟩,(R u104 (R u100 Z1863 100) 104),Z3512,(R Z6056 u70 70)⟩,⟨⟨Z1033,(R (R Z7329 u85 85) u118 118),Z1033,Z1033⟩,(R u34 Z2557 34),Z3860,(R Z6640 u108 108)⟩⟩,⟨⟨⟨Z139,Z6854,Z139,Z139⟩,⟨Z1331,Z7704,Z1331,Z1331⟩,(R u121 Z2932 121),(R Z5175 u112 112)⟩,⟨⟨(R Z590 u16 16),(R Z6988 u70 70),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1547,(R u111 Z3245 111),Z5678⟩,⟨⟨(R u65 Z866 65),(R Z7138 u108 108),(R u65 Z866 65),(R u65 Z866 65)⟩,(R (R (R Z2164 u98 98) u108 108) u110 110),Z3618,(R Z6120 u85 85)⟩,⟨⟨Z1099,(R Z7382 u108 108),Z1099,Z1099⟩,Z2642,Z4964,(R (R Z6718 u70 70) u85 85)⟩⟩,⟨⟨⟨(R u8 Z261 8),(R (R Z6898 u70 70) u118 118),(R u8 Z261 8),(R u8 Z261 8)⟩,(R u91 Z1384 91),(R u57 Z2952 57),Z5191⟩,⟨⟨(R Z665 u69 69),(R (R Z7034 u70 70) u118 118),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u91 Z1597 91),Z3290,(R Z5820 u112 112)⟩,⟨⟨Z936,(R Z7212 u118 118),Z936,Z936⟩,Z2239,Z3666,(R Z6352 u85 85)⟩,⟨⟨Z1132,Z7535,Z1132,Z1132⟩,(R Z2671 u36 36),(R Z5066 u112 112),Z6744⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6793 u85 85),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1197 u85 85),(R Z7604 u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R Z2779 u38 38),Z5099⟩,⟨⟨Z459,(R Z6928 u70 70),Z459,Z459⟩,Z1446,Z3069,(R Z5404 u120 120)⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z7064,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z3390,Z6022⟩,⟨⟨Z1013,(R Z7262 u118 118),Z1013,Z1013⟩,(R (R u111 (R (R Z2430 u103 103) u109 109) 111) u112 112),Z3820,(R Z6448 u85 85)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6818,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z7657 u118 118),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,Z2861,Z5136⟩,⟨⟨(R u27 Z531 27),(R (R (R Z6968 u70 70) u85 85) u118 118),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1509,(R u46 Z3174 46),(R Z5474 u112 112)⟩,⟨⟨(R u80 Z806 80),(R (R Z7104 u85 85) u118 118),(R u80 Z806 80),(R u80 Z806 80)⟩,(R (R u37 (R Z1888 u33 33) 37) u38 38),Z3525,(R (R Z6074 u70 70) u108 108)⟩,⟨⟨Z1040,(R Z7336 u108 108),Z1040,Z1040⟩,Z2571,Z3868,(R Z6692 u118 118)⟩⟩,⟨⟨⟨Z175,(R Z6878 u118 118),Z175,Z175⟩,⟨Z1353,(R Z7727 u118 118),Z1353,Z1353⟩,(R u121 Z2937 121),(R Z5179 u120 120)⟩,⟨⟨(R u80 Z602 80),(R (R Z7002 u70 70) u108 108),(R u80 Z602 80),(R u80 Z602 80)⟩,(R u27 Z1564 27),(R u111 Z3257 111),(R Z5739 u120 120)⟩,⟨⟨Z911,(R Z7156 u108 108),Z911,Z911⟩,(R (R (R Z2169 u98 98) u108 108) u110 110),Z3635,Z6154⟩,⟨⟨Z1103,(R Z7490 u85 85),Z1103,Z1103⟩,Z2647,Z5021,(R (R Z6724 u70 70) u108 108)⟩⟩,⟨⟨⟨Z326,(R Z6903 u70 70),Z326,Z326⟩,(R u91 Z1390 91),(R u121 Z2975 121),(R Z5296 u112 112)⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z7039,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R Z1630 u16 16),(R (R Z3314 u112 112) u120 120),(R Z5845 u112 112)⟩,⟨⟨(R u91 Z964 91),(R Z7218 u85 85),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u46 (R u37 Z2281 37) 46),Z3742,Z6388⟩,⟨⟨(R (R Z1147 u70 70) u118 118),(R Z7561 u118 118),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,Z2682,Z5073,Z6750⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z6799 u108 108),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1202,(R (R Z7627 u85 85) u118 118),Z1202,Z1202⟩,Z2813,Z5106⟩,⟨⟨Z484,(R (R Z6946 u70 70) u85 85),Z484,Z484⟩,Z1469,Z3096,(R Z5412 u120 120)⟩,⟨⟨(R u80 Z751 80),(R Z7082 u85 85),(R u80 Z751 80),(R u80 Z751 80)⟩,Z1765,Z3417,(R Z6031 u70 70)⟩,⟨⟨Z1021,(R Z7277 u108 108),Z1021,Z1021⟩,(R u46 Z2447 46),Z3828,(R Z6482 u118 118)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6827,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7671 u108 108),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2872,Z5160⟩,⟨⟨(R u91 Z548 91),(R Z6973 u70 70),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1520,(R (R Z3205 u110 110) u118 118),(R Z5491 u112 112)⟩,⟨⟨(R (R u80 (R Z825 u72 72) 80) u112 112),(R Z7111 u108 108),(R (R u80 (R Z825 u72 72) 80) u112 112),(R (R u80 (R Z825 u72 72) 80) u112 112)⟩,(R u121 Z2093 121),Z3572,(R (R Z6090 u70 70) u118 118)⟩,⟨⟨Z1051,Z7342,Z1051,Z1051⟩,(R Z2591 u98 98),Z3881,Z6699⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z6885 u70 70),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1357,(R Z7731 u118 118),Z1357,Z1357⟩,(R u121 Z2943 121),(R Z5183 u120 120)⟩,⟨⟨(R Z615 u108 108),(R Z7008 u70 70),(R Z615 u108 108),(R Z615 u108 108)⟩,(R u91 Z1580 91),Z3267,(R (R Z5798 u112 112) u120 120)⟩,⟨⟨Z927,(R Z7171 u118 118),Z927,Z927⟩,Z2224,Z3642,Z6186⟩,⟨⟨Z1108,(R Z7499 u85 85),Z1108,Z1108⟩,Z2652,Z5026,(R Z6730 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R Z6908 u70 70),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,(R u27 Z1397 27),(R u121 Z2980 121),Z5331⟩,⟨⟨(R u46 Z678 46),Z7044,(R u46 Z678 46),(R u46 Z678 46)⟩,Z1641,Z3326,Z5854⟩,⟨⟨(R u91 Z973 91),(R Z7226 u85 85),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u46 Z2335 46),Z3763,Z6400⟩,⟨⟨Z1158,(R Z7567 u85 85),Z1158,Z1158⟩,(R Z2695 u120 120),Z5082,(R Z6757 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6766 u85 85),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1182,(R Z7577 u85 85),Z1182,Z1182⟩,Z2762,Z5088⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z6916 u70 70),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,(R u91 Z1424 91),(R u57 (R u27 Z3014 27) 57),Z5338⟩,⟨⟨(R u46 Z689 46),Z7052,(R u46 Z689 46),(R u46 Z689 46)⟩,Z1647,Z3372,(R Z5956 u70 70)⟩,⟨⟨Z989,(R Z7235 u118 118),Z989,Z989⟩,(R u46 Z2348 46),Z3794,(R Z6414 u85 85)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z6806 u85 85),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u8 Z1213 8),Z7634,(R u8 Z1213 8),(R u8 Z1213 8)⟩,Z2832,Z5114⟩,⟨⟨Z506,(R (R Z6956 u70 70) u118 118),Z506,Z506⟩,Z1496,(R u57 Z3112 57),Z5441⟩,⟨⟨(R u111 (R u80 Z757 80) 111),(R Z7092 u118 118),(R u111 (R u80 Z757 80) 111),(R u111 (R u80 Z757 80) 111)⟩,(R (R Z1817 u97 97) u103 103),Z3465,(R Z6046 u70 70)⟩,⟨⟨Z1029,Z7316,Z1029,Z1029⟩,(R u34 Z2547 34),Z3837,(R Z6524 u118 118)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6837,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7686 u118 118),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u57 Z2929 57),(R Z5165 u112 112)⟩,⟨⟨Z560,(R Z6981 u70 70),Z560,Z560⟩,Z1538,Z3233,Z5553⟩,⟨⟨Z830,(R Z7125 u118 118),Z830,Z830⟩,(R u46 Z2130 46),Z3598,Z6104⟩,⟨⟨Z1095,Z7352,Z1095,Z1095⟩,Z2616,Z4957,(R Z6714 u70 70)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z6892 u70 70),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1379 91),(R Z7850 u118 118),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u57 Z2948 57),(R Z5188 u120 120)⟩,⟨⟨Z640,(R (R Z7031 u70 70) u118 118),Z640,Z640⟩,(R u91 Z1591 91),Z3283,(R Z5807 u120 120)⟩,⟨⟨Z933,Z7206,Z933,Z933⟩,Z2233,Z3661,Z6280⟩,⟨⟨Z1113,(R Z7509 u118 118),Z1113,Z1113⟩,Z2662,(R Z5043 u120 120),Z6737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6775,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1194,(R Z7586 u85 85),Z1194,Z1194⟩,(R Z2776 u38 38),Z5096⟩,⟨⟨(R u65 Z437 65),(R Z6921 u70 70),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1428 91),(R u121 (R u91 Z3041 91) 121),Z5388⟩,⟨⟨(R u80 Z700 80),Z7057,(R u80 Z700 80),(R u80 Z700 80)⟩,(R u80 Z1652 80),Z3380,Z6014⟩,⟨⟨Z1005,(R Z7245 u118 118),Z1005,Z1005⟩,(R u46 (R Z2354 u38 38) 46),Z3813,(R Z6442 u85 85)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6815 u85 85) u118 118),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1229,Z7641,Z1229,Z1229⟩,(R (R (R Z2856 u103 103) u117 117) u120 120),Z5133⟩,⟨⟨Z510,(R (R Z6962 u70 70) u85 85),Z510,Z510⟩,Z1504,Z3158,Z5458⟩,⟨⟨(R u111 Z765 111),(R Z7096 u85 85),(R u111 Z765 111),(R u111 Z765 111)⟩,(R (R u100 (R Z1868 u98 98) 100) u108 108),Z3517,(R Z6058 u70 70)⟩,⟨⟨Z1036,(R Z7331 u85 85),Z1036,Z1036⟩,(R u34 Z2558 34),Z3861,(R (R Z6642 u108 108) u118 118)⟩⟩,⟨⟨⟨Z141,(R Z6865 u108 108),Z141,Z141⟩,⟨Z1345,(R Z7714 u108 108),Z1345,Z1345⟩,(R u121 Z2933 121),(R Z5176 u112 112)⟩,⟨⟨(R u80 Z592 80),(R (R Z6989 u70 70) u118 118),(R u80 Z592 80),(R u80 Z592 80)⟩,Z1548,Z3246,(R Z5691 u112 112)⟩,⟨⟨Z883,(R Z7142 u118 118),Z883,Z883⟩,(R (R (R Z2165 u98 98) u108 108) u110 110),Z3620,Z6122⟩,⟨⟨Z1100,(R Z7392 u118 118),Z1100,Z1100⟩,Z2644,Z4974,(R Z6719 u70 70)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z6899 u70 70),(R Z272 u38 38),(R Z272 u38 38)⟩,(R u91 Z1385 91),(R u57 Z2954 57),Z5192⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z7035 u70 70) u118 118),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R u91 Z1598 91),Z3294,(R Z5821 u112 112)⟩,⟨⟨(R u27 Z941 27),Z7214,(R u27 Z941 27),(R u27 Z941 27)⟩,Z2242,Z3668,Z6354⟩,⟨⟨(R (R (R Z1144 u70 70) u85 85) u118 118),(R Z7536 u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,(R Z2673 u36 36),Z5067,(R Z6745 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z6794,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R Z1198 u85 85),(R (R Z7614 u85 85) u108 108),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2806,Z5100⟩,⟨⟨Z480,(R (R Z6929 u70 70) u118 118),Z480,Z480⟩,Z1447,Z3073,Z5405⟩,⟨⟨Z724,(R Z7065 u118 118),Z724,Z724⟩,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z3394,Z6024⟩,⟨⟨Z1015,Z7263,Z1015,Z1015⟩,(R (R u111 (R (R Z2432 u103 103) u109 109) 111) u112 112),Z3821,Z6450⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6822 u108 108),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1252 u72 72) u120 120),Z7658,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,Z2863,Z5137⟩,⟨⟨(R u91 Z541 91),(R (R Z6969 u70 70) u85 85),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1510,(R u46 Z3178 46),Z5475⟩,⟨⟨(R u80 Z809 80),(R Z7105 u85 85),(R u80 Z809 80),(R u80 Z809 80)⟩,(R u37 Z1970 37),Z3539,(R (R Z6076 u70 70) u108 108)⟩,⟨⟨Z1041,Z7339,Z1041,Z1041⟩,Z2582,Z3873,Z6694⟩⟩,⟨⟨⟨(R u100 Z176 100),Z6879,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1354,Z7728,Z1354,Z1354⟩,(R u121 Z2940 121),Z5180⟩,⟨⟨(R u80 Z603 80),(R Z7005 u70 70),(R u80 Z603 80),(R u80 Z603 80)⟩,(R u27 Z1565 27),Z3259,(R Z5789 u112 112)⟩,⟨⟨Z914,(R Z7157 u108 108),Z914,Z914⟩,Z2170,Z3637,Z6156⟩,⟨⟨Z1104,(R Z7492 u85 85),Z1104,Z1104⟩,Z2648,(R Z5022 u112 112),(R Z6727 u70 70)⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z6904 u70 70) u85 85),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,(R u91 Z1391 91),(R u121 Z2976 121),(R Z5320 u112 112)⟩,⟨⟨Z671,(R Z7040 u85 85),Z671,Z671⟩,(R Z1632 u16 16),(R (R Z3315 u112 112) u120 120),(R (R Z5848 u112 112) u120 120)⟩,⟨⟨(R u91 Z967 91),(R Z7223 u85 85),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u46 (R u37 Z2284 37) 46),Z3743,(R Z6390 u118 118)⟩,⟨⟨Z1148,Z7562,Z1148,Z1148⟩,(R u100 Z2687 100),Z5074,(R Z6751 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6802,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u8 Z1204 8),(R Z7628 u85 85),(R u8 Z1204 8),(R u8 Z1204 8)⟩,Z2815,(R Z5108 u112 112)⟩,⟨⟨Z485,(R Z6947 u70 70),Z485,Z485⟩,Z1470,(R Z3099 u108 108),(R Z5424 u112 112)⟩,⟨⟨(R u80 Z752 80),Z7084,(R u80 Z752 80),(R u80 Z752 80)⟩,(R (R Z1787 u33 33) u36 36),Z3434,(R Z6032 u70 70)⟩,⟨⟨Z1022,(R Z7287 u118 118),Z1022,Z1022⟩,(R u57 Z2490 57),Z3829,(R Z6484 u118 118)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z7672 u108 108),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2874,(R Z5161 u120 120)⟩,⟨⟨(R u91 Z550 91),(R (R Z6975 u70 70) u108 108),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1524,(R (R Z3208 u110 110) u118 118),(R Z5492 u112 112)⟩,⟨⟨(R (R u80 Z826 80) u112 112),(R Z7115 u118 118),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,(R u121 Z2106 121),Z3575,(R (R Z6092 u70 70) u118 118)⟩,⟨⟨Z1063,Z7344,Z1063,Z1063⟩,(R (R Z2592 u98 98) u118 118),Z3884,(R Z6706 u118 118)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z6887 u70 70),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u27 Z1363 27),(R (R Z7779 u108 108) u118 118),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u121 Z2944 121),Z5184⟩,⟨⟨Z618,(R (R Z7018 u70 70) u108 108),Z618,Z618⟩,(R u91 Z1584 91),Z3270,(R Z5799 u112 112)⟩,⟨⟨Z929,Z7177,Z929,Z929⟩,Z2226,Z3644,Z6190⟩,⟨⟨Z1109,(R Z7500 u85 85),Z1109,Z1109⟩,Z2654,Z5027,Z6731⟩⟩,⟨⟨⟨(R u8 Z354 8),(R (R Z6910 u70 70) u108 108),(R u8 Z354 8),(R u8 Z354 8)⟩,(R u27 Z1403 27),(R u121 Z2981 121),(R Z5333 u112 112)⟩,⟨⟨Z679,(R Z7046 u108 108),Z679,Z679⟩,(R u80 Z1642 80),Z3327,(R Z5857 u120 120)⟩,⟨⟨(R u91 Z977 91),Z7227,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u46 Z2339 46),Z3776,(R Z6402 u85 85)⟩,⟨⟨Z1164,(R Z7569 u85 85),Z1164,Z1164⟩,(R u37 Z2703 37),Z5083,Z6760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17710 ok17710)
