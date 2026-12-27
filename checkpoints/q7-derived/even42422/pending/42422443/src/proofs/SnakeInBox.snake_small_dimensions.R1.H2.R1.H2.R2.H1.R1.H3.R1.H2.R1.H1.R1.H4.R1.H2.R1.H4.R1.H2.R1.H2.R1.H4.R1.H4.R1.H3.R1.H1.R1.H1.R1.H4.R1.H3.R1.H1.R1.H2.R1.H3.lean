import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s20740 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6862963500321660567580) (lf 57349) (lf 57349)) (node (lf 101716705222793) (lf 2023492) (lf 101716705222793) (lf 101716705222793)) (node (lf 6107603027) (lf 12617220156) (lf 6107603027) (lf 6107603027)) (lf 3293453)) (node (node (lf 1206988891270258698) (lf 8265006128515753967656) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 97318524526737) (lf 999873890375270408) (lf 97318524526737) (lf 97318524526737)) (node (lf 140202833862815) (lf 8781442902787499622436) (lf 140202833862815) (lf 140202833862815)) (lf 3195211)) (node (node (lf 102265185861787) (lf 9371954894725486215220) (lf 102265185861787) (lf 102265185861787)) (node (lf 12953526425) (lf 846761396367736844) (lf 12953526425) (lf 12953526425)) (lf 13429788191944845590572) (lf 3539327)) (node (node (lf 123708011454623) (lf 806222407751811080) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325179) (lf 130851414065166) (lf 17114325179) (lf 17114325179)) (lf 1693419988264583224) (lf 1135009370343440442))) (node (node (node (lf 872488965) (lf 7084360458003596869660) (lf 872488965) (lf 872488965)) (node (lf 59926672416805) (lf 1466496) (lf 59926672416805) (lf 59926672416805)) (node (lf 14967038163) (lf 14898937948) (lf 14967038163) (lf 14967038163)) (lf 3440927)) (node (node (lf 97317584773263) (lf 1144046258022760488) (lf 97317584773263) (lf 97317584773263)) (node (lf 8855301943827497287824) (lf 9127559176) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6913040483) (lf 1071946879858491428) (lf 6913040483) (lf 6913040483)) (lf 3162463)) (node (node (lf 10738704538) (lf 8412724209487914467392) (lf 10738704538) (lf 10738704538)) (node (lf 1548349) (lf 846766893925957644) (lf 1548349) (lf 1548349)) (lf 1974511) (lf 756690508969213980)) (node (node (lf 29140078370853) (lf 87968916439052) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557171361) (lf 792711605917188110) (lf 106115557171361) (lf 106115557171361)) (lf 70926889492573) (lf 1008923973939626070))) (node (node (node (lf 10134560903) (lf 9371909845535072895004) (lf 10134560903) (lf 10134560903)) (node (lf 34637904994319) (lf 135800692637732) (lf 34637904994319) (lf 34637904994319)) (node (lf 1117015867253227672) (lf 84670985830426) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3375413)) (node (node (lf 5838675991) (lf 8265096202707324796972) (lf 5838675991) (lf 5838675991)) (node (lf 1098979476296319140) (lf 792708307382304776) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 13208400242012121219110) (lf 999907975236206660) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3178861)) (node (node (lf 88521357582479) (lf 1144037459110920264) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399599773) (lf 891816085010481164) (lf 103916399599773) (lf 103916399599773)) (lf 2056371) (lf 756691608480841758)) (node (node (lf 8412526040113757855876) (lf 806232303759261710) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 10335649818) (lf 1630279) (lf 1630279)) (lf 140203773386943) (lf 1135043455203901560))) (node (node (node (lf 9740205152083657170950) (lf 9150359766565317345310) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12819226767) (lf 16576774236) (lf 12819226767) (lf 12819226767)) (node (lf 68725718556701) (lf 999887084515262496) (lf 68725718556701) (lf 68725718556701)) (lf 3408193)) (node (node (lf 88520954929289) (lf 1135002771931070510) (lf 88520954929289) (lf 88520954929289)) (node (lf 1368215) (lf 9529573388) (lf 1368215) (lf 1368215)) (node (lf 16712081577) (lf 1071965570348187718) (lf 16712081577) (lf 16712081577)) (lf 3375481)) (node (node (lf 8191210140627843072142) (lf 9150612004428334268512) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298010295745849426076) (lf 8590688268) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 16980549845) (lf 864785696119324716)) (node (node (lf 26940786647049) (lf 98415821193230) (lf 26940786647049) (lf 26940786647049)) (node (lf 647179) (lf 108862657576996) (lf 647179) (lf 647179)) (lf 14167680482238421467232) (lf 9372062965723380514840)))) (node (node (node (node (lf 286727) (lf 9150359765465805717532) (lf 286727) (lf 286727)) (node (lf 6789194545579406164104) (lf 2023516) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14430134419) (lf 12617515068) (lf 14430134419) (lf 14430134419)) (lf 3244303)) (node (node (lf 9961593105863866925062) (lf 1026913080728682536) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 106114751783057) (lf 78074452492296) (lf 106114751783057) (lf 106114751783057)) (node (lf 139653010940062) (lf 90167201792036) (lf 139653010940062) (lf 139653010940062)) (lf 3342675)) (node (node (lf 18143888236557) (lf 9150593969139103825978) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622809) (lf 999883785980035084) (lf 16711622809) (lf 16711622809)) (lf 69826438291503) (lf 92368640958504)) (node (node (lf 8264866511433774596240) (lf 806234502379896840) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 9371810785588751483038) (lf 693632415188598798) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 8523849851) (lf 1135012668878323776))) (node (node (node (lf 4630618117) (lf 9297996768450533867548) (lf 4630618117) (lf 4630618117)) (node (lf 33538124849165) (lf 738678303241830432) (lf 33538124849165) (lf 33538124849165)) (node (lf 14967038103) (lf 14899052638) (lf 14967038103) (lf 14967038103)) (lf 3457315)) (node (node (lf 10805715081) (lf 6862999537914772619308) (lf 10805715081) (lf 10805715081)) (node (lf 417827) (lf 9127854088) (lf 417827) (lf 417827)) (node (lf 126459139874978) (lf 999895880608284720) (lf 126459139874978) (lf 126459139874978)) (lf 3318163)) (node (node (lf 1302559) (lf 9298167925027583557696) (lf 1302559) (lf 1302559)) (node (lf 33539064504365) (lf 999889283538255884) (lf 33539064504365) (lf 33539064504365)) (lf 1007699) (lf 837755302262030364)) (node (node (lf 88255274378863047984037892) (lf 108863664209932) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 869299194305118368) (lf 78071500144654) (lf 869299194305118368) (lf 869299194305118368)) (lf 68726792364093) (lf 1144031962760986710))) (node (node (node (lf 11208351879) (lf 9371954881531346681884) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 12013240388) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6241869907) (lf 1071941381092376602) (lf 6241869907) (lf 6241869907)) (lf 3408183)) (node (node (lf 10671562903) (lf 9150548925446248644652) (lf 10671562903) (lf 10671562903)) (node (lf 93696104730989123072213014) (lf 846751502910849032) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16040911047) (lf 130849266434116) (lf 16040911047) (lf 16040911047)) (lf 3309933)) (node (node (lf 122608365609119) (lf 139654083887176) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557138589) (lf 122052099473420) (lf 106115557138589) (lf 106115557138589)) (lf 8121131109) (lf 1116979578671136798)) (node (node (lf 6912598055) (lf 738668412200583182) (lf 6912598055) (lf 6912598055)) (node (lf 98531217821732469624815622) (lf 96767761055776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1148553160883421374) (lf 1080969473886257176))) (node (node (node (lf 92919001391241) (lf 131951999123486) (lf 92919001391241) (lf 92919001391241)) (node (lf 131404458745999) (lf 1071978769118249054) (lf 131404458745999) (lf 131404458745999)) (node (lf 12839492372788973043740) (lf 891800693324169248) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3178821)) (node (node (lf 10805780617) (lf 1080987067548958766) (lf 10805780617) (lf 10805780617)) (node (lf 8120639541) (lf 10737680396) (lf 8120639541) (lf 8120639541)) (node (lf 136354878750888) (lf 130849266565212) (lf 136354878750888) (lf 136354878750888)) (lf 3473785)) (node (node (lf 53330676293663) (lf 1144046261780856928) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592287) (lf 8590819340) (lf 4362592287) (lf 4362592287)) (lf 16443416757) (lf 1008900884195442732)) (node (node (lf 10920724715757726105608) (lf 12013797408) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 6375989319) (lf 130852890460196) (lf 6375989319) (lf 6375989319)) (lf 3252619) (lf 7895918118056491204636)))) (node (node (node (node (lf 1106053) (lf 8264925057125391384604) (lf 1106053) (lf 1106053)) (node (lf 102266259734690) (lf 1466476) (lf 102266259734690) (lf 102266259734690)) (node (lf 64327672045637) (lf 884804) (lf 64327672045637) (lf 64327672045637)) (lf 3391763)) (node (node (lf 783713206245908614) (lf 8412724196293774934056) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 132504104607917) (lf 639585921125171208) (lf 132504104607917) (lf 132504104607917)) (node (lf 70925010329693) (lf 891802894763343908) (lf 70925010329693) (lf 70925010329693)) (lf 3408215)) (node (node (lf 51129237069837) (lf 1135012667535720512) (lf 51129237069837) (lf 51129237069837)) (node (lf 94905178124558541550665754) (lf 846764694902669324) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 13503584176538449985582) (lf 702645114417414168)) (node (node (lf 1335331) (lf 98415418245128) (lf 1335331) (lf 1335331)) (node (lf 70922862567457) (lf 6936696425724523053070) (lf 70922862567457) (lf 70922862567457)) (lf 8523833435) (lf 16107307080))) (node (node (node (lf 1105927) (lf 9298023790048298139676) (lf 1105927) (lf 1105927)) (node (lf 11879686309) (lf 891811143248035872) (lf 11879686309) (lf 11879686309)) (node (lf 16711950551) (lf 1048684) (lf 16711950551) (lf 16711950551)) (lf 3375401)) (node (node (lf 1812127763) (lf 7822257251347178405932) (lf 1812127763) (lf 1812127763)) (node (lf 1466531) (lf 6051252706886319079432) (lf 1466531) (lf 1466531)) (node (lf 64328745918533) (lf 96764271755312) (lf 64328745918533) (lf 64328745918533)) (lf 3391845)) (node (node (lf 52229017165839) (lf 1135039060378615872) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221977645) (lf 96761587040268) (lf 35738221977645) (lf 35738221977645)) (lf 2056437) (lf 963856091828633628)) (node (node (lf 125905424130181) (lf 122057803939852) (lf 125905424130181) (lf 125905424130181)) (node (lf 565315) (lf 87971265249306) (lf 565315) (lf 565315)) (lf 16980590836) (lf 1135030261064368224))) (node (node (node (lf 1122313) (lf 1135039057962696732) (lf 1122313) (lf 1122313)) (node (lf 16040468655) (lf 130853897093188) (lf 16040468655) (lf 16040468655)) (node (lf 53332555817045) (lf 738678305993293856) (lf 53332555817045) (lf 53332555817045)) (lf 3522871)) (node (node (lf 10671546503) (lf 1135039059036438572) (lf 10671546503) (lf 10671546503)) (node (lf 1515671) (lf 74774039199752) (lf 1515671) (lf 1515671)) (node (lf 9076870067985174806694) (lf 122054381387844) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309935)) (node (node (lf 122606218076303) (lf 8412724220483030745172) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472861) (lf 108857825738764) (lf 139101174472861) (lf 139101174472861)) (lf 8389566549) (lf 837761899331797032)) (node (node (lf 15503515811) (lf 98415820701710) (lf 15503515811) (lf 15503515811)) (node (lf 15436669062) (lf 10738171936) (lf 15436669062) (lf 15436669062)) (lf 70927023841345) (lf 1080987066072563736))) (node (node (node (lf 756688309476966532) (lf 9371954882630858309662) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 35737416622125) (lf 12013535340) (lf 35737416622125) (lf 35737416622125)) (node (lf 69825498701911) (lf 87968178733088) (lf 69825498701911) (lf 69825498701911)) (lf 3342661)) (node (node (lf 1269787) (lf 9298185929530488422446) (lf 1269787) (lf 1269787)) (node (lf 3825541145) (lf 557068) (lf 3825541145) (lf 3825541145)) (lf 7315742819) (lf 3375485)) (node (node (lf 53330676293657) (lf 9298276031209849946212) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341883) (lf 90169483231246) (lf 8523341883) (lf 8523341883)) (lf 974935) (lf 1135001673762045996)) (node (node (lf 97318121824393) (lf 11006828580) (lf 97318121824393) (lf 97318121824393)) (node (lf 6375989263) (lf 108863462883376) (lf 6375989263) (lf 6375989263)) (lf 3178761) (lf 6346436651858344083484)))) (node (node (node (node (lf 1335431) (lf 9150368772665060474908) (lf 1335431) (lf 1335431)) (node (lf 12483674274) (lf 15973376110) (lf 12483674274) (lf 12483674274)) (node (lf 1761367) (lf 122059079008326) (lf 1761367) (lf 1761367)) (lf 3195163)) (node (node (lf 95668115988614) (lf 9371954888128416448552) (lf 95668115988614) (lf 95668115988614)) (node (lf 7084346957107568115856) (lf 96766150443016) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1843423) (lf 90168544165924) (lf 1843423) (lf 1843423)) (lf 3195229)) (node (node (lf 51131384602653) (lf 9371900858127027437632) (lf 51131384602653) (lf 51131384602653)) (node (lf 16845873339) (lf 87968178241548) (lf 16845873339) (lf 16845873339)) (lf 131957436235950) (lf 1116976280136253464)) (node (node (lf 15235063971) (lf 98415418540040) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268288241696) (lf 738668410388643854) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 17114816699) (lf 1008922874427998292))) (node (node (node (lf 4764803079) (lf 1080980469271134236) (lf 4764803079) (lf 4764803079)) (node (lf 103365905588388) (lf 135800424333344) (lf 103365905588388) (lf 103365905588388)) (node (lf 16711852185) (lf 738675009874329626) (lf 16711852185) (lf 16711852185)) (lf 3211569)) (node (node (lf 14161207443) (lf 9371783753541599313964) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447589) (lf 7305649318299359805448) (lf 103916265447589) (lf 103916265447589)) (node (lf 15369789605) (lf 1071953475720282160) (lf 15369789605) (lf 15369789605)) (lf 3359079)) (node (node (lf 86441664369572614550798358) (lf 9372081002112122585152) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115557187765) (lf 96764271394828) (lf 106115557187765) (lf 106115557187765)) (lf 2056439) (lf 131951865495580)) (node (node (lf 8412526040113757855906) (lf 12013535244) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 55531042054213) (lf 10335322138) (lf 55531042054213) (lf 55531042054213)) (lf 2089087) (lf 1135032460087623780))) (node (node (node (lf 40134926082057) (lf 9372080982320913285148) (lf 40134926082057) (lf 40134926082057)) (node (lf 131404458762415) (lf 999907980940656710) (lf 131404458762415) (lf 131404458762415)) (node (lf 51133398294557) (lf 792721502595579936) (lf 51133398294557) (lf 51133398294557)) (lf 3473723)) (node (node (lf 1253401) (lf 9372080991117006307372) (lf 1253401) (lf 1253401)) (node (lf 1466519) (lf 8781650052977196253192) (lf 1466519) (lf 1466519)) (node (lf 16175128745) (lf 108858899660870) (lf 16175128745) (lf 16175128745)) (lf 3391859)) (node (node (lf 7010483411371519295630) (lf 9298185950421209350228) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 7084401006900703232156) (lf 108860241657868) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 16980582645) (lf 1116985076229275688)) (node (node (lf 8486285992611741450374) (lf 999897533097164814) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 180324806475844) (lf 10738466848) (lf 180324806475844) (lf 180324806475844)) (lf 70926889590881) (lf 1117024659184746520))) (node (node (node (lf 122891) (lf 9297933724652820332584) (lf 122891) (lf 122891)) (node (lf 1369129474381430828) (lf 720650709317550088) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 105785658228184424664186958) (lf 6936768495413189017636) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3342663)) (node (node (lf 85232590957988797898440714) (lf 9298023803242437673012) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416622761) (lf 884748) (lf 12416622761) (lf 12416622761)) (lf 68726792429613) (lf 3359103)) (node (node (lf 88521357631641) (lf 1144050660901109880) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575599) (lf 108861181181966) (lf 12953575599) (lf 12953575599)) (lf 2023639) (lf 1008905282241953844)) (node (node (lf 11879653541) (lf 12617932860) (lf 11879653541) (lf 11879653541)) (node (lf 1974417) (lf 130853695766576) (lf 1974417) (lf 1974417)) (lf 3178765) (lf 8412471988117571960860))))) (node (node (node (node (node (lf 155653) (lf 7822194192156302082076) (lf 155653) (lf 155653)) (node (lf 12416589993) (lf 13288128563) (lf 12416589993) (lf 12416589993)) (node (lf 5704933395) (lf 122058407919676) (lf 5704933395) (lf 5704933395)) (lf 3326221)) (node (node (lf 9887652997285959254020) (lf 1080969474959999016) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 106114751783081) (lf 74774038544392) (lf 106114751783081) (lf 106114751783081)) (node (lf 140202699579551) (lf 846766897147379748) (lf 140202699579551) (lf 140202699579551)) (lf 3260747)) (node (node (lf 102265051635858) (lf 8265006138411358617658) (lf 102265051635858) (lf 102265051635858)) (node (lf 16711688377) (lf 84666958954508) (lf 16711688377) (lf 16711688377)) (lf 1639378441399468076) (lf 3178881)) (node (node (lf 106113677893785) (lf 9127223304) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819226783) (lf 9530507278) (lf 12819226783) (lf 12819226783)) (lf 1693423836756623416) (lf 1008911879311720512))) (node (node (node (lf 2483101701) (lf 9297969746852769595420) (lf 2483101701) (lf 2483101701)) (node (lf 33538393350157) (lf 1048695) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134471) (lf 884828) (lf 14430134471) (lf 14430134471)) (lf 3211553)) (node (node (lf 10805715087) (lf 9298275998224501112872) (lf 10805715087) (lf 10805715087)) (node (lf 8855301943827363070096) (lf 122054918258696) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 7181475939) (lf 846773494217146416) (lf 7181475939) (lf 7181475939)) (lf 3211615)) (node (node (lf 103364831715482) (lf 8486511185782886891584) (lf 103364831715482) (lf 103364831715482)) (node (lf 35738222026805) (lf 90164517175308) (lf 35738222026805) (lf 35738222026805)) (lf 16175194289) (lf 774704907478728732)) (node (node (lf 55528357437477) (lf 98417296834572) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557105825) (lf 8191147080333092323342) (lf 106115557105825) (lf 106115557105825)) (lf 70926889492541) (lf 1026938372449140822))) (node (node (node (lf 11208302727) (lf 1080987066340999196) (lf 11208302727) (lf 11208302727)) (node (lf 61027123601455) (lf 1071955128611618852) (lf 61027123601455) (lf 61027123601455)) (node (lf 136354475983000) (lf 999883785980575770) (lf 136354475983000) (lf 136354475983000)) (lf 3391797)) (node (node (lf 2080563219) (lf 9150539918246993887276) (lf 2080563219) (lf 2080563219)) (node (lf 516153) (lf 8191147077034557440008) (lf 516153) (lf 516153)) (node (lf 13208400238163494748198) (lf 108860241657924) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3195245)) (node (node (lf 122606352326807) (lf 131956831207496) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100906021037) (lf 103360267517964) (lf 139100906021037) (lf 139100906021037)) (lf 1859763) (lf 774706006990356510)) (node (node (lf 1368103) (lf 720654013691068430) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848834) (lf 130852219371546) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1148555360443678942) (lf 1144050654458658936))) (node (node (node (lf 9740205152083657170948) (lf 9297933719155262193694) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16040583343) (lf 130853897093212) (lf 16040583343) (lf 16040583343)) (node (lf 12839492374438441861204) (lf 87968178536480) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3440961)) (node (node (lf 10805780631) (lf 8265096203806836424750) (lf 10805780631) (lf 10805780631)) (node (lf 2023591) (lf 78069889089548) (lf 2023591) (lf 2023591)) (node (lf 136355549855972) (lf 108860241969222) (lf 136355549855972) (lf 136355549855972)) (lf 3408249)) (node (node (lf 1318945) (lf 9298185957018279116896) (lf 1318945) (lf 1318945)) (node (lf 9298023808193998979228) (lf 122053039210508) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16980549813) (lf 94567664255020)) (node (node (lf 31339370061833) (lf 78073916481550) (lf 31339370061833) (lf 31339370061833)) (node (lf 745539) (lf 11006607396) (lf 745539) (lf 745539)) (lf 14167680481138641207360) (lf 9372080980121890029592)))) (node (node (node (node (lf 548871) (lf 9297933718055750565916) (lf 548871) (lf 548871)) (node (lf 11745468579) (lf 14899634270) (lf 11745468579) (lf 11745468579)) (node (lf 117661972979858) (lf 13288128580) (lf 117661972979858) (lf 117661972979858)) (lf 3260687)) (node (node (lf 9961593105864873598986) (lf 131952670212136) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 132504104607919) (lf 5682236760618164142088) (lf 132504104607919) (lf 132504104607919)) (node (lf 1144037465621446814) (lf 90168543969316) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3391829)) (node (node (lf 33537319477275) (lf 9150611983537613340730) (lf 33537319477275) (lf 33537319477275)) (node (lf 1531963) (lf 84670985486348) (lf 1531963) (lf 1531963)) (lf 13503584176538450182222) (lf 139646433034251)) (node (node (lf 8265006124671624773776) (lf 1112479277041090568) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1581121) (lf 8781343811501069385742) (lf 1581121) (lf 1581121)) (lf 8389615723) (lf 1144019868133081152))) (node (node (node (lf 4630814725) (lf 8265006121918684200988) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723173) (lf 806234503990509600) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430036119) (lf 130856782774366) (lf 14430036119) (lf 14430036119)) (lf 3522851)) (node (node (lf 11879456905) (lf 7084360466799689891884) (lf 11879456905) (lf 11879456905)) (node (lf 417811) (lf 6051225685288554807304) (lf 417811) (lf 417811)) (node (lf 1876069) (lf 96764271558704) (lf 1876069) (lf 1876069)) (lf 3342687)) (node (node (lf 18144022454287) (lf 9371954901322555981888) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860085) (lf 90167201529868) (lf 68723570860085) (lf 68723570860085)) (lf 811091) (lf 864776900026302492)) (node (node (lf 88255274414894044227608580) (lf 135802974158860) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 869299194305052832) (lf 891790797719519246) (lf 869299194305052832) (lf 869299194305052832)) (lf 114852675792889672658419772) (lf 1026943870007279712))) (node (node (node (lf 13355835527) (lf 9150611967044938924060) (lf 13355835527) (lf 13355835527)) (node (lf 11879702695) (lf 16576643140) (lf 11879702695) (lf 11879702695)) (node (lf 8255152219) (lf 84670986158106) (lf 8255152219) (lf 8255152219)) (lf 3424567)) (node (node (lf 10268893319) (lf 9150593961442522431532) (lf 10268893319) (lf 10268893319)) (node (lf 1515699) (lf 8781496930589865377800) (lf 1515699) (lf 1515699)) (node (lf 16040911015) (lf 8590688324) (lf 16040911015) (lf 16040911015)) (lf 3342701)) (node (node (lf 87421577519247) (lf 1135043453861691464) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472885) (lf 7248314380) (lf 139101174472885) (lf 139101174472885)) (lf 8121131093) (lf 1134993977180651550)) (node (node (lf 11342766243) (lf 846754799298174990) (lf 11342766243) (lf 11342766243)) (node (lf 98531217821735768159698950) (lf 103364830920736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9408965512754617893054) (lf 9298023787849274884120))) (node (node (node (lf 6198790635083801870468) (lf 1144001175227007006) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8781505959783715618958) (lf 122057804218462) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12839492374438441811996) (lf 891800694397911072) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3195205)) (node (node (lf 12416458905) (lf 9150593962542034059310) (lf 12416458905) (lf 12416458905)) (node (lf 4362543145) (lf 11006148620) (lf 4362543145) (lf 4362543145)) (node (lf 136355549855912) (lf 8590819420) (lf 136355549855912) (lf 136355549855912)) (lf 3539321)) (node (node (lf 35736342732825) (lf 9298276029010826690656) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523358271) (lf 130850474541068) (lf 8523358271) (lf 8523358271)) (lf 991351) (lf 1026915282704957484)) (node (node (lf 10920724719606218145800) (lf 10738393120) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7449731143) (lf 11006902308) (lf 7449731143) (lf 7449731143)) (lf 3416479) (lf 8264852999531353325596)))) (node (node (node (node (lf 1204357) (lf 8412499009715336232988) (lf 1204357) (lf 1204357)) (node (lf 11678351522) (lf 974956) (lf 11678351522) (lf 11678351522)) (node (lf 12544308438262509879364) (lf 15972810820) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3490067)) (node (node (lf 86871083442310) (lf 1080987067146305576) (lf 86871083442310) (lf 86871083442310)) (node (lf 106114751733905) (lf 84671522357256) (lf 106114751733905) (lf 106114751733905)) (node (lf 53332690051105) (lf 999889283538714660) (lf 53332690051105) (lf 53332690051105)) (lf 3424599)) (node (node (lf 51131384569883) (lf 1144019866924679232) (lf 51131384569883) (lf 51131384569883)) (node (lf 11585104750433446281242) (lf 87965493886988) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 13503584176538181550126) (lf 756688309945958424)) (node (node (lf 10699552943005363372067) (lf 135798813589512) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 35737953509409) (lf 720654011879129102) (lf 35737953509409) (lf 35737953509409)) (lf 8523833403) (lf 136349106503752))) (node (node (node (lf 1006706695) (lf 9371810766343270563868) (lf 1006706695) (lf 1006706695)) (node (lf 12685025453) (lf 98417028857888) (lf 12685025453) (lf 12685025453)) (node (lf 15101255833) (lf 15972958318) (lf 15101255833) (lf 15101255833)) (lf 3457321)) (node (node (lf 5570224147) (lf 1080966176693501996) (lf 5570224147) (lf 5570224147)) (node (lf 1466515) (lf 720650711733633032) (lf 1466515) (lf 1466515)) (node (lf 59930162274341) (lf 1071953475720151088) (lf 59930162274341) (lf 59930162274341)) (lf 3424613)) (node (node (lf 52231030448159) (lf 1144046259633373248) (lf 52231030448159) (lf 52231030448159)) (node (lf 68723839311925) (lf 891809487940616204) (lf 68723839311925) (lf 68723839311925)) (lf 2007267) (lf 1008892088102420508)) (node (node (lf 125906229502117) (lf 12013371404) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 90170288537626) (lf 581699) (lf 581699)) (lf 16980590780) (lf 1144037460319125600))) (node (node (node (lf 22541666164743) (lf 1144046257217454108) (lf 22541666164743) (lf 22541666164743)) (node (lf 97318524477583) (lf 12013535300) (lf 97318524477583) (lf 97318524477583)) (node (lf 68725987057755) (lf 8191093047033168429088) (lf 68725987057755) (lf 68725987057755)) (lf 3359035)) (node (node (lf 14429708439) (lf 1144046258291195948) (lf 14429708439) (lf 14429708439)) (node (lf 2023609) (lf 1071931485487595528) (lf 2023609) (lf 2023609)) (node (lf 16175128805) (lf 8590819396) (lf 16175128805) (lf 16175128805)) (lf 3342703)) (node (node (lf 122608365592731) (lf 9298167936022699835476) (lf 122608365592731) (lf 122608365592731)) (node (lf 103915996946589) (lf 999907975236206604) (lf 103915996946589) (lf 103915996946589)) (lf 8389566517) (lf 92368640999464)) (node (node (lf 11745419399) (lf 891811142040076302) (lf 11745419399) (lf 11745419399)) (node (lf 126458200121478) (lf 122056528871456) (lf 126458200121478) (lf 126458200121478)) (lf 70927023808609) (lf 9150593950447406153752))) (node (node (node (lf 756688309946753158) (lf 6862963506918730334248) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 35737416622121) (lf 130853897240686) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332690001951) (lf 1071944679627128864) (lf 53332690001951) (lf 53332690001951)) (lf 3162439)) (node (node (lf 32437673631771) (lf 9298276001523035996206) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639529) (lf 13288128524) (lf 8120639529) (lf 8120639529)) (lf 8255283307) (lf 3391869)) (node (node (lf 10625612834976808796184) (lf 9372063007504822370404) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4228243487) (lf 96766553096206) (lf 4228243487) (lf 4228243487)) (lf 2040055) (lf 1144008873016803372)) (node (node (lf 11879653543) (lf 11811577904) (lf 11879653543) (lf 11879653543)) (node (lf 7449731087) (lf 11811913776) (lf 7449731087) (lf 7449731087)) (lf 3211529) (lf 6420223628153316507676)))) (node (node (node (node (lf 1335443) (lf 9297942725255005323292) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 15972884590) (lf 1417261) (lf 1417261)) (node (lf 52232641470535) (lf 13288439878) (lf 52232641470535) (lf 52232641470535)) (lf 3277083)) (node (node (lf 88520417992841) (lf 9298185926231953539112) (lf 88520417992841) (lf 88520417992841)) (node (lf 8855301943827497320616) (lf 103363220307976) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15101321377) (lf 999889284478255140) (lf 15101321377) (lf 15101321377)) (lf 3277149)) (node (node (lf 51131384569869) (lf 8265105220901695832128) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819325083) (lf 1071944679626637324) (lf 12819325083) (lf 12819325083)) (lf 139654084812974) (lf 1134990678645768216)) (node (node (lf 1368227) (lf 1466380) (lf 1368227) (lf 1368227)) (node (lf 106115691421873) (lf 8191093037137563779086) (lf 106115691421873) (lf 106115691421873)) (lf 2072701) (lf 1026937272937513044))) (node (node (node (lf 1543626759) (lf 9150539909450900865052) (lf 1543626759) (lf 1543626759)) (node (lf 1433647) (lf 1071955128343183392) (lf 1433647) (lf 1433647)) (node (lf 16711950489) (lf 792718201376342042) (lf 16711950489) (lf 16711950489)) (lf 3244337)) (node (node (lf 945853788618670227) (lf 9298023798844391161900) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 134702591025317) (lf 8781388844198808289288) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443547813) (lf 103360267583548) (lf 16443547813) (lf 16443547813)) (lf 3408231)) (node (node (lf 86441664369572064459407374) (lf 131956428505160) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115557187757) (lf 1071953475719790604) (lf 106115557187757) (lf 106115557187757)) (lf 2023651) (lf 1116978479159509020)) (node (node (lf 8412490009117514285188) (lf 12013649934) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953868501719538221060) (lf 108861986488346) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 70927023726687) (lf 136355549151352))) (node (node (node (lf 9740061028098481635332) (lf 6346436652957855711262) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131403519221903) (lf 108863664685126) (lf 131403519221903) (lf 131403519221903)) (node (lf 68725987057749) (lf 8781442900588476366880) (lf 68725987057749) (lf 68725987057749)) (lf 3522875)) (node (node (lf 18143619768329) (lf 8412553062806469427246) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564839) (lf 1071931485487726600) (lf 1564839) (lf 1564839)) (node (lf 16711999657) (lf 1071965570348056646) (lf 16711999657) (lf 16711999657)) (lf 3424627)) (node (node (lf 8191075032088930599054) (lf 1135039061720793172) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298023808194401697964) (lf 122052099670028) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 16712114405) (lf 1134999474738790440)) (node (node (lf 1384489) (lf 999877190588547086) (lf 1384489) (lf 1384489)) (node (lf 647235) (lf 96768029491236) (lf 647235) (lf 647235)) (lf 70926889590849) (lf 1135039057694261272))) (node (node (node (lf 221195) (lf 9371720700947792756776) (lf 221195) (lf 221195)) (node (lf 1369129474381430824) (lf 792708304429219848) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 105784551419033653416149022) (lf 792723700545093668) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375433)) (node (node (lf 102815008792731) (lf 131953475518516) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622745) (lf 15972810764) (lf 12416622745) (lf 12416622745)) (lf 1639378441399517284) (lf 3383707)) (node (node (lf 106113677910173) (lf 1144052859924365436) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575583) (lf 9530212366) (lf 12953575583) (lf 12953575583)) (lf 2039929) (lf 1008908580776837178)) (node (node (lf 101716168319113) (lf 557107) (lf 101716168319113) (lf 101716168319113)) (node (lf 16175079569) (lf 11812208688) (lf 16175079569) (lf 16175079569)) (lf 3195149) (lf 1080956280014962716))))) (node (node (node (node (node (lf 286725) (lf 8264916049926136627228) (lf 286725) (lf 286725)) (node (lf 11879653513) (lf 13288529990) (lf 11879653513) (lf 11879653513)) (node (lf 102157552558725185994768402) (lf 12617351228) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3162383)) (node (node (lf 1171471) (lf 9298023796645367906344) (lf 1171471) (lf 1171471)) (node (lf 97318524493969) (lf 1071931485486940168) (lf 97318524493969) (lf 97318524493969)) (node (lf 139653010940118) (lf 90166128050212) (lf 139653010940118) (lf 139653010940118)) (lf 3293515)) (node (node (lf 102265185853586) (lf 9298023806540972556346) (lf 102265185853586) (lf 102265185853586)) (node (lf 12416524441) (lf 891797393312530444) (lf 12416524441) (lf 12416524441)) (lf 1957999) (lf 3309953)) (node (node (lf 106113677861009) (lf 9127780360) (lf 106113677861009) (lf 106113677861009)) (node (lf 17114325167) (lf 693632412504244238) (lf 17114325167) (lf 17114325167)) (lf 2040053) (lf 131954281414720))) (node (node (node (lf 4630585349) (lf 7084387479601361141788) (lf 4630585349) (lf 4630585349)) (node (lf 59927477755949) (lf 2023552) (lf 59927477755949) (lf 59927477755949)) (node (lf 14430134423) (lf 15972810844) (lf 14430134423) (lf 14430134423)) (lf 3277089)) (node (node (lf 11879456911) (lf 9372062974519473537064) (lf 11879456911) (lf 11879456911)) (node (lf 434227) (lf 9127690248) (lf 434227) (lf 434227)) (node (lf 6778806307) (lf 891809487940780080) (lf 6778806307) (lf 6778806307)) (lf 3277151)) (node (node (lf 12617752730) (lf 1080987068756918336) (lf 12617752730) (lf 12617752730)) (node (lf 35738222026797) (lf 891802890870751244) (lf 35738222026797) (lf 35738222026797)) (lf 16175194289) (lf 783712106733486108)) (node (node (lf 88253503491431971867082756) (lf 12013043724) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115288670369) (lf 846754799835119630) (lf 106115288670369) (lf 106115288670369)) (lf 70926889361469) (lf 1117010364996714582))) (node (node (node (lf 13355786375) (lf 9150593952646429409308) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060943) (lf 98417297588260) (lf 61026184060943) (lf 61026184060943)) (node (lf 136354475966616) (lf 84670986027034) (lf 136354475966616) (lf 136354475966616)) (lf 3424565)) (node (node (lf 5838725143) (lf 9298113870836938735660) (lf 5838725143) (lf 5838725143)) (node (lf 466967) (lf 792708308456046600) (lf 466967) (lf 466967)) (node (lf 16040911075) (lf 122052099670084) (lf 16040911075) (lf 16040911075)) (lf 3244397)) (node (node (lf 105014166282383) (lf 136355548954696) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021021) (lf 108856349327372) (lf 139100906021021) (lf 139100906021021)) (lf 9224480056518695862450) (lf 963857191340261406)) (node (node (lf 3154452519) (lf 738668407637180430) (lf 3154452519) (lf 3154452519)) (node (lf 98530627489893313900199942) (lf 10335813658) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1148555360443678910) (lf 1144052853481914492))) (node (node (node (lf 84122371432583) (lf 9371720695450234617886) (lf 84122371432583) (lf 84122371432583)) (node (lf 16040452239) (lf 12013535324) (lf 16040452239) (lf 16040452239)) (node (lf 12839366271999406669852) (lf 1071944679626932256) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3522881)) (node (node (lf 10268893321) (lf 9298113871936450363438) (lf 10268893321) (lf 10268893321)) (node (lf 9076653869361316282518) (lf 78071499702284) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117024664420122792) (lf 122053039210588) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3424633)) (node (node (lf 53328528793629) (lf 1117024664016584800) (lf 53328528793629) (lf 53328528793629)) (node (lf 1564735) (lf 1071978764487606284) (lf 1564735) (lf 1564735)) (lf 16443547861) (lf 954857688666898476)) (node (node (lf 89462576903014139050622984) (lf 16577151002) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 876635) (lf 122056797306916) (lf 876635) (lf 876635)) (lf 3162371) (lf 6641539521041959993372)))) (node (node (node (node (lf 548883) (lf 9371720694350722990108) (lf 548883) (lf 548883)) (node (lf 12550791341) (lf 16577708126) (lf 12550791341) (lf 12550791341)) (node (lf 1744981) (lf 753732) (lf 1744981) (lf 1744981)) (lf 3293455)) (node (node (lf 81605370723245044522893318) (lf 8265096200508301541416) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 97318390276241) (lf 6051171642093026263048) (lf 97318390276241) (lf 97318390276241)) (node (lf 139652943757470) (lf 891802892347424804) (lf 139652943757470) (lf 139652943757470)) (lf 3424597)) (node (node (lf 51129505521691) (lf 1008911876090298432) (lf 51129505521691) (lf 51129505521691)) (node (lf 11584834534455804051482) (lf 738678302235164684) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 13503584176538450182190) (lf 1144037459110920203)) (node (node (lf 8265006124671624741008) (lf 891787497708085256) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738356162593) (lf 693632416530776078) (lf 35738356162593) (lf 35738356162593)) (lf 8389615707) (lf 123154966773832))) (node (node (node (lf 11074084997) (lf 1080969474154692636) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 738678307805233184) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076798001593970114710) (lf 14899216478) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227941)) (node (node (lf 11879587985) (lf 9297969755648862617644) (lf 11879587985) (lf 11879587985)) (node (lf 1482931) (lf 693629113969360904) (lf 1482931) (lf 1482931)) (node (lf 59930162520133) (lf 891809489417191472) (lf 59930162520133) (lf 59930162520133)) (lf 3514795)) (node (node (lf 52229017165851) (lf 1080989267780206656) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570860077) (lf 90168543707148) (lf 68723570860077) (lf 68723570860077)) (lf 111830139851395718072385586) (lf 85771571232796)) (node (node (lf 99517413531813) (lf 12013240332) (lf 99517413531813) (lf 99517413531813)) (node (lf 869299194036617376) (lf 78072574083086) (lf 869299194036617376) (lf 869299194036617376)) (lf 114852675792889672658288700) (lf 1035951069262037088))) (node (node (node (lf 13355901063) (lf 9298185919634883772444) (lf 13355901063) (lf 13355901063)) (node (lf 12819243183) (lf 122057803939908) (lf 12819243183) (lf 12819243183)) (node (lf 6241869851) (lf 738678304382681120) (lf 6241869851) (lf 6241869851)) (lf 3473719)) (node (node (lf 10671546515) (lf 9298167914032467279916) (lf 10671546515) (lf 10671546515)) (node (lf 1564857) (lf 891787500258377736) (lf 1564857) (lf 1564857)) (node (lf 15503777959) (lf 122053039210564) (lf 15503777959) (lf 15503777959)) (lf 3211631)) (node (node (lf 122606218076311) (lf 1144050653250650184) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557073053) (lf 130849266237452) (lf 106115557073053) (lf 106115557073053)) (lf 8121131061) (lf 1144001176435408926)) (node (node (lf 11745435815) (lf 846754803257671694) (lf 11745435815) (lf 11745435815)) (node (lf 15436792007) (lf 10737975328) (lf 15436792007) (lf 15436792007)) (lf 70927023841401) (lf 9371810764144247308312))) (node (node (node (lf 684626317392527492) (lf 9150593953745941037086) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1450033) (lf 135804585246814) (lf 1450033) (lf 1450033)) (node (lf 1826911) (lf 8781541979780278698016) (lf 1826911) (lf 1826911)) (lf 3227973)) (node (node (lf 12416393353) (lf 9298167915131978907694) (lf 12416393353) (lf 12416393353)) (node (lf 4362543129) (lf 11811553292) (lf 4362543129) (lf 4362543129)) (node (lf 136355549839528) (lf 130850474541148) (lf 136355549839528) (lf 136355549839528)) (lf 3187075)) (node (node (lf 53328528777241) (lf 9372063005305799114848) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228341807) (lf 84671925010446) (lf 4228341807) (lf 4228341807)) (lf 1040503) (lf 131952939237420)) (node (node (lf 92919941079177) (lf 16577200160) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302181903) (lf 103365904662576) (lf 5302181903) (lf 5302181903)) (lf 3547567) (lf 9297870667660967264284)))) (node (node (node (node (lf 1335429) (lf 8486285986010308657180) (lf 1335429) (lf 1335429)) (node (lf 12483674284) (lf 2023532) (lf 12483674284) (lf 12483674284)) (node (lf 1531287651155091538) (lf 1048644) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 3375385)) (node (node (lf 95667176464518) (lf 9150593959243499175976) (lf 95667176464518) (lf 95667176464518)) (node (lf 132504104607913) (lf 87970057289736) (lf 132504104607913) (lf 132504104607913)) (node (lf 70925010329633) (lf 90167201988644) (lf 70925010329633) (lf 70925010329633)) (lf 3490135)) (node (node (lf 33537319477261) (lf 8265096213702441074752) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819341499) (lf 891800691847462924) (lf 12819341499) (lf 12819341499)) (lf 132507192058031) (lf 774702708455473176)) (node (node (lf 11208532131) (lf 98415418376200) (lf 11208532131) (lf 11208532131)) (node (lf 70922862469153) (lf 8191075022739054264334) (lf 70922862469153) (lf 70922862469153)) (lf 17114833147) (lf 138548129792072))) (node (node (node (lf 1543577607) (lf 131951864905756) (lf 1543577607) (lf 1543577607)) (node (lf 12684992677) (lf 999897534305124384) (lf 12684992677) (lf 12684992677)) (node (lf 16711868569) (lf 6936696432321592819738) (lf 16711868569) (lf 16711868569)) (lf 3359023)) (node (node (lf 5570256915) (lf 9150422824656682041388) (lf 5570256915) (lf 5570256915)) (node (lf 93091568025198314593337380) (lf 6493992579054663139336) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 13134604257418382426148) (lf 999895881548021808) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3457381)) (node (node (lf 52228882915343) (lf 9298276011418640646208) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311917) (lf 96763197653004) (lf 68723839311917) (lf 68723839311917)) (lf 2007251) (lf 1026906486611935260)) (node (node (lf 125906229436549) (lf 130853897093132) (lf 125906229436549) (lf 125906229436549)) (node (lf 680003) (lf 96767358402586) (lf 680003) (lf 680003)) (lf 139105000128700) (lf 131956697333860))) (node (node (node (lf 40134925950983) (lf 9298275991627431346204) (lf 40134925950983) (lf 40134925950983)) (node (lf 131403519221927) (lf 108863664390214) (lf 131403519221927) (lf 131403519221927)) (node (lf 53332555816989) (lf 8781388857392947822624) (lf 53332555816989) (lf 53332555816989)) (lf 3391803)) (node (node (lf 14429642887) (lf 9298276000423524368428) (lf 14429642887) (lf 14429642887)) (node (lf 1564851) (lf 74775381377032) (lf 1564851) (lf 1564851)) (node (lf 16711999717) (lf 130850474541124) (lf 16711999717) (lf 16711999717)) (lf 3482023)) (node (node (lf 122606218043535) (lf 9371954912317672259668) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905971869) (lf 108858899480588) (lf 139100905971869) (lf 139100905971869)) (lf 7852564565) (lf 963862688898400296)) (node (node (lf 15503581351) (lf 98415820898318) (lf 15503581351) (lf 15503581351)) (node (lf 126458200121478) (lf 10738303008) (lf 126458200121478) (lf 126458200121478)) (lf 70927023808577) (lf 9298167903037351002136))) (node (node (node (lf 756688309946753156) (lf 7822194198753371848744) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 35737416605737) (lf 9126903816) (lf 35737416605737) (lf 35737416605737)) (node (lf 69825498701855) (lf 87969520910368) (lf 69825498701855) (lf 69825498701855)) (lf 3211591)) (node (node (lf 85232590831888008332066826) (lf 7084387492795500675124) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639513) (lf 753676) (lf 8120639513) (lf 8120639513)) (lf 68726792478821) (lf 3416479)) (node (node (lf 10625756967207516225564) (lf 9372081021903331885156) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341855) (lf 103363622961166) (lf 8523341855) (lf 8523341855)) (lf 2089207) (lf 95667175882798)) (node (node (lf 11342766217) (lf 12013928496) (lf 11342766217) (lf 11342766217)) (node (lf 1974497) (lf 122057602613296) (lf 1974497) (lf 1974497)) (lf 3227913) (lf 7822176177757792567324)))) (node (node (node (node (lf 89070240841860) (lf 9371729701549977747484) (lf 89070240841860) (lf 89070240841860)) (node (lf 33538393350181) (lf 16577839214) (lf 33538393350181) (lf 33538393350181)) (node (lf 12618104422856248672278) (lf 130855172161606) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326235)) (node (node (lf 97316511015049) (lf 1117024660258488360) (lf 97316511015049) (lf 97316511015049)) (node (lf 8855234388183685070992) (lf 9127362568) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15101321377) (lf 8781650068370359042084) (lf 15101321377) (lf 15101321377)) (lf 3293533)) (node (node (lf 103914654638235) (lf 9298122889031309770816) (lf 103914654638235) (lf 103914654638235)) (node (lf 16845856923) (lf 87969520418828) (lf 16845856923) (lf 16845856923)) (lf 1144046262788341934) (lf 1143997877900525592)) (node (node (lf 1859747) (lf 2023436) (lf 1859747) (lf 1859747)) (node (lf 106115691421857) (lf 8781388847497343172622) (lf 106115691421857) (lf 106115691421857)) (lf 70926889607261) (lf 1117009265485086804))) (node (node (node (lf 4764852231) (lf 9298113862040845713436) (lf 4764852231) (lf 4764852231)) (node (lf 26941189316623) (lf 98417029152800) (lf 26941189316623) (lf 26941189316623)) (node (lf 136354475983060) (lf 792718202986954778) (lf 136354475983060) (lf 136354475983060)) (lf 3309873)) (node (node (lf 1237015) (lf 131952938647596) (lf 1237015) (lf 1237015)) (node (lf 846777897163571364) (lf 738665114269679624) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 134155788370084) (lf 103362683502652) (lf 134155788370084) (lf 134155788370084)) (lf 3457383)) (node (node (lf 88521357615247) (lf 1117015860944044104) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472891) (lf 96765613572108) (lf 139101174472891) (lf 139101174472891)) (lf 2056419) (lf 1134992877669023772)) (node (node (lf 8412526037914533249156) (lf 16577052686) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940559313576148996) (lf 10335518746) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 115457138711704186634616894) (lf 138554572406908))) (node (node (node (lf 9740205143286557491204) (lf 7822194193255813709854) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745419407) (lf 122057803939932) (lf 11745419407) (lf 11745419407)) (node (lf 53332555767837) (lf 846764697050382368) (lf 53332555767837) (lf 53332555767837)) (lf 3350935)) (node (node (lf 31338296188937) (lf 8265006131814288850990) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564823) (lf 74775381508104) (lf 1564823) (lf 1564823)) (node (lf 16712081637) (lf 108860241838150) (lf 16712081637) (lf 16712081637)) (lf 3473779)) (node (node (lf 8191210140627843104918) (lf 9298276022413756923988) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808194401697948) (lf 7248510988) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16712114357) (lf 1144006673993547816)) (node (node (lf 26940786663433) (lf 98415821029390) (lf 26940786663433) (lf 26940786663433)) (node (lf 745551) (lf 103365099356196) (lf 745551) (lf 745551)) (lf 70926889394241) (lf 1144046256949018648))) (node (node (node (lf 1206980094170578948) (lf 8412553059507934543912) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1369129474381414440) (lf 74771354189832) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 105785658228184424664186910) (lf 8191147092427720228900) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3424585)) (node (node (lf 837756402579759250) (lf 9150593965840568942644) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622837) (lf 1048588) (lf 16711622837) (lf 16711622837)) (lf 1639370194860933164) (lf 3408255)) (node (node (lf 106113677910169) (lf 9372081032898448162936) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114341567) (lf 122055320911886) (lf 17114341567) (lf 17114341567)) (lf 1693423836756623476) (lf 1026922979286351930)) (node (node (lf 12416524453) (lf 1466436) (lf 12416524453) (lf 12416524453)) (node (lf 16107962512) (lf 12617023548) (lf 16107962512) (lf 16107962512)) (lf 3244301) (lf 9297915703657241051164))))) (node (node (node (node (node (lf 155655) (lf 1080958479038251036) (lf 155655) (lf 155655)) (node (lf 12416524425) (lf 1466460) (lf 12416524425) (lf 12416524425)) (node (lf 14430150867) (lf 130854501072956) (lf 14430150867) (lf 14430150867)) (lf 3211535)) (node (node (lf 9961593097067773902854) (lf 9371810772940340330536) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 132503030849705) (lf 74775380721672) (lf 132503030849705) (lf 132503030849705)) (node (lf 123160269340830) (lf 999889283538518052) (lf 123160269340830) (lf 123160269340830)) (lf 3342667)) (node (node (lf 1286173) (lf 131953878171706) (lf 1286173) (lf 1286173)) (node (lf 16711622825) (lf 84668569567244) (lf 16711622825) (lf 16711622825)) (lf 69826438324271) (lf 3342721)) (node (node (lf 123708011454617) (lf 806232303356608520) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325151) (lf 7305604285601620901902) (lf 17114325151) (lf 17114325151)) (lf 2039993) (lf 1116998270368809024))) (node (node (node (lf 2483134469) (lf 1080966175619760156) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416781) (lf 1112511164086730778) (lf 59926672416781) (lf 59926672416781)) (node (lf 14967038151) (lf 1048668) (lf 14967038151) (lf 14967038151)) (lf 3391779)) (node (node (lf 97317584773257) (lf 9372080988917983051816) (lf 97317584773257) (lf 97317584773257)) (node (lf 483379) (lf 130851011411976) (lf 483379) (lf 483379)) (node (lf 15504023779) (lf 96763197816880) (lf 15504023779) (lf 15504023779)) (lf 3293535)) (node (node (lf 12617777309) (lf 9150593972437638709312) (lf 12617777309) (lf 12617777309)) (node (lf 68723839311931) (lf 90166127788044) (lf 68723839311931) (lf 68723839311931)) (lf 1974449) (lf 810733704497758236)) (node (node (lf 88255274414894044227608610) (lf 16576446476) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 869299194305118384) (lf 846754801445732366) (lf 869299194305118384) (lf 869299194305118384)) (lf 68727329366109) (lf 1135024763506229334))) (node (node (node (lf 10134610055) (lf 9298167905236374257692) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 1071960077420576828) (lf 61026049777679) (lf 61026049777679)) (node (lf 6376104027) (lf 999883786920116250) (lf 6376104027) (lf 6376104027)) (lf 3359031)) (node (node (lf 10268893331) (lf 9371900847131911159852) (lf 10268893331) (lf 10268893331)) (node (lf 516119) (lf 8781442887394336833544) (lf 516119) (lf 516119)) (node (lf 15504007367) (lf 7248511044) (lf 15504007367) (lf 15504007367)) (lf 3260781)) (node (node (lf 122606352326799) (lf 138554572243016) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557138605) (lf 6174572556) (lf 106115557138605) (lf 106115557138605)) (lf 8389599349) (lf 1008893187614048286)) (node (node (lf 6912548903) (lf 806234502782550030) (lf 6912548903) (lf 6912548903)) (node (lf 98531217785703672605851654) (lf 90170691190816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1148555360443547838) (lf 8265006119719660945432))) (node (node (node (lf 84122371432581) (lf 1080969474288910366) (lf 84122371432581) (lf 84122371432581)) (node (lf 131403384938639) (lf 122057804054622) (lf 131403384938639) (lf 131403384938639)) (node (lf 12839492374438441861148) (lf 87969520713760) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3547567)) (node (node (lf 101715631349897) (lf 8412724199592309817390) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543157) (lf 10334978060) (lf 4362543157) (lf 4362543157)) (node (lf 131956832239784) (lf 1071978764487606364) (lf 131956832239784) (lf 131956832239784)) (lf 3449251)) (node (node (lf 53328528793625) (lf 1135039062526099552) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592303) (lf 122054381387788) (lf 4362592303) (lf 4362592303)) (lf 16443547829) (lf 963864887921655852)) (node (node (lf 10920724719606218145828) (lf 10737836064) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12175328519692063621130) (lf 11006738468) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 3227907) (lf 7084261378811794538524)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6862972507520915324956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550791331) (lf 884787) (lf 12550791331) (lf 12550791331)) (node (lf 51132995625029) (lf 14898937924) (lf 51132995625029) (lf 51132995625029)) (lf 3326223)) (node (node (lf 96217938927759) (lf 9298113868637915480104) (lf 96217938927759) (lf 96217938927759)) (node (lf 106114751766673) (lf 639585920051429384) (lf 106114751766673) (lf 106114751766673)) (node (lf 1843297) (lf 8191246171619522560036) (lf 1843297) (lf 1843297)) (lf 3359063)) (node (node (lf 33537051025421) (lf 131954280824896) (lf 33537051025421) (lf 33537051025421)) (node (lf 11585104751533025091634) (lf 792721498568917004) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 13503516619794991923246) (lf 1144052852273938443)) (node (node (lf 8265006124671490523280) (lf 891787500996575240) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 35738221944865) (lf 6051252710184853962766) (lf 35738221944865) (lf 35738221944865)) (lf 8389615675) (lf 125353990062152))) (node (node (node (lf 11006967941) (lf 9150449837458353291292) (lf 11006967941) (lf 11006967941)) (node (lf 59927477723149) (lf 98417028661280) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430150809) (lf 15972810860) (lf 14430150809) (lf 14430150809)) (lf 3309861)) (node (node (lf 792721505079378056) (lf 7084387488397454164012) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1532083) (lf 7305604282303086018568) (lf 1532083) (lf 1532083)) (node (lf 59930162520101) (lf 999895880608481328) (lf 59930162520101) (lf 59930162520101)) (lf 3375461)) (node (node (lf 52229017165847) (lf 1117024661869101120) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723570860061) (lf 846773490995822604) (lf 68723570860061) (lf 68723570860061)) (lf 2023669) (lf 954848892573876252)) (node (node (lf 125906229469349) (lf 16576643084) (lf 125906229469349) (lf 125906229469349)) (node (lf 869298094524989600) (lf 78073916260366) (lf 869298094524989600) (lf 869298094524989600)) (lf 114852565098911132447113276) (lf 1117015862554853472))) (node (node (node (lf 13356032135) (lf 1117024659453181980) (lf 13356032135) (lf 13356032135)) (node (lf 11879702671) (lf 16576774212) (lf 11879702671) (lf 11879702671)) (node (lf 6376087579) (lf 7305649331493499338784) (lf 6376087579) (lf 6376087579)) (lf 3506487)) (node (node (lf 14429642899) (lf 1117024660526923820) (lf 14429642899) (lf 14429642899)) (node (lf 1515687) (lf 999873890375925768) (lf 1515687) (lf 1515687)) (node (lf 131407143297191) (lf 1071978764487606340) (lf 131407143297191) (lf 131407143297191)) (lf 3285391)) (node (node (lf 105014032031887) (lf 1144052852273938504) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472877) (lf 8590491660) (lf 139101174472877) (lf 139101174472877)) (lf 8389566565) (lf 774711504548495400)) (node (node (lf 15503532199) (lf 78069889392654) (lf 15503532199) (lf 15503532199)) (node (lf 14362927238) (lf 108862389141536) (lf 14362927238) (lf 14362927238)) (lf 70927023841377) (lf 131951596470296))) (node (node (node (lf 756683911430455428) (lf 9298167906335885885470) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941189365801) (lf 130853897093228) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332690034719) (lf 891800695740088352) (lf 53332690034719) (lf 53332690034719)) (lf 3293509)) (node (node (lf 828750302635278472) (lf 9371954891426951331886) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120705081) (lf 12616957964) (lf 8120705081) (lf 8120705081)) (lf 7449976939) (lf 3219847)) (node (node (lf 53330676293661) (lf 9372081019704308629600) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228341791) (lf 87970459942926) (lf 4228341791) (lf 4228341791)) (lf 974951) (lf 1116987275252531244)) (node (node (lf 11342766245) (lf 11006271524) (lf 11342766245) (lf 11342766245)) (node (lf 7449862223) (lf 11811717168) (lf 7449862223) (lf 7449862223)) (lf 3383707) (lf 9371657643955939688476)))) (node (node (node (node (lf 1204359) (lf 1080959578549895196) (lf 1204359) (lf 1204359)) (node (lf 12483657890) (lf 15972810803) (lf 12483657890) (lf 12483657890)) (node (lf 16376307922) (lf 13288308806) (lf 16376307922) (lf 16376307922)) (lf 3162395)) (node (node (lf 95668115996815) (lf 9298167911833444024360) (lf 95668115996815) (lf 95668115996815)) (node (lf 132504104607889) (lf 90169080578056) (lf 132504104607889) (lf 132504104607889)) (node (lf 70925010313249) (lf 1071946878650384420) (lf 70925010313249) (lf 70925010313249)) (lf 3178845)) (node (node (lf 51129505521677) (lf 9298113881832055013440) (lf 51129505521677) (lf 51129505521677)) (node (lf 12685107355) (lf 87967104499724) (lf 12685107355) (lf 12685107355)) (lf 139654084813030) (lf 810731505474502680)) (node (node (lf 1351843) (lf 135798813720584) (lf 1351843) (lf 1351843)) (node (lf 96718788228421268288241712) (lf 720654014295048206) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16980598971) (lf 139647641436232))) (node (node (node (lf 2617319431) (lf 1116978477548503068) (lf 2617319431) (lf 2617319431)) (node (lf 103915728511141) (lf 98417028988960) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101239449) (lf 720660608948895770) (lf 15101239449) (lf 15101239449)) (lf 3178801)) (node (node (lf 10109185075051814371347) (lf 9297996777246626889772) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 11363716799950966136882) (lf 6936714436824497684488) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 13134604253569890156580) (lf 8781650074967428808752) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3539301)) (node (node (lf 52228882882575) (lf 9372062987713613070400) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570810925) (lf 999895880608120844) (lf 68723570810925) (lf 68723570810925)) (lf 2007219) (lf 1035913685866692636)) (node (node (lf 6641602578041397330052) (lf 130849870561292) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 811075) (lf 103364428267546) (lf 811075) (lf 811075)) (lf 16980541628) (lf 1117018061578109028))) (node (node (node (lf 40134925950981) (lf 9372062967922403770396) (lf 40134925950981) (lf 40134925950981)) (node (lf 105015240155279) (lf 135802974339142) (lf 105015240155279) (lf 105015240155279)) (node (lf 68725718605909) (lf 792721499911225376) (lf 68725718605909) (lf 68725718605909)) (lf 3440955)) (node (node (lf 7895918115861830975622) (lf 9372062976718496792620) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466535) (lf 999873891315466248) (lf 1466535) (lf 1466535)) (node (lf 16712081639) (lf 999907975236386886) (lf 16712081639) (lf 16712081639)) (lf 3359091)) (node (node (lf 122608365592719) (lf 9150611997831264501844) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905906333) (lf 1071965570347876364) (lf 139100905906333) (lf 139100905906333)) (lf 7852564533) (lf 1008898685172187176)) (node (node (lf 15503515783) (lf 999877188910473230) (lf 15503515783) (lf 15503515783)) (node (lf 40136939708425) (lf 130852622024736) (lf 40136939708425) (lf 40136939708425)) (lf 70927023611969) (lf 9371954879332323426328))) (node (node (node (lf 106507) (lf 1080958479843557416) (lf 106507) (lf 106507)) (node (lf 1369121227842879528) (lf 693629111150673928) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 69825364418591) (lf 1071944680835235872) (lf 69825364418591) (lf 69825364418591)) (lf 3227975)) (node (node (lf 85232590957989897477251082) (lf 9297996781644673400884) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526453) (lf 14898937868) (lf 12953526453) (lf 12953526453)) (lf 59930565189677) (lf 3441021)) (node (node (lf 10625756967207516209176) (lf 1135043461646352504) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575611) (lf 9530015758) (lf 12953575611) (lf 12953575611)) (lf 2023655) (lf 98965710766132)) (node (node (lf 97318121808009) (lf 11812134960) (lf 97318121808009) (lf 97318121808009)) (node (lf 1843345) (lf 11812044848) (lf 1843345) (lf 1843345)) (lf 3326217) (lf 8264898035527627112476)))) (node (node (node (node (lf 1089541) (lf 6862999529118679597084) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 1048627) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104422856248573974) (lf 13288603718) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3408159)) (node (node (lf 9731956873) (lf 1135039058768003112) (lf 9731956873) (lf 9731956873)) (node (lf 8855301943827497320592) (lf 108860778528776) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1843361) (lf 90168544296996) (lf 1843361) (lf 1843361)) (lf 3342685)) (node (node (lf 103364831715482) (lf 9371909865326282195008) (lf 103364831715482) (lf 103364831715482)) (node (lf 9224227824150620029082) (lf 792723697592205324) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 139654017630382) (lf 711654512695427100)) (node (node (lf 1351717) (lf 98417028366348) (lf 1351717) (lf 1351717)) (node (lf 106115691323553) (lf 738668412804562958) (lf 106115691323553) (lf 106115691323553)) (lf 68727732019293) (lf 1135023663994601556))) (node (node (node (lf 9597689991) (lf 8265105201110486532124) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060967) (lf 98417297293348) (lf 61026184060967) (lf 61026184060967)) (node (lf 123159665344664) (lf 84668569911322) (lf 123159665344664) (lf 123159665344664)) (lf 3326257)) (node (node (lf 2080579607) (lf 7896161321232462676012) (lf 2080579607) (lf 2080579607)) (node (lf 1098981675520925874) (lf 7305703361494888349704) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1892455) (lf 108857825738820) (lf 1892455) (lf 1892455)) (lf 3539303)) (node (node (lf 122606352326811) (lf 1135030259721961544) (lf 122606352326811) (lf 122606352326811)) (node (lf 103916399665325) (lf 103358656905228) (lf 103916399665325) (lf 103916399665325)) (lf 2056403) (lf 1144000076923781148)) (node (node (lf 8412526040113556504708) (lf 693632411363393550) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940565910645915652) (lf 122056126218266) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 140204578824415) (lf 139654084034686))) (node (node (node (lf 9740205152082650513412) (lf 1080958479172468766) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040452263) (lf 12013371484) (lf 16040452263) (lf 16040452263)) (node (lf 68725987057693) (lf 87967104794656) (lf 68725987057693) (lf 68725987057693)) (lf 3375425)) (node (node (lf 1261038684137005078) (lf 131953072865326) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 2023615) (lf 1071931486695702536) (lf 2023615) (lf 2023615)) (node (lf 16711983273) (lf 999907976175927366) (lf 16711983273) (lf 16711983273)) (lf 3252619)) (node (node (lf 8191210140627843104910) (lf 9372081013107238862932) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298023808194401632412) (lf 130849266434060) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 16980549861) (lf 837764098355052588)) (node (node (lf 31339370061861) (lf 1071955127135223822) (lf 31339370061861) (lf 31339370061861)) (node (lf 876623) (lf 11006410788) (lf 876623) (lf 876623)) (lf 70926620958785) (lf 9298275989428408090648))) (node (node (node (lf 1206988890263601156) (lf 9297996775047603634216) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 97318524526761) (lf 891787497707765768) (lf 97318524526761) (lf 97318524526761)) (node (lf 105785658228184424664121374) (lf 792723701618835492) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162443)) (node (node (lf 86871888846994) (lf 9298167918430513791028) (lf 86871888846994) (lf 86871888846994)) (node (lf 12953526441) (lf 720660604922314764) (lf 12953526441) (lf 12953526441)) (lf 1639378441399517228) (lf 3441023)) (node (node (lf 106113677910161) (lf 98415417589768) (lf 106113677910161) (lf 106113677910161)) (node (lf 12819325087) (lf 9530343438) (lf 12819325087) (lf 12819325087)) (lf 13872528070710259515448) (lf 1116994971833925690)) (node (node (lf 11342749833) (lf 974916) (lf 11342749833) (lf 11342749833)) (node (lf 5839167571) (lf 108864268189756) (lf 5839167571) (lf 5839167571)) (lf 3260685) (lf 6420241642551826022428))))))
set_option maxRecDepth 524288 in
private def p20740 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2de35680b68d2b1ab434a41938daa064a350c6d50d691a2637a86d88c231bd430845e78dea179a342c6f50de51a0e37a86b08cab1bd432a46358df618d2340c6a90e09003e36f800e8cef1b7c33b46498dda19222f2c6ed0bc919fe37686a08a5b1b6c296464f8dba14b2202c68908090f9e34183e68c9b1a041f3464b8d0a0f9a324c67f07cd0b2632782c88c57193416446298c960b22313c6490591064e31481928c2718ac0c946118c4e064a05bc613016d179e30880b6801f179c00745e58bca003a681c3ed00f2340a69bc5751a6d34d62ba8d348b8715d42e145cb8aea172a2e2c5750b8917262ba85c881770acc05d42bf855a0afa678c57719e113462bb84d0885b15e421646cf80963442352c6cf0d49382e11885b69c1308c40dd4d5d836e159c6ae4da5805a3692129c25305c91b4635486d09c0f16ec2884e05874a0102044c03d00f20ecc2f986070cea017402f808701120f140608373038a18c2701c029045a12cc2f44e018b2e085a020c04100860b926ffc4ef0a2118c66d0805d05e218c269ccd3903cd37f669884fc8bef19742fb4dfb8832036421f4075840a01ce039801100e937e612882129bef16a42334df5807236820e0c1fd05c906e60e080150371099e0248267012937c60a582e4840f081c17246518592199c32846198dde18626a8c2e50092097404c46999aa21a626adc4ed09d6129c2684c3582a237c2580cc3516222c040868b42986b356c62e8111186937ce2f985fb8dde17ea65ec3950b4224c265dccbb0b4232f2679c2af19e537c607f8def802e024a621cc4316b6044c5844c43821e046c6214ded8b5213fa6f5c8a3112e174c4534de99a4a09e257fc26105c90c7e157837f063d042e57f8115021604645834c3784ca026257fcc370236044c57f4c37962e043c61b4de78f161e0c2e987869bcb125c2334de3855e0c7a6f0c2650425377e2d185a9175d37762d185a918e9376e1c782789bb303a40c64dd7832e085a31fc65d0c7d37560c5818906020e9a36cc6d90a59374e00b81049b8b00640dd406384ca3712030c063000201826e8c0d90319373e2ff8dcd8c4a05da33ec6e70cf91a4e37386929b9700fc04f80929b93099428d4dc7871e05d26e2c219003202626e1c019043137060ce82189b7f17042444dbd83c22f826ddc197042136e60cb81b68d931244233461787c20f7436086c90dda1aa430b860101ea000c0414db7807e027c04a46038cba180a312c6cf0c49367e10c8d9f042936d613285b69b6704642334db1807e026c0494daf804236aa6d6c02100fd36ae1ef8d969b5315e42ba84849b4f055c1c280989b4b065c00e4da384b602526d0c02100bd186e367861a9b3f065c11c4d9d832e08626cdc1470911366611a81970375365e6c8807e9b2b16a4117811b09fe33e4040469d9b0e1a726c9c2b3056200726c8ccf909fd363e0f081a49b1b099404a463d8d5218f26c5c13d01fd35ce0148d729b1305040a282e499df071c6774d878d521b226a5c5750702352a2e3c5750b8d361615682fb057d360e02e86058c0a1bb42f846878d0e0f9a2fac6df0be9360630386c38dde1b0a6bfc4e108850c4615380f3062135f615383108df31bec37c4d7b889e04d407a4d7985ba0eb26bbcd7100fd35d6303866b8dde19aa6b9c07d077635c6301865d0ce135be33b86df0c1135b62b78cee8c8b1b9c32246538df6194a321c111177117ae2f58643056d35ae21384869acb0dec1d64d578ad60ba46ab4d07870a1462347c56b0a9633dc2c08d650d1d18c60f382c91a0e18c26b4c56305810ade15282b69acf15d42ca85c28d171bd43454d658df61b820f5c2f30ad607aa319c6d50c65358e33186e58dce1b926b0c5631ab907ae0f585811abf18cc36a86e89abb0ab417b82be9ab704245db4d5985e615ac152854d0342355e2c082b51aab3534371415f870e05620adc15b05ba057a6a9c5fb1aa31bbc3114d4f8a7a16c2332cbb7022230022f6c5ed0cc91b5e1be83ac8d7b1b5435e45ef8bde1b5c2964d4d8dea190a6a5c5990b8d191e2f7864705911ae637d86b89a93037c1648d070c29351e08b8bb09a8b15041724d438b2a15126a0c4cb05c934fe2b382c09a7b04440848bd085830ab4160436d86da34ee2c7830f854e0c3a69cc6b90df618c269bc5950b8916de0cb82128b6706540ec42bd855a0af21d7c5b70a6216ca1d5c3af059a0eaa69ac37d0b8d34ce21383ce9a631b14336c6df0cd934be16d83a6883f15c420f4d2d85fe0c140c64d2b893a122a694c027043e01fc693c2771a4b17ec37786389a47024c04a806f00da034c1c1830519e9348612885188bd301fc2fe85e90cda0ef268fc2f7075134762ff869b8d9e1a6a68dc3b109660ef268cc3b1096600ac1de462f8d5218ba68bc2451a2518b6013862d00ff01dc03f4d15805607841eb803900bd344e03c80889a23093c04a4d0f840a01ba686c3070411342e18083ac9a13107429686910dea1b62339c6ed0ce5341e37d86469a0b07dc0374d03807a0222680c1ff00dd33fe2fc8cfd8dda1812070c0e105c933ee376861699f31b2435486008c5b06a42fe82c78dbe18b2162c2c5058e0e6267bc3ff083933d62bb81cf05c933ce1c08599063d33c60ea84d084070a3411c41f3840607cc1724cef894213022bec56b0af9) (ReplayFast.packedGroup 6 0x2bec60983870052395c2c3844301c60c1417d8bd71d2a17f433683bf1d0212ac0de8be89e1334cc0268427093239dc77c843f0612395c0778149090d3b3e76780829e0f045c782cecf0101199e062866687a7013c1e94e57809a395a781c069060a03ba780c6ad0bf13bfe08786ac9dfb00e41eb805c806f00dc3234efb83ce357c2c04ef9884e10f220ac3ff08293bde0848eb69deb012c1e743a986020ea2779c29709d939660088e589de3149c2764eef88323bb61f68ec29dd704d46914ee98e5a1cbc1dc87349dcf1e343cc83b90f553a462a5857e91771204457c3870b9122b60198e9100bd22ae5958b38915322a445d88ad064622da454c8a9115e0cac45548a9864e0ccc4544cf399e6146a772c0cb018e0072771c02900fd360e0198d831a25392e12f826305c91ab667d8cfd07e21ab2220c5790ae61102651c033007a29fa641c0291c9531fe067801c965f15a4160422b84562cba63cc22f045a31e2595cb2b194608a463f4b2b8446087c641421d843a2caa770c38306fe0862046c03d07da0232590c227044208945904e758a9a39d276fc6530de13b760148d7707753b6e2bb85750a2d2c7e019805e845708ac58f4ed9809a0f422f4c3b10bd1035e009801101ad3b5e2fc807e9dab00cc71185f89da7089c27f4ed18252121a767cd1d08c93b3601e83c69d9700a47494ec980da01bc0e68e649d8f16ec23f4ec58c061b4a6c8cd9101053b0e01e83c49d8304fc2434ebf827a024a75ec02100661c140438da100ba0dcc05f826f038a18c275dc03907893ae60888eb7805201f275ac6330c9d3ace0388435079d3ac62a4857c837f004400c81be9d5f09a40a280969d5b01143764eab8b2a16c2754c5931af9378e1bb8de29d4f154423085ac9d4b012c04a4ea386d20e621aac3551b093a862ed82ef0afe358c1cc4d398b2a171a364c4470d91346e2fe85fb0cda346c69c83bc9d3f009c74ec22d00fd3a6e000807c9d3338442604d39807217cc33a805d00be0f1c1788d388143148c0504e978476340a74ac0211d27045c03e40e381d6038c1724e919c4617c2231c3e70d36118a272c57309c93a3e00785fc9d1b04ac04345e78bce189a745ccf900fd3a26226864c8d8b33f431b42c787e204c404541a999fa39fa0b5c6c50d9617d4163863f035209f4004816b00b535d601283ed07ae348c6ba83bc9c0b38143254e878b2e378a742c5f700bd3a0e0aa80929d0300ac25983be9cff00f41f680869cfb10ac1e74e7b88f610641e74e79848a022a36ac04507a21b541e74e77808a34ca68bc3f31a2d11ae2d0849708d539d6174857e9ce703b457f46978cfe1a5a738c04b1a650e062cc83810b891236082831d091939be28786d10c1939b60958d229cd70fbc2874e698966399e27784fc813b00fc04e420783ea081a732c0ed01ca0b92731c3ef0c91094e049825301292bfe12e8afe9cc305540ab82e484a70e0c12940e78926039a04ec09d1a21397e2f985fb1ae53976023804905c937c60a78df09a73071c69c86a89cb70ffc20e84150d161a4230dc44d0256186c07a4e59803206f218ec31b063a171272bc04f05c939561f88131010d394e01e83ed02560424728c08719fe01f2704c1971c11393e18e81049c9b00cc02e4e4b9c8201f26b7c3c71ade021a724c49108c5391e26484e687a713341e944a9843e01fa0cec19d0951391671f8d029c870de41d34db1828e36c2720cd71077938fe30385fb00fd38f61e38e3b847612fc28c4e3984ca0862718c3f11c6138de00d81ba9c6b0bf415f4cef878e35bc68143a5843e07846d68df31b4102860508cef04b6099c0a281411b1207cc1d282a09c67087c68a8df31b5938c609a80869c5f17e40414e2d870216642e54e2b896a1a843274e298d7a18aa713c093008e0b92262c3f30989389622680f881cf111c23240e181ce0382068c60300f9033617280cd01a20072711ccfd010d186e30d860b010d15962b284169c4316842814e1f89920f3270ec4730795386e022801c9c33168427f4e17884e0f326e8c38b1ba138561eb83ba9c2703a403944c58066345a0ccc1990989384634486ba9c1f10641e54701888e1a1a32dc65b0e0138361f284669c0b1b442874e0399f6113407a800d0c91369625f85b90a1535ee1cf8e049ae7008403e4d5789921462691c033010d33de1138dac898b12e426284a899df028412d80968e0b00cc68946fb8096363237ac04b01311bce1228d028d5b04d43568007010d1bbe27782450a211bb626483d08dcf07c410082e48dbf012c04946dd806617e467e8d128db701146d246d98326193a318c0210c611b5601f8d228d6b01dc6b945e9805217a2359c54d1aad1ac61d88e028d5b01ec6bd46a98ade33ba261c56f098513062b784c087770ec41dd43bf87620efa1dec3b107790c36153830c883b15c420e46678ae233da2c1c56b0b0515fe2b5857e8b0315ac2c045bd8ada16f21e5c3b307950c4e153831281f301ec07c40f780f603da1e1c3b307850f261d983c8878f0ecc1e340f580f603d2045c07901150ad615282b4811b01e4046408780f2021a1e2c3b3078901f603b807c810301dc040408380ee020a309c6670c25196e333865a8a5b1b9c29646298dce18a2346c6e70d651976373868c8c3b197430e460f8cba183a326c6ef0c99)) (q (ReplayFast.packedGroup 6 0x3241724ddb844a376a6dac2351b693e4e2778dfc9bdb08946f64def82a237bc0824f91877211a27c7c55f1a9e12f27c6c1c11c6d132e1ca849502e907d60fa84cb09d53e2e0cb8f8a838307bc0e0465b8cb63b527c5c317046a08427c4c6550c4d3e1e2dd89329ef301ec7bc4f8586fe05726e3c4b3044213f234cc39504f9129608c8493094a1a646e34f83822a05d26c9c03f005a364a14fc257012e0dec14f4d479a7a351c5de4e37802638da7c0cd1d01053a0e0238e829ba705446e9809884a7012412943d58aee15e402583d49eff04f40804f7d97a2046c5e54f7b8aee0f52073c11701cd3aee1f58eba9ef3113c324406181b2076c0304f7787fa10ec0394f758a3616e423f4f73893212227b8c01b01f93dbe0a3809685730ae40dc4e279b12389a761c57901a60b921b1c35b01f60d8a272c57709c9381e1f78e069bb308bc6ec461b821a186a701c07b1c053ace0228eb29b2b01dc6ca4d8f8046363a2a6c3ed1d850ba6174854c9df3126477c4c79844e31e2309c2a90c25064e15481928c230aa43084405876a1012359c2a50d653b561b58ed49d9b0fb47664f2586e23c92099c23502653aa61b88ea89bfb37f41de4b2f85f62cba1aac56306a93db63e1878b0bb61f127b5c3a305453da615f81b89ecf01146824f65872a09e27b1c2f707593d860ff80729ebf13bc28745078a0e11fa7aec4911d8d38960888e249a1f02ac6874d05805a34127adc2511b55389615582a71c493a3e15582a900523a3c75b4d079a0e145a7acc3b10d69363e15482a51b1d39a61108e689eaf04fc7ab424d84660c5412682109eaf047407f4d0581563412707c4bf1c1e121a2adc5330ab6134427340719cca01c27aac6e50cad3d4e1f78e049ea3109c70f4f4f8066395271ac55d1c693d3604a8097053a0a7c023837b03e53d2e22384669e931b542f84da5884e385c6d2848a9a43148c6904f478766111c1f486489e8b0fc41f04f438436084a761c3d71d8511ee09883f10926111c23d431d89120c747a0c12702013cfe213843e9e7b0fc40434e859d0a19c279dc49f07f9398e29383fc9aab111c731454d8a9a355473a4f398852121a79ac2511c1516b62c785ac8aaf155c15b4b018a9e3cd2085c10b16013cde179857e9e6b13e42c7832d0b553cce17985829e6333e40404f2f8a8e15fa2a6c54d05693cb62ef8e749e570e142e44ed58ba216242de4d739daa35ca794c57f0b5a3a7634286e28a230fcc2884d7180523a746b88e809d43151c7504f27870a34e2792c5930b79397e01080331cbe017a0d7c2f90ace06bc16046d587da1b5271ec2791a4a020a23dce3d08f51aae30786aa9e470d341d54f21822e020278fc02d057207ec0db4f1d84ee0bac13c44a9804e12a278dc05902e53c661728aff062a084278bc1e1043e09f278ac31701f902c605880bf01e900de01a80369e271b8c2c04f11806a016a787c4c5048a1b12775c3f11dd51b1636282769e1b0c1410442bd85f60af22f5c6270aae17aa288c5111a25123621380170919384e0538e129d93096c7524dc580223712288c60d0da21442704c02d1c1139ee1f98d129c9f01141e84e3d8d56183c0434e119a4e02022dbc2350b6d37ee02586ec9bb316a42778d908987071c25084c29b570c5c10a43db87da0f6a50ec5fd0bea17e4339803907d601746fd83c4942f02a424f8dd88dab00f467e86731c7a344a30bc44d021a03d2252c1190926111c6fb447d80520eea232c4a109e638446b643e1888e19fc67e84931caa04c40188e7a87b719cc67e803d1d86021c1e3c4191da106f60198ebd03463682099c197062e085a097c039078d04b6113807e81bb08b427e40d1844e36aa05bc3df184a02dc60e83ed1702034404f80a3014a2a9c57d8bd717f2008408b807d0c02361c61782271c3230ca068c0b7183a0fa461583ed1702309450c8a1d1826034455383d7093203745eb878d092e30ca06ec147090e024c04b84890852005c024838501c60b940c4818d07421714727812481a32bec05b8c1d07d230ac1f68b81184a00fc6e58db1012a055c0a88bd71786045c0948c2f18262bec1ef8a19143a3b240168be9045a12cc30b84fc816f286450e81bd18560fc45c0804b016e027c6e583d1079e1b5404a81d501a600b411d838305ca2bec5f48c2b07e22e0404f80ed00e6076c1008d2917f102de57d80b7154e06f461583f1170230940108f0d01a210340de8c2b184a0f742328491186502de55381bd18560fc45c0804b184a11f405180a515f62f5c5fc8f0d1d2a124c2ff8625182603740ba8e950bfe189424981770c0218f41f88b81025204b40978133013208ec05b8c8300b209ea05bc3dd1d2a17fc34d8465081e02da06ec395186502de1ee8e950bfe1a6c23284670aa218942fe86010c7a00841f083db142e286c0bb80dd04f607740f080530c8e0b2431386af016e003c25286890b3e12d223ecc13143206f461583f117021b7c025809507060f3c2158a1d07a207541728129184a2bec7868587083230ac50c8a1d08fa2f5c24f80e3088911f61ee84931d9617e42ff867f0c4a1a6c23e817508ce17446194f0d822e04445eb8bc3014604f436f4f0b822e3c2623380d181a21a7a0decc2f184a286450e8f09081a34cc02780190022109c73b8aa70932286450e8487090a) (q (ReplayFast.packedGroup 6 0x6841fe8073005201fc2fe866d077a12ac21d84ec8343149c10280ab04360a74151837900e60c044c581bd0ea602ac50880411a0a2f9c0d181a10f1e34fc3bb4373837a2a947ed8425037a00a45098e4d1b5a3b742fc85fd19fa19cc2fa840d01b200cc5ea8a0f06e6395460d84e51851284e29381bd04da2f545098bdd822e308a509ca13141e00a46418e5f00fa12ac0d181db0bf63f7c75e8c2f07da391c60d4425837a2dfa205c42508152b2608886ac86e700a458f82f100660fb42a6812f1cfe340c2b880c1038e0dcc05f82c91caa3e8a05fc2f100661c1404381c5017d2af61fe898b008610ec6ad4ab98052046c7c08ab78b4a1b22558c4991ad502fe05f83731a912a360cd821884b33b6c12c4993888e264a516c0ad1ed5185e095861694530fcc22781351d8d264e2dd847884b30b9412a82a106fa146a12ac25504b1262e2bb857309d506de15682b1036d06f60de80ab0a4e1e4212cc25905c9093619e8214837b09340de80a503f2149c1278fdc8d6b0e1c24241bd837a1ad4126429b94362a520dec98b1fb606f4126821b045e2a5429381f90536065c108837720063ffc641498b9316093479a823b037a286c12681f9043606f4014807d190618042fc84ab0da233f46e28993154d286e08b8aa093272a2468183f3153e3e6c7af498b9fb606f454a424d9452286c0de8029131628b468c86710c06020c08a8117014a093c04a8019008e149c4c98991049a2b22516c1bd152d0936119824d143b07cc14e498b814a086c116898b1312149c1278f4c943728740de80291436020c2fc85fd0cda34645468527156228b469086d515712ac60de8029010617f43368d190c02361c5588ab71ff22af2558c527046622f2516c6b11575286e0de8fdb0d62286a514c1bd200928760de8fdb0052086c116822f156e2a342938a1b00fa320c30085f909f21b4467e8a1d106a251c1a28214943b08ec1288abb09de0fcc2878d031a2612fc55c803107a1286e2c88ab083cf12641fe41bd83ce06f435a49e78182396a35ac527046222f2272c4991e7d079e01481bd00fe17fc31285fd0bea17a425586b11fb6149c0f380a5049e025404b80310092011c0948da103b60a74150823307160dec2728bdd1f06123c1fe4631855a3f02272c52709ca28ac17283031de1079e0de81e68803094410c41e78d6200a403f81e70b2209b403b83b116e200cc74789f1048e18c20f3cfdb04da00a45148a2d171e3f5462a8d1b1a42313a0dec9e70436149c0fc81bd014a3fda0dec1f91e6a086c136802900ee0ec40f3807d19061ad42fc85fd095613dc67e85f51b8a287401984011d1e286c05b81bc943b10342fc8f35005201dc1d88b8116f635545be8499143a3f620f3c1e7045e045c6008fdb0266351a4f3c21b13ce029412780950032084a4f3c1e70d6209b40148b7113de27c42c8807d1fbe18c668d8be91a422f822c8c11717c5100627780330d6200a403b83b11d1e100403e41e7843640040f380a50a4e07e47fb41e783ce4022200c6010da2091c1f9850a83cf400479a8fdb17ae40040f3823b1c15079e1f984ef00661ac47ed826d005201dc1d886310e0a360c2b686070c1a1824335864d0da217d41de83bb080216446d084b1095a3d7c17881c713ce3ad40f350099fb62dba803c1db037137e6128851a863f0c7c6fc50059fb61ac4558500382122a6c7c58a92a0031ac47ed8bc685d317341744fff895606e419c8d1e9ffb16e46f385d50bae1eba18fc25b043237241198599063d3fee15782b104313fe62d184fe9df70bcc77d4ff7849e0a727fac13f1ad53a2e74585029faf16847eb4ff387e219227f2c3ef1fc93fc62d084fe9fdf132437684eb0b0e341c72b4fed846637e27f5c019002a01b27f4c0ad1e753f9e34d84689fcb168427780770762124422384639aaa118c36083b909f53f8629f85b0897312e47f04fe38abe16c27f0c4c7033938260fb8e089fbf091c03e44fb89de13ea28ec5750a393af62f986071d793f6e0568fda86b30ab415783589fbb08c414e4d1b8052346a7edc5271e753f665be8d3316f13f5e0148d969eaf12ac71b8f569a370fb468d4e4d9b5a37cc7264fd5848e36b27e9c13f023a0c5c080424787e600cc2fc85fd19fa17d40438d13048e0172745c0291d153f4672b8d329bb3046c6ec4fcf894e157c2764fcd88ae1922318c03309de1442253c4ed09d6129c25e4247817e0dcc12386309a4313246904de5822e16846f2450b8ada15bc2854fcb871605da7e4c03f013e340252bc3d514ad3f1e2618ed50a193d2e2498f4a8db30aa436c4fc587ae37d206bc42901ad037625980dc9f87349c0964061888a01842764fc185ee0b92680c02d1a013efe2c384429ea701ec2278f529f7b161c2754e0589de38127ddc45b07753ee62bc857509153ede11285a90a053ed61328f6e9f6719343664fb1827a0c5c0314faf8432084c11c8fad86760d040c74fab8ae6110a7d4c4ef1aa93e9e27783eb0c913e9627783eb0c993e8e34a86669a1310442078d089f430df42e44f9d892e3e727cfc4210a893e761ca85a10bc53e6e25f83d09f3308942d484ff89de13fa7cbc6890d761aa228fc5750aee099428f402b89de00aa7c9c33305d137f62598f929abf357c2bf402b805612cc1108dfc83f707ec0f682e49f2b) (ReplayFast.packedGroup 6 0x17342d54a2783fe371468044758ae615e423a8a2714da20166978b0085c70bec077425385c6094a1d4c3a910093b46613811115f934be6218cab01e61ccc2ec873c99571e042ec877a98871d1c2ec874a96031cec3bf80f30e91258e39989518bb21cea188c36f06210cbe37b86e50afd0a3e19785ac81ff0a3c07f82fb1a5d22363728f3290771cbc2a5873a812300fc04848379e021bc42d647ff8a92155441d474d8e7a1cfc2e6873a8c67152c2a88854852309bc14842bf85e63a4215ec5d90b9e215a0f4c1e9106e20ec4258855103220241dc84f904de32aa0f4c57d05e61ba437186330d0a07a40e28813101e206c58087fe81ff0afc07f8d9d0579159e2b3845d08be25622b3c95108c2258a1d4c1070752159a3a2c88d08c2225a23aced108ea1d3423887448f53310c601447588e611d43d442bf85f60de415f86309df705f41bd815c83a70de40e986309c2705f47094d858ba62162420c845108e1734424466590a217344294195832a06ea15fc52f057d044e332811315dd199e4208bfc8523071477d428f851e0a2c14880ff1b760af2147c28f057911de23b86668eef07cc276428f9b0a15747c682fb030a0a3c3bb80ee9f1b07e427684eb036638fc14e4ed18f661e8423b874699773b4465d8c049da316942d18cc69c270dec7094e4d8216390624587e91805357e2ba837d0c6125d62e985d912e907961798d5f03c938fe1bc857703aa18c2709c10302b1044e3328ae702262bd24b0c5cd1131210608d8c0c907f25cc4b885cf12c103fe07f82bc8f33008472643a988c2117c3cc40ff86ee03fc1d447ef845e16a428047e98fd21fac41f847710911fae23a847310811fa63f587e908e21fba6f1c049012503fe0c1817d030a061c1bb80ff04623752402c5670e66116c39745678e7a1e7c22e87b081ff0ddc17d82bf0a5e159c1568f8d02fa060c17d82bf0a6203fc6f14803900a202c22d88029a77195469d4dcf808a03a40364d7b888613841fe469fa0021a7a677c5a10d911b9e2dd8491128111ee019847a873f33f4768808684a300a471f8e548403137422241f1804a39046d641ab807a0fb467741a79d2a045c6e74143826239e206bc2510429029e0748e13040207c4053814902863b0c7d586e6814f384c07480a71f7206346bd839f00da035c3734005835600140d346c79fce1b1a7fac5310a7a12f277bc41907c30fc408b83e09d7f028c75f46ad82121ab42fc8ef69e03194c7ea4e7589363fd26b4c2f9035a35a26b1c07300de010c73248f79f82044478045ab8b1e16ac76f8d7c91eb0ab417c82e482c30dec0c08160866f0cdc19688f4872f0e5c6b18e7486630c9419a833111ed34862ea8d209c8f148472346ef87e61bba4fcc11513f13f561b88fd4857707f415d4bdf80522f7a044c3ed011111962588464a0270a1c6db48bb91763cac04b499387de264a474c8e91e5625a2808c0a901d2393c03984d907f9403e2fc8eb69d37149c05581e687c30f8423d85f91d3540366a58d9e99df146c28b823b097e33ba805ccff1d293e9e1f8807919fa19240058e549cd7099c7578e269c0713bc7354a1d87663e9a001c11107e604ac70185f91d260004001861a853f368c023825b0a460a7c50e5009848a3d927dec39518113b4e2778ed2850b0f5c36a42558dda13246ab804d050a3ef412a4fdd845a13bc7ee4e7987e639e2802c0a501293d6e1198f5a9c8716842d48c089baf08d46eb4a139426171a1e3c02700fd023604683c71dd90e161c285c499e333c40ea854305c931e6009801700dd2cae63c8b2a9b63087c1138c949a4317342e9892885070a0c17f8e4295c72d1401e8ae2942f00a46908082850f03a40548073093e0ff414381cd142e138429084d9088611141358e4f080e36c46e581410859285e1bc8383142d1b163628d12a0070e840c750018c063a4a7ffccfd1a2d3fe601483b100ee113432485f91f81091e2fc8cfd098a091a715c357075d38360a884888b17089c79086010bfe361c34d8e1907ca3792251c4a309ea162c7154501810218042ff8d870d3638342804f938bb63e4a7cbc56f09423e5a065c0c90196024a7fbc5cd0f113f7e7fe87b29fbb16846cb4fd9812a0e0c0494fd58b260c3a7e0c11100f9033e0878223010502ee20480cf01753cf60198f3c9f03012c1e842b3855e0acc7c04fa3899213aa7cdc0370cbd3e0e11d8ffa9f0304fc0824f6b85620abc71c4de99bd202027a6c2b1055e085a79fc3e508d1386e67f8eb69a8b0b5c16a82cb05b23512200c2b1055e10020d4c1a90bf106de11881f7036d209615882b31c350cae418832b10493bc60478ffa85870b0c1874ec7845a3a7c75eccf91ccd3ad66aa85f89d1f0ec46aa468f845e3fe225dc5bb15f90aee15d84bb03710bd617a868e9a4334842fe4e5f8bde1abc25b4e5b8bf63a5227dc5a109f5360e1198daa9abb0c5c0934bdf804e2f7a6a4c5b90909351650a8a1105c906de01681b69a4319b41df46658cca043c08d8bbc9a3716ec3d94a39946e28e41724c01822e0454600468f81821a3a682c1210e452fa6064815c97c339940ed8072956308cc1094a138a723512507cab11a66054c72b477783ee00b40cb8d5d1c111d4e0948ab0879f01141e744e581560ff2212c43b1de10dce08b8c0083430dcc10285270156)))) (q (q (ReplayFast.packedGroup 6 0x234c432837b075a0a5c3b9428f883a3a9a086c187086e019407f834706720c8443a88c311620bcc2c78481118e173414784b51d5204345ec44b5911a195a240c43701fe0ce41a388b1054e0194461856b06420bec6af843302c2070c45f885d06de0c440628f88851f10dc07f8339068e22c403288c30a8e0a3c20ec88d0ded0f4e43983d310b505860c3848102c203ba0f5c80303d510560d78066865f152c2a3895a83471b8479941958a8e0cbc2d641779d523c94078846d1df5019617d819501fe019c69f81af087610d407781a300ca105436b834902ee1b5c1d6837b0916104c3f48b49199a33446548cc50b1631820bbc067035e0bec69f81b5032a03bc75980ff087210ec21a81a3013e019420a84dd068e0d2419c834b01b205dc28d8e3f0a2d05de1c58177083a2bd441c884308b6214220ecaed15ea2bec570824514da223a0bbc1770052107425a85290c0e17ec03f86a117e604b461145299a0608ec6dd44b5982e045c5e7441d96de045c5bd41779d6e17e42ff8cfd0c4a05dc5e48b6f179e1bcc5eb417782ee05cc09487eb09162fd45be8c190de630aa20ac57307360a2431884d50b65104e32e8af085c7351c2098af4834706d40d78573068e0ce403781d31b75065621d806709ba06141fe4067834610e40d18b2f01fe0d1c17d806707460e6c077819503ee18c42bb84e880cf068c597819f01fe0d1c1a4833906960c8417d806705c610540778437085e058c0be841c88bb2cf42d08b38827303142398138883b117425a87b10f021d2c3d3847301e60dbc06281398272188430f86930caa10742948310896b117c3d587470ed21e843bd87af0a9213e4079836f0ae20314153858f0b5635f46af865703861a3431484b505e612843ab81cf0f59117639a87230e7a1cec39984f90bb230c220ac0ff068e068c03385691f190656016819485c7019c5f98c2305c6089c57a42e381fe0d1c3b7876b06961dc40d18339064210dc17142c38bb21da2033c1a3165e03fc17d81851e0603bc0338d9883d32d745a384b3164d068e1618af5034603fc0f482c30696105467a8af0882b168457e441395d2043457341a3834607a61618af883470bec0c280ef00ce3c0c07f81a30aba366416041a385f6061407780511e060b0c07f834706920ce41a5832109d213b471f82970dae0fec20981e9082a159c3a284f9034611742a48291118111764b5845d12b9105629586e9082a20fc4ab890b12e6154441b44158a8e1054448887d12ea15f474e85ac882b151c17985810dc61a1420a88e711b625d414746e992b225c444d88f10a961052295c4f90a56252c45188f312ba09bc1dc8ca68a5715242958deb10fe229c2be8f010dc114ae2a481a305e60a442c088e511c20ee429541e98dd21ffc27c884710aa21643fe85d3034607a2374c7f9109621344098547082b071413781ea88270d1c1a4834b0fea2bd21cec55108c2163c17985cd1e510b0e07f834706920d2c17d839d058606142098f0301de13b414b84148cbb303408b8bcc882b13b420a83fb0fe910565e88bf3181a00a403f8521013e18046128c2716f618f48044413873a0b0c0c280ff05f63c0c077806708263bcc6cc8be7043e2fda209c18505f603bc03380ff1e06089c11684131b322f6a209c2ad07360a5c0f642c385f60b0c0c380ef01fe0d2c1a48347082610541618187091e0e2c06c8a270cb91a8608b8bc90d17089c5ea465d97be197408b8bc7045a2f5232ec73d0e6a3ba403e84f90bfe373463144158ee21c8c230876481230dec1bc809088270b0c0c3839d01fe0d2419c834b0642104c39a87b70f361df43dc85470b1e10cc69e87a30626195c32e841488270bec07f832106960ce41a3839d0586104c34587930f3a1f041dc84f9198d1a2e2a482fb01fe0c841a58339068e0e7416184131846089c11684f919ea1e7c3de8ca70a560a542c082f30eb5104e0c3876f0ec61dac3b887650a920ee446685cd0ee61db421986d70ece0a541ff874f08260bcc3458f1285870e7407f834706920ce41a5832105861fd43b7876b0ee20b8e3b485d905c634ba161c0ff06920d2c1d482c285c73a7475842c38586331c1169017190a3824171452b8dd21b8c350868b096e14ac20942c3873a03fc1a4833906960c847738ee919ea308c27c87b70f361df42ec85470b1e0a3c37b86f10dca194c1618e9087a7163c1888edf051d0e7607f834706920ce41a582fb0ae615747f3843b086a40541d480ef05820e8c0be839d0c6207bc1e98e3701fa30fc80b8cf51846089c27c8ac1195a1e3e1eb878ea02f331c1138ca6987f1d8c3b5875f0e461d943a183b901e630fa80acfe705f640060c280ee9fcf157407f82fb058200b47f380691b313f9e2ae80ff068e3e3617d8a2705810b8e07f83a305c5238e16d83ac919b1dc43b78d2f0a9e1bdc372857c911f223c460c8ed08ba2392447c46108be238a401c05101dd1fd640187f51f1a23323fac46108be23023a2c88f0e8a117c22d87f4911f223c44b845d0ff936c66d88b5d04422c9a3a2c7450fed3e3622e88c49a5f1dc43af876f0a8e16b20f6c1ed09d933d63cf87b907721e52580c2a70a123e5a0b0c37b02c202741d641ed99ea138a0cac1ed032929b61bc83ac8b5716ac3a3836f0ef516ae3a387b10f5e1dec3d980f30a8e) (ReplayFast.packedGroup 6 0x92e4fa823113ea04247f489f504960a047fd426b89de0fcc343424b843606dc4fa8109049609fc014807f0bfe1a6c135828b131109ae13581bc84ff25fc4d189a909661e3a135c10907ae28c452a81e7022e296c6778a58849727d41258109043606dc4fa82b1055e391c13f86cf043208ec1358289051712cc3da4289934626244e38dad07e61b72135c26b0966290a13fc23313e906de13f81b713e909fe29b89f5015604241028f77094d09ae20085410a6e16d45318a470b521ee2125c27f1ff507ae67f8f3c83cb04a46d241098212086c7a641098a4e04220e2c0211b2d06d62698f80835f1b746d6419588a62872084ca1113ea0424290854105aa0b2c2e2899b035e0eb40f283fb038a29cc51e81950c023c840da419589de361c0ca8fc914a6371c52241959b0e3b4c2cd863d09de01dc16b82cb055e0ab44cc802119ee17e45328dd918120d6c11a819504121c243a8875d04fa355432d8fd4838b0b2c16a83ad038a27a20f2c2cb05aa06bc1d6899b0a4215044fa81090a8614dc51081c514760794300866f1b5a261c7e48a2b145e12f401384b31d02020c20685b10ace28ca0f2cd871fe228ca0e2c58b036a180431e8f831ec906d61e38081020e27e41ac8235147d06be4cd80770a420b542a085c513ea04240d78a7309de127c809899919ee17e45328d9b14a63a3c53541af893e3fec08480a31336148416a85410b8a14dc0d78d9b0b62298c53485a109221ec20d7c23b02120b542a085210b8a13bc0d786cd1c0e366c52e8fd7149906be27785fb0d8636b470c8287132106564cc81e1148903fe01080ff00fd061e75e8dac827309141f986c482131484084410d8b9a173c475410985aa0b5c1358ffa81ff37cc7e2406589060e1c06985c70a7e10b2021c2fb0086400402182fb00ca03ba033c7af0f6217343d9406581fe05f4086806500ce0bec69f8139085e06bc1a4833906960c840848187100a0d2c1a3833906920e8c0d783210212061c0ca83a9036a04cc58341b587520c840da8133187906d611381b50f821e043ad879f0e960dbc18682f30a963d542c041b5836a32ac2ec85470b1e0c4c20e8756836b1dfc3ce858f0626154476f85ae832b1dc4161876e830f0ea476881331889042608489630e7904e603382fb1a7e067c0d780ff02fa058c0868065068e0d2419c834b064204e439e873b0e521c84398871f0e46151c2b582f3054e03141b7858105221b8439286471c7e071c39b413982721dec3bf87811956117c7688101188904e609c87470e821d243a58c4305e6117c0ca413981e60dbc0da8139030e1ec20dac7a7030f163c07983110cae1b940c387af0f621d5c17985470b01061e1b781390eaa1e943d382f30bb2160a021c0e9008504261d4872f0e421cf441d873b0e5216b474e82be808707940214091805235dc1df404381fe061c1a3833903d603fc1a481870086019c0da841506720ab40488103002e3402048cd6302122672021c2fb01fe061c03381b5082a04341a3834906720d2c15681c5085e0794048806f18f2384c02180fd1abe122c125839b08ea358a125c3ad03d70de46dd41e585f603fc0c38339068e07aa0e2c2fb01fe061c1a3833903d6061c03381b5082a043403282ad038a0de421e85791ac5071607f8187033e1054028810d00ca0d1c1a4834b0389024604e80910759071639287210e7a20ec39d87330e4609bc0e285d903c9061e17d8d3f00cd043603381af021904264f2810913d9043617d80ff06920d1c0c380671a7e03bc08682e30672040c63c81eb82ee36ea0d1c5cd0eb9043608681a301fe0d2403282fb030e05dc39d41a381fe0d2417d8187021a05843fd80ff06960d240c382fb021a058442880ff06960d240328187086e0bec1bc83ad02c20ce419081a30496357a0d1c2890cca3cdc41386e310a60dc469d410d81fe0d2408687f301fe0d2c1a4881b0672203c2c780651032151c0c3832105f60e743708653034609b41d68365061d068e0c380ff0692019440c834b1036151c17d81eb06960d2440d81c3038e357c40a881d0aee1734318839b17f50436086843700ca03fc1a4833906960bec0d142898c66151c41e41a38642068c390873d10761cec14587288347061c0d183ad06fa0fec144428b873a3d541b64289909e1fec332826f17f5068e1908297109e21443fd832f073a1b84329836d104d043603280ff068e0d2419c834b06420bec086872303460a5c40341a3830e1fc4400880b10120eb41be880d0b9a3c040d1417786f20a241d6416186f20a2c1d6410d886e019407f834706720d2c19082fb021a234443c88d5118a22dc3b8854b030e0a5c1d686d706f6236443185930901043603280ff068e04340b088cf02ee10cc464417780ca03fc1a382fb067222d42c7828f030e0c841e9837b02ee0eb21e9c8d710c20c4432b869308ed0a3e0c386d702ef0a5c3b74161821a061c07f834706720bec0b088b310e605dc45c86d7052e1d7a0bbc0ff064217342c4828e82c304342a8846101fe0d1c19c832105f6163c0b08877096a21ec2e683d31d4e1bc432986f902ed12d60c386d7052e1d3a0b0c58f0aa203fc190816109030c4420ec6570dca0e76179858082c303fc1a3832105f605841ce841c82c3061c07f834705f60df40b083ad10be0a5c3a1441d830e)) (q (ReplayFast.packedGroup 6 0x2006307826a8feb1fd457d47ff87e639b23fec0291e151fee1d5839112491a8622386a08e6325a47d0892483d707ac6d64229845234743984337866e1fec2ef85d712f11fee19b89330ba624ba3c2c5790f091fe621183cc8feb30940888bc28f6b25144a485cd128d0cce487833311f51cbe48785dd128d179e134872e8ae31fd460b44678896119a18fc51f063d10260098408888315d43da425385ae094a074c44101d10aae15585e688cb15c468442e18ade1192135c07904d5094e17082528feb2bcc0888bba8fe71dbc3b885cd0ee5102620480d48f2b0bdc0dc47938f261e52216c941127e173449e40d581aa10b23f8c87110de17344364071808a15e418780708fd737ac2e785d911491f0e6f38ffd1fbe177c3e147e98e7a1ccc2ee872a8f83210c42785df10591ef64a8873c8f7725a44b385d112491e1672b8e7d05c91c963c287250f791e1e395873b0baa1cfa3adc7850f7617543df432b905a1fec1398816864f0cac40f8823064e2082343cf6d0d0e3fdc3c341a38eb6068c3ac410d91da043447747b99bd6258444a47b790820af615e8d8510a91e4e3c985cd0f2d0f1e1e38d2112d6174449345798af23dea1c1c3870706146a3dac5611a850cde4b489650baa2492198c33111520cdc47c832912090cc61c5833111511e9e3d388808f5b0e1c69c47a7912e174444c47a58dda013472b81f30b0e3e8a3d1c1db00b51e8601984d28f3f088c55c43338666251a3cec44d02223b3a3cdcd4b1b91152e098854a82bf057c242478f8436133a233c4970b3a119a3c0cf97079105260a48dbe8eff12445fd477d872a125c0ba477b9f823a4c5d84531872a125c49244178a7e14c420b476b87ae1d9e0128e8507791d9654d811b15411d5e117822717d91d560888a928ea32a641118a9a8e97161427641d783ae13423a4c1171849097e0998bc0808307fc016837f1bae16dc18a804104be01c23a2c5bf03551d0e2d28c048e832aec04e8b9c8e6f15c41e547359c1e1462050c51f01411cc608d8ab68e5f170428d4729862e37ba1c8c6e917f60e445f647258ba21efa240c48102091c7e223855c8e1339947f546f79bbe2e9a378c5a91b650f0e2b7857107851ba61c78fbc80f701ec74440f999f6001c07c41959b2e06542fc46dd82222ec22ccc1270e7115de18a826104290c7e12d80971b4600647708219008e148c0f98df9063e0a842cc81511a6914762bb851c8daf00840128b128d8b046c6fb46a19f66381a154c2a9055617922b4c56905f20b0234ac13507e2044472846938d163b8a343c5d10baa1f02054c4ef01511a161dc81bc83af07440eb801c8cb70c5c08e8f7104310cfe10c833f04250afe01082be8c8717e467b44d3822e134a21ec579087918ce0fc84bc8b5f0b2c16a85ae8c63091430fc0291c89081e10384ec80d301a478646059d0234c46e345b582d23a8a2d9c0c9088516be118826d07590e5e1778323072d16b61128bd4843b3014595821d115516ae0128efc85e70bcc7974337866a0cda2c9c0290779163e18186d68b070df469b40898042022212ac52304a9091e01082468b03262c7f7446589de11922bec98b1ab5159e2bb8cf08abb0ecc7d2454f82060b8a2a5c13517610ce61bb82f706720e9a2a4c6b90d510d4e1a98e348a871564755434b8696347a295c29515e114a62b08416851f0b9c147451382523942269c1311ca1133e01e8250896b073c26844a785a235e2195c32b06460ccc4144373823a04fc08042958c86303208cc373052a045408c8af4887b15cc21e44a3840a13aa09cc227027209140008fc2860b098c10c8213062a08e2148c30505210dfe0cb82351e3d0dce7be8ae8852b0dfc1b9829516850dfe7be8b1085030dec1bc809681f703ec1bf8280859315c41648695083d122e72e809881e703cc0b28bb08903006c10c4185830a342a23bc57703aa0b9223ac90f128e0c9c483429582322bba114c027045201fa143c6ab08fd03a6222843f0b0a3e7a054c4c5048a0fcc73740a781d202a4143849f08c201cc7f583fd0212029c0c68d2d052a11dc23a804100da00b47d74477893e4042053c0a901d201cc24f8d7b093e02a41fe810901d23fac0398461050e034c23b853509023ebc24f80a907fa04240748073014e10b426c8e4e8903034c01681fb1b9e05242164477893e02a41fe80e900e613842228407082d11d624f83fd05ba06341be8d7f08ea101c270844488eb122421644618af23eaa229c04d1a0e0702148c1cd052110de014812c885f16ec4bd441d92ca259c2ed8924882b389c0719002880315e42bb83cc87a704b467f8d16878f25b44b785db12550efe22385a11c910e7624a8a2887370d9c7504297888e0a5a053c49b014d0dc61138e670d821b2c67e86031a2e0004096436f84420784787436d88320f3218cc3191bad0d961b2882f1066174c415436586ca215c2eb884486cb17542ef884886b3153c251430d80520c32197c3f1048a16ec289430f809e133c1e8430d8daa3b5a17dc033163e181468b42c3845a36b215fc0391e92017a158c5a91e110a5e03c8ff2819b0e0c066429187063e52147c55306660ad2145c55d05fa0b0206ac0d518fd0a26772804285030d14743427f846227f2125c3d7034104be1eb812e846335147a689f50a8614dc12582310979) (q (ReplayFast.packedGroup 6 0x33f414281290476355c28d81f510c902262908edb076201e411889f313ee077c5f883d7050a1ac404485f90cd219346d684f70b25101e01980250d2a0fc4269852100a202140578bb11792089c0f581af025208ec2408598870702141368fdb034208c41eb8523179d094602081ab0a4200940198a0714120e0c5f9812d044e17e41288bd103be0a1460b4383940e02140d083d70a46305a0d5c04115ea0e0c2908025133a266c0ef8af307ae1b540d585f10cd21c0c2dc8b1f077a076c25584ed15fa15ec2d084910bc10e0e1c1852100a2021457480af08f6106470f8af307ae1e421c1cfdb0a42111c1f88ae909263d3c098860b0d4a20a423f431b897e04ba0efc49f0a4213241878d570ff23b646838e4b01c6161c27181a98aca1112022c3d716a101060208a9d00822a9402080450352077c18d8383153d0c6e0208045153e077c0d4804115323f6c14d82ab8a42096480741df8352010402281df153e00a409685ff0d3617e43398cfd044e0fb401e861f1cfe08ec0948aa3099e38c42908a9515262a8428c865b088e12fc54d8e1d0d8907d632d900c83bf06a40208045153e2a6401e83ed00523f6c5518a950262286c72841a9808229d20c8c52103cd04de2908f3a8083010460881f5008a010409b80a7179904de5788137194a32fc2c58cc2826f058c32e813717de089c18d8080826f058c32e8bef044e06a40988cc50b163342020c045008207d42038137014e2f3a09bc03d07da00a41d88079014e2f245ea89eb086e089c2fc861f19fa19cc11d8241047a39fc29082590a32146c5e984bf1c6204dc1e5841b1a9608646ce8191178e1794259862d03be0aaa203c1f5094a306c2038bf0894b00a401e83ed094a308c76584d30bf20a8461444a5894a0e0c5f9831b1d95129601484a5044e133c61085798b1630b2252c03d07da2fcc2698bf4870710dc18dc5f90543148412cc49904b1081e03982a101b23f2a020c04503ea2bcc5768263014e2be457a852106362bdc24c81e707060964381899b133a2be45768af515fa125c2d08f9d0ff614c44b3857b0082129c7c782068637098c01e899b133a129472a8aef0c0e01043618aeb096608847108afc84b300f41f68cfd0ce639fc681812904761cd20fac52501560ff413681b7040a01d407680e5087607d412c4263814e2ba206bc0a7161d01167568a9d1d5a2a9406b8ead008a098c18d8a9715322a8411684370c02361c229ce2115510c6e255886284c7011406b8ead1fb62a5c54a8aa110c235c42fc840d1e8a2a8c21384991a663be421f804d061203ba06bcead14e901c67f680d70e11011679a8453008a2a745528f5100e210dc2ff869b0bf22a8c5508ac9152604cc3b28cef155101c64fa8401063501161e7842b008a15e40168263104a01c2438cbf507c22f22229cead080225fc18dc5210dda1324229858084c7098c18d8d9c8a6b14d47f0486f80423f0467b8c3a811b17e433985fb011a38ec766486d99be38cc64d486598323bac5dd4863861e13242908e471a1a138a193c3271c81120618b848090233bfc71747f782521df23a1c32b07f620ac40882730fed17067218742870717041fc83f70706122241fc12302161caa203c83f182d0dc608b8aec82731d341fd87b6822b111c203403b8d1e2fea00fc9fb182227fc1b8803b102e089c09c84ab003e2f7c04081db022a36645fe48619d962a723e9c23b1b0516a638c87d307f61f620fbc0ab1ece07dc01685a88d8f01ec3038e8c8b53149c6878abd1ec114767cc85a90d8d0dd628e83748ff7058c3fd4027804e3f72043c3f1010d12367a8848c863f3dac18f4253859e094a42fc0f105c51d5e3ab8dac90bb360c5e540c38186179242dc027045a3f946fe408d8c0e19d40464859957e2b344c7898d102d215e5ed8be713e227bc40b485584622692429c4ef048a00f437985110c1216e433b8eef09090f561ea89aa909b17e474945a38b0e15f21bfcbed0b462fea066c02d032e09741bf80cc84572c8411543159cee30a206bc233062a035a425cb051fa62d4a424cb7f048a2fda423c15704c21bd2420c44d1c0920fe2c58c1e8e230164388483d825200c471148399a66109c41c4821832e0c6411a88211e310aee15d82e49077016444945338a66353a41cc031073d20de08c81270e79166608c8598905316e46fc482781d63efa411c4471f4d148e20085230f4b132468387a490430aec2a2448d891a34ca36dcf99048a1b2c31f8dda8b4b16a430085ff1b0e1a6c79f8dec86371b6c18d80ba8b47168c2d28cb0903f088c1138c048123089c048481d87b619a240dc58709d120662c380d4902f089c03f803b8c0200ec2fc4561844637a2294c5290ac23f8240ac5b90a21204e08e818a901b0ecc406480f99e6367a0d4c1a90101202e099880a807718f43688cfd007501c60fd80708a9708841138b22810f152c043480b8516202a302c4ef0c09035622280d5088520061d888010989101e1d888010285022e303808a81ab101c06a480d90021bca405c31706b920261f887a081fb0d4407e47a180421e82252c1310949201e2778eb4900b111c08b84931e0912d627184b509d910260108f0a86eb14641c18d40838f006c204403b844e13bc12283f306e204e468b86ef0de639e478e850f038e130c01d83751c51) (ReplayFast.packedGroup 6 0x1040538087079e39dc20c801f17ae30ac1f08c24803f007c05380871c9e12fc1e784191cee02244388bf281130fcc014824501120c545ea82c71845022621b8ec51ebd021e00f8041010e02246178bd7184a162c61940898052022460d8a03140a205a044c029007a0c341ef83d317b9021e0148041076201e45fc8bf317922fdc5f883f3022e394c2778eb7176a17e467e86491a0608ec6ec8bed1f162f6c6b884b3045a115c745401f814e2fbc5e68041003e304a01dc0ad010e00ec7ed8bf68077021c7ed841b03d602b401d8089176a2f6c5f98133004237645f64087815a106c0438bf5179220245f940878836021c07b8c28810f022420d8087019e2ec44048bbc819f021c20d81eb00660fcc09a8dad0c0217e46c38cfd1caa033c0874135807608bc09a8bc702662f2a09ac03b045e106c01081eb07e6021c08786070bf601f4404811f980204cc5f1410f80661c1472a823b10b9021e20d81eb007602241f98bbf17a62f94043822f18063e2c11d8c2120161c12043c41b03d600ec5f28089177e0fcc6d681af0c0208ec6c38f8b021d00ee044841b03d60fcc01d8087177e30a4161822d035e180411d8d871b06043e601868f1859021e0f5841b00763f6c01983f3010e106c01d8fdb01ef2f544048c22810f0b0c11681af0c0217e411d8d8719fa021c72a885d019f1a3c5ec403b83d6106c056808900660fcc5da8bf517ee0b0c11686010bf206bc6c38cfd0476348c72a81291792196c01d8bec815b106c0f58089006600841e980cf015a2f02067c4c50c0e17ec40f8dac815b131430385fb09520084136813310ad022620d802103d6022407b8c03015a131467f80ce815b03dc0568bf481ef02b4044841b00423bac30385fb0eae30140678bf6815b0224078841b03d60fcc0428fdb02b602b46018bd3021e04ac6b940ad81e2047c775860b0d4a02b45e5839d181102b677586070c32113c09a8021021e204407b832d06520c943f687e51ac21f9a044c41b004200cc0f583f3011217e42fe8cfd0bea1c147758d230ffe08ec094842517a608cc24f80ad07460a64143818c884b106c0f580890bf233f477584c517e90226212841b00423f040788c0d1fb60222212c41b00423f0401981eb17e60f4c6114421888e3d7220dcaa5153a00a40f58983130a2a8c40b8a991fb62a541638aa083d70104612841b0082008401980b71856304c26988f717ae2f0c6178fdb17f2089c0f581af025208ec32d8c07157230ca20dc041154d088e1118ab915bd0b1e74982c70bf101d629380ab00ea1392203c4490896193a03ac3cf086601d2151c7531ca10a7667e82058fa61c12076c04118d90396293820500ea0a7415180e501da10ec1bc856709450f960558527040a01d421284e487bf1a2c31843cb82520c72163c67f19fa0fcc163431d9b060c72103c0ab0a4e0814272848f040d0f0e2b78736870713c42798e98858f124c22381311046141c1634359870208620f2c3f309de07946b9431b895613ea186ce1b0de50b867cc869d0de10afe13c8ed51bfd0aae1a08def024103a61f8813101d23d3a150c227045a2ad2143c0d90f4501c67f6819b00e104b601e83ed00520ec403c8227025a3b742f4861f0bf21554256823d0ce60aa41e18eed1d9a0ffc6b682e10d76365c324858d0d110a16765869284bf16847c88e2084b3168424b850084a30fb401e8d6e8457045c36e421d845608720fac3d7128d00160f0800483bf0f5c1f680251a4635d445686090956076c33b831b09cd06ae1d8870081d3124c14340bf86b23d2a046c085049502266108bd10d5a2ef2020c089182202fc020808915e202347ed8f510a422fbc60582590c8502fe020808915e200840468bcd1ea214846058259109a3032046c089008200cc50089fd181e14841f88c0d088e02345e68fdb03be2fbc6058af100421a540968227177217e42ff81af19fa19cc34d823b1e7a146409484bf09020f2c3338bfd08e637da046c089181a0fc402087a115e10226074808900820144042852109323d446118c1b07ae02fc0468af9034217c43348dad1d720afc1288bf71a2a164c10d881f1782076c7ab8be6833310840cc81c10e961512074c089008200940198521142a28446148c2301d23f6c5fb81df18362be41eb830d1c661a5440f825f17cd03a661183f1004a00cc5ea84d315f102fe1eb83da811307d40b181ab008200940198f511fb603a41428089182e2fc45018a05025a089c30085f90bfa1e646c38cfd0bea368460f80bf07be3862044c0e90a423f6c24e83ed05420aac046866919ee11f45f9845901110a1601283d7182e2fc409682270c0217e42ff8d8719fa1a6c60f85a11c3238846d783e5077206bc6918469047604a408d85710cb62ffa0fac1ab008202140fa802500a23d4412881a107ae2f3c60b8c1f022e3a4c2d084970bfe3c2434d844d08d62eec1dc87ef1eb62ffa0fac1ab008203a624c80251ea214844cd8af307ae0a843a281f50cd2036468c83bb15d610340cc80e8829b053479c4251815e06420fac3d70b560f6c2f841ab835630845068a0b008202142908af703ea2fd4113825103be30641eb830c84a32fd457b857917a507d650581a107ae148c60c41ab808206ac128803307e200942698383080e111c2908089025a089c2fc81eb035e))))) (q (q (q (ReplayFast.packedGroup 6 0x56e0128001040900ee09680410002056a00fc001194604b4020801f03b600ec0f5815b840e056c36041eb825a000401281eb0cd2081606e8205166507ae0008ca3008233f43b581588077076c1d88001194604b40208079096212b40d78025007633f433982a902b20fb41eb83c3025e04ac59d8b1f1a0617cc11e866b09820eec35e840f080e0e0c324412b99fa04b4000807909de04ac2628d5503ca2cda0acc00116ae1314599403b808200040ac83d716ae2ccc01d8b5882b317c40128b1e807713bc3348637048a056401d85d504f506be0008a7482b700040208a851ffe29ea00fc3b10002328c096804100f213a42bd81eb035e19bc33486711b0e33f42fb822f04662a1454384ef02b6355400f8a80846719cc67e83b1000201e401284c5055226dc5ab83ed07ae153409785ab1a062c7c06086a905e2090411e8e28845f04b40208001040e13145ab8b6b07ae340c710826f1111081e54284fb150d06be0f583b10002328c096804100f206bc1028a85150e13bc0ad84fb003e1b046aa8a80840b0104000802501ba2d5c5ac84c51b0213ea0f5c3b1025a01040008b3b14f62ccc5fd845d09de0f5c0f28b370b76124414b87030bc107960008085003e126405781e5161d06be05b83f3035d079624b878c835f0ec40008ca3025a01e4277824502b22a1c0ad801f0d422a020adc12d000229e47ce8d170c1e1c1a0acc0011002009426284470c1a1a040ac83bb07ae2d4c5ac801f1f3a2c520acc4c50c1a1a0430386c31002111c01280010772115c22882fb09fe09d42f18b6716b212644294135888e0fcc2dd832f092212fc1b68478825b000457c412b80022a1c2628bfa81d3111c0008a75097603a208fc001169e29f42dd803a821f11b42dd849111d103de40e80dc81db13bc70340e581da002c1f980e501db113427783f30d8e09ac003861d0c2d022e045800b01cb003430d40dd87ae0ef2045c12b00f6022a040c4011fa1007e00080811fb602dc00f8aec819f0004576401f803e126c2368001019e385c25f80a915f1033e26286070d860fcc1d88001019e0f5c5aa84ef1f3201ec4258b40819f131430486770bea181c3358025006600041dd805d081a036421f84190a9a2bca05bc04100022bea040cfdb000201040538a8507e6007c1d8849b00f229ec1228a83010239d470b8a77097e2102040c001150a328c53f880d00022a142778245089a29dc09f8815091100ee01982450a21007e24d80410002029c5a58b4d14fa13bc0198fdb1662091400f8511089a16e4581813f0911007e00080a9101a12fc70b8b448007020467c8ed28003000c00080dd153203740678029016e000c00f80010076089c1e98631006234cc42c40dd819e00a405b8003003e00cc1e98bf3003e02dc27780cf07e63fe4014803307a6000c000803b176a03740768e75022e2f2206ec003003e033c01480b700660f4c000803b093203745ed89f313ee2fc409983d7048e1d5a06ec01f005200cc1e98e9f0d6217e41eb810f17e1033e0008a9d003e02dc001803300420f4c5f740b79822308c001801f07e6000401d8085154a21245fb8705035e181c40f85fb050a3ae47e98bc08007000c61180010076000c05b8163093202145508c0d0496305c2138d33021e121c242804d0bf20e1c1618eb7023e056205bc0031fb62f42001c0b7003e033c27780010076126407280f700062ab476586010bf2361c67e810f155e340c11d8e0b01ba2aaa087c01f07e6000441c803a81ef3f6c00f80cf09de03941f9800117623fe455940ed800200ec24c801f07e634cc6b580310a250396000803b019e007c1f98fdb053603dc076807d01ca17e4699883d091903de0148a9c81db00f400f800107e601f42fc8cfd1a2608ec6ec8d83153503960008a9e819f000455240b7816e007c1f98505000200ec24c8fdb17aa045c74a8d730bf204a40958cfd17821c1411d831c816f3f6c05b80cf01ca03b430385fb058604cc5e340ed803e0fcc10240e5803e0fcc74a829d0bf1033e000803b0932007c277802100660fcc042877b0bf2033c0018bb904960e7c2138bba819f00843bd86010da217e411580010076126400f80791762113450e81e5179d02de00f8021023201f42fc8cfd016e033c3ff8dd91795033e00f802100fa18046c38bb70d1e2f1205bc01f07e6008408c807d0bf233f4382823b1ae604a4000803b0932141418e401f8082007a056ce95011b354c3be40898462294200fc0010076022400f808d004200cc05b8c1d0e920a8a00fc08d010a007c1258c12803f02346178bf9003e304a046c001154d02260008aa718260224000803b17ae39d46128d330032109c01080b717861fd46b98fc1025217e46958cfd0e0a08ec1ac4089811202347ed80ec81132fe460e8c2f003f0f5c0964001814e01040008089003e39dc1e78c2b1dee2f5a00fc0890002029c020801f182602dc5eb8c1d005200f42698e9b1855022600080411849000600f8001011201d460b4089800202241e0801f0156010429384e5181a079c072878f184102260538bd08003007c74d801f0002022408b8c0f1d9617e42ff8cfd0c4a01d41038e97183102260538bd28003007c0538041000207dc5ec8bcd178e216c5ea4001858e00040148c1507e604c472a86ab0841021e34b8420803f) (ReplayFast.packedGroup 6 0x3600683e301e90006000874085f700044df42f580022732178c00113b90b460008ae0858f00044eb42c38002276215cc00117190aa60008a90854700044ed413b800204ea124c00104910a760008ba0853700044e8429980022dfa14bc00113750a4e0008b7c851b00045b6428780022dba135c00116e9098e00089bc84a300045c2424780022e2a122c001151509060008b86847b00045d3423380022de2117c00113a5081e0008baa840b00045b841fd800227220fdc001172d07de0008b8883d700045d741e580022dda0efc001170106be0008ba4831b00045c8418980022e4a0afc0011745056e0008b9482b30004544415380022e3a0a1c001173d04d60008b98826300045d4412f80022e6a096c001130104ae00089c2824b00044f1411f8002272a08ac00113a903de00089ce81df00044e240e980022782072c00113bd038600089c081af089c7988502819f1d6413a876e819b03ac0c681890742049205cc40f082217ba05bc3130ebd02a600c8e38813b1f6c2e687d8811714141ca85bb092a1cc2001c227000502160008b82810300045b9404180822fcc03c809d00f501e6000804115822a3c03c807f814a398a03cc0010a0a2a3c0208ac1014a126445d8acf15aa16ec0008a8f014a149c3df4041954201e4020807f1f92000403f802d09de2b940ff8ba900523b8c6cb86011b0e399c2558d990ded01fe040803f013e36dc7ec823b04ba02145208a3f190a2c9c014807f0c0218f413b827903b601cc0708c51072a3262042c03f013e36dc11d8fd909de02146e386cb0c0618fc21b8277135a26bc5f0408584762d1c5258a491a5212a40ed860100e618f4070827918be0e546654081800213bc5cc8ae5095218046c38dc7175101e603c807b80022dea03ccaa1013e372c6db8fc90476297c5308c9516ba34a40ed8073019239ca03ac09f07f9013e0fe82b880830004550804115ca089c5d640419b9636dc6d88d930082207c1138a61019901066d88d931b6e372c5ae89af044a03345a1401f8bba2502000c01f00022bd201ec0b9081500ce2dd84951255007e01e8033003e01040008079009e2d345a58b4f16920fcc24b85bb088e04c423f86a30d4e15743688b450dde01d4598404f806600045a58033008200045a6801f1d3639dc24c803d0066029c000808509de2d3c5718b451662091437985110c1616e4312848908261fda019c033007b007c0008262806701040008afb0066000457b800115f2007c73b849907e6013c00084ef133a2bb4579899b048a1b6c01e86f301162bbc288860715ce16e4361814d091239a40a98aeb03f600b457e831b1b31013e019801f000202ac29381e715ed00ce00f8041000200cc57d846d07ca149c0fb8f8f1fea2be457e85c30b4210ba019c04100022bec019813107e200040278b390286182c352842116d1013e0198131088e0fc41d8807909de045432686a308422fea019c44707e20ec400f80a70082000403c8b19163613bc14b864d0d821b3401980d7048a03b458e4033814e0f9418d8b1c803f007c7ed800115d2013c000803315ed013e07480b68067007c2938fdb035e00041368855025a126401985870b0a02a405b80cf00f6013c2138d6b0d6a0202067c12d00022c4c0728b02815300cc2c28587003e149c24c8da9035e00041368855025a01045078afb15e22bcc03dc3f300f200941eb83db0be219a458f80dd0776076c25584e7097e04bc128867502521574244845708a23aac49f4033803e149c24c8da9035e00041368855008200cc03d80a901de1ddc06784ab169a2d5c01283d701ed03be24c85270066079c7ed82db059a054c2be848905260a340fc83811e8203bc22285290ad20d6a067c041003e0004136885500f602a424c8527006636a47ed81f30eee13ac2be84ab03aa0f2c1f9801f0a4e06bc09680011a46181c36184fb169e077c5ac40a98932149c0198da9084e35ac77c848502a617143bb853f0ac901ee24c801f00663f6c0968085016e01ec027842702be35aa03dc0b70932007c2938fdb035e000403d8bb116162c0c24b83d7127501ee1d9812d09de0fcc00f852708da3f6c0d7800100f21134072807b0c922c4c36b85f30cea19a41eb85ab0a9a0eec17a8944809f000458280e5162900ce21485b31e71007e00f812d008200040198a8514f613bc122804f15021264699842700623524288404f800229f41d8812d00822a1427783f300f2111c1f3864b0d4a1b4409a8a868067007c0968041000200cc5a68b3109de02a425f8e17023e2d22019c12d006602dc05480ce809b0b4416e804d0f0900ee02784cd07a100ce00f812d0082000457d84bf079a106470b83b10066000403c83f309de00ec59b844703560f9c30786a51cf614243bf8478807712fc70b80011002111c57b401f825a0104000803b003e12fc0958a8514fe29ec1f984ef048a143c369860f0de504ae01d801f097e04b4020812b00022d5c0548b32825700ec00f84bf07da0f5c09786750cf2183c0ac812b1a0505660968041000201e459d8bfb03ca1c7c59b412b848a02da01dc001194604b40208b4d14fa2cc45a2836f101a345c591844d0c0e2c0c3618f9902662cfa00fc3b10002328c0968041003e12ac01d81eb02b619bc3348d8719fa05641eb812b16762dac710826f1a05)) (q (ReplayFast.packedGroup 6 0x1bfc32b86bd01ee090c11f86d9016e008403b811702d609f425b81e30762189c06d8035018605ca0b5c273023d02de168829903be13bc6ca800b028e02dc0a9c12f0182054a0a3cc030182063208fc3930c4e045606d8f1081ef13bc15f827904ee0fac7e340b78532077c168822709de00040108d970b3e3654136800b046a02dc078c0c1052502de16880af016e04841158722816f03c418b80b681df0b441538e25058e03bc08f82fb018208d418b80af0ebd002e0ef829909de0b44000802100ee111c1f7811519ee089c6cb86010bf2180c2d3859f1b0e1b4450e8d55035613f428583b700160ed40a380f71cbd051e67b86010c5e089c6c78147074905660108d8f1e2e07842f7805b04ee197c17682430731045600081df05320b4408a81e4828f17bc33d83d8822b0fbc27780770356180c74a81151fca2fec7ed81fa822b06f404040018002056203cc13d1025000653a8aa100f2000408b875502d63ec454a4001822a2a5c5528147022a000404186011b0e2a74259845280030004150411580f236d40b5831d153a0ec40a38aa500ee045400081f515322a8c1138fa91c5d07d603c8db5154d06de6da82651b1a099c04b8019008e378471c8305062e0b940ae80eb093e3eb203cca9d14ea07d403c850500ee06dc01481f7040a05ac04142058762045400086010bf2361c7d48ac31f32300a0fbc1f500f204540008ac515ae30143cf8adc83eb2a740fa8115000209946cf85210f35066613280a3012e04f40cc41f5822a000418e8ad915962a141118ac6836f00043a841998a42203a0bfcde1068638e20b5c31d022e2a543aa810702b21d9475f813d002e3c5208ac11514e90536399878306a21ec20a4c1551e7104fe0cb804903de09740ec411580022a640608a95154a2aa42c58aa0821f041400b8da6814317343ea400180020aa405285270142079c56b40a180020aa4127800115a22a0c15480a50a4e3cec54a811701422b6c56e83ef028e401404b80190252108435185fb1e86020a050c00115a2111c54182a9028e149c0528997132a028412d8ec9053e2a5404b8acd0436045c249812907d2020c2fc867f1ee9000653a811502b20294087831f049e3444705831d15be2b6400c8001156208a4565411582b202947ed8a95028e13bc0208117049e344400c82131562086c7218d90821f056429380a503cd03461f78420818303040878fdb0101030608782d10532030408781e5044e127409f84891b523b041598115021e03440ef8521029216fc04285a11d1612ac2598205029a0662068c029022a14146ec849d027e1224087838106e609aa060c10f02d607dc06080a7048903060878251004a045417d846d05a2089c67b86010bfa361c2fa866d02fe091c7a882b9048216847108e191c2a16ac06884ad09e60304232417f821e04541688cf7044e18046c38ff10571034667b85f90ce6008401c83d701a20f120b5c10f0532043c0b581e5022a1134168811119ee089c30085ff1b0e1a6c04285a11fe2097c0ef8521128e20d471588bc82d7043c19641478052008454e41358d1e39a411e85b70269045603d810f8146051c24e8fb91ede3a0c087808b022a033457f412d876217f433685f9004201dc1f58fcd1c290456087814705aa15042e2849b0911043e0518fb4821300846d686010bfa18f42fa82791ba20172074c5590b6103960b585dd0bae229a070c4911a35022e6f783811c1902267908d1d1e9501d603a807f0212150429b85b101123d446a28f6b025a0a6c08a822f01d216840fa4089821201fc0f3808b13ea01d424c854105aa0b2c2e28f73090a109c04482f114be29c40a383ad0a6228da044c9f50112150416a85c50a6e16c40848ef1025a02bc08a822f01ca03a40bf81950f75022629b85410b620b444d981470111022e13680a504620a6a03ac07f093204240db80a700ea0b44070811505e2162c074407f852e3dac03f4089859609b416a83ad0212267c4d68cbd137101fe044808b13ea08c403f829a8117022416a85410b96042415683fd01460abc0458a6714be3fec11d810f14e1022e084808b133e26c44d6849312d216ec4dc408b81162924517858b14a5022e113807707623b8c2fc808b146a3ea4519408b80ee04241618fa901162992161ca5d0b1629aa157c9b514c629bc51d858b14e50ab607482d501ca0b0c04485410b9604242dd896909220452044c2d50a82172c24f80890586039407080e90b760d6414d4089893e123c16a85410b96282c0448a5314ca28f422382ad0ffa26e2156c2d50a82172c505808914a608c453983ef14ca111c24f85af147a123c15782ad0b3629c417084ef18120d7408389b900ee0b5a16cc077022e0b5e75b86030355022624f81090a8214dc16b82d505960b640448a33147616ec2d88a390b4225ea044c10906da02244fa85bb014a1efa1b6c49f02120b54165826d072a0eb47c38a1886b3042411885af072a24ca197c1c10b010cb60538158832b089c27780770042065467b432989de168403b8ff11b221b0422a8a1c813b02743ee4325914222742e6889e863b0104569416b910e173c44240f9889a0ef43b380f90cd1008e0f08023044205ac733431b892224ea18ac5a1092e14c4421835112cd0c4e0408287061b162c04240f5844e0202073c69f01cd) (q (ReplayFast.packedGroup 6 0x32cc116811704b104d602d8b3519623b1c63d413184360d8c01a405380a604c43f185dd0f9904c62e785d70f9502863eb80a10b5104be57f80068257016c1d586e9107d00d602d8034824b001c02481cd0129047e02d82cf11c504565928c8d189e2014647410f9bc2001a07ec05b17f630e46508c99165a327c64881950f3903de1e380f70bb2174c2ef893881ef03dc2eb85dd12f903de49a85cf126d03d602d835f1ec60d82078c05b15d903be02d8c570d162c4a006ccfb001a3de202dcfdb00b5031663183d718d5030e66d83d71991016e293805a816f147c00340a58cca213a02dc007014a079c00380a500b6093c68880970032011c7c28218816b321c6268495191502ce00381510702043c69b40af8b421022055c41d015617742ec892e815724c42ef8976810f1cb4388872080b7149c00380a50d9e001c052807f00b60c7c00380a500ea094c04382d30a5e14ec2b9898b0c6607b2043c2e503e6168a042c0070932022a040ce2d020901fe00380470296024a03dc3ef010e1b22038c33d01f9016e00380a504ae053c04b405587923aec2a440538fae1f542e887c6809f001c0608def1aba30d2026c235009d00d6595821c801f001c05181368013089c0c3400780f60b440f28007053203041438009061a0202004c00709320a5c1318e9b1cc60684000800907ae0954119400783ca01ec003807f05a200a4149800f000200d4053844704c60a1c14c80850926045c158858b04d601c40404035853201ec0078001014e0b440558312801f01ec149800f000e00d4026823307ae127c290831b0109013602882d1009a02ba01ac2d1001e00d4026c24b046500d6003807b05a204dc1898298801f003c0038525080201fc3d2400f800e0c3c200807f0a423ab42648e1f009a003c05783fd0a2e341c218832f0b8e3fd4271400f89921fe4187804d1d5a148424f8d571a0e392c19780e30b0e06a4431400780f6001c14981e503be0a641f780a709de0a1c16c82d0801709cc4454009853201d424c800700020b4400481e51b52092c10384271ad634cc24283871cae161c77c84170b8900260ef80c105a2001c000829d0262062467b82270c0207ac6c3863d072a09e411d8134800f0024042800700160a6400082d10042077c6ec800f180604bc0af81f90a4e08dc516815b1d26045c30085ff1b0e1a6c27d805308d5003e0ef829900020b44010800f006a3a4c08b86010bfe361c34d84fb08d603d4029c68503c900d60608286801f077c14c85a109de00040e282d08013077c14c82d1004e0212003c1df053213bc1688001004201dc67b82271b2a365c30085f90bfa169c2cf85a11b0e18f431785f509fa07740038e691b1e3c5c0f084af04ee090c092800f034a00246d0805b05da014c08a811f0c8e1a2433d84490069014e67b86010c7a3c5c0f085fd0bea008402d82ed1b42089c13b824309de361c27e84af0c5e39a46cb85a10b3e169c2fc8d9500ee0e640ac8663089219f401aca1d07b1003e01082e7001e04542f5400f85ce0e6433186450aad001e14c81df05a2089c277800119ee18046c384fd0bf233ec36880211b2e16846ca826d001603bc0298007094212b40a1800f01e20a1a007c2d1000233dc30082270c7a07742778d8709fa17f42fa86d10042365c2d0859f1b2a09b40b18117015e003c11d8f1d04f2143c0fb850d071a0fac33d85bd0dfe18a406d803507b20172007c00f035d014e168826d0ada15bc17a82a303fa1434060823b015e04ac08b800f9f1608d4682400783be002c13682d100020a6411384ef1b2a33dc30085f919f603bc31e81dd1b0e13f42ff86250bfa00846cb860300ee030c1da8449143a015413e827903c608ec1218007028e054c00780530bca00d40fa862680a7000416882990016077c010822709de365c67b85fd0c0617fc31286011b0e13f431e81dd04da36542fc8cfb01de030c03b8449143a015413e81e304f2090c00381930cb202da007c0b50319001e33685a7004201dc08b8007001e02d420180b30c4e18a43418621096e04ec78d83ba801f11241da800f0326184c31586b701b612dc0b9840f018a1012003c449000e00d402982c9034e116c202405585a20a640008cf70bf2077c27780c300ee112450e800b04da089c6ca860119f603bc31e81dd1b0e13f42fe85f50042365c2d38603037a045c1c6839300aa09cc0b586830c22045407b800708920b240d5840481ef11241da802100ee016c2f2817108063c1a02ac3b5044e33dc300863d03ba13bc6c384fd0da200846cb85a70bf201dc13b81f70d5e12dc2078f5900aa081407b86bb0d7e18440fd8650840b0ed437e86ff0c2218a40fdc0b30bc907de35c86f901ed06f616880770532000467b85f903be030c2248a1d044e180431e84ef1b0e13f436881bd06ce0dac13b850d098607d435d41dd847e077413b41bd818606f40fac655016d06f600581df053213bc16880011b2a33dc2fc80770892287411386011b0e13f42fe85f50da218f40108d970b42169c30186fd0d76198434880f707320b1413982ed00b6001c05b841f0cae101434681ab881e12da0c6cf8b0519030e0ef800b04da0b440008299044e13bc6ca8cf70c0217e467d80ef1b0e13f42ff86250bfa17d4368863d0042365c2cf85a70bde14b432786890d5e) (ReplayFast.packedGroup 6 0x241c47d85fb0bea0a9c19182e71b5a017c1cc89a11f3500de069821b0d1604ec2d681971622085c09983451762217c41a402387ee0fe404f80a31276243c46f8023005600dc1388260806f22f401b816f02d220d41018868806f22f46b488fb05ce0a9401588df06ce076c36b8069128a15ac58e8dad0bfa17d402f80370dc23cb2034c8df03b6136c2a1851904be250c4a4850918da2c6c07f8c648057177c2eb89450a862522011c90f11be0d9c49d89470046251418384db0a32097c4a180af0ade072413888bd00d20624036815b068220d40b7845f18e6317c638802b18a101a64a3872f121e067c0d688fb06660a94173828f0c8235343238661017a0b1406d8f030f9d008e4a3893b0e5e237c487857b0a8e07fc13888bd040a01a40e581cf0386237c13888bd05de15ec1b381ef09c615fc0c484ab0dc21b8c375815b067e0c8431a8d4d0bda0d0447d82b507320924011883480d315ec4a3890f042a01b403482f903f908560cf81ad1f2623ea102ccd319d62da422d8edc840703ec1ab8d9d040507fe055826083fb0ccc48788df0f9e251c4a281710735002e46f800b121d07d644185dd113d07ce41d87d083cb08fc28a825e83ab01fc11482e482bf05440ea406f805a027c0f2806e80a300fc04f8094800301bc1488000805f0144017406d80a2057a000c06d000101be037800080d701ac000407380e600020f2c1ff0001029e0538000813f027c000402d805a000204dc09b000100fe01f80008213042403d405b80ea016a095c1630255077e43680ae83b3156c2be41398556049a052c1390149046e08d85608113045c04441d581823d020e9c54b03b907160d0822e816702cc6b341af808e074a0d4c0a31e7505ae02481d880db00fc036406f807e01ba035c03f00d5056e0d28a8c82ab068410a4143821e0cec154413b82862c641108b0c826f0df4089c2ff0325009e0698e950bfe1a6c2fc867f0c02361c08b80af04b210ac211825504be131c266841900961bb4200827f0226264c0f9868f004e098c156815a8227081467781de81a70b4403d40bb857e079203dc0af056602bc03d849f00960974200827f047e097c0ea80e304ce096421582e504aa034c1188051017600bc00e85870416098445784450a5203dc3f983a1006901ee069826101a20794057825500f60afc0e2407b815e08c4094807b037903460ee81a9040a0554259813a80f7098403d80d10b4209a43518e5b03e9034e057804b04ba08fc37681a504fe08c412c8ec301a612e420082550846161c13088af055a0ebc09b80f7032a099c0bd81130f6d04de057827f047e0694118825901a612e42008423055a0ebc24f82af106d02fe0c38096815f03c4130816b035607940d781bd0922111c05f813703f202bc0e2416b835e06f40ee816b07ae02fc28285bb04821e5a0d7c1e5018207140b5803903ba0f5c0d78025057e3a547ac8c830bf217f42ff840d081e104433985f50d3601747e280d903f90b5e4f385aa83fb00e40ee83d7093210fc130841908ce3aec3c040bf81e2028c0ee816b035e07f40e281e503f20f5c01c82bf1d2a1ac47ac8c830bf217f42ff840d081e19cc2fa869b017e16ac0de80d9093210fc13084191bca0f741e240bf9d2a17fc34d85f900ee02fc7a342d181460712120c8af1e56025a0dbc00103420902072c0e50f4d01e667b8d250d31001e03c80068117022c003405b800e016c0db42c98e52001a09fc13f000d05260a48006815302a40034199800e016c0cc417f82fe001a0dac1b5000d0aae1558006858f016c6b242c380b621ba15fc05b06e10ae6423800685671bec00342b187aa001a157c05b06fd0ab64108006855338e400342a39b16001a150c5e7000d0a7e7358006853b016c1c8429b9b6a001a14cc577000d01a602d8068852f016c19c42939c1a001a146cd51000d0a1e61b80068503016c253427d882a001a139c48b000d09b61408006830b016c0c2426b80b6163a134c05b08b9099e75f800684cb378c003426380b62fb2130c05b17f5032e065800684bf3e04003425d9fb2001a12dce61000d096677a800684af295c00342559ce2001a129cd8d000d09467138006849f37c4003424b9ba6001a123c6f5000d09167bf80068487369c00342419b6e001a11fcea5000d08f66fd800684733c64003423780b63c8a119ceaf000d08c636f8006845f016c6cf422984ce001a111cdc9000d087602d8dd4841330d4003406380c6001a103cd89000d053e0a78006840b016c65c40998132001a0fec05b13ed01260248006808f011c00341fb80b62ce20fcc05b17ed07de02d8cb083eb016c62c41f380b632d20f6c05b195d07ae02d8b3483cb016c5f941df80b632da0eec05b17dd071602d8bc8837b016c5fa41af80b627ca0d5c05b17f106a602d8c5a834f09a400341a584ba001a0d0c265000d065602d83aa8327016c1d6418d80b60e9a0c4c05b0471061e130800682d7016c5f8415f80b6082204fc09f000d00fe01f800682b7016c63e415980b631ea0abc05b17b5055602d8c808137026c00340a38146001a04bc097000d024e0498006812b0254003415182a2001a0a9c157000d04f609e800682830504003414b82aa001a0a2c145000d023e0478006828f016c59b414380b62c3a025c04b000d04ee02d8c811676)))) (q (q (ReplayFast.packedGroup 6 0x1d8c667874f04be2d2402b83291981013e027812102561cac1908025001e0bdc18187210e4e356439d40ff821e006412940a98152094a07ec0c1027103ee0108e3c81f3136c26a8e5881c3370c04c40db85a60b7c0c940d781ae1eec2ee85d712f5035e3dd89330b9e24c2061c6b3120102462e7890c810707740e98b4b043e3222040c4c704bd017626881d9097a139a026c32100f6003c0128303068e0d3c38987190e2e1c6c0f082e880731a2c09d401d805e0072018c71d0e32173438d402584da064a007c26d0225002601280a70012028c060807519ca298400781a919d2090467585bb0f2e0f5c66c804b04be00ec12e84d901c61d7402c871c804b058c05380d3093e00240518075004a012c11f825f04b20ff4215825d006208ec23b81e50072028c24f80c109ae09043e18c3080730e2c1d0811b180900960078009014e0094617813d0182099c00b8081093e306c61483d70dce30c2012c039014e127c0048c4919c20f5c01280308073029c24f800901460304120803100720f5c67180e119bd00e60608025188e1b9c625402582c6029c22681111d723d6464185f90bfa103467d86730bea00e460d400980620094060804d01620022026c0a702c6034c67b86011b0e17e4113807701820ec47d480da80130094004804d014e00c40b180d319ee17fc34d849f014603046158c33077e12441dc878c809b029c018816301a633dc3008d87044e127c0cf80a301220ff47458fb708b61da43d581b30ef21acc26e87ae80130024018c163009a029a004c02500ba002404184b304ce00fc67b85ff0d3617e4051813d012e08ec0188017044e01dc06083b1093e003c1518109020e04741dc85a50186300a041c267007e33dc2fe866d0c02361c02582270052009471080dd183d002602e82270052028c0048129012608c404b803f047633dc30085fd0c7a19b404180dd1b7a09da041c4b3004a017405180090252024c01f8cf70bfe1a6c04b823b006208c411380290182127c007810907720f5c07e83bf191d0026012805d044e00a403b80c10762002404186010bf217fc6c3869b01f2009402e82270012285c20680a3093e0ff406b859b08b60ea43a387ab02f20802004c02500ba04440538bb3096638cc0048bbb047a1fd207cc4b3001e030c64e80db9fe230b2061cfa919de328202ec0a300f6029a012c0a702c601340b180a701a6028c0608cf7044e18042fc863d0da219cc0618025093e003c3c687751e5609e43cb85d7185a33b406d84711d763372012c163014e034c11380c31dba103467b85fd0bea0094051823b012a025c018804900ba0364079c075093e10f42228587040d030e05380a3018201d41eb8257018608ec11f8095012e004400c8049028a127c10380e31031030e05383d702c6034c67b86010da218f46c382270182030c616800f19ae097c6738279097e3b4c27785d10a19030e0b180d301b6337400780ed0185036e05180c100ea012c118823d04b2097c12e88af017e3b0c25f8e0319da127c2c3827907161f0a026c0d30116013457440b7830e051404b40b1814602dc02d8198809b013405880a30762003c07980db16be2d745a884ef009608fc12f8267047612fc7a98b0681e7028c5b58b5916d213bc025823f04be099c11d84bf1ea62c2a077c5a10922111c1d883ef0dce16ec277870d08c5036e0268491001e028c120849f1a36003c57d404d81620ac4051807516a6012c118823f047a09741338b5b028206940978b6316ca2c24226849f0352038c2c381b5088a10343028b29009a300c3d4851c8163003c57d83d715ee02c45ae89af0146127c1208b610b761c2c4a080ef0aba036a077c44f08de2c1c09e886a81b7028c24f86750d9a3aec07684190476209c06d40b187ae028c24f82410dce2bf2045c0c115d203cc24c80ef0116126407780b103cd03ce0c880ef8932030457480c101a61a4c2fe85f50d1601841eb825501822f3a030c3f90182002c76e81f1081a12ac03080df8b0e09ac16384888163095429080c101a61a2c34986011b0e02c402ac3d7018a015463440b18182034c3458edd03e2155429086930bfa17d42fc867308da02c46398c6905ae3aea058c0d30d163b7420681f117621a4c2fe85f50bf219cc67d86011b0e08ac226803918d601566368ff118dd00e606980390b5637d406c80b103c610fc06f841900aa185206dc0bf012e3fec10340bf8092069404a40bd840e02fc1284069833605aa02fc2cb05aa064a015c2810602200a011c03f013e014401680010125002e1fc8023013e01a4069800b011e0fdc051893b121e222c43482eb04ea078445e805f128e00ac05e883501de16d433180db0dca0bcc4a240ef841a11d206dc6630c8a0a3c1a988fa817b117c63a405f917a21a402f820d106a0404079890680d3008c1fb83f9013e24ec487816902e205bc43487cf106a023c00588df015e0d9c12c8435128a07fc2ef80fb06aa241c1cb88fa80bf0d5c093402b8e5e24ea011c09f0046028c1fc83f7011e00aa01bcc77047a31ba015c23b03b624ec487886906d205a406986d70056251c01b83350d162f54077813b16222c5c09984f91bae117c5d8830b01f100de36b80d304ee18e42fd866b1b5a2c4c7dd8b1680571b5c069823b03b600ac01b88bd04ee08346b486390c76) (q (ReplayFast.packedGroup 6 0x8c00080a3004a352c1c38dc1045e018c6eb824700b900960c382cd05b6088c06b8195058e0ddc2db82471b820172011c3f70001007e0fa8892802f33641eb8cc68027000404f823d015d004600889110122244a008c011127e175c4a740118ba2007a007c7db128e016444f40078606064a000c001002200d4007802d043603fc003802302420b8c00b8025007e097407a8381002500960008011004601ec0458395009d005e000821b01fe001c00880230482004e3a680170211003e01680bf0002086c07f8011006a36ac18b82c9030e090410b80010022001c0118019002a024c094800f0026009400b830100d601ec01c8db100ae068c0f08aea80270004003801102620a2c009400f80fe003c09882f911ea14bc160402d8022019a011c0090105004601680110002086c03a80bf016e00c42b9802304a20c1c0dc40318002086c0cb8085000e1a1c0088001043600c40df82971b76000410d8011006206fc6e28197010a00b40048007035e0a0c4d3834902660a543a640318002086c0cb808500e200b600880010436001c0168031002a02143438025001e1e52018c02d0022000410d8007032e02140dd800f0d0d00b600880010436001c00b802d032e02140dd84e10e4900b600b8015000e000410d808501510046000821b000e065c04280110e4a137434340238ae60bf41284011817e000403a826d0022008c00782ff001209440ee89a7044e293a011c26d0002086c0cb8db905ee0a240c68025069204cc02640118002086c0cb8085017e001c008802d0362008c181830103461e4c02c8030810b03fc1c0821680e3024c003800904ce06040bd852b0f6d008e049826d00ea00940c0817d08c20942009c687000f008c0038ae900ea000410d80bf0026065c042802300e203c2042c2dd05be0b3411c83ae80e301c41d7807f017e000410d801300ea0c6409c82bb0b6101c6000821b072a004c003812b06320484171872b001e0d2c7f181b88047001c000802300f61a2c1138bdd075e008c03d8071000e3adc300863d0002086c345839500260c640428dbb0b6208ec2af8563200e09ea038c001004601ec1138071198d02161a2833d0e5501c6000802300f6001c3458395044e166c24b81170812111c666804f00f5008e00980750272008a02bc117011a3ada009c0070b36000402b801300f6089c3458395006a020c6d88071022e125c0948409029a08c4223849903bd01c6000868b010636c414281170119004e02b8001043603fc003803f0126004c094806700e200040fc822d02ad01c6000821f0d1616441ca8eb70e5617fc0908625010a132c3be8c9280cf020c0004057800203c4575822115f1001e24f83af000e015c16780eb019a14a40794057827201d405f80bc809b01d4004849f014e14ac230827d024a021a003c13d00e2001a024c7eb0f71004e012800f060201ca000c01300ce00042ba80d48003025400080490d0e0094007830100e6000404a80490d0e003c0d180250602019c02b879300b2013438e40958002015c03380490ae6005c2c38097012a04241a081210162053c0c383888163048403f8075017e0b9204bc5870ae6004c024807505c602c4120809703a902c60248017000202a608983f50e4902562b9801301aa019a00bc3030049004e00080570092126407e820905c602c4399802506061ef2000c05700ce01241a783570002126410482e30e561ccc2eb85df0e7e150c39d400180ce015c1a18357069e012408e813900021ce43ad8101002e0254171807f00ea161c0974001823a04e4000852907ea1f0c270801301960c244014013810e10fc08081c709ae097a000c075007e0144049825d0002004c08081030e721e1c5f484e100e5019e1d780670092065408c8127015202c624c87e880cf01240ca8119024e0422032c5c118ba37746384049893e019c02483af0162044a024c0670012127c0608057000e14ac032811d06ae012439f85d70e65012603a849f031e062c0a283650ae6038c0248095047603ac00481dd014e20cc07d80ce80cb019c24f8007018201d40a080f70156090409d81e501d6033403284428283019c24f80c10ae6044c06ac05b0481019e00480a7093e015c03a826d01aa019c1d0834f06760914295813b0f6e15cc13e812504ca05f4043413b818215d409d406781aa09b424f818d075e0874181813d0162019c004852b057902c606080b104810356136849f0182015c1a6817b0306063411880930606004400c80d482770a7c12041398a5e14e42d84097870e069c04b40a98482352c054411d9e4e1eb404b411b823604744aa85d112a504762eb85dd12bd046e48c89170b9e2452089c1130f161e242e787828227044c3e285dd0f65044e2e885d70f61042639f872b0ba21cf2080c1070a9d033e00480c100ea269c5a4829f0b762d32038c093002e01c202bc1010ee6015c3b085d70baa1db43b4876f09c210ec067405780ae009400781088203015c0808761026e0094084c301019d04063b683f50ed2177c2ee876f0a861dc2067c7150e9e1d8c02c807280af01d4060800903ba015c3b985751a960904119829f1a721dc465d83a106b61d8417c82fd0bb6033a02bc0090182127c3b480570eda331429085bb1991015e00480c10ba612443b6876f0a42138426b80a71822) (ReplayFast.packedGroup 6 0x5409b80251a72005c1fb87c0802f0d141258120802b001c290800f002200541a7824c802b0cac1ab834502a90046007801106860004051800702fe006c08040118002028c0038155062e0b8a003c001013e00cc0078f8f002200ac00080a3003201d400a802307f2139c7e7801701d2165c003801f02b6134200fc00f1f9e03a42cb8f8f09ce133412c842b0b0e007c097829904320d5c00d81010655007e02585870f09001e08f801f000e01741bc8246802f000405181dd01a6034400b8497004e07ec0778146805b0004051812105c60d9200ac00f0022006400a8f8f04aa00cc16784d11035006609c800e802b003c00a834300ea00ac00c802f025e086200cc01500ea00640cd825b0416026200ac07500560044007802d003600547c7802f006200cc27480150036075c0e882b905c900ce299800e8063003c00080e90a7a09541fc81d709cd00be24c814b091100b6007802d1c0203a2016c00f002200041fc8fce8057003c2ca8381070a3704000800f1ace030469b82dd05aa0b34121804b015e16541c285830166004401583570a6a150c220880305c61d0c24784448057003c69b82db1ace090c2ba82dd05aa0b3400c82388023003c0088d671a6e090c16d82cd00da00fa00bc04703b900460088001002e0c1c01584d907ee0cda015c00f1f1e00041fc84e2802f00f403681cb039a003c10983430431004617f8011023e01b401e4011801e0cf41a782ff0002026c03681cb039a0842007c0010146004406d811f032a003c17f828100be00f401a806c80230004051809f00ea003c0ed83f707f2002c05580d70ae6137c26d825f015e00ac00b8011005a0e544988925125a05940b684f910ce1f2403c8387019207040f4402d98d20f5c62f40118002027c00783f707f202ac26d825f015e028c0158107002214c4574880b0455005e0628031022e005a015c001013e003c1fb83f90156136c12f80af0016076c015802d005e00c4010807d0bfa17d4000809f015e0e54492853102ce33642d58cc6805b000404f800f07ee0fe405584db04be02bc0ed800b00560e5426f8011062a24c449684f900f201145a3402b8002027c05780a315d21a2c0628dad0c0238446c3823b0a32015462f8ff118c9004600080110146048c08583f707f200ac14e806510a100ae007882b1062176441784e11059004600083f70021009616d82cd00d900460088293001e00041fc815f01560e0426d81a10a3100460088025001e000401583f9015500ae03a8d4b0aea0c1c26d84e10056093c7a0402b85b6073428c85c8804b003c07b84e101ad00460518000801f0004051800f0022008c01280aa801f003c015802d1ee5003e012803d00020df40c283f70066004401c800f0bb2227402c87d8806707cc49d402b805a065401582870032050a015c02d007a00447d0802b015e034c123823b0066041c0d581dd0762034c0248497037a010c01381fa809307740f581f703da3adc76280ec808f05640fb84b30269010e2d084ef0b760fbc07684470e1e3eca019c0bb014900ae7d08001005a00f4008804707f60124021803300b200ac02687e30bb21f82026c5cf0ba61f7a015c02b0079010e01e81e103c600041fd819506420a043f8842d00b202841808043030a05841bb810d04de013c02680c312d9013e4b586b311fd01360ca83210b9a162447e88cb1212154c15a82370c8221143298310808f00b401e80111f420c9400087b500b20274180818502ee0ddc070403d813e0002016c001011e00b4028402f806200bc00b403196960f5c5aa402f822e02b2016c023058e0c04008802d005e016401880250073251c2ec8944806700cc2e785d9129900ce4a585d3129d00c61638301005e0164012893a805f000401783f90fa100be000802f07f21f6a017c0010bb20fe43ec402d802201241bd82c706020a0401681510b8e105c222402d8886120c0ae401f86060b1a008c0230002028c00880df005a1484016801f050e0064087804700c60684000809f0022095405780a300ea15cc28c82a1051a0bf407c8189062e0d04171832a805b008c01280d70702004403a814902b615cc2c382e5025e086400c8242804b0fe4000401f802209540118001011e054c00f83f901ae17141c0853d1b3a056c02e401f8022052c000808f00ea14842c383748023008c00080a3013e01d40128007002200746a583f90016071403181551bae056c10d80130b0e08f45098ec3019210fc206801f00b207843e8811507ae02d200ec5210445004600080a3004a001c011809f00ea15cc2e480d701ca004402c8053061210d421c84dd04b2046c05781e10072135c2c28031072a00cc1ff801d005a0a3413980c7005e3b94107810505820d6c19881231c9900b604780c900d20b9200ec5c90002062400e808f0192057418b802c803b0a341398047018e082c00e4039804a17242c28001013e008c0518025000e035c072801100b2014c21a830909ba10e403a857309ae067409f82e5008e032404c8039063200f42a240399ed2049c08c8e35041a0c9a012c00107f2009201ac197046a08e2019c91b123a173c48f40318002028c04f80c518a2313462a80ef18a500b60168c9718a200cc649402d805a124424b8c52805b24a449188dd1256240c49085510b3a2c02012c18705b6))) (q (ReplayFast.packedGroup 4 0x401b403380ea0ab2001c00302e900c60008cec805f0004633402d800230ca015c00302e500a60008cd4804f00046204025800609e2011c001183d007e0008b2c803b00045f5401b80022d3a00ac0011861002e04484f51e8d00160008afc8007000457e8001002e005413080191d9618046c3800b000630c40378c331cd22faa001c00b002e005400280191d96045c0008c2d04c230c46198255000613bc0968c1e8017000400b8005185a0e2c0db8255183e002c0c840058002005c00a8261071e0e4c14e8c27000211b4014826100ee0ec47658493088e039c61886010bf21ff41138fa90c5e30cc0028f47047a307a002c0011862167c2088a1f144a288c13084f109ea02e402d829b0c82027c5f582b7000900660008c26802f000460a40158002003c0048c1480270004616400b87ae002a008c00104c1003e0008bd8800f3024000c00f075e001c11a8007001e00042b18012800300540088007001e06fc18c829b01d2005c000813300590006000800f000e0c640748015053601d40dc8033027214d41fd84b504be096421581cf0559005e0078d67048634da00ac007001e157c009c3190b610046019800f027214d4003800100ea028c08f82810559001e008801d000d004600380130342004400080a3000e00f400785430a42) (q (ReplayFast.packedGroup 3 0x402840078002027a001c03f0003005c004800f0002001400b8023000202bc00a8cf70bfa19b42fa822700420f5c00180dd005a001c009849900c20642003c001015e005467b85f9044e01dc005801880070004057801519ee18046c3801909de04b476940018022095411e800300960f0400a801900260004051800904ce08c4014801b0586009c09484ef07de17e4088800c8003006400a8ae9005e000403b8cf70762201a001c0150006188c2fd8cf70009000e001801504420894113803b01020964211842b0802001c019801e8007001412a8019002a33dc08b86010c7a009411d82470252000c24980128003) (ReplayFast.packedGroup 2 0x3003a0004037400380160684002800700020024008821f0006036403981db001a004469380128013000402080308007004410f80170012003c0018013022e354c01540139dc6005a001c1290005003611d800a8007000c00380928017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20740 : (runProg 6 (evenMask 217) (s20740,get4 s20740 0) p20740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h56 h74 h85 h102 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u98 := (R u104 (R u102 (R u101 Z1932 101) 102) 104)
  have u110 := (R u104 (R u102 (R u101 Z1933 101) 102) 104)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s20740 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5090,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1032,(R (R (R Z6196 u10 10) u74 74) u98 98),Z1032,Z1032⟩,⟨(R u57 Z2070 57),(R (R (R Z7242 u10 10) u74 74) u110 110),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3378⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z5366,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1230,(R Z6726 u70 70),Z1230,Z1230⟩,⟨Z2418,Z7510,Z2418,Z2418⟩,Z3663⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5637,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1426 91),(R Z6921 u70 70),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2778 u38 38),Z3886⟩,⟨⟨Z813,Z5958,Z813,Z813⟩,⟨(R u91 Z1592 91),(R (R Z7051 u10 10) u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R Z3076 u44 44) u52 52),(R Z4847 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5116,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1108,(R (R (R Z6230 u10 10) u74 74) u128 128),Z1108,Z1108⟩,⟨(R u108 Z2197 108),(R (R (R Z7278 u10 10) u74 74) u110 110),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3463⟩,⟨⟨Z387,(R Z5414 u56 56),Z387,Z387⟩,⟨Z1252,(R (R (R Z6758 u10 10) u74 74) u110 110),Z1252,Z1252⟩,⟨(R u57 Z2490 57),(R Z7566 u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3750⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u110 110),Z5732,(R (R (R Z719 u70 70) u74 74) u110 110),(R (R (R Z719 u70 70) u74 74) u110 110)⟩,⟨Z1500,(R Z6948 u70 70),Z1500,Z1500⟩,(R u116 (R u104 Z2891 104) 116),(R Z4752 u8 8)⟩,⟨⟨Z894,(R Z6043 u70 70),Z894,Z894⟩,⟨Z1644,(R Z7112 u110 110),Z1644,Z1644⟩,Z3172,(R Z4876 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5171,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1156,(R Z6380 u110 110),Z1156,Z1156⟩,⟨(R u108 Z2272 108),(R (R Z7361 u98 98) u128 128),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3563⟩,⟨⟨(R u27 Z522 27),Z5474,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1357 u74 74),(R Z6823 u110 110),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2616 u52 52),(R Z7736 u98 98),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3810⟩,⟨⟨Z755,(R Z5773 u100 100),Z755,Z755⟩,⟨Z1534,(R Z6983 u70 70),Z1534,Z1534⟩,(R u121 Z2941 121),(R Z4768 u8 8)⟩,⟨⟨Z935,Z6110,Z935,Z935⟩,⟨Z1765,(R (R (R Z7185 u10 10) u74 74) u118 118),Z1765,Z1765⟩,Z3257,(R Z4901 u8 8)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5219,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 Z1188 85),(R (R Z6664 u110 110) u118 118),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2348,(R Z7448 u98 98),Z2348,Z2348⟩,Z3615⟩,⟨⟨Z596,(R Z5549 u100 100),Z596,Z596⟩,⟨(R u91 Z1390 91),(R (R (R Z6884 u10 10) u70 70) u74 74),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u116 Z2691 116),(R Z7794 u118 118),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3858⟩,⟨⟨Z775,Z5840,Z775,Z775⟩,⟨Z1551,(R (R (R Z7026 u70 70) u110 110) u128 128),Z1551,Z1551⟩,(R u121 Z2978 121),(R Z4802 u8 8)⟩,⟨⟨Z1001,(R Z6166 u128 128),Z1001,Z1001⟩,⟨(R u37 Z1881 37),(R (R Z7206 u10 10) u74 74),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R Z3285 u56 56),Z5055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5099,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1036,(R (R (R Z6212 u10 10) u74 74) u110 110),Z1036,Z1036⟩,⟨(R u121 Z2106 121),(R (R (R Z7247 u10 10) u74 74) u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3385⟩,⟨⟨(R Z323 u8 8),(R Z5376 u100 100),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1235,(R (R Z6731 u10 10) u74 74),Z1235,Z1235⟩,⟨(R (R Z2432 u103 103) u109 109),(R (R Z7528 u98 98) u118 118),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3706⟩,⟨⟨Z673,Z5690,Z673,Z673⟩,⟨(R u91 Z1430 91),(R Z6927 u70 70),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2824,(R Z3987 u8 8)⟩,⟨⟨Z825,Z5974,Z825,Z825⟩,⟨Z1603,(R Z7065 u118 118),Z1603,Z1603⟩,(R u57 Z3106 57),(R Z4857 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5136,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1112,Z6293,Z1112,Z1112⟩,⟨(R u108 Z2203 108),(R (R (R Z7284 u10 10) u74 74) u118 118),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3483⟩,⟨⟨(R u104 Z397 104),Z5431,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z6763 u10 10) u74 74) u128 128),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2537 u97 97) u117 117),(R Z7647 u98 98),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3756⟩,⟨⟨Z724,Z5736,Z724,Z724⟩,⟨Z1505,(R Z6954 u70 70),Z1505,Z1505⟩,(R u57 Z2924 57),(R Z4756 u8 8)⟩,⟨⟨Z906,(R Z6066 u70 70),Z906,Z906⟩,⟨(R Z1655 u128 128),(R (R Z7131 u98 98) u110 110),(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z3178,(R Z4882 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5177,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1174 u21 21),(R (R Z6546 u98 98) u110 110),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z2281 37),(R Z7395 u118 118),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3574⟩,⟨⟨(R u91 Z544 91),Z5485,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1377 27),(R Z6833 u110 110),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u116 Z2626 116),(R (R Z7757 u98 98) u110 110),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3816⟩,⟨⟨Z760,(R (R Z5785 u56 56) u100 100),Z760,Z760⟩,⟨Z1538,(R (R Z6996 u70 70) u98 98),Z1538,Z1538⟩,(R u57 Z2948 57),(R Z4781 u8 8)⟩,⟨⟨(R u27 Z954 27),Z6115,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1789,(R (R Z7190 u10 10) u74 74),Z1789,Z1789⟩,(R Z3262 u128 128),(R Z5008 u56 56)⟩⟩,⟨⟨⟨Z184,(R (R Z5273 u56 56) u100 100),Z184,Z184⟩,⟨Z1194,Z6682,Z1194,Z1194⟩,⟨(R Z2354 u38 38),(R Z7455 u110 110),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3632⟩,⟨⟨(R u108 Z609 108),(R Z5568 u56 56),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1398 27),(R (R (R Z6902 u10 10) u70 70) u74 74),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R (R Z7840 u110 110) u118 118),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3862⟩,⟨⟨Z787,(R Z5849 u56 56),Z787,Z787⟩,⟨(R u27 Z1559 27),(R (R (R Z7035 u70 70) u118 118) u128 128),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u121 Z2982 121),(R Z4806 u8 8)⟩,⟨⟨(R Z1013 u52 52),(R (R Z6174 u10 10) u74 74),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1969 37),(R (R Z7213 u10 10) u74 74),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z3322,Z5065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5108,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R (R Z6222 u10 10) u74 74) u118 118),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z2134,(R (R (R (R Z7254 u10 10) u74 74) u98 98) u118 118),Z2134,Z2134⟩,Z3403⟩,⟨⟨(R Z347 u69 69),Z5397,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1242,(R Z6745 u118 118),Z1242,Z1242⟩,⟨Z2438,(R Z7538 u128 128),Z2438,Z2438⟩,Z3718⟩,⟨⟨Z680,(R Z5715 u100 100),Z680,Z680⟩,⟨Z1470,(R Z6935 u70 70),Z1470,Z1470⟩,(R Z2830 u56 56),(R Z4733 u8 8)⟩,⟨⟨Z830,(R Z6006 u110 110),Z830,Z830⟩,⟨Z1622,Z7071,Z1622,Z1622⟩,(R u57 Z3117 57),(R (R (R Z4864 u8 8) u56 56) u100 100)⟩⟩,⟨⟨⟨Z88,Z5146,Z88,Z88⟩,⟨(R u85 Z1122 85),Z6314,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u108 Z2255 108),(R (R (R (R Z7291 u10 10) u74 74) u118 118) u128 128),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3508⟩,⟨⟨(R u1 Z417 1),Z5445,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6779,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2558,(R (R Z7675 u110 110) u118 118),Z2558,Z2558⟩,Z3776⟩,⟨⟨Z733,(R Z5748 u56 56),Z733,Z733⟩,⟨Z1511,(R (R Z6972 u70 70) u98 98),Z1511,Z1511⟩,(R u121 Z2931 121),(R Z4760 u8 8)⟩,⟨⟨Z925,(R Z6082 u70 70),Z925,Z925⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7173 u10 10) u74 74),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R (R (R Z3205 u110 110) u118 118) u128 128),(R Z4887 u8 8)⟩⟩,⟨⟨⟨Z141,(R Z5188 u56 56),Z141,Z141⟩,⟨(R u85 Z1178 85),(R Z6562 u98 98),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2330,(R Z7405 u110 110),Z2330,Z2330⟩,Z3579⟩,⟨⟨(R u91 Z555 91),(R Z5504 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1381 91),(R (R Z6871 u110 110) u118 118),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2646,(R (R Z7762 u98 98) u128 128),Z2646,Z2646⟩,Z3824⟩,⟨⟨Z765,Z5796,Z765,Z765⟩,⟨Z1542,(R (R Z7003 u70 70) u110 110),Z1542,Z1542⟩,(R u57 Z2952 57),(R Z4787 u8 8)⟩,⟨⟨(R u91 Z977 91),(R Z6130 u98 98),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z7196 u10 10) u74 74) u110 110),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,Z3268,(R Z5038 u56 56)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z5297,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1203,(R (R Z6706 u118 118) u128 128),Z1203,Z1203⟩,⟨Z2388,(R (R Z7476 u110 110) u118 118),Z2388,Z2388⟩,Z3641⟩,⟨⟨Z618,Z5575,Z618,Z618⟩,⟨(R u27 Z1402 27),(R (R (R (R Z6907 u10 10) u70 70) u74 74) u98 98),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u37 Z2706 37),Z3873⟩,⟨⟨Z796,Z5860,Z796,Z796⟩,⟨(R u27 Z1566 27),(R (R Z7039 u10 10) u74 74),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4811 u8 8)⟩,⟨⟨Z1021,(R (R Z6179 u10 10) u74 74),Z1021,Z1021⟩,⟨(R u37 Z1973 37),(R (R Z7229 u10 10) u74 74),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3351,Z5073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5112,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R Z6226 u10 10) u74 74),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨Z2170,(R (R Z7260 u10 10) u74 74),Z2170,Z2170⟩,Z3443⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5402,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1248,(R (R Z6752 u10 10) u74 74),Z1248,Z1248⟩,⟨(R u108 (R u104 Z2466 104) 108),(R (R Z7556 u110 110) u128 128),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3743⟩,⟨⟨Z687,Z5724,Z687,Z687⟩,⟨(R u85 Z1482 85),(R (R Z6943 u70 70) u118 118),(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R (R Z2855 u103 103) u117 117),(R Z4748 u8 8)⟩,⟨⟨(R u65 Z866 65),(R Z6026 u128 128),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1629,(R Z7089 u110 110),Z1629,Z1629⟩,(R u121 Z3144 121),(R Z4869 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5161 u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1147 u70 70) u118 118),(R Z6340 u118 118),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u108 Z2265 108),(R Z7319 u128 128),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3546⟩,⟨⟨(R u65 Z447 65),Z5453,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1344,Z6797,Z1344,Z1344⟩,⟨(R u116 Z2571 116),(R Z7685 u118 118),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3784⟩,⟨⟨Z747,Z5752,Z747,Z747⟩,⟨Z1527,(R (R Z6979 u70 70) u118 118),Z1527,Z1527⟩,(R u121 Z2935 121),(R (R Z4764 u8 8) u56 56)⟩,⟨⟨Z931,(R (R Z6098 u70 70) u128 128),Z931,Z931⟩,⟨Z1726,(R (R (R Z7178 u10 10) u74 74) u98 98),Z1726,Z1726⟩,Z3211,(R Z4892 u8 8)⟩⟩,⟨⟨⟨Z161,Z5192,Z161,Z161⟩,⟨Z1183,Z6582,Z1183,Z1183⟩,⟨Z2336,(R Z7431 u118 118),Z2336,Z2336⟩,Z3594⟩,⟨⟨Z565,Z5508,Z565,Z565⟩,⟨(R u91 Z1385 91),Z6876,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u116 Z2680 116),(R (R Z7784 u110 110) u118 118),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3835⟩,⟨⟨Z771,Z5805,Z771,Z771⟩,⟨Z1547,(R (R Z7008 u70 70) u128 128),Z1547,Z1547⟩,(R u121 Z2973 121),(R Z4796 u8 8)⟩,⟨⟨Z985,Z6150,Z985,Z985⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z7201 u10 10) u74 74) u128 128),(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,Z3276,(R Z5051 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5325,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z6716 u70 70),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2403,Z7501,Z2403,Z2403⟩,Z3651⟩,⟨⟨Z643,Z5606,Z643,Z643⟩,⟨(R u91 Z1422 91),(R (R (R (R Z6914 u10 10) u70 70) u74 74) u118 118),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2771,Z3880⟩,⟨⟨Z804,(R Z5870 u56 56),Z804,Z804⟩,⟨(R u91 Z1584 91),(R (R Z7044 u10 10) u74 74),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4831 u8 8)⟩,⟨⟨(R u116 Z1028 116),(R (R Z6190 u10 10) u74 74),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u104 (R u102 Z2053 102) 104),(R (R Z7236 u10 10) u74 74),(R u104 (R u102 Z2053 102) 104),(R u104 (R u102 Z2053 102) 104)⟩,Z3372,Z5082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5093,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 Z1033 116),(R (R Z6197 u10 10) u74 74),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u57 Z2074 57),(R (R Z7243 u10 10) u74 74),(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3380⟩,⟨⟨(R Z272 u38 38),(R Z5369 u56 56),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1232,(R (R Z6728 u70 70) u118 118),Z1232,Z1232⟩,⟨Z2427,(R Z7519 u118 118),Z2427,Z2427⟩,Z3666⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5656,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1427 91),(R (R Z6922 u70 70) u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R (R Z2779 u38 38) u56 56),Z3887⟩,⟨⟨Z815,(R (R Z5961 u10 10) u74 74),Z815,Z815⟩,⟨(R u91 Z1596 91),(R (R (R Z7052 u10 10) u74 74) u128 128),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R Z3077 u44 44) u52 52),(R Z4852 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5125,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1109,(R (R (R Z6231 u10 10) u74 74) u128 128),Z1109,Z1109⟩,⟨(R u108 Z2198 108),(R (R (R (R Z7280 u10 10) u74 74) u110 110) u118 118),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3470⟩,⟨⟨(R u104 Z388 104),Z5415,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1253,(R (R Z6759 u10 10) u74 74),Z1253,Z1253⟩,⟨(R u57 Z2493 57),(R Z7640 u118 118),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3752⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z5733,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1501,(R (R Z6949 u70 70) u98 98),Z1501,Z1501⟩,(R u116 Z2892 116),(R Z4753 u8 8)⟩,⟨⟨Z896,(R Z6046 u70 70),Z896,Z896⟩,⟨Z1646,Z7113,Z1646,Z1646⟩,Z3173,(R Z4877 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5174 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1157,Z6394,Z1157,Z1157⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z7383 u110 110),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3564⟩,⟨⟨(R u27 Z524 27),Z5478,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1363 27),Z6824,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2618 u52 52),(R (R Z7740 u98 98) u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3811⟩,⟨⟨Z757,(R (R Z5779 u56 56) u100 100),Z757,Z757⟩,⟨Z1535,(R (R Z6986 u70 70) u110 110),Z1535,Z1535⟩,(R u121 Z2943 121),(R Z4769 u8 8)⟩,⟨⟨Z936,Z6111,Z936,Z936⟩,⟨Z1786,(R (R Z7186 u10 10) u74 74),Z1786,Z1786⟩,(R Z3258 u128 128),(R Z4902 u8 8)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5220,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 Z1189 85),(R Z6666 u110 110),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2350 u38 38),(R (R Z7450 u98 98) u118 118),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3616⟩,⟨⟨(R u108 Z598 108),Z5552,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1391 91),(R (R Z6891 u70 70) u98 98),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u116 (R Z2694 u100 100) 116),(R (R Z7795 u118 118) u128 128),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3859⟩,⟨⟨Z777,Z5841,Z777,Z777⟩,⟨Z1552,(R (R Z7028 u70 70) u118 118),Z1552,Z1552⟩,(R u121 Z2979 121),(R (R Z4803 u8 8) u100 100)⟩,⟨⟨Z1006,(R Z6167 u128 128),Z1006,Z1006⟩,⟨(R u37 Z1882 37),(R (R (R Z7209 u10 10) u74 74) u110 110),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R Z3290 u56 56),Z5056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5100,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1069 85),(R (R Z6214 u10 10) u74 74),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R (R Z7248 u10 10) u74 74) u98 98),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3386⟩,⟨⟨(R Z324 u8 8),(R (R Z5378 u56 56) u100 100),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1236,Z6732,Z1236,Z1236⟩,⟨(R Z2433 u103 103),(R (R Z7530 u98 98) u128 128),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3708⟩,⟨⟨Z674,Z5695,Z674,Z674⟩,⟨Z1447,(R (R Z6931 u70 70) u128 128),Z1447,Z1447⟩,(R Z2827 u56 56),(R Z4585 u100 100)⟩,⟨⟨Z827,Z5976,Z827,Z827⟩,⟨Z1606,Z7066,Z1606,Z1606⟩,(R u57 Z3110 57),(R Z4858 u8 8)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5141,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1113,Z6294,Z1113,Z1113⟩,⟨(R u108 Z2205 108),(R (R Z7285 u10 10) u74 74),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3486⟩,⟨⟨(R u104 Z398 104),Z5432,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6765,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2541,(R (R Z7649 u98 98) u118 118),Z2541,Z2541⟩,Z3757⟩,⟨⟨Z726,Z5737,Z726,Z726⟩,⟨Z1507,(R (R Z6956 u70 70) u118 118),Z1507,Z1507⟩,(R u57 Z2926 57),(R Z4757 u8 8)⟩,⟨⟨Z909,(R Z6068 u70 70),Z909,Z909⟩,⟨(R Z1656 u128 128),(R Z7139 u110 110),(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z3180,(R Z4883 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5180,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1175 85),(R (R Z6548 u98 98) u110 110),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z2284 37),(R (R Z7396 u118 118) u128 128),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3575⟩,⟨⟨(R u91 Z546 91),Z5491,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1378 91),Z6837,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u116 Z2627 116),(R (R (R Z7758 u98 98) u110 110) u128 128),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3817⟩,⟨⟨Z761,(R Z5786 u100 100),Z761,Z761⟩,⟨Z1539,(R (R (R Z6998 u70 70) u98 98) u118 118),Z1539,Z1539⟩,(R u57 Z2949 57),(R Z4782 u8 8)⟩,⟨⟨(R u91 Z964 91),Z6125,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1791,(R (R Z7191 u10 10) u74 74),Z1791,Z1791⟩,Z3263,Z5010⟩⟩,⟨⟨⟨Z188,(R Z5276 u100 100),Z188,Z188⟩,⟨Z1199,(R Z6686 u128 128),Z1199,Z1199⟩,⟨(R Z2355 u38 38),(R Z7458 u118 118),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3633⟩,⟨⟨(R u108 Z610 108),Z5569,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1399 27),(R (R (R Z6903 u10 10) u70 70) u74 74),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u116 (R Z2698 u100 100) 116),(R (R (R Z7841 u110 110) u118 118) u128 128),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3864⟩,⟨⟨Z789,Z5850,Z789,Z789⟩,⟨(R u27 Z1560 27),(R (R Z7036 u70 70) u128 128),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4807 u8 8)⟩,⟨⟨(R Z1014 u52 52),(R (R Z6175 u10 10) u74 74),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1970 37),(R (R (R Z7214 u10 10) u74 74) u128 128),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3331,Z5066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5109,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R (R Z6223 u10 10) u74 74) u118 118),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R Z2138 u44 44),(R (R (R Z7255 u10 10) u74 74) u98 98),(R Z2138 u44 44),(R Z2138 u44 44)⟩,Z3408⟩,⟨⟨(R (R Z348 u69 69) u103 103),(R Z5399 u56 56),(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨Z1244,(R (R Z6748 u10 10) u74 74),Z1244,Z1244⟩,⟨Z2439,(R Z7552 u110 110),Z2439,Z2439⟩,Z3719⟩,⟨⟨Z681,(R Z5716 u100 100),Z681,Z681⟩,⟨(R Z1472 u21 21),(R (R Z6936 u70 70) u98 98),(R Z1472 u21 21),(R Z1472 u21 21)⟩,(R Z2831 u56 56),(R Z4735 u8 8)⟩,⟨⟨(R Z852 u21 21),(R Z6008 u110 110),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1623,(R Z7076 u110 110),Z1623,Z1623⟩,(R u57 Z3118 57),(R (R Z4865 u8 8) u100 100)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5147,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1123 85),(R Z6326 u110 110),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u108 Z2256 108),(R (R (R Z7292 u10 10) u74 74) u128 128),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3512⟩,⟨⟨(R u1 Z421 1),(R Z5450 u56 56),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6783 u98 98),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2560,(R Z7676 u110 110),Z2560,Z2560⟩,Z3778⟩,⟨⟨Z734,(R Z5749 u56 56),Z734,Z734⟩,⟨Z1513,(R Z6973 u70 70),Z1513,Z1513⟩,(R u121 Z2932 121),(R Z4761 u8 8)⟩,⟨⟨Z927,(R (R Z6090 u70 70) u118 118),Z927,Z927⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7174 u10 10) u74 74),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R (R Z3208 u110 110) u118 118) u128 128),(R Z4888 u8 8)⟩⟩,⟨⟨⟨Z149,(R Z5189 u56 56),Z149,Z149⟩,⟨Z1180,(R (R Z6566 u98 98) u128 128),Z1180,Z1180⟩,⟨Z2332,Z7406,Z2332,Z2332⟩,Z3589⟩,⟨⟨(R u91 Z557 91),(R Z5505 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1382 91),(R Z6872 u110 110),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u116 Z2674 116),(R (R (R Z7767 u98 98) u118 118) u128 128),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3825⟩,⟨⟨Z766,Z5800,Z766,Z766⟩,⟨Z1543,(R Z7004 u70 70),Z1543,Z1543⟩,(R u57 Z2953 57),(R (R Z4789 u8 8) u100 100)⟩,⟨⟨(R u91 Z979 91),Z6134,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R Z7197 u10 10) u74 74),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,Z3270,Z5039⟩⟩,⟨⟨⟨(R Z192 u100 100),Z5315,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1206,(R Z6710 u128 128),Z1206,Z1206⟩,⟨Z2389,(R Z7477 u110 110),Z2389,Z2389⟩,Z3642⟩,⟨⟨Z621,Z5584,Z621,Z621⟩,⟨(R u27 Z1403 27),(R (R (R Z6908 u10 10) u70 70) u74 74),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u37 Z2708 37),Z3874⟩,⟨⟨(R Z798 u8 8),Z5861,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1570 27),(R (R Z7041 u10 10) u74 74),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4812 u8 8)⟩,⟨⟨(R u116 Z1022 116),(R (R Z6185 u10 10) u74 74),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u37 Z1974 37),(R (R (R Z7232 u10 10) u74 74) u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3352,Z5074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5113,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,(R (R Z6227 u10 10) u74 74),Z1095,Z1095⟩,⟨Z2181,(R (R (R Z7262 u10 10) u74 74) u118 118),Z2181,Z2181⟩,Z3446⟩,⟨⟨Z384,Z5406,Z384,Z384⟩,⟨Z1249,(R (R Z6753 u10 10) u74 74),Z1249,Z1249⟩,⟨(R u108 Z2468 108),(R Z7558 u118 118),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3746⟩,⟨⟨Z691,Z5725,Z691,Z691⟩,⟨(R u85 Z1487 85),(R Z6944 u70 70),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R (R Z2856 u103 103) u117 117),(R Z4749 u8 8)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z6034 u10 10) u70 70) u74 74),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1634,Z7090,Z1634,Z1634⟩,Z3158,(R Z4870 u8 8)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5162,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1148,Z6342,Z1148,Z1148⟩,⟨(R u108 Z2268 108),(R Z7333 u98 98),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3547⟩,⟨⟨(R Z455 u74 74),Z5462,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1348,Z6804,Z1348,Z1348⟩,⟨(R u116 Z2582 116),(R (R Z7691 u98 98) u110 110),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3786⟩,⟨⟨Z750,(R (R Z5770 u56 56) u100 100),Z750,Z750⟩,⟨Z1528,(R Z6980 u70 70),Z1528,Z1528⟩,(R u121 Z2936 121),(R Z4765 u8 8)⟩,⟨⟨Z932,(R (R Z6102 u10 10) u74 74),Z932,Z932⟩,⟨(R Z1734 u38 38),(R (R Z7179 u10 10) u74 74),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z3219,(R (R Z4898 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5193,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1184,(R Z6598 u128 128),Z1184,Z1184⟩,⟨Z2341,Z7432,Z2341,Z2341⟩,Z3596⟩,⟨⟨Z570,Z5526,Z570,Z570⟩,⟨(R u91 Z1387 91),(R Z6881 u118 118),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u116 Z2682 116),(R Z7785 u110 110),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3837⟩,⟨⟨Z772,(R Z5812 u56 56),Z772,Z772⟩,⟨Z1548,(R (R Z7022 u70 70) u110 110),Z1548,Z1548⟩,(R u121 Z2974 121),(R Z4797 u8 8)⟩,⟨⟨Z989,Z6151,Z989,Z989⟩,⟨(R u37 Z1878 37),(R (R Z7203 u10 10) u74 74),(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z3277,(R Z5052 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5326,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z6719 u70 70),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2404,(R Z7506 u110 110),Z2404,Z2404⟩,Z3652⟩,⟨⟨Z647,(R (R Z5613 u56 56) u100 100),Z647,Z647⟩,⟨(R u91 Z1423 91),(R (R (R Z6915 u10 10) u70 70) u74 74),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R (R Z2774 u38 38) u56 56),Z3881⟩,⟨⟨Z806,(R Z5871 u56 56),Z806,Z806⟩,⟨(R u91 Z1585 91),(R (R (R Z7047 u10 10) u74 74) u110 110),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z3052,(R Z4842 u8 8)⟩,⟨⟨Z1029,(R (R (R Z6193 u10 10) u74 74) u98 98),Z1029,Z1029⟩,⟨(R u104 Z2057 104),(R (R (R Z7237 u10 10) u74 74) u128 128),(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z3373,(R Z5084 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5095,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 Z1034 116),(R (R Z6199 u10 10) u74 74),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z2086,(R (R (R Z7245 u10 10) u74 74) u118 118),Z2086,Z2086⟩,Z3382⟩,⟨⟨Z300,Z5371,Z300,Z300⟩,⟨Z1233,(R Z6729 u70 70),Z1233,Z1233⟩,⟨(R (R Z2429 u103 103) u109 109),(R (R Z7525 u98 98) u110 110),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3668⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5661,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1428 91),(R Z6923 u70 70),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2806,Z3891⟩,⟨⟨Z820,(R (R Z5963 u10 10) u74 74),Z820,Z820⟩,⟨(R u91 Z1597 91),(R Z7058 u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u116 (R u108 Z3092 108) 116),(R (R Z4855 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5127,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1110,(R (R (R Z6232 u10 10) u74 74) u128 128),Z1110,Z1110⟩,⟨(R u108 Z2200 108),(R (R (R Z7281 u10 10) u74 74) u110 110),(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3472⟩,⟨⟨(R u104 Z389 104),Z5416,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z6761 u10 10) u74 74) u118 118),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u57 Z2497 57),(R Z7643 u98 98),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3754⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u110 110),(R Z5734 u56 56),(R (R (R Z722 u70 70) u74 74) u110 110),(R (R (R Z722 u70 70) u74 74) u110 110)⟩,⟨Z1502,(R Z6950 u70 70),Z1502,Z1502⟩,(R u104 Z2895 104),(R Z4754 u8 8)⟩,⟨⟨Z904,(R (R Z6062 u70 70) u98 98),Z904,Z904⟩,⟨Z1649,(R Z7118 u98 98),Z1649,Z1649⟩,Z3174,(R Z4880 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5175,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1158,(R Z6398 u128 128),Z1158,Z1158⟩,⟨(R u108 (R Z2275 u100 100) 108),(R (R Z7387 u110 110) u128 128),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,Z3566⟩,⟨⟨(R u27 Z531 27),Z5479,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1365 27),(R Z6826 u118 118),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u116 Z2621 116),(R (R Z7754 u98 98) u110 110),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3813⟩,⟨⟨Z758,(R (R Z5783 u56 56) u100 100),Z758,Z758⟩,⟨Z1536,(R (R Z6992 u70 70) u98 98),Z1536,Z1536⟩,(R u121 Z2945 121),(R Z4776 u8 8)⟩,⟨⟨(R u27 Z941 27),Z6113,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1787,(R (R (R Z7187 u10 10) u74 74) u128 128),Z1787,Z1787⟩,(R Z3259 u128 128),(R Z4903 u8 8)⟩⟩,⟨⟨⟨Z172,Z5221,Z172,Z172⟩,⟨(R u85 Z1190 85),(R (R Z6670 u110 110) u128 128),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2351 u38 38),(R Z7451 u98 98),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3619⟩,⟨⟨(R u108 Z600 108),Z5557,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1393 91),(R (R Z6895 u70 70) u110 110),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u116 Z2695 116),(R (R Z7834 u110 110) u118 118),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3860⟩,⟨⟨Z781,(R Z5847 u56 56),Z781,Z781⟩,⟨Z1553,(R Z7029 u70 70),Z1553,Z1553⟩,(R u121 Z2980 121),(R Z4804 u8 8)⟩,⟨⟨Z1010,(R (R Z6172 u10 10) u74 74),Z1010,Z1010⟩,⟨(R u37 Z1885 37),(R (R Z7210 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z3317,Z5060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5101,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 Z1070 85),(R (R Z6216 u10 10) u74 74),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2117,(R (R (R (R Z7251 u10 10) u74 74) u98 98) u110 110),Z2117,Z2117⟩,Z3388⟩,⟨⟨Z326,Z5383,Z326,Z326⟩,⟨Z1239,Z6734,Z1239,Z1239⟩,⟨(R (R Z2434 u103 103) u109 109),(R Z7533 u110 110),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3710⟩,⟨⟨Z675,(R Z5710 u100 100),Z675,Z675⟩,⟨(R Z1468 u21 21),(R Z6932 u70 70),(R Z1468 u21 21),(R Z1468 u21 21)⟩,(R Z2828 u56 56),Z4669⟩,⟨⟨Z828,Z5993,Z828,Z828⟩,⟨Z1614,(R Z7067 u128 128),Z1614,Z1614⟩,(R u57 Z3111 57),(R (R Z4861 u8 8) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5144 u56 56),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,Z6295,Z1114,Z1114⟩,⟨Z2222,(R (R (R Z7286 u10 10) u74 74) u128 128),Z2222,Z2222⟩,Z3491⟩,⟨⟨(R u104 Z399 104),Z5441,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6769 u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2547,(R Z7654 u110 110),Z2547,Z2547⟩,Z3763⟩,⟨⟨Z728,(R Z5739 u56 56),Z728,Z728⟩,⟨Z1509,(R (R Z6958 u70 70) u128 128),Z1509,Z1509⟩,(R u57 Z2929 57),(R (R Z4758 u8 8) u100 100)⟩,⟨⟨Z920,(R (R Z6078 u70 70) u110 110),Z920,Z920⟩,⟨(R Z1657 u128 128),(R (R Z7160 u110 110) u118 118),(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z3181,(R Z4884 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5181,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1176 85),(R Z6550 u98 98),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z2285 37),(R Z7401 u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3577⟩,⟨⟨(R u91 Z550 91),Z5492,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1379 91),(R Z6853 u118 118),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u116 Z2630 116),(R (R Z7760 u98 98) u118 118),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3820⟩,⟨⟨Z763,(R Z5787 u100 100),Z763,Z763⟩,⟨Z1540,(R (R Z6999 u70 70) u98 98),Z1540,Z1540⟩,(R u57 Z2950 57),(R Z4783 u8 8)⟩,⟨⟨(R u91 Z967 91),Z6127,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z7192 u10 10) u74 74) u98 98),(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,Z3265,Z5011⟩⟩,⟨⟨⟨(R Z189 u100 100),Z5295,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1201,(R Z6688 u128 128),Z1201,Z1201⟩,⟨Z2382,Z7459,Z2382,Z2382⟩,Z3635⟩,⟨⟨(R u108 Z611 108),Z5570,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1400 27),(R (R (R Z6905 u10 10) u70 70) u74 74),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u116 (R Z2699 u100 100) 116),(R (R Z7842 u110 110) u128 128),(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,Z3866⟩,⟨⟨Z790,Z5851,Z790,Z790⟩,⟨(R u27 Z1564 27),(R (R Z7037 u10 10) u74 74),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4809 u8 8) u56 56)⟩,⟨⟨Z1018,(R (R Z6176 u10 10) u74 74),Z1018,Z1018⟩,⟨(R u37 Z1971 37),(R (R Z7227 u10 10) u74 74),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3339,Z5071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5110,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R (R Z6224 u10 10) u74 74) u118 118),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R (R (R Z7256 u10 10) u74 74) u98 98) u128 128),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,Z3432⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z5400,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z1245,(R (R Z6749 u10 10) u74 74),Z1245,Z1245⟩,⟨Z2445,(R (R Z7554 u110 110) u118 118),Z2445,Z2445⟩,Z3722⟩,⟨⟨Z685,Z5718,Z685,Z685⟩,⟨(R u85 Z1475 85),(R Z6937 u70 70),(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2839,(R Z4736 u8 8)⟩,⟨⟨(R u65 Z859 65),(R Z6018 u118 118),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1626,Z7077,Z1626,Z1626⟩,(R u121 Z3132 121),(R (R Z4866 u8 8) u100 100)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5153 u56 56) u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1126 85),Z6330,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u108 Z2259 108),Z7296,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3536⟩,⟨⟨(R u1 Z424 1),Z5451,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1329,Z6794,Z1329,Z1329⟩,⟨(R Z2563 u52 52),(R Z7679 u118 118),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3780⟩,⟨⟨Z739,Z5750,Z739,Z739⟩,⟨Z1515,(R (R Z6976 u70 70) u110 110),Z1515,Z1515⟩,(R u121 Z2933 121),(R Z4762 u8 8)⟩,⟨⟨Z929,(R Z6094 u70 70),Z929,Z929⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7176 u10 10) u74 74),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R (R Z3209 u110 110) u118 118),(R (R Z4890 u8 8) u56 56)⟩⟩,⟨⟨⟨Z151,Z5190,Z151,Z151⟩,⟨Z1181,(R Z6578 u110 110),Z1181,Z1181⟩,⟨Z2333,Z7409,Z2333,Z2333⟩,Z3591⟩,⟨⟨(R u91 Z558 91),Z5506,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1383 91),(R (R Z6873 u110 110) u128 128),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u116 Z2675 116),(R (R Z7768 u98 98) u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3830⟩,⟨⟨Z768,Z5801,Z768,Z768⟩,⟨Z1545,(R (R Z7006 u70 70) u118 118),Z1545,Z1545⟩,(R u57 Z2954 57),(R Z4791 u8 8)⟩,⟨⟨(R u91 Z980 91),(R Z6146 u110 110),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R (R Z7199 u10 10) u74 74) u118 118),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z3271,Z5040⟩⟩,⟨⟨⟨(R Z193 u100 100),Z5318,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1212,(R (R (R Z6714 u10 10) u70 70) u74 74),Z1212,Z1212⟩,⟨Z2392,(R (R Z7478 u110 110) u128 128),Z2392,Z2392⟩,Z3644⟩,⟨⟨Z640,Z5587,Z640,Z640⟩,⟨(R u27 Z1404 27),(R (R (R (R Z6911 u10 10) u70 70) u74 74) u110 110),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2758,Z3875⟩,⟨⟨(R Z801 u8 8),Z5862,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1572 27),(R (R Z7042 u10 10) u74 74),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4816 u8 8) u100 100)⟩,⟨⟨(R u116 Z1025 116),(R (R Z6186 u10 10) u74 74),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u104 (R u102 Z2051 102) 104),(R (R Z7233 u10 10) u74 74),(R u104 (R u102 Z2051 102) 104),(R u104 (R u102 Z2051 102) 104)⟩,Z3353,Z5079⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5114,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1106,(R (R Z6228 u10 10) u74 74),Z1106,Z1106⟩,⟨(R Z2193 u44 44),(R (R Z7263 u10 10) u74 74),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3449⟩,⟨⟨Z385,(R Z5412 u56 56),Z385,Z385⟩,⟨Z1250,(R (R (R Z6754 u10 10) u74 74) u98 98),Z1250,Z1250⟩,⟨(R u104 Z2470 104),Z7559,(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3747⟩,⟨⟨Z700,Z5730,Z700,Z700⟩,⟨(R u85 Z1493 85),(R (R Z6945 u70 70) u128 128),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R Z2857 u103 103),(R Z4750 u8 8)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z6036 u10 10) u70 70) u74 74),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1635,Z7093,Z1635,Z1635⟩,Z3161,(R Z4873 u8 8)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5163,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1154,(R Z6346 u128 128),Z1154,Z1154⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z7337 u110 110),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,Z3550⟩,⟨⟨Z512,(R (R Z5469 u56 56) u100 100),Z512,Z512⟩,⟨(R Z1354 u74 74),(R Z6805 u128 128),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R Z2592 u98 98) u118 118),(R (R Z7696 u98 98) u128 128),(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩,Z3789⟩,⟨⟨Z752,(R Z5771 u100 100),Z752,Z752⟩,⟨Z1530,(R (R Z6981 u70 70) u128 128),Z1530,Z1530⟩,(R u121 Z2939 121),(R Z4766 u8 8)⟩,⟨⟨Z933,(R (R Z6104 u10 10) u74 74),Z933,Z933⟩,⟨(R Z1735 u38 38),(R (R (R Z7182 u10 10) u74 74) u110 110),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z3234,(R (R Z4899 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5213,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1186 85),(R Z6654 u110 110),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2342,(R Z7438 u110 110),Z2342,Z2342⟩,Z3613⟩,⟨⟨Z582,Z5535,Z582,Z582⟩,⟨(R u91 Z1388 91),(R (R Z6882 u118 118) u128 128),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u116 Z2684 116),(R (R Z7786 u110 110) u128 128),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3839⟩,⟨⟨Z773,Z5814,Z773,Z773⟩,⟨Z1549,(R (R (R Z7024 u70 70) u110 110) u118 118),Z1549,Z1549⟩,(R u121 Z2976 121),(R Z4798 u8 8)⟩,⟨⟨Z995,(R Z6158 u118 118),Z995,Z995⟩,⟨(R u37 Z1879 37),(R (R Z7204 u10 10) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z3280,(R Z5053 u56 56)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5357,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z6721 u70 70) u98 98),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2405,Z7507,Z2405,Z2405⟩,Z3654⟩,⟨⟨(R Z665 u69 69),Z5635,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1424 91),(R (R (R (R Z6916 u10 10) u70 70) u74 74) u128 128),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R (R Z2776 u38 38) u56 56),Z3882⟩,⟨⟨Z809,Z5872,Z809,Z809⟩,⟨(R u91 Z1586 91),(R (R Z7048 u10 10) u74 74),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R Z3073 u44 44) u52 52),(R Z4843 u8 8)⟩,⟨⟨(R u116 Z1030 116),(R (R (R Z6194 u10 10) u74 74) u98 98),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u104 (R (R Z2062 u100 100) u103 103) 104),(R (R (R Z7238 u10 10) u74 74) u98 98),(R u104 (R (R Z2062 u100 100) u103 103) 104),(R u104 (R (R Z2062 u100 100) u103 103) 104)⟩,Z3375,Z5086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5098 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u116 Z1035 116),(R (R (R Z6210 u10 10) u74 74) u110 110),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u121 Z2093 121),(R (R Z7246 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3384⟩,⟨⟨(R Z322 u8 8),Z5372,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1234,(R (R Z6730 u70 70) u128 128),Z1234,Z1234⟩,⟨(R (R Z2430 u103 103) u109 109),(R Z7526 u98 98),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3670⟩,⟨⟨Z671,(R (R Z5668 u56 56) u100 100),Z671,Z671⟩,⟨(R u91 Z1429 91),(R (R Z6926 u70 70) u110 110),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2821,Z3892⟩,⟨⟨Z822,Z5970,Z822,Z822⟩,⟨(R u91 Z1598 91),Z7059,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u116 (R u108 Z3098 108) 116),(R Z4856 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5134 u56 56),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1111,Z6276,Z1111,Z1111⟩,⟨(R u108 Z2201 108),(R (R (R (R Z7282 u10 10) u74 74) u110 110) u128 128),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3479⟩,⟨⟨Z396,Z5417,Z396,Z396⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6762 u10 10) u74 74),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2516 121),(R (R Z7646 u98 98) u110 110),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3755⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u110 110),Z5735,(R (R (R Z723 u70 70) u74 74) u110 110),(R (R (R Z723 u70 70) u74 74) u110 110)⟩,⟨Z1504,(R (R Z6953 u70 70) u110 110),Z1504,Z1504⟩,(R u116 (R u104 Z2904 104) 116),(R Z4755 u8 8)⟩,⟨⟨Z905,(R (R Z6064 u70 70) u98 98),Z905,Z905⟩,⟨(R Z1654 u128 128),(R Z7122 u110 110),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z3175,(R Z4881 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5176,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,Z6526,Z1167,Z1167⟩,⟨(R u37 Z2278 37),(R Z7389 u118 118),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3572⟩,⟨⟨(R u91 Z541 91),Z5480,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1372 27),Z6827,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u116 Z2623 116),(R (R (R Z7756 u98 98) u110 110) u118 118),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3814⟩,⟨⟨Z759,(R (R Z5784 u56 56) u100 100),Z759,Z759⟩,⟨Z1537,(R (R (R Z6995 u70 70) u98 98) u110 110),Z1537,Z1537⟩,(R u57 Z2947 57),(R Z4777 u8 8)⟩,⟨⟨(R u27 Z945 27),Z6114,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1788,(R (R Z7188 u10 10) u74 74),Z1788,Z1788⟩,(R Z3260 u128 128),Z5005⟩⟩,⟨⟨⟨Z178,(R Z5264 u56 56),Z178,Z178⟩,⟨Z1193,(R Z6678 u118 118),Z1193,Z1193⟩,⟨(R Z2353 u38 38),(R (R Z7452 u98 98) u128 128),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3620⟩,⟨⟨Z608,Z5566,Z608,Z608⟩,⟨(R u27 Z1395 27),(R (R (R Z6901 u10 10) u70 70) u74 74),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z7835 u110 110),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3861⟩,⟨⟨Z784,(R Z5848 u56 56),Z784,Z784⟩,⟨(R u27 Z1558 27),(R (R Z7030 u70 70) u128 128),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u121 Z2981 121),(R Z4805 u8 8)⟩,⟨⟨(R Z1011 u52 52),(R (R Z6173 u10 10) u74 74),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R (R Z7212 u10 10) u74 74) u118 118),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z3321,Z5062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5103,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 Z1079 85),(R (R (R Z6221 u10 10) u74 74) u118 118),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z2122,(R (R (R Z7252 u10 10) u74 74) u98 98),Z2122,Z2122⟩,Z3390⟩,⟨⟨Z334,Z5388,Z334,Z334⟩,⟨Z1241,(R Z6742 u110 110),Z1241,Z1241⟩,⟨Z2435,Z7534,Z2435,Z2435⟩,Z3716⟩,⟨⟨Z679,(R (R Z5713 u56 56) u100 100),Z679,Z679⟩,⟨(R Z1469 u21 21),(R Z6934 u70 70),(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R Z2829 u56 56),Z4729⟩,⟨⟨Z829,Z5995,Z829,Z829⟩,⟨Z1620,Z7068,Z1620,Z1620⟩,(R u57 Z3112 57),(R (R Z4862 u8 8) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u98 98),Z5145,(R (R (R Z87 u70 70) u74 74) u98 98),(R (R (R Z87 u70 70) u74 74) u98 98)⟩,⟨Z1115,(R Z6310 u98 98),Z1115,Z1115⟩,⟨(R u108 Z2253 108),(R (R (R Z7290 u10 10) u74 74) u118 118),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3495⟩,⟨⟨(R Z400 u70 70),Z5443,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6770,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2548,(R Z7673 u110 110),Z2548,Z2548⟩,Z3775⟩,⟨⟨Z731,(R Z5747 u56 56),Z731,Z731⟩,⟨Z1510,(R Z6971 u70 70),Z1510,Z1510⟩,(R u121 Z2930 121),(R Z4759 u8 8)⟩,⟨⟨Z924,(R (R Z6080 u70 70) u110 110),Z924,Z924⟩,⟨(R Z1658 u128 128),(R (R Z7162 u110 110) u128 128),(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z3183,(R Z4886 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5187 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1177 85),(R (R Z6560 u98 98) u118 118),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z2291 37),Z7402,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3578⟩,⟨⟨(R u91 Z554 91),(R Z5503 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1380 91),(R Z6869 u110 110),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2639,(R Z7761 u98 98),Z2639,Z2639⟩,Z3823⟩,⟨⟨Z764,(R Z5788 u100 100),Z764,Z764⟩,⟨Z1541,(R (R (R Z7000 u70 70) u98 98) u128 128),Z1541,Z1541⟩,(R u57 Z2951 57),(R Z4784 u8 8)⟩,⟨⟨(R u91 Z971 91),(R Z6129 u98 98),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R Z7193 u10 10) u74 74),(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,Z3267,(R (R Z5017 u56 56) u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5296,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1202,(R Z6702 u118 118),Z1202,Z1202⟩,⟨Z2386,(R Z7460 u128 128),Z2386,Z2386⟩,Z3639⟩,⟨⟨(R Z612 u74 74),Z5571,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1401 27),(R (R (R Z6906 u10 10) u70 70) u74 74),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u37 Z2703 37),Z3868⟩,⟨⟨Z793,Z5852,Z793,Z793⟩,⟨(R u27 Z1565 27),(R (R Z7038 u10 10) u74 74),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4810 u8 8)⟩,⟨⟨(R u116 Z1019 116),(R (R Z6177 u10 10) u74 74),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 Z1972 37),(R (R (R Z7228 u10 10) u74 74) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3341,Z5072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5111 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R Z6225 u10 10) u74 74),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R (R (R Z2168 u74 74) u98 98) u110 110),(R (R (R Z7259 u10 10) u74 74) u110 110),(R (R (R Z2168 u74 74) u98 98) u110 110),(R (R (R Z2168 u74 74) u98 98) u110 110)⟩,Z3441⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z5401,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1247,(R (R Z6750 u10 10) u74 74),Z1247,Z1247⟩,⟨Z2451,(R Z7555 u110 110),Z2451,Z2451⟩,Z3742⟩,⟨⟨Z686,Z5723,Z686,Z686⟩,⟨(R u85 Z1481 85),(R (R Z6940 u70 70) u110 110),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R (R Z2853 u103 103) u117 117),(R Z4738 u8 8)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z6020 u118 118),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1628,(R Z7081 u128 128),Z1628,Z1628⟩,(R u121 Z3138 121),(R (R Z4867 u8 8) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5154 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1132,(R Z6338 u118 118),Z1132,Z1132⟩,⟨(R u108 Z2262 108),(R Z7301 u110 110),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3545⟩,⟨⟨(R Z429 u10 10),Z5452,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R Z1330 u10 10),Z6795,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2565 u52 52),Z7680,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3783⟩,⟨⟨Z742,Z5751,Z742,Z742⟩,⟨Z1518,(R Z6977 u70 70),Z1518,Z1518⟩,(R u121 Z2934 121),(R Z4763 u8 8)⟩,⟨⟨Z930,(R Z6095 u70 70),Z930,Z930⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7177 u10 10) u74 74),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R (R (R Z3210 u110 110) u118 118) u128 128),(R Z4891 u8 8)⟩⟩,⟨⟨⟨Z157,Z5191,Z157,Z157⟩,⟨Z1182,(R Z6580 u110 110),Z1182,Z1182⟩,⟨Z2335,(R Z7424 u98 98),Z2335,Z2335⟩,Z3593⟩,⟨⟨Z560,Z5507,Z560,Z560⟩,⟨(R u91 Z1384 91),(R Z6875 u118 118),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u116 Z2678 116),(R Z7782 u110 110),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3833⟩,⟨⟨Z770,Z5804,Z770,Z770⟩,⟨Z1546,(R Z7007 u70 70),Z1546,Z1546⟩,(R u57 Z2955 57),(R Z4792 u8 8)⟩,⟨⟨(R u91 Z982 91),Z6149,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1822,(R (R Z7200 u10 10) u74 74),Z1822,Z1822⟩,Z3274,Z5041⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5323 u56 56),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z6715 u70 70),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2401,(R Z7488 u128 128),Z2401,Z2401⟩,Z3645⟩,⟨⟨Z642,Z5596,Z642,Z642⟩,⟨(R u91 Z1421 91),(R (R (R Z6912 u10 10) u70 70) u74 74),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2760,Z3876⟩,⟨⟨(R Z803 u8 8),(R Z5869 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1580 91),(R (R (R Z7043 u10 10) u74 74) u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4828 u8 8) u100 100)⟩,⟨⟨Z1027,(R (R Z6187 u10 10) u74 74),Z1027,Z1027⟩,⟨(R u104 (R u102 Z2052 102) 104),(R (R (R Z7235 u10 10) u74 74) u118 118),(R u104 (R u102 Z2052 102) 104),(R u104 (R u102 Z2052 102) 104)⟩,Z3359,Z5081⟩⟩⟩,⟨⟨⟨⟨Z35,Z5115,Z35,Z35⟩,⟨Z1107,(R (R (R Z6229 u10 10) u74 74) u128 128),Z1107,Z1107⟩,⟨(R Z2195 u44 44),(R (R (R Z7264 u10 10) u74 74) u128 128),(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3462⟩,⟨⟨(R u104 Z386 104),(R Z5413 u56 56),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1251,(R (R Z6755 u10 10) u74 74),Z1251,Z1251⟩,⟨(R u108 (R u104 Z2479 104) 108),(R (R Z7565 u118 118) u128 128),(R u108 (R u104 Z2479 104) 108),(R u108 (R u104 Z2479 104) 108)⟩,Z3749⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z5731,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1496,(R Z6947 u70 70),Z1496,Z1496⟩,(R (R Z2858 u103 103) u117 117),(R Z4751 u8 8)⟩,⟨⟨Z883,(R Z6042 u70 70),Z883,Z883⟩,⟨Z1640,(R Z7094 u128 128),Z1640,Z1640⟩,Z3166,(R Z4874 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5165,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1155,(R Z6378 u110 110),Z1155,Z1155⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R Z7356 u98 98) u110 110),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3551⟩,⟨⟨(R u27 Z518 27),Z5473,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1356 u74 74),Z6820,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2594,(R (R Z7735 u98 98) u110 110),Z2594,Z2594⟩,Z3792⟩,⟨⟨Z754,(R Z5772 u100 100),Z754,Z754⟩,⟨Z1531,(R (R Z6982 u70 70) u98 98),Z1531,Z1531⟩,(R u121 Z2940 121),(R Z4767 u8 8)⟩,⟨⟨Z934,Z6105,Z934,Z934⟩,⟨(R Z1737 u38 38),(R (R Z7183 u10 10) u74 74),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z3251,(R (R Z4900 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5218 u56 56),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1187 85),(R (R Z6662 u110 110) u118 118),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2345,(R (R Z7447 u98 98) u110 110),Z2345,Z2345⟩,Z3614⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R (R Z5547 u56 56) u100 100),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1389 91),(R Z6883 u128 128),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u116 Z2688 116),(R Z7788 u118 118),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3854⟩,⟨⟨Z774,Z5816,Z774,Z774⟩,⟨Z1550,(R (R Z7025 u70 70) u110 110),Z1550,Z1550⟩,(R u121 Z2977 121),(R Z4801 u8 8)⟩,⟨⟨Z1000,Z6162,Z1000,Z1000⟩,⟨(R u37 Z1880 37),(R (R (R Z7205 u10 10) u74 74) u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z3283,Z5054⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z5361,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1228,(R Z6722 u70 70),Z1228,Z1228⟩,⟨Z2406,(R Z7509 u118 118),Z2406,Z2406⟩,Z3661⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5636,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1425 91),(R Z6917 u70 70),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R (R Z2777 u38 38) u56 56),Z3883⟩,⟨⟨Z811,(R Z5954 u70 70),Z811,Z811⟩,⟨(R u91 Z1591 91),(R (R (R Z7050 u10 10) u74 74) u118 118),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z3074 u52 52),(R Z4846 u8 8)⟩,⟨⟨(R u116 Z1031 116),(R (R (R Z6195 u10 10) u74 74) u98 98),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u57 Z2067 57),(R (R Z7239 u10 10) u74 74),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3376,Z5088⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20740 ok20740)
