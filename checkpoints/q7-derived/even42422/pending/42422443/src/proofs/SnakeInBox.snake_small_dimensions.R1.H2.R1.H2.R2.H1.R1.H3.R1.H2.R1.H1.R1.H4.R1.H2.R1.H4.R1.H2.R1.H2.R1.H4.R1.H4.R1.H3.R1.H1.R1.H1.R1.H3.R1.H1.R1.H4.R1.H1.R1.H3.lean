import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s17510 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7896071249239915102252) (lf 57349) (lf 57349)) (node (lf 12483674284) (lf 122056126218266) (lf 12483674284) (lf 12483674284)) (lf 68725987057749) (lf 3162383)) (node (node (lf 1206988891270258698) (lf 116555749523540) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1466515) (lf 884804) (lf 1466515) (lf 1466515)) (lf 66528037642343) (lf 3457353)) (node (node (lf 84122774184073) (lf 2023532) (lf 84122774184073) (lf 84122774184073)) (lf 103916399665325) (lf 111830139851395718072385586) (lf 3449251)) (node (node (lf 4362313753) (lf 130849266434060) (lf 4362313753) (lf 4362313753)) (lf 15436669062) (lf 141304224719037) (lf 7084360458003596869660))) (node (node (node (lf 1335431) (lf 9371810776238875213870) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 103361341259812) (lf 1433647) (lf 1433647)) (lf 140202699579551) (lf 3277089)) (node (node (lf 1812111379) (lf 417804) (lf 1812111379) (lf 1812111379)) (node (lf 1564857) (lf 130855172161606) (lf 1564857) (lf 1564857)) (lf 128108541542568) (lf 3195229)) (node (node (lf 102265185853586) (lf 96766150443016) (lf 102265185853586) (lf 102265185853586)) (lf 4228341807) (lf 8389566517) (lf 6346382606463792283672)) (node (node (lf 55528894275619) (lf 78072573624334) (lf 55528894275619) (lf 55528894275619)) (lf 5302181903) (lf 9445881521099733975230) (lf 1116978477548699676))) (node (node (node (lf 1543577607) (lf 105560633049152) (lf 1543577607) (lf 1543577607)) (node (lf 16040452263) (lf 127550597431332) (lf 16040452263) (lf 16040452263)) (lf 1876069) (lf 3424565)) (node (node (lf 83417800140907063963435012) (lf 12013699092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362543145) (lf 15570141288) (lf 4362543145) (lf 4362543145)) (lf 13429788193594314358828) (lf 3539301)) (node (node (lf 6241624093) (lf 81370034634764) (lf 6241624093) (lf 6241624093)) (lf 4362575929) (lf 2040055) (lf 810731502253277208)) (node (node (lf 11745419427) (lf 81368424153108) (lf 11745419427) (lf 11745419427)) (lf 46734814781461) (lf 70926889590849) (lf 9371810767442782191646))) (node (node (node (lf 22541666164743) (lf 9372062987713613070400) (lf 22541666164743) (lf 22541666164743)) (node (lf 11216124826914795126824) (lf 1071953475720282160) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 16376439010) (lf 3350935)) (node (node (lf 2080579607) (lf 2023492) (lf 2080579607) (lf 2080579607)) (lf 11585104751533025091634) (lf 17047609574) (lf 3342703)) (node (node (lf 87421577519247) (lf 12616957964) (lf 87421577519247) (lf 87421577519247)) (lf 581699) (lf 8389615707) (lf 1116976278525575192)) (node (node (lf 57727649128457) (lf 127553281785876) (lf 57727649128457) (lf 57727649128457)) (lf 118211661586583) (lf 3227907) (lf 92366493712424)))) (node (node (node (node (lf 155655) (lf 1026915279752134700) (lf 155655) (lf 155655)) (node (lf 33538393350181) (lf 140747824168986) (lf 33538393350181) (lf 33538393350181)) (lf 12839366271999406669852) (lf 3293455)) (node (node (lf 9961593097067773902854) (lf 138546787516512) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 64324987297813) (lf 7248511044) (lf 64324987297813) (lf 64324987297813)) (lf 66527500738633) (lf 3260747)) (node (node (lf 101165338640520) (lf 16577839214) (lf 101165338640520) (lf 101165338640520)) (lf 139100906021021) (lf 2007219) (lf 3375485)) (node (node (lf 1297071879068287000) (lf 140746079174668) (lf 1297071879068287000) (lf 1297071879068287000)) (lf 57729259986953) (lf 139105000128700) (lf 864776897878818844))) (node (node (node (lf 1409359877) (lf 1116988373153153070) (lf 1409359877) (lf 1409359877)) (node (lf 61027123601455) (lf 122052099473444) (lf 61027123601455) (lf 61027123601455)) (lf 139652943757470) (lf 3227941)) (node (node (lf 5570256915) (lf 78068748419086) (lf 5570256915) (lf 5570256915)) (node (lf 1564851) (lf 8781695123058330501190) (lf 1564851) (lf 1564851)) (lf 7315742819) (lf 3342685)) (node (node (lf 4093878299) (lf 9127362568) (lf 4093878299) (lf 4093878299)) (lf 8523341855) (lf 16712114405) (lf 7084261376612771282968)) (node (node (lf 88253503491431971867082756) (lf 103363622961166) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12322920488879339913230) (lf 70927023841401) (lf 8412471989217083588638))) (node (node (node (lf 4764852231) (lf 954868681635692608) (lf 4764852231) (lf 4764852231)) (node (lf 1450033) (lf 108863462883376) (lf 1450033) (lf 1450033)) (lf 55531981545509) (lf 3424567)) (node (node (lf 86321931657363) (lf 974884) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416622761) (lf 17180917868) (lf 12416622761) (lf 12416622761)) (lf 62129856897103) (lf 3457383)) (node (node (lf 10537353364) (lf 84668569567244) (lf 10537353364) (lf 10537353364)) (lf 4362543153) (lf 2039929) (lf 7822284261949826400280)) (node (node (lf 8486285992611741450374) (lf 1071938082556903444) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 64327135043605) (lf 70926621089889) (lf 1026907583976079390))) (node (node (node (lf 9740061028098481635332) (lf 7516979272) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879702697) (lf 122058407919676) (lf 11879702697) (lf 11879702697)) (lf 108203214755541699262988326) (lf 3547567)) (node (node (lf 84023517438318590189256710) (lf 12013371460) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12685107355) (lf 139654017630382) (lf 3482023)) (node (node (lf 122606218043535) (lf 127550328700940) (lf 122606218043535) (lf 122606218043535)) (lf 11953868501719538221060) (lf 16980598971) (lf 9372062965723380514840)) (node (node (lf 128105521225897) (lf 1153002877057990676) (lf 128105521225897) (lf 128105521225897)) (lf 1108007568553853078) (lf 3547567) (lf 9150611973642008690728)))) (node (node (node (node (lf 286739) (lf 7084360467899201519662) (lf 286739) (lf 286739)) (node (lf 59927477755949) (lf 96761587040292) (lf 59927477755949) (lf 59927477755949)) (lf 1826911) (lf 3277077)) (node (node (lf 11745353871) (lf 1144052852273938528) (lf 11745353871) (lf 11745353871)) (node (lf 93091568007182266614972436) (lf 1071984262045827140) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 66528037642281) (lf 3342675)) (node (node (lf 85232590957989897477251082) (lf 6493920521460625080328) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 103915996946589) (lf 1728691) (lf 3383707)) (node (node (lf 1335331) (lf 81373390077966) (lf 1335331) (lf 1335331)) (lf 745551) (lf 115457138711704186634616894) (lf 954848888547246108))) (node (node (node (lf 2483134469) (lf 864793387868880954) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943850287122137102) (lf 14898937892) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1585337444088922204) (lf 3359023)) (node (node (lf 14161191059) (lf 9529876494) (lf 14161191059) (lf 14161191059)) (node (lf 1564823) (lf 15570108508) (lf 1564823) (lf 1564823)) (lf 68726792478821) (lf 3318163)) (node (node (lf 33537051025421) (lf 130851011411976) (lf 33537051025421) (lf 33537051025421)) (lf 17114341567) (lf 16980549845) (lf 9297870665461944008728)) (node (node (lf 88255274414894044227608580) (lf 122055320911886) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 102157552558725185994768402) (lf 70927023808625) (lf 8412499010814847860766))) (node (node (node (lf 11208302727) (lf 1135012667535917120) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622121) (lf 11812044848) (lf 35737416622121) (lf 35737416622121)) (lf 64328745918533) (lf 3359035)) (node (node (lf 117108525703317) (lf 11811577904) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526425) (lf 130849266565212) (lf 12953526425) (lf 12953526425)) (lf 69826438324271) (lf 3195245)) (node (node (lf 2080595983) (lf 6174310412) (lf 2080595983) (lf 2080595983)) (lf 141300197744817) (lf 13872496543863466164280) (lf 83569326751768)) (node (node (lf 26940786663433) (lf 846758099980615700) (lf 26940786663433) (lf 26940786663433)) (lf 16376307860) (lf 141304359002361) (lf 864783492264230952))) (node (node (node (lf 9740205152083657170948) (lf 125351842578504) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 864788446912544936) (lf 140750105870396) (lf 864788446912544936) (lf 864788446912544936)) (lf 128108608413863) (lf 3260741)) (node (node (lf 14429708439) (lf 13288529990) (lf 14429708439) (lf 14429708439)) (lf 35738222026805) (lf 62129856913457) (lf 3424627)) (node (node (lf 999903581552459926) (lf 108858899480588) (lf 999903581552459926) (lf 999903581552459926)) (lf 98531217821735768226848834) (lf 70926889492573) (lf 6420223628153316507676)) (node (node (lf 1044931881915957384) (lf 84669643391002) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 6241869851) (lf 3227913) (lf 9298275998224501112872)))) (node (node (node (node (lf 1106053) (lf 7822284274044454305838) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 1071953475719790628) (lf 59926403915789) (lf 59926403915789)) (lf 105785658228184424664186958) (lf 3277083)) (node (node (lf 1450121) (lf 1144052852273938544) (lf 1450121) (lf 1450121)) (node (lf 466983) (lf 1153052355081388100) (lf 466983) (lf 466983)) (lf 128108608659625) (lf 3490135)) (node (node (lf 837756402579759250) (lf 74771354386440) (lf 837756402579759250) (lf 837756402579759250)) (lf 1564735) (lf 8121131093) (lf 864774695835664408)) (node (node (lf 1368227) (lf 792711602964299790) (lf 1368227) (lf 1368227)) (lf 876635) (lf 141304358756543) (lf 1134992876326420508))) (node (node (node (lf 4630814725) (lf 963875879145504832) (lf 4630814725) (lf 4630814725)) (node (lf 16040468655) (lf 17180917796) (lf 16040468655) (lf 16040468655)) (lf 6778806307) (lf 3309873)) (node (node (lf 46730922074131) (lf 81367283302420) (lf 46730922074131) (lf 46730922074131)) (node (lf 4362543157) (lf 127558247841886) (lf 4362543157) (lf 4362543157)) (lf 13429788193594314408036) (lf 3342691)) (node (node (lf 4093878293) (lf 9529573388) (lf 4093878293) (lf 4093878293)) (lf 17114325167) (lf 991351) (lf 774702706307989528)) (node (node (lf 6912598055) (lf 140747018862606) (lf 6912598055) (lf 6912598055)) (lf 117661972979858) (lf 70927023743041) (lf 7896071241543333707806))) (node (node (node (lf 13355835527) (lf 1116998268758130752) (lf 13355835527) (lf 13355835527)) (node (lf 62125695672361) (lf 96764271755312) (lf 62125695672361) (lf 62125695672361)) (lf 107598678076773038304280612) (lf 3522875)) (node (node (lf 7822230220957885309074) (lf 108859637678148) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 16711622809) (lf 110620845065368920025317422) (lf 3342701)) (node (node (lf 4228112399) (lf 96763197653004) (lf 4228112399) (lf 4228112399)) (lf 141300197695665) (lf 1153058410315284664) (lf 9298113859841822457880)) (node (node (lf 57727649128485) (lf 108861583835156) (lf 57727649128485) (lf 57727649128485)) (lf 12618104422856248672278) (lf 141304291885248) (lf 92365419773992))) (node (node (node (lf 122891) (lf 139646433361992) (lf 122891) (lf 122891)) (node (lf 417811) (lf 108857825738820) (lf 417811) (lf 417811)) (lf 9076870067985174806694) (lf 3211591)) (node (node (lf 1677910025) (lf 1466460) (lf 1677910025) (lf 1677910025)) (lf 95509714830349899919622172) (lf 70926084186161) (lf 3252619)) (node (node (lf 6509813789) (lf 884748) (lf 6509813789) (lf 6509813789)) (lf 98531217821735768159698950) (lf 68727329366077) (lf 7084324429206577840156)) (node (node (lf 12550791341) (lf 10335322138) (lf 12550791341) (lf 12550791341)) (lf 104576584825608357357961242) (lf 3244301) (lf 783720897994670124))))) (node (node (node (node (node (lf 155653) (lf 9150449846254446313516) (lf 155653) (lf 155653)) (node (lf 12483657890) (lf 127553684439066) (lf 12483657890) (lf 12483657890)) (lf 53332555767837) (lf 3211535)) (node (node (lf 9887652997285959254020) (lf 1026937270790029396) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1482805) (lf 15972810820) (lf 1482805) (lf 1482805)) (lf 66528037642341) (lf 3162443)) (node (node (lf 101715094446217) (lf 15972810803) (lf 101715094446217) (lf 101715094446217)) (lf 139100906021045) (lf 2056437) (lf 3539321)) (node (node (lf 6509797401) (lf 127550597431308) (lf 6509797401) (lf 6509797401)) (lf 126458200121478) (lf 140754468946164) (lf 7084387479601361141788))) (node (node (node (lf 1335443) (lf 95663954657326) (lf 1335443) (lf 1335443)) (node (lf 26941189316623) (lf 1071960072789655588) (lf 26941189316623) (lf 26941189316623)) (lf 17047478486) (lf 3391779)) (node (node (lf 5570207763) (lf 1466380) (lf 5570207763) (lf 5570207763)) (node (lf 1515687) (lf 140750776959046) (lf 1515687) (lf 1515687)) (lf 136355080093864) (lf 3244381)) (node (node (lf 1286173) (lf 8191147077034557440008) (lf 1286173) (lf 1286173)) (lf 4228341791) (lf 7852564533) (lf 7084252369413516525592)) (node (node (lf 29140078370853) (lf 1071934784022020110) (lf 29140078370853) (lf 29140078370853)) (lf 7449862223) (lf 9445881518900173848766) (lf 1116978477548830748))) (node (node (node (lf 2617319431) (lf 1116998268757803072) (lf 2617319431) (lf 2617319431)) (node (lf 12819226767) (lf 130849266565156) (lf 12819226767) (lf 12819226767)) (lf 59930430972003) (lf 3522869)) (node (node (lf 83418980732527781374738436) (lf 9933086740) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362543129) (lf 130857453863016) (lf 4362543129) (lf 4362543129)) (lf 1957999) (lf 3359079)) (node (node (lf 51129237020685) (lf 81371108376588) (lf 51129237020685) (lf 51129237020685)) (lf 4362575921) (lf 2089207) (lf 7822257240352062128152)) (node (node (lf 15503515811) (lf 891794094777729044) (lf 15503515811) (lf 15503515811)) (lf 64327672045637) (lf 70926889525345) (lf 86867861635102))) (node (node (node (lf 40133852209159) (lf 9372081002112122585152) (lf 40133852209159) (lf 40133852209159)) (node (lf 11216124835161333678124) (lf 12617023548) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 16376463589) (lf 3375425)) (node (node (lf 5838675991) (lf 6174572595) (lf 5838675991) (lf 5838675991)) (lf 94905178124558541550665754) (lf 16040902830) (lf 3375473)) (node (node (lf 105014032031887) (lf 103360267517964) (lf 105014032031887) (lf 105014032031887)) (lf 680003) (lf 8389615675) (lf 1134990677303492632)) (node (node (lf 89464347826477860678582308) (lf 9932996628) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 122609976533143) (lf 3252619) (lf 1116985074618466344)))) (node (node (node (node (lf 286727) (lf 1116987273641721900) (lf 286727) (lf 286727)) (node (lf 26941055082509) (lf 84669643849754) (lf 26941055082509) (lf 26941055082509)) (lf 12839492374438441861148) (lf 3326223)) (node (node (lf 9961593105863866925062) (lf 139646433362016) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93089501971846011145191444) (lf 130849266434116) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 66527500738601) (lf 3342667)) (node (node (lf 101165338624136) (lf 17180917879) (lf 101165338624136) (lf 101165338624136)) (lf 106115557073053) (lf 2056419) (lf 3416479)) (node (node (lf 1297089471254331416) (lf 1153052355081388044) (lf 1297089471254331416) (lf 1297089471254331416)) (lf 57729259970569) (lf 140754468896956) (lf 9150449837458353291292))) (node (node (node (lf 2483101701) (lf 95665028595758) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060943) (lf 13288128548) (lf 61026184060943) (lf 61026184060943)) (lf 6510338141) (lf 3309861)) (node (node (lf 82814444134824463330082835) (lf 98415820439566) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1466535) (lf 1071965570348187718) (lf 1466535) (lf 1466535)) (lf 8255283307) (lf 3162463)) (node (node (lf 6241361947) (lf 9127559176) (lf 6241361947) (lf 6241361947)) (lf 12953575611) (lf 16712114389) (lf 711652308840333336)) (node (node (lf 88255274414894044227608610) (lf 9530015758) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 5839167571) (lf 70927023841393) (lf 7084324430306089467934))) (node (node (node (lf 4764917767) (lf 1026926274868412480) (lf 4764917767) (lf 4764917767)) (node (lf 26941189365801) (lf 11811913776) (lf 26941189365801) (lf 26941189365801)) (lf 59930430971973) (lf 3473719)) (node (node (lf 99516071190675) (lf 2023460) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622745) (lf 140753461313646) (lf 12416622745) (lf 12416622745)) (lf 62129856897071) (lf 3539303)) (node (node (lf 12617752730) (lf 1071941381091704844) (lf 12617752730) (lf 12617752730)) (lf 8657575985) (lf 13872528070710259515496) (lf 864774697781821464)) (node (node (lf 1384489) (lf 7305703368091958116372) (lf 1384489) (lf 1384489)) (lf 16376307922) (lf 70926621089857) (lf 774711499716657192))) (node (node (node (lf 9740205143286557491204) (lf 136347495694408) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12953460911) (lf 127555966140476) (lf 12953460911) (lf 12953460911)) (lf 128108608643271) (lf 3178821)) (node (node (lf 10671562903) (lf 140749501890628) (lf 10671562903) (lf 10671562903)) (lf 12819325083) (lf 62129856946281) (lf 3539313)) (node (node (lf 122608365592719) (lf 7248314380) (lf 122608365592719) (lf 122608365592719)) (lf 11953940559313576148996) (lf 17114816699) (lf 9372080980121890029592)) (node (node (lf 128105521160329) (lf 891797393312612378) (lf 128105521160329) (lf 128105521160329)) (lf 6376104027) (lf 3383707) (lf 1116985074618597416)))) (node (node (node (node (lf 548883) (lf 810743595270570030) (lf 548883) (lf 548883)) (node (lf 59926672416781) (lf 11811553316) (lf 59926672416781) (lf 59926672416781)) (lf 69825498701911) (lf 3227927)) (node (node (lf 95668115988614) (lf 1117018059967430756) (lf 95668115988614) (lf 95668115988614)) (node (lf 103916265447573) (lf 1153049056546455620) (lf 103916265447573) (lf 103916265447573)) (lf 62129453998121) (lf 3359063)) (node (node (lf 85232590957988797898440714) (lf 81372987424776) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 139100905971885) (lf 9224480056518695862450) (lf 3408255)) (node (node (lf 2617548835) (lf 8781316789903305113614) (lf 2617548835) (lf 2617548835)) (lf 876623) (lf 141304358985951) (lf 85768350007324))) (node (node (node (lf 4630618117) (lf 102262098165818) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594819598) (lf 15570108452) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1859683) (lf 3440943)) (node (node (lf 10403111059) (lf 12013649934) (lf 10403111059) (lf 10403111059)) (node (lf 1368215) (lf 884828) (lf 1368215) (lf 1368215)) (lf 68727060930661) (lf 3342687)) (node (node (lf 51129237069837) (lf 140746616209416) (lf 51129237069837) (lf 51129237069837)) (lf 12819325087) (lf 16980549813) (lf 6346436649659320827928)) (node (node (lf 1368103) (lf 127552879132686) (lf 1368103) (lf 1368103)) (lf 14430150867) (lf 70927023808609) (lf 7084360459103108497438))) (node (node (node (lf 13355786375) (lf 1144019866924875840) (lf 13355786375) (lf 13355786375)) (node (lf 62125695688745) (lf 130853695766576) (lf 62125695688745) (lf 62125695688745)) (lf 64328745918501) (lf 3391803)) (node (node (lf 99516071190661) (lf 12013928496) (lf 99516071190661) (lf 99516071190661)) (node (lf 16711688377) (lf 140746079174748) (lf 16711688377) (lf 16711688377)) (lf 61029808201775) (lf 3244397)) (node (node (lf 6375596059) (lf 127550328438796) (lf 6375596059) (lf 6375596059)) (lf 106115557171377) (lf 141303956283625) (lf 83570400493592)) (node (node (lf 57727112241161) (lf 891794094777991188) (lf 57727112241161) (lf 57727112241161)) (lf 1761367) (lf 141304359002305) (lf 864783493874843688))) (node (node (node (lf 11342651529) (lf 1117018059967332424) (lf 11342651529) (lf 11342651529)) (node (lf 434227) (lf 103361341521980) (lf 434227) (lf 434227)) (lf 131407143297191) (lf 3293509)) (node (node (lf 14429642887) (lf 16577511494) (lf 14429642887) (lf 14429642887)) (lf 68723839311931) (lf 70926084202545) (lf 3473779)) (node (node (lf 999903581552459918) (lf 753676) (lf 999903581552459918) (lf 999903581552459918)) (lf 98530627489893313900199942) (lf 70926889492541) (lf 7084306414808068325404)) (node (node (lf 8560118009301034123400) (lf 1071941381091786778) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6376087635) (lf 3326217) (lf 9372062974519473537064)))) (node (node (node (node (lf 1204357) (lf 7896071250339426730030) (lf 1204357) (lf 1204357)) (node (lf 59927477723149) (lf 891816085010481188) (lf 59927477723149) (lf 59927477723149)) (lf 105784551419033653416149022) (lf 3326235)) (node (node (lf 11812323464) (lf 9127223304) (lf 11812323464) (lf 11812323464)) (node (lf 974871) (lf 13288308806) (lf 974871) (lf 974871)) (lf 136904835915945) (lf 3539287)) (node (node (lf 86871888846994) (lf 9127100424) (lf 86871888846994) (lf 86871888846994)) (lf 4362592315) (lf 8121131061) (lf 83569326710808)) (node (node (lf 1859747) (lf 78069889269774) (lf 1859747) (lf 1859747)) (lf 12175328519692063621130) (lf 140203773386943) (lf 1144000075715379228))) (node (node (node (lf 10000343173) (lf 105559559307328) (lf 10000343173) (lf 10000343173)) (node (lf 131403519221927) (lf 7248511012) (lf 131403519221927) (lf 131403519221927)) (lf 106993846205060452603936802) (lf 3326257)) (node (node (lf 29139004497941) (lf 81371846705172) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639465) (lf 14899052638) (lf 3825639465) (lf 3825639465)) (lf 13429734148749317144620) (lf 3375461)) (node (node (lf 6241361941) (lf 846758097832804364) (lf 6241361941) (lf 6241361941)) (lf 17114325151) (lf 1040503) (lf 7084333434206809341976)) (node (node (lf 11342766243) (lf 1044913186124136462) (lf 11342766243) (lf 11342766243)) (lf 1744981) (lf 70927023611969) (lf 864777996316704798))) (node (node (node (lf 13355901063) (lf 1135012667536048192) (lf 13355901063) (lf 13355901063)) (node (lf 62126769446957) (lf 1071953475720151088) (lf 62126769446957) (lf 62126769446957)) (lf 107598678058756990325784612) (lf 3178813)) (node (node (lf 7822230218758660702340) (lf 557107) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 9150449853405299277976) (lf 110621361578709332567638062) (lf 3211631)) (node (node (lf 6375596047) (lf 1044931877552914444) (lf 6375596047) (lf 6375596047)) (lf 869299194305118384) (lf 1121531563521933496) (lf 83570400690200)) (node (node (lf 57727112224777) (lf 891794097328144404) (lf 57727112224777) (lf 57727112224777)) (lf 12618104419007622332438) (lf 141304291852480) (lf 1026913080728682536))) (node (node (node (lf 221195) (lf 1135043453861691464) (lf 221195) (lf 221195)) (node (lf 1482931) (lf 753732) (lf 1482931) (lf 1482931)) (lf 1908841) (lf 3227975)) (node (node (lf 1677893641) (lf 974940) (lf 1677893641) (lf 1677893641)) (lf 95509714816837451367415836) (lf 70926084153393) (lf 3375481)) (node (node (lf 4362330137) (lf 15972810764) (lf 4362330137) (lf 4362330137)) (lf 127008023044231) (lf 68726792364093) (lf 7084333436405832597532)) (node (node (lf 12550791331) (lf 108861986488346) (lf 12550791331) (lf 12550791331)) (lf 53332555817045) (lf 3260685) (lf 7084360466799689891884))))) (node (node (node (node (node (lf 286725) (lf 94565516771372) (lf 286725) (lf 286725)) (node (lf 12483674274) (lf 10335649818) (lf 12483674274) (lf 12483674274)) (lf 68725987057693) (lf 3244303)) (node (node (lf 1171471) (lf 1135023662652325972) (lf 1171471) (lf 1171471)) (node (lf 33538930286629) (lf 17180917828) (lf 33538930286629) (lf 33538930286629)) (lf 62129454227529) (lf 3195211)) (node (node (lf 84122707067016) (lf 15973376110) (lf 84122707067016) (lf 84122707067016)) (lf 103916399599773) (lf 2007267) (lf 3187075)) (node (node (lf 6510092317) (lf 1071984262045827084) (lf 6510092317) (lf 6510092317)) (lf 57729259987013) (lf 1153060609606975676) (lf 864776895194464284))) (node (node (node (lf 89070240841860) (lf 1035923578652524590) (lf 89070240841860) (lf 89070240841860)) (node (lf 61026184060967) (lf 557092) (lf 61026184060967) (lf 61026184060967)) (lf 14967029918) (lf 3457315)) (node (node (lf 1812127763) (lf 974860) (lf 1812127763) (lf 1812127763)) (node (lf 1515671) (lf 108858899660870) (lf 1515671) (lf 1515671)) (lf 136355080077480) (lf 3277149)) (node (node (lf 1946378261) (lf 792708308456046600) (lf 1946378261) (lf 1946378261)) (lf 8523341883) (lf 7852433461) (lf 7822122132363240767512)) (node (node (lf 55528357437477) (lf 1152999578522648590) (lf 55528357437477) (lf 55528357437477)) (lf 6375989263) (lf 9408965512754617893054) (lf 756691603649003550))) (node (node (node (lf 4764803079) (lf 1135012667535720512) (lf 4764803079) (lf 4764803079)) (node (lf 16040583343) (lf 103365904662576) (lf 16040583343) (lf 16040583343)) (lf 59930162520133) (lf 3359031)) (node (node (lf 83418980840616371454885892) (lf 10335739930) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120705081) (lf 140753058660456) (lf 8120705081) (lf 8120705081)) (lf 69826572574827) (lf 3408231)) (node (node (lf 51131384569869) (lf 846761396367736844) (lf 51131384569869) (lf 51131384569869)) (lf 70922862567473) (lf 2023655) (lf 837753100017549336)) (node (node (lf 11745419399) (lf 9932406804) (lf 11745419399) (lf 11745419399)) (lf 51132995510293) (lf 70926889525313) (lf 86868935376926))) (node (node (node (lf 40134925950983) (lf 116554675683400) (lf 40134925950983) (lf 40134925950983)) (node (lf 11216124835161333661736) (lf 108864268189756) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1892455) (lf 3440961)) (node (node (lf 2080563219) (lf 12013240388) (lf 2080563219) (lf 2080563219)) (lf 11585104751532957909018) (lf 17047609518) (lf 3441009)) (node (node (lf 122606218076303) (lf 557068) (lf 122606218076303) (lf 122606218076303)) (lf 811075) (lf 8523833403) (lf 1143997876692451352)) (node (node (lf 128104984289447) (lf 130851816718356) (lf 128104984289447) (lf 128104984289447)) (lf 1108007568553951382) (lf 3318163) (lf 1134999473396383784)))) (node (node (node (node (lf 548871) (lf 1026915280557473836) (lf 548871) (lf 548871)) (node (lf 59926672416805) (lf 1071941381092245530) (lf 59926672416805) (lf 59926672416805)) (lf 12839492372788973043740) (lf 3391763)) (node (node (lf 9961593105864873598986) (lf 1135043453861691488) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 93091568025198314593337380) (lf 1044957166320730180) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 57731139051561) (lf 3457359)) (node (node (lf 1269787) (lf 9126903816) (lf 1269787) (lf 1269787)) (lf 139101174472877) (lf 2056403) (lf 3539325)) (node (node (lf 1297089473536049180) (lf 666610812592488462) (lf 1297089473536049180) (lf 1297089473536049180)) (lf 1477237857281687620) (lf 2089087) (lf 9298023790048298139676))) (node (node (node (lf 4630585349) (lf 864790089333997620) (lf 4630585349) (lf 4630585349)) (node (lf 61026049777679) (lf 108858899480612) (lf 61026049777679) (lf 61026049777679)) (lf 8657838175) (lf 3326245)) (node (node (lf 10134659219) (lf 78073311821838) (lf 10134659219) (lf 10134659219)) (node (lf 1466519) (lf 9445804931310846591046) (lf 1466519) (lf 1466519)) (lf 8255299691) (lf 3211615)) (node (node (lf 15944730714125) (lf 122054918258696) (lf 15944730714125) (lf 15944730714125)) (lf 12953575599) (lf 16712114357) (lf 7822131139562495524888)) (node (node (lf 88255274378863047984037892) (lf 108861181181966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6107603027) (lf 70927023841377) (lf 8412490003615593103390))) (node (node (node (lf 9597689991) (lf 105560633245760) (lf 9597689991) (lf 9597689991)) (node (lf 35737416622125) (lf 122057602613296) (lf 35737416622125) (lf 35737416622125)) (lf 59930430971941) (lf 3506487)) (node (node (lf 86321931657349) (lf 7248175140) (lf 86321931657349) (lf 86321931657349)) (node (lf 16711622837) (lf 127550597431388) (lf 16711622837) (lf 16711622837)) (lf 69826572574799) (lf 3309929)) (node (node (lf 12617752724) (lf 103358119837708) (lf 12617752724) (lf 12617752724)) (lf 96718788228421268288241712) (lf 113643749955258445950943288) (lf 864774698855563288)) (node (node (lf 26940786663461) (lf 96766955749396) (lf 26940786663461) (lf 26940786663461)) (lf 14295908500) (lf 70926620958785) (lf 783718698971414568))) (node (node (node (lf 9740205152082650513412) (lf 138546787385416) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12953460909) (lf 12617351228) (lf 12953460909) (lf 12953460909)) (lf 131407277777095) (lf 3195205)) (node (node (lf 14429659287) (lf 13288128563) (lf 14429659287) (lf 14429659287)) (lf 9224227824150620029082) (lf 70926084202605) (lf 3359091)) (node (node (lf 855771350710796430) (lf 13288128524) (lf 855771350710796430) (lf 855771350710796430)) (lf 11953940565910645915652) (lf 2072701) (lf 7084261378811794538524)) (node (node (lf 828759099802173576) (lf 10335059994) (lf 828759099802173576) (lf 828759099802173576)) (lf 6241869907) (lf 3178761) (lf 1134999473396514856)))) (node (node (node (node (lf 548899) (lf 7084387489496965791790) (lf 548899) (lf 548899)) (node (lf 33538124849165) (lf 96763197653028) (lf 33538124849165) (lf 33538124849165)) (lf 53332690001951) (lf 3162395)) (node (node (lf 1171593) (lf 1135043453861691504) (lf 1171593) (lf 1171593)) (node (lf 1098981675520925874) (lf 130849266565188) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 66527500509225) (lf 3408215)) (node (node (lf 85232590957989897410068490) (lf 84671522357256) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 139100905971869) (lf 8389599349) (lf 3441023)) (node (node (lf 6644080675) (lf 9445399576558056931342) (lf 6644080675) (lf 6644080675)) (lf 647179) (lf 141304358887647) (lf 85769423749148))) (node (node (node (lf 2483200005) (lf 954865383100809274) (lf 2483200005) (lf 2483200005)) (node (lf 11879702695) (lf 884772) (lf 11879702695) (lf 11879702695)) (lf 6913040483) (lf 3178801)) (node (node (lf 14161240211) (lf 9530433550) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361316282518) (lf 15972810844) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 62129722662957) (lf 3440993)) (node (node (lf 51131384569883) (lf 74774039199752) (lf 51131384569883) (lf 51131384569883)) (lf 17114325179) (lf 16443547861) (lf 7084324427007554584600)) (node (node (lf 3154452519) (lf 9530343438) (lf 3154452519) (lf 3154452519)) (lf 14295916691) (lf 70927023808577) (lf 7084387480700872769566))) (node (node (node (lf 10134610055) (lf 1026926275673751616) (lf 10134610055) (lf 10134610055)) (node (lf 62126769446959) (lf 140749300564016) (lf 62126769446959) (lf 62126769446959)) (lf 59930162274341) (lf 3440955)) (node (node (lf 6641530511650192507012) (lf 11812134960) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12416524441) (lf 110621361578709332567834702) (lf 3260781)) (node (node (lf 2080563215) (lf 7248052236) (lf 2080563215) (lf 2080563215)) (lf 141300197728441) (lf 141303956185273) (lf 954846690329395224)) (node (node (lf 31339370061861) (lf 9932668948) (lf 31339370061861) (lf 31339370061861)) (lf 52232641470535) (lf 141304358969537) (lf 864783494948585512))) (node (node (node (lf 756688309476966532) (lf 136347495825480) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 483379) (lf 1071960072789917756) (lf 483379) (lf 483379)) (lf 9076870068535266394278) (lf 3342661)) (node (node (lf 1253401) (lf 135802974470214) (lf 1253401) (lf 1253401)) (lf 68723570860085) (lf 70926084186217) (lf 3506547)) (node (node (lf 2080612377) (lf 14898937868) (lf 2080612377) (lf 2080612377)) (lf 98531217785703672605851654) (lf 70926889361469) (lf 8412471988117571960860)) (node (node (lf 1044936280432255112) (lf 96767358402586) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 8255168603) (lf 3178765) (lf 9372080988917983051816)))) (node (node (node (node (lf 1335429) (lf 8412580084404233699374) (lf 1335429) (lf 1335429)) (node (lf 12685025453) (lf 12616957988) (lf 12685025453) (lf 12685025453)) (lf 105785658228184424664186910) (lf 3440927)) (node (node (lf 1204243) (lf 9127780360) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123072213014) (lf 122059079008326) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 136904835899561) (lf 3490139)) (node (node (lf 102265185861787) (lf 74772964999176) (lf 102265185861787) (lf 102265185861787)) (lf 4362592303) (lf 8389566565) (lf 83570400452632)) (node (node (lf 29139809902627) (lf 9529753614) (lf 29139809902627) (lf 29139809902627)) (lf 6375989319) (lf 9445881521099734106334) (lf 954848890426392604))) (node (node (node (lf 1105927) (lf 1026926274868215872) (lf 1105927) (lf 1105927)) (node (lf 131404458762415) (lf 130849266434084) (lf 131404458762415) (lf 131404458762415)) (lf 15504023779) (lf 3375413)) (node (node (lf 46732801155093) (lf 81368424275988) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639449) (lf 130856782774366) (lf 3825639449) (lf 3825639449)) (lf 13429788193594314407980) (lf 3391845)) (node (node (lf 4093878285) (lf 81368424022028) (lf 4093878285) (lf 4093878285)) (lf 1581121) (lf 974951) (lf 783709902878392344)) (node (node (lf 11745435815) (lf 84672327663636) (lf 11745435815) (lf 11745435815)) (lf 51132995625029) (lf 70926889590897) (lf 864777997390446622))) (node (node (node (lf 13356032135) (lf 1144019866925006912) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446953) (lf 8560289146082511536176) (lf 62126769446953) (lf 62126769446953)) (lf 134155989721314) (lf 3277117)) (node (node (lf 7822230220957683957892) (lf 1466436) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1531963) (lf 110621361578709332299202606) (lf 3285391)) (node (node (lf 52228882915343) (lf 1071953475719790604) (lf 52228882915343) (lf 52228882915343)) (lf 1153027620231119024) (lf 8523849851) (lf 1116976278525444120)) (node (node (lf 31339370061833) (lf 9932865556) (lf 31339370061833) (lf 31339370061833)) (lf 12618104422856248573974) (lf 141304157634752) (lf 92366493515816))) (node (node (node (lf 1206980094170578948) (lf 1144050653250650184) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1532083) (lf 14898937924) (lf 1532083) (lf 1532083)) (lf 62129454243941) (lf 3375433)) (node (node (lf 3825410069) (lf 1466476) (lf 3825410069) (lf 3825410069)) (lf 95509714830349899516968988) (lf 13577380161132323209264) (lf 3408249)) (node (node (lf 6509813785) (lf 17180917772) (lf 6509813785) (lf 6509813785)) (lf 15436792007) (lf 114852675792889672658288700) (lf 783712101901647900)) (node (node (lf 102266259734690) (lf 891797395863027738) (lf 102266259734690) (lf 102266259734690)) (lf 68725987057755) (lf 3293453) (lf 864785691287486508))))) (node (node (node (node (node (lf 548869) (lf 954857686519414828) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 130852219371546) (lf 1417261) (lf 1417261)) (lf 68725718556701) (lf 3260687)) (node (node (lf 9961448981879698046982) (lf 136347495825504) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 33538661720085) (lf 127550328897604) (lf 33538661720085) (lf 33538661720085)) (lf 62129454227497) (lf 3244363)) (node (node (lf 101165338640532) (lf 15972884590) (lf 101165338640532) (lf 101165338640532)) (lf 139100906021037) (lf 2007251) (lf 3219847)) (node (node (lf 6510092313) (lf 1153049056546455564) (lf 6510092313) (lf 6510092313)) (lf 40136939708425) (lf 140754468946108) (lf 864776896805077020))) (node (node (node (lf 872488965) (lf 95665028399150) (lf 872488965) (lf 872488965)) (node (lf 34637904994319) (lf 6174572580) (lf 34637904994319) (lf 34637904994319)) (lf 17047478430) (lf 3522851)) (node (node (lf 5570224147) (lf 2023436) (lf 5570224147) (lf 5570224147)) (node (lf 2023609) (lf 1044943972449714246) (lf 2023609) (lf 2023609)) (lf 7449976939) (lf 3293533)) (node (node (lf 1946378253) (lf 103363220307976) (lf 1946378253) (lf 1946378253)) (lf 4228243487) (lf 16980582645) (lf 702645111196188696)) (node (node (lf 55528894308389) (lf 96766553096206) (lf 55528894308389) (lf 55528894308389)) (lf 7449731087) (lf 2105473) (lf 756691605259616286))) (node (node (node (lf 1543626759) (lf 1144019866924679232) (lf 1543626759) (lf 1543626759)) (node (lf 16040452239) (lf 11811717168) (lf 16040452239) (lf 16040452239)) (lf 59930162520101) (lf 3408183)) (node (node (lf 83418980840616371656237060) (lf 1466404) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825541145) (lf 15972810860) (lf 3825541145) (lf 3825541145)) (lf 62129856929839) (lf 3424615)) (node (node (lf 103914386186389) (lf 10334978060) (lf 103914386186389) (lf 103914386186389)) (lf 8657575997) (lf 2023639) (lf 864774696171208728)) (node (node (lf 15503581351) (lf 81370034765844) (lf 15503581351) (lf 15503581351)) (lf 64327672045589) (lf 70926889394241) (lf 86868935573534))) (node (node (node (lf 40134926082057) (lf 1135023662652096584) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702701) (lf 12617220156) (lf 11879702701) (lf 11879702701)) (lf 108203214782563847118798886) (lf 3522881)) (node (node (lf 5838725143) (lf 7986708548) (lf 5838725143) (lf 5838725143)) (lf 12819341499) (lf 139654017630382) (lf 3457393)) (node (node (lf 122608365592731) (lf 6174572556) (lf 122608365592731) (lf 122608365592731)) (lf 55531042054213) (lf 17114833147) (lf 9298275989428408090648)) (node (node (lf 128104447402121) (lf 140747421515796) (lf 128104447402121) (lf 128104447402121)) (lf 1108003719927611542) (lf 3326211) (lf 1026913081534218280)))) (node (node (node (node (lf 155659) (lf 9298185928430976794668) (lf 155659) (lf 155659)) (node (lf 33538393350157) (lf 846773490995822628) (lf 33538393350157) (lf 33538393350157)) (lf 12839492374438441811996) (lf 3227925)) (node (node (lf 11745222791) (lf 1144050653250650208) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593337364) (lf 127550597431364) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 66528037642313) (lf 3277139)) (node (node (lf 85232590831888008332066826) (lf 78074452492296) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 139101174472861) (lf 1859763) (lf 3359103)) (node (node (lf 1297089473536032792) (lf 6493920524759159963662) (lf 1297089473536032792) (lf 1297089473536032792)) (lf 1477237857281687560) (lf 115457138711704186634747966) (lf 9371810766343270563868))) (node (node (node (lf 1409392645) (lf 98963563282484) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567662002214) (lf 753700) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 8657838173) (lf 3375401)) (node (node (lf 10403094675) (lf 78073312083982) (lf 10403094675) (lf 10403094675)) (node (lf 1564839) (lf 14898937948) (lf 1564839) (lf 1564839)) (lf 68727060930667) (lf 3277151)) (node (node (lf 51129237069845) (lf 9127690248) (lf 51129237069845) (lf 51129237069845)) (lf 12953575583) (lf 16980549861) (lf 711652310450946072)) (node (node (lf 88255274414894044026257412) (lf 9530212366) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 5704933395) (lf 70927023841345) (lf 7084333437505344225310))) (node (node (node (lf 10134560903) (lf 1116998268757999680) (lf 10134560903) (lf 10134560903)) (node (lf 62125695688749) (lf 127555160834096) (lf 62125695688749) (lf 62125695688749)) (lf 57731139018789) (lf 3522871)) (node (node (lf 99516339658901) (lf 7986839588) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526441) (lf 1153049056546455644) (lf 12953526441) (lf 12953526441)) (lf 62129856700463) (lf 3178861)) (node (node (lf 1302559) (lf 294924) (lf 1302559) (lf 1302559)) (lf 141300197744829) (lf 13872528070710259515448) (lf 9298023787849274884120)) (node (node (lf 22542605918217) (lf 103364025614356) (lf 22542605918217) (lf 22542605918217)) (lf 134154714497172) (lf 70926084087873) (lf 783718700582027304))) (node (node (node (lf 9740205152083657170950) (lf 139646433230920) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12953460905) (lf 130854501072956) (lf 12953460905) (lf 12953460905)) (lf 131407277777063) (lf 3227973)) (node (node (lf 14429642899) (lf 13289021510) (lf 14429642899) (lf 14429642899)) (lf 1548349) (lf 62129856946225) (lf 3391859)) (node (node (lf 999886538786652302) (lf 108857825738764) (lf 999886538786652302) (lf 999886538786652302)) (lf 1630279) (lf 68727732019293) (lf 711654509474201628)) (node (node (lf 1044936280432255142) (lf 84668569649178) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 8255152219) (lf 3211529) (lf 1144006672785473576)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864786790799114286) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477723173) (lf 96764271394852) (lf 59927477723173) (lf 59927477723173)) (lf 69825498701855) (lf 3195163)) (node (node (lf 1450127) (lf 1144050653250650224) (lf 1450127) (lf 1450127)) (node (lf 9002857885867424759956) (lf 140746079174724) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 108807751488355205487591464) (lf 3424599)) (node (node (lf 102815008792731) (lf 792708304429416456) (lf 102815008792731) (lf 102815008792731)) (lf 139100905906333) (lf 8121131109) (lf 3539327)) (node (node (lf 10699552943005363372067) (lf 84671925010446) (lf 10699552943005363372067) (lf 10699552943005363372067)) (lf 876611) (lf 141304358887615) (lf 1116978477548503068))) (node (node (node (lf 4630683653) (lf 954868679756546112) (lf 4630683653) (lf 4630683653)) (node (lf 12819243183) (lf 15972810788) (lf 12819243183) (lf 12819243183)) (lf 7181475939) (lf 3211569)) (node (node (lf 1220629) (lf 16577052686) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 17180917852) (lf 1515577) (lf 1515577)) (lf 68726792429613) (lf 3514795)) (node (node (lf 1946329101) (lf 1044909887589253128) (lf 1946329101) (lf 1946329101)) (lf 12819226783) (lf 16443416757) (lf 7822194189957278826520)) (node (node (lf 6912548903) (lf 130851414065166) (lf 6912548903) (lf 6912548903)) (lf 14430134419) (lf 70927023743073) (lf 864777994706092062))) (node (node (node (lf 11208351879) (lf 9298185939426093072448) (lf 11208351879) (lf 11208351879)) (node (lf 35737416605737) (lf 1044931877553274928) (lf 35737416605737) (lf 35737416605737)) (lf 64328208785445) (lf 3473723)) (node (node (lf 7822122132367603810436) (lf 16577331248) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16711622825) (lf 110621361578709332567834670) (lf 3309933)) (node (node (lf 6375596055) (lf 11811553292) (lf 6375596055) (lf 6375596055)) (lf 141300197728433) (lf 9445854497302812360888) (lf 954846691403137048)) (node (node (lf 26940786647049) (lf 81370035027988) (lf 26940786647049) (lf 26940786647049)) (lf 52232641372183) (lf 141304291885304) (lf 9298023796645367906344))) (node (node (node (lf 106507) (lf 138546787516488) (lf 106507) (lf 106507)) (node (lf 417827) (lf 13288128580) (lf 417827) (lf 417827)) (lf 9076843046387410583718) (lf 3162439)) (node (node (lf 1677910037) (lf 753715) (lf 1677910037) (lf 1677910037)) (lf 68723839311925) (lf 62129722695729) (lf 3539315)) (node (node (lf 4362330141) (lf 15570108428) (lf 4362330141) (lf 4362330141)) (lf 98531217821732469624815622) (lf 68727329366109) (lf 756690506821730332)) (node (node (lf 11745468579) (lf 846761398515499034) (lf 11745468579) (lf 11745468579)) (lf 6376087579) (lf 3195149) (lf 7084333445201925619756)))) (node (node (node (node (lf 1204359) (lf 9150449847353957941294) (lf 1204359) (lf 1204359)) (node (lf 12617908397) (lf 103360267517988) (lf 12617908397) (lf 12617908397)) (lf 105785658228184424664121374) (lf 3211553)) (node (node (lf 1543675923) (lf 12013043724) (lf 1543675923) (lf 1543675923)) (node (lf 1515699) (lf 13288439878) (lf 1515699) (lf 1515699)) (lf 136355080093924) (lf 3178845)) (node (node (lf 102265051635858) (lf 74774038741000) (lf 102265051635858) (lf 102265051635858)) (lf 8523358271) (lf 8389566549) (lf 5829873772398985314328)) (node (node (lf 55528088969251) (lf 78071499882510) (lf 55528088969251) (lf 55528088969251)) (lf 7449731143) (lf 9445881521099734106302) (lf 85769423945756))) (node (node (node (lf 1006706695) (lf 1035933474257174592) (lf 1006706695) (lf 1006706695)) (node (lf 11745419407) (lf 140746079043620) (lf 11745419407) (lf 11745419407)) (lf 15504007331) (lf 3391797)) (node (node (lf 46732801187861) (lf 9932529684) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639541) (lf 140752387571806) (lf 8120639541) (lf 8120639541)) (lf 13429788191944845590572) (lf 3457381)) (node (node (lf 6241361933) (lf 9932275724) (lf 6241361933) (lf 6241361933)) (lf 4362592305) (lf 974935) (lf 7822230218754297856024)) (node (node (lf 15503532199) (lf 693635712649740308) (lf 15503532199) (lf 15503532199)) (lf 51132995624981) (lf 70926889590881) (lf 9150449838557864919070))) (node (node (node (lf 1122313) (lf 9298276011418640646208) (lf 1122313) (lf 1122313)) (node (lf 11215908654132681343016) (lf 1044931877821808688) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 15571132642) (lf 3309885)) (node (node (lf 7822230220957885309060) (lf 974916) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 67624193450011) (lf 140203773452463) (lf 3309935)) (node (node (lf 86441664369572064459407374) (lf 1153018270220419084) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 565315) (lf 8389615723) (lf 1134990677303361560)) (node (node (lf 57728186064937) (lf 122055723565076) (lf 57728186064937) (lf 57728186064937)) (lf 122609976631495) (lf 3162371) (lf 1116985074618269736))) (node (node (node (lf 1206988890263601156) (lf 1144052852273938504) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1466531) (lf 15570108484) (lf 1466531) (lf 1466531)) (lf 57731273498665) (lf 3408201)) (node (node (lf 3825410057) (lf 974956) (lf 3825410057) (lf 3825410057)) (lf 139101174472891) (lf 13577380161132188991536) (lf 3424633)) (node (node (lf 6510092319) (lf 7248510988) (lf 6510092319) (lf 6510092319)) (lf 14362927238) (lf 141304224768189) (lf 783712104586002460)) (node (node (lf 11678351522) (lf 10335518746) (lf 11678351522) (lf 11678351522)) (lf 68725718605909) (lf 3326221) (lf 7822284272944942678060))))))
set_option maxRecDepth 524288 in
private def p17510 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa36139828c852309cc148408780f2021a044c07901110dce1b0837280fb01dc03e408180ee0202041c07701051836334860c8cb319a432c46618e021a0a311c7010c45005e33080168c5b1984316461b8cc2186a305c6610c15191e383864687f31adc1fc46918d6e1a621d4c6e90751065e37481968d1f1ba435f46818dd21a02346c70b0ddd179e38585e681571c2c05546898e161af2329c70b0ca518c638886308cbf1ac432f464b8dba192a074c6f901d1178637c85e08cf71be433d46278e0a189a2efc7050bbd1a1e38286aa8a031bdc28046858dea1402341c6f10a011936379850088771ae421d43f98d3a0fe21d8c6910761192e34783b087531a341d4439b8d120e6a324c6870735191e342839a8c4f1a0c1cd429d8c9a0a72312c64b0539188e324829c8c27191c14e41978c4a065a306c627032d179e311819681d3184c07440ab8c1a02aa00bc5e7002d17862f080168bbf177c00b4ae5874201e45724b3f8a822cfa2d0c3b70b41161e2a18586893b0b5c24e44778a8a11da58dc54116352c3e1c58b0e8b3b150c2ce45a58a8616922cfc5430b3d156e2a0855a8aaf15042ab45a38a86168a2acc5410ab111e62a2847883d315140f444758a8a11d21f2c54707c90fa62a383e88d5f1b743574ba78cda17ba289c46b0a251b7e35886de974b067406040518066086422a85e2809f013c02882b49747129c26d464396ba01ac16386428c2318440f14ba18cde12ea2f9c6610be52e7e11c81fe973b15ec2054b9b808a2d720b0c16105692dc60f582b48c9f0a74334864e964317645b885da8c2f1c1c30b46a196421a824fbc4a5094610f423c494593ee2514095896293ef049c09f89f6973307840374b978bde17de38385f69707009c5c14a71869629c256cc27d15b11a9635286dd0ce12e562bd84bc9727009c0f0807f162609925c8cb1304c5252612182b4825304f4094814112912e3e1238092971b15d45594b8b885e102a176c27d05d92e2612381fe87cf151c1f34b878506036a5c2c34304c51b1e38086c68c77198431d4b8383c22be2377c6ef0a012e0600f812096ef091c5bb4b6f8066112c2f140718bb22dbc272406f80e200040374b7f85620d6a5bec5fb0c42063a0f7c2cf03dd183e37c860e8c2b1854382866a8d2f1c0434b4b7b848e13925bcc34303192dde102802101252dd607a80d68337066c10242a7854a0a9c1f34b738b2a13925b8c5270b112ce614181b0872b0e541c88b3896df088419e82628cbb1b7432e45ff8cc217fa310c6dd0c412db610f820096d71c1c3504b699612102a5b3c2dd04092d96013807e96c7151c2a1842296c305ac19c809296bf11b42714b5d804e01b230cc6dd0c3116062bf85810a252d6e2268a2496b3076458c4b5784262d465a8807e96ab15ec10d8145097a2b7c0404b53850209fc0124b5195be12f25a7c1d703512d361aa82b4962f009c0f08b168c731ac431c4b3380662cca5a5c1eb020601d25a4c077005e04dc03e4b47836e2b525a2c02f01062b7c25d46d78d621b5a5a1c2d50211168607783e48577150c19a82ba852f150c2d040cf84f6033c16582968d171a2c1cd45f18df217c2368c7070da12bde2a08af6968303440a44b3f85b22bda171c27505c51c3e388870e967b0fdc0ae810e96770ac41ae4b398142043a59bcb3100fd19b6383866c966b2b842fa4b3380fa0da4598c5ff0cc219d2320c7010c8102f605e828e8ca31c443284b2f82e60a3a24ec541093a155a58fc541163d2cb6197835c964f14e415f8b2695cf0ce4271464383c60a74573862e8bd317a4321428f84e60a3a595c5430ace1672594c6650dff1c0437f4b278aa20a340b9c63f0df905be0b782b102e52c960c58b238bee2c86383861e8a17142c2c146678bd2199a376c33106b9117621e845c8d931ba436445eb8bd61bb42804477887a11da31fc70b0c7d0aee2b585a083a70aec13981db03a62ba414846458bd6191414e46c38e221b0a58fc5270aad1b9e37486e6963b159c289429584f60a52349c56305c309d417046118d861c44317458b8e221a4a2c3c5670b3d118e061867108bf1b74308443f8b16140c2c341c38a8a070c21f84748217117c2828462820b042c15281048d9b214c44585cb111d0d66057811a86a30d641a882b48bcb1794366466f8da60f7637c866e87a314fc1ee43cd879a141c1e841f585aa03b408441f183e20a8c0fa4b1b85ae156a58cc03104162c5e03f8b1584c22c4e2fb87070c6d2be61c48af8961b13dc5864b118472138a587c35f089600b41b545e380fe17e42f1866f06d52c3622584ba961717ec584c6dd0d492c1e1af845506d52c161af845500720daa581c1c30382138a580c6730c571ac43154aff8456022a56ec03115ba01fa57ec57b097d01fe03b807e95f700e40eb838715f301140364af78a4e1562045c07901152bd601c81d9089e06b2579c3ff097d2bc616b81ec95df0b441ae4aed87b2140434a870b0ddd19de382867695d713bc25d4ae9853a18f4573c7110c892b96024808a95c717d4300c7050c012b86382861495bf1b5c35885fc95bb06b42fc86298df218a21d5c4010a3e15f2066c3ab07b1032606480cd00492b6e2a281bf05692b6619a856b05d92b5e184814c83d306fc23a41e583d2079415a4ad5886a119a2a5c5390a95) (ReplayFast.packedGroup 6 0x4cc0874c8b96160202234c1b7086a11a2644c1590e01321e174820097b70124300867717b6022a642c3f10256043a641c14108560fac5ce4c1f87d61a1c300842b17fa056c01e8c1e97af0e2c01f8bd686eb01141ba4c81842601fa63fc6730dae12e263ec13f1787102c5e186a887730f7c05a83b898f704fc63ccc67010131de07380cc98eb0afc2a74c0180b63002639c045070e01aa638c0430c8931be011801d01b530660938c5297e301641bf429182e60a42510c33b0b45283e1c083e68c33028401786190225260e5408a9f070e24ba4a9c03300fd25361208245056905765708601074a0572449cba715f121ce0198bf08c3318642fd808290e3086c10c8a0e8fd3083c1058a208fbf254c22a8982890f00fc0434485890a121a3edc213041a08444a645e38a36306224ac033166e0da2249c5450a861382247c03f00d9123602d838089130d7c2f144858912123424984850fd1123624487eb091a224a244c48f092a12243f3448b809e01d2243c7db090e21c42458874890f121c24888728fb71f743ef84830fb52eee01f8bbb0be912f610984ef097931b61108b7298d704cc1f8810e98d3050c62c8c6796161022117c1e3045e18c43174c6580920dd2631c12704260202630c0331889317e2ff86e086e701241b94bbd87e22ef262ec6a50819092e013803f0dee02245ae806b064e038412581b50c85316e081829301a918262fe860900fe00040444c59805e050c03e4c57808a0dca62ac13318a700cc03e4c51815e0ba408f459d8b46167415085030ab12d4e28b854a838300945a981c1056930f602986dc9637176c2ec852716352c1e018844d1879154628d8550819f0c5406742978ace0a5a308c5f90bee0f74583861106d5313e0188c4d843201fa625c00100f931262268adc9753165427345a58676169233ccba908cd184602285ef0cf201ac0368375058e184260acc1506b12fbe0148bee988f009c622c13f00f9310e2f085f898830544044462d8c5a1b62055c0ab0c2530fe0228bd5804e2f5261ec4bb18772b7c03f464787e2191a61cc02f00fd30de0bb82628c6b180431a4c35874a056c0464c3388e20ad2618c601184130be36986d90be218a431d81ad04ca002c0c08068985b19ac5ba4c2b801601b257dc387005a2bea176c56905d92c0658081ac975f17cc0364afb95f611545d74c29801201a2613c64f0e05309601c845506d930860248c2098470e9c0444c21874202225bac02d06d201ac1dd8b74983f106c1e9837e983b08ac0464aff874e2bfa60dc571085e103a60cc2bf0a99117e338867508be17cc2b5c0c3001201aa19ac56b066a167a60bc03f006e2fbc5d38bcc982b0ccc08f4bcd806e2f32602c15b08563012609cbc717fa182c3544c1182a21c02607c45515d52dc60a7835895d7129c57541e783ce2dc2606c3a30c4d252611f894882d305a40b582b4876f0edc1f34bc788562f1a605c5ef0bee1c12058c0b107be0ee2604c63d0519196632c8500974b2e942ef4bd5826e2f545f7405780aa015c15a416182c60582308c1b70c221a0a603c3f102a214d40874c0597fa062c601c6210c0d300602e82b497fb0e945fe439582a20e540444bff8142030a5fec15b01110e161c28bf297f701241d08151024e2fe60448ae300f92fde25384cb09752fd601f806a97e700cc2258bf197c201f25f7c0fb00d52fb623684a097d72cc43834be988be17ea296c20b00fd06860d080c481bf14b406f4be797be2b925f2c23503fd14de06a853701ad2f8e019820b089e01fc5f0cb3106d52f7e3018bdd8bee01fa5edc3750442119427146a38cf61a8a59cc3bb06ce2ce400d40d981b206a25ecc2470409037e166855881b30a0c00dc0df003603625ebc02703b62f045d38b5c97ab2e5c03e4bd384162bec5cb8b6497a3050c1e286b8979f0f140614bcd878a0da25e5c3350ad61692347c4f1162d116622c868f0c992f26364862497570e9c5d5439b8c320e6a5e3c3eb08112f1633a8bc38bfe01f25e0c44f07160daa30ac61517792efe2ca8422977b0284097810e9777180404445358c32181c04443cf8a6a0f3a5dcc57109f21302377c4450ddd185630a8706976f06441024bb58442022a5d9c05300492ec62b884f909792ebe5d3836a975b0e1c1b44bab807e2bfa5d4c68d0d892dbe242848700d92d2e28683e6968f11945a2c3d306f12cf61f5868a966701641108092964f0fc408847178cb21c5a56ac143005e020a388c4bd0e170e642054707878a0db2382c02700f91c0601f80888df3084c5b241a18342177a37bc03f01151bd602c80928de70ad4378c46f03911bbe0cb86248d3308ac572415d82ba1a64374c0090111136e253822b09b51b7623683808d7f00fc2fa860101151af60cb864c8c87009c32146b980ee2cca35bc0771689178e01985e28d630d7c5b746ab8a362c9a028c35f00a11a7601d8b4a8d3301ec59e46838a7a2d1a334c53d15a911a629e846888cf14f4233436986be0da21b6c35f06d90dae1af836a85cb09d417243d98a7e0f62066c53f0199153e29c854e8a9b14e42a645518a7215421edc53f07b5164629d85908b1f14ec2c7437986c20de208ac07b0229044e03d8112822301ec088437186c20dc21bbc36106ed0dd61b08374821f01ec087408d80f20232145c2730515)) (q (ReplayFast.packedGroup 6 0x8be60881510722044424381b5064208ba4f7c123024e314401f89f31a0a2e7c4f58023003a0e845ed8c2c89ab086c02884d513de287226ac4a7007e0144019807706be310c03e8873096a13524f7c127027e31444f7499f827e267a26ac5fd0dbe02241d384d49a57165411cc23909c934a623f86770be9349e1ab82709a4b09f413f82049a470e1c5504d21925a0e1c54e4c2b88aa30aa68fc92b1a3b0e1c54d4b31958a0e2c4994ad595aa2cc438344e789ce130268dcac5126630f45514d19847208741384d17843a2e7a2d0c5a10bf9345628685829a2715c45334d11811201f21c1cc0107c60e0a687c455089628ca686c023003a0372125c5ef0c06092a685c21b04322872308c0330742184261dcb65172e2fd2373c5410a86176a070c6e70c9902261d3803f0bea17e430085f10112022c070806a89cf00cc61d443d88da139c246843d03c9342610c891a864f0c9c29784a48c870ffc31344e788da1b74251848d00ba155415a843d847a165c2734327894a128c21e846081c30384193822d0c85341e028899c9a0b11b45884d0388aa12fa680c221029e021a67fc13f171715c45c544d58a7614f426a40d980160362663c1d7198e328267ec469063e135a20dc3a308351c26215870899f7082c67cc21314692f8e5f18a3480e316540384cf7841628d267acac1089e28d235ec2770d7933ce1c38b9a817302e403543f5895a0fd431344c582f6098a20cc4c5083133c62978460962b2c546404cef841628b230ac3f10c29224e0168b0f03c2224a097c3f1078a04bc2044ced960a246a09ac2110af61302071c57b026a102a066c0e30199174e2e9858698570dac33784be979b129c38b4aed894e0e7c3134395805a2c1422a820d03ae19d41ca85f318551a161e183bd15d9117e01680fb179a0f1409d845e87f30fe434243f782a60fdc20f4ceb85ba0be2388c2110af6050438840b98172177a674c0f90c251a0e34686c50d052dd60918b7489d3150c2a2824709d103de25384ef01ed0456011809d0229168636b84c087af115450940f78072115410685a081d3000c64240ad8076040405680d68097027c02580f707ae03a25c2c211170930ce34e8c3307012cce131814f16652f3e2ca8b7a972b04ac01680fb01422f3a5b3c211172904565b38114976f0b745db4cbf8c5617c465f4ce78c6e1302378c1990de1339601c8455181e18b40d64ce38dae12fa20dc15307ee106a31bc2650da218da670c455041a12ea66fc34b04c92de60a0842b19061a845bc4cdd885e0d1c0c649bf826e049c09f89be99b70534659814a970305945c0809287670ecc1e54cd981062cc41b448f991f20f144604c578a8a0e0a5e3c13f178d11fe1cf8c5686eb17e42f885f50cee0e745cd847f06e933461fb8153022132e6140827d023d2dc60a38b70996702bc0904c078a8e03c415a4b01827e21ca1f0c0ef07c10e5601c8b00824b04941ca4b358256301a30ac0370c2918660998b34825b04b430c4b0784322c1a26dc4ef09b52d5603b8b54818b00dc0624c8f805233425a7c02b169d0dce1d0837282e70afc0b94871842621c262dc03b18b51fa610987e8978300ac5e04bd186be2f4221dc3650875183613b860c832f09dc0cb45e784ee179a1d8c3630761192e1b1864a8e0f00dc38346ab84e61aaa632c47d1971157601d8c8e863f0c7c2ae4ba187423192192c325196511a623f84688aa30afc2a8468388fe1a0a2d0cba106d5033e29980ce8a53151c2d0449d8a521272296c0330a5914de27784d88a5b14b410585fd0c563352268c4d1083d0f8607683e10a6d30b62f68c2c99af08e46434c4384f209dc0198c4318a52b9e57384e083d310f424c81e897d700cc5f58c5899ab09dc1398031035d1ae61af86b899a70f1461240c584f209cc1e280c499a309e41398ccf81f603025a7c27704e62d3a666c4f70975303e1068c0e99970b9c1004c6988560fac6344cc98d5217fc62c4b4588ca2d142124cc7972e01ba611c03f1845032e0658024998b00fc5fe470987d6102a2bec5eb0e1215f2661c2130d6133061c581e1175e2c3a5ffc12517fd32fe0348cbd801606b25c1c02717062e5c6404cbb86c20fac1ce8626996b0e9460f4b0196020daa1b9c38706e51ace0ad83a508560fac3594c0d823a0484057814c975f2ebc33a471787d630322c7c4a709d612ea2b2c3250aca0b8438b858e82e732d40b985e298ef148c14749458252251220ac41518ed32e60dc84cb0cd1105e1928416996f14841474cb58a360a3214ac533052931d628d8c748b23158c171455d8b5e15742c84bbb97761c12646c63f051931360198c4d1662309259ac3f1191a2cd40404cb38aca1642658c15b1401302e013803f181601b220bc565082e1642087c10f07220222657c127027e27fa656c5f100d132ae0a88153136132a609789468c930f743244ca784ca2c4c04046b38d66106a652c13f0101328e13082c104c53286018852c9293019c0c441fd856a252417381fc993f075c105826482330ba408c4c51828e3142638c04118e1324e02080688c6b18d41304345868a324a64ec2d503d9326e0238155011114de29b83cb01ad070e01081c3070132661cf8374992f014c1c046b38d66182c0444c95962a0202649c57505f1324602c86dc991f02b408080da991b) (ReplayFast.packedGroup 6 0x21b2202c867080a21925eec13f026e275a063c02f018d2ece10c8bdc965f2fbc4bf820d12a11f7e49f8ca912e5031e0a18c5917d2031a084c05f02111bfe37f8b2e8f33008c10247938fbe25a22a0c5410a86175a3c8c7910f3210043c9437b8282085c2bd837a81a7086c2bd888e8197034c06546a997661aa261dc3e305d6308a609c13b182530ae3058cc497c32b8c5fe4bdf80662f7c5fe437586ea21ca5c6c02d17c22d925becc47027e2df25b4c15b1815145e28b84830a992d6e22a8b8c86430e2c19041b1995632c44cb41ab805601a2002c1b1000a06aa543c455089a2a1a3fac7f10b621fd242bcb5b14fd1c2e1a38856885b2dac368870a87d310bc2168aae86f72c141bd867107322da21bdc039185503ce294802506f603cc1f44c15805a3302359c3a5027e1aca0aec12702ba17d460c4b2582a6049c5928c18971b086448e4b53878a31a2336c02302410d961b281950bbd0ed61da811e8bdf123c2f7866d17811b1e36386e4852b0b2414a4b2f89062d4a594c27b05920ad2349c3230d2522462dc88908ae715cc6898a6c8ae715cc5c649d18a362cbc2f14935869a2ca42f146f183ae07845194241827e04dc4e8415784821bc2025c1570095136e1d384da8a5702bc60a43b7806624d21d9c52b076503be07783b6834300d40d04ba5806a2e9259cc039167115ae014856a834b06944364c338bea314a60fc1d7004e328456e85f9001632b2359cc1f0d6617d46254c3195c6311a616c3a500f21804313800d17f9308e0298c3295db0d8457642eb82ce0bac6594b598056075c03644bd894e12f2278c4f104562d6260ec4fb19bd2b3610c84ed094e2b32605c3a718392e661c58b98980b03c409049db843a335a4e5c9db09f2272a4c5c21319dd257e4c4895f09de262a600c2130432284a5fac3390b3d2fce297850b08c12fbe105821314752f7622a8ad497b7343c67a4955948e292c1e289cc8a230ab428883e4923b00cc48e47df92aa1f7a48ec91d0105284610c821314212f160198bc506d92556225844f12a918d631a808a97af04ec6024bb38bfe311205cc029017129ce019835f00ee0fc431385f514e52d9e25384ef16cd2ec60b284268abf084c65285fd0bf61b5c5848bb1073233fa22ccadf194910de21b84b10abe11625cfc1511841223e04085fd0bf61b5c584870b8e1612fa248c4910bc51a0e29e84350d050f2e2888509079521865cf8861109e16e444748618b6e173c4304b9f8b9617242d8885296eb127c57382d718012b362b88b5094e704cc03e4a438a561562520c059070128b613f827d17b105d6516817d02ea1e1a516c74b02f21c8a511c455118d199661885f48cc703ec460464184fe0a0401d8bb285c714842b186650cc61904328828f05c602dc08681488597035c16580dc943717d46304a0d8b0216662ee85d90aaa166415a4a0b8d0219324f9c13b12cd2466018891893e30594049491d923a17e24f7c165084927ae16e812093930e1c61f49c782ca046a4e1c3f102562e2a21dc19508751ba62b986e893830874643439b87362ef24ddc2e90299267e32a82e2926f18b425d4935806200bc4e0491d87ba0db2467c1271419233601f8bee8dd30d1c17c46118622036a2f6c3c51565135609b89e2858f05443748c84849704f409f8a72842b0c8404485ed013228d45eb844f0c2221ca0e2c05306fd07060e081c50569022604c8088839f085451a4089864224bc04485ed007e2f5419089e2833f0fbc20540ad807602b406e82810569022604c8321158202242f6824b016e0c84019835f00ee30ec5b2803f0bea17e424a85f107ba123c1b582c701f2135462184410396180401f803306be01dc51a88ff1566073c0cf83bd0bbe22e41d083a7153e2fb456348b99822322405544d5827e2aca125c321125d08be0cc8204834b21a42e2883a81ff15d420740898112085426a4089917202640448321126e26ec19080ff181621cc0d28a4081ff0c8409f8acc81130c8449780ff039617b40448c0a81ff0c844978249064217b4019835f00ee00fc0448c4310e601f460584410bee069412588cf1a220e845218bed145902261908249027e24d40198c51123a17d42fc860115c217c41ee848f17ea0dac07f81a5119e233451d89f1011204fc117491d8066318403e8127141522ee0a88c8491730c845364611827e24d2125c8cf119a092c48f45ed864226d226ac321146908f60198bdc847708ec11e4359828e0d62243c5450a82128a190c099064108f611e82b4864313541908033090e020c2fc83dd19d9121e1908051090d13561908d08890f04fc48e432186422c3c33a85ff17e61ac410d80511692121c0938051143a31444f6432180a228cc04b8033064201fc2fa867709121104028807706be1354683803f1816310c0e584a108ca2e8412488c9145602246828a3689ab04f409f84d5043a287a26ac137090e04fc09e8a1f006601fc2fa8601133e30ec4f7817518450c8604b80511466014412480330642267401f8bd5117222ec243807d1a2218444e48d051385121e09f89c68643086c1038051049200cc683803f09aa0c845118d05173e286c011801d074218445ed807d0bda19ac5ba4321849213541038051006627bc605807d0bea17e4308860115c217c45fa80ff045e31444f98d0513d5))) (q (q (ReplayFast.packedGroup 6 0x84c000807e93e72b8c60542879a1e2aca023c211050e07642268046800317f400085f4841f083c5c88080923331fc383489783b20012373c6e71419224622a8a2a911b0d7c62a83f10bfe1a2a2d0c4f708961682332c6650101222e5b784be80230864008861890df03ec4e6486b81f62752431c0271231000631c86df0c020002430cc6313f1217e1098c38889f129c22742f789ee0bda2dac35f0b6a2da2046c603011921461d28027170d0bde10882f689bf051464584de8c5b0fac09f842b18f1171659480da81b303d406c44db804e31f226cc0fb15b500460088adc86532a342268a28836f084c0ec8c48808f04d431680048003084c27784a704560e9c4f9800115fe136c34c8c0b194613640db8469008e0ca45e445b58c161a2a2d0c0330426168464043038a660c0a2d9c5c5112221422c2c8610b6a16142e685bb112d16162da886110ba16cc42c43038ad20c0c2c245b990d220ec2dc886e90af21d443c85a910ed172e42085c710ed14d62e5886a868b083c1a242cd825614d2164c2cd0591214e2e188628b8b171442946cd8a861b3202bca2d00ad09e603b89f6817b149405e412f806e04ba055c27901551a1629f8684909f083c5f7405789d2015a345c0790d151e8e68788568f43141c1f3477f8b92210a3bbc5c30eed1dee3bd877f0f4617343c4477f8b9e30fa3bdc7a10f3e172c3c345af911622242d7884c8eef17242e7885e8ee721ec2e488768ee31dc43c4877704a21dfa3b8c77104aa094c3b947718ee209743bd45c18b82213c44685cb10a1213e2e285c30b7a213a431c5cf0b6e218a429c5ab0b86214a443c03319b1151e2a38c56866f0cec19b84e48d9b14c458e45b590c21b3444385b5109921b643685bd10d52d0e07d89d293d703ec01f8bd68aeb15d45a18347029e27ac17c4b87807e2c52012c03b00492476018891d035e0eec5c346a58e0e1a9420442a5854a0f9229ac3a1009214d261fc5c90f150d160a28344984f0f041e4868c98070d2c217818c8a6b054429a4baf869610bc4264025815e00925d4c9d115012e764b98965078a24fa5a2c02d175e0daa53ac13f027a29d20efc1df06920992593c46f1751038e1f880e294e314fc1bc4a45968a138a379c94d009e1bca4ddc9bb024117be01685ee926f03ec49f46478c8e29541a38a44885b085c2bd814108591e663cc812090cf0d2c2be43718a7a14fc1b84423884e301c211464b81f6277207fc14101fd191e1a18a70872f300c5a1407b80f6191a0d6cb5110ce17d200ac015072e24dc0d64409878a102229ac535164d0bde22681d905ed137e0a28b9c85ef130400282f704c909de13b82790bbd11de19c84df0b0d05de0df849908ed05d60ba817f02f605dc393436d805a0db21eac3d50c95307e02483a1166a000c5fd4c158ba2161a5ffc2e90409076e0ed8a128603081418081fe8b2f165c2724be789ee2e4a58ac13f16292f8655d815b13692dfe185814c93a317b44f148b9854a2dfa376c92f0d2303ec4f1466f8456146e0198be680e701cc64e448784aa1a42164c2a30592121a227cc250cde3382137c26f059e1bb21ebca4707ae2942179c44f08aa297a148c51b057e0a4463a42e18ac60c6c17982e0869b0b0418d82f306990e0e1568382821f049c08742d5805a31ca15ec2d513a102fe29280be836b0b040da40bd857a02f22e9c3310ba50bd613c88b885c70bd417145998dce16621c1c2a5070527de1af8c42890f121c4fb4bdf8052333a1fac3a307e92ef61068ce49687050466e411f823e101a59dc5270ace160a2eac2d30ba92c560ad8bf8825f04bc5ff817d17792a1e1f88aec928301245ef4935857224d2336cbab04262b8c5b2454b81be036a28cc5190a95043e008800b15c2180408745ef83b60e2c2f74241854a2cea101c66d0405043e0a8810e8273090409e8141027225024b1ccc9081918d63cc811e80af091c02b400189de084c31a822b00022c52173c245040a07fc173821e92772f845a446c780e62d0a23ec5690b110906120893b12c50d362e2825d06990f4623e83d0866701cc082427d8a3a291208bc117066609f214ac31305291a4618e834c87a3132c63286c709f90a7629f829d0d220f4202bc057012515466138550927704ec0a0893a81ff10bc07f4a2795122a1c5134bef868604f46534be9806632022e0c887111217044264bdd870e08525d3c5470a8a0df259bcba717312c1e6408ae315fd2b6e1058c1e817f02fc14749d181d60cec56d46118c22035a0f1c2bf13a106d60da825103c514765318a6d012e02644b089a9042a249c190838714d62994533851d14c629b463085fd0dae17fc09f807706be129c3458a1d08aa08645798b5a85db129c17649f384262bac36786d90c0217fc57f80011901234e20f82210b1a13922abc05300e914766828a6e886f147421b44eb807e30521c0c05d08e60e02176c4eb160d09fe169855684fb0c241764089870e0222133c26704fe09f4101426791a6099c692468b894e0e9c3454951804e2d4235fc6bf16c924f61c5821490cf0ff457647df804e1f7c03f486596ca2b7c575463584560e9c31a47df972e33ca196c033166e0db2135c32d04d60d722eac3310baa0d723c8cbdd13e624f2203c9bf0fbd100e2018790880b25fc4b3845512a1100e20284070806) (ReplayFast.packedGroup 6 0xe645dd8c891936137c206817f02fa0bf4034852503a515f609e86e889732e2c1cc84b889d7286c21bc6870c0215f21b9c571085e223a1b8cc4d00a2075c59c40e1989a115427384bf07860ef427e84a9095603821a3c35f167905761f5842b0b41049621b870881732a740ae89fa800f02e454080b913aa001c1b88373017200fc4358b490bea18045708a7b024a18244fc8a850abe10bc5238b7d068e276c53143738172275405c8007007e0dc449d8a7c86e3259405cc0b913c613ac05c8007007e0dc41b98ac08aff0e2c1c38aa689d702e44f180b9000e017c1b888fd12022acc5f58bd10882260c23686dd16ea2fb21b8c979017302e4003893f06e22784275832113990dc602f8085013624fc0428215070e34144ec40b9800e15fc05c8371007e0dcc01f8137169217d42fd860116122ac430483c518362b122bfc0b9000e25dc587838b0cea17cc46640b986e2001c01f857f0172185462c8beb0bea17ec220860116121824335846d174e2fb41c0849f05ae15642848337070519ae0a183c518362a8a30ac57f000e185402f80850e3d185654d80b9810a0e1c05c8bd1042a292a2bfc6150afe001a30ac00712e60f14124826700be0f34453810501f6305c5c2843d12fa10bc3aa437186e2277c1d28007005a00fc30a8b1506e2277230ac371127d168630a841e86e316841b8866b078a3134518466b86e22aba2f6c4eb157116864ba83718b420dc400345a1800e27ac4b94593870e25ba1b9c38b17a90dc601f893a817300b464085f90be217d433b8601042600fc03c83a10a3630841b982270446039c016835f04ee19dc109838717a61f7c5c6849506e202e40ee86ee8aff017c07fc0850135001e0038929000e24bc07f8007008d03fe486800781fe2a0404c800701fe259453b89d5148e01245a4893b0bea29f43008ae514f608842af8b73150914ee53483c996da0d0c37040ff800e0f2407f80990a7627622bec3a502b610ac1f588d3186914ee4e689e30426250428d89df04422dcc4ee855f13cd03fe00383c901fe14b654f813715360f145ad8a2a81ff0f245a485fb161217d43008033010a2fec5728c210442053c2968be1140a1dbc5368b73156617b407f8ac88a5b14b45a484f589ea17d2296c137009224ec55783c516b628c21e4c007127e25cc4b689790a76012409d8c1312ea0f24383866b0ce218045848ae5183608845b9897c89eb01241d086010cee3084572814f044229121e4c455129d0f0610883b7868615ec17c439b88aa00da0cac07907e205441cd4007800e24a4003892f0b26001c02340a1888213d468740479226246c5d9892a800f164c0ca8a81187a026450883b700f229fc4ea8a47144a29ec3d181d909ee320456e8143008e325435b80070bea002c0c88a6304420e64050820505ef0ba44fc41958b26065461e8bdb13c62fac5594195987a164c04c8195139a27144f08c4f036e076427b85f50322043c58c884f137a08845ff89ce832b30f46878593013215fc42f8be9042628342968beb0bfa0f241e088fb15621b5c31c862b036e16840ec8ccd05ee065460e84ab0af9217e5178beb1389164e486896512f230f408580991a1e255c4bb853b079a13dc441457f939a293c4aa813708962f12297c57f0b2504b62838d14814300bc050812d176e177a22ec52f08b913d61c0846d17da2bc424f44b98ae213d425c4799804e15ec4458b548edf0ba43cc471f9a0a026a350c1750e3e1a843b640f3838a03cc64b46e18af633aa36dc6db025604fc4a546db919e2602350c0f5030e06022a2c595177e109c59080f116950cde2cd8337084d0ca668783288a5704ac4e186a118050f8605781471972316c01d8c97038a151423983e10a560ad216dc1030aaa07ac149835505b5060639787bb03021dba304c59516e6340421345b5961632920e1c053038513761f585b4818304dc017822b074e13bc109885f160e18242fc800909ba183c06082730de5182636d86e10dbe17dc31d8609186e02022c7cc3117550d4656f858e83cb2b8c627405d884a0f8c0f2805d056a0d442aa83270b3119ce03d8603188114de2538536883310ac20c40d98056036232cc0311599072610b8672808f13dc023405d80ba0722324c19917c915d60a08574825f0f1409740e586be0e9c03c84a70c91005607285de800f001c00a46498c923092172c65905c92e1e10d808284130d0c104825e891b21ac03442b3856611d4246438387060ad23e6c8270f9a097440b444f89de113a5c2c90d12ca0e1c4b64b6f8132292a20cc35f00ee318420c85f48387070c01241c9833207221fcc15117f108d62b083f8839311c411a81c8806f0f1401b416b82d6090c37a4b6981f627924f9cc1902a227ca48fc20b123d2cce599818881b3075c5ac80d900dd14ee49f83c512e5137629d853d09b9106634383eb08321c5a58ec59509c1287e10d89528d4b14a460283e48b27164c2ec46178432086c50f450b80ce1f82282c5050a1503a62fb861701d2311230ac58d0471137e10d84de88c70fac6164037814200dc1f8812b0d4a1c1c30a817d08c52bfe2778b6704561b6431d8b848ce715ec22a8c2515fe19cc1cc8ce295ff31746124a8d98760712514cb550732137a379c00110bd04ce1f8813318ce31520f3c1e70de52836109832c93ef)) (q (ReplayFast.packedGroup 6 0x327c263825e83b324ac51781e5198a2aba0d8c921149a2144525416d8426086448b400387e204fc217857119fe2f0c34f800315c222ea079c0fb06962df2043c2dd02fe0be2003c075150203cc4b2816d125200fc013800713f2049c0a8807d177617d42fd83910c022c2453d8cff0c122a12003c075150203cc4b2816d1252238446f88dd010e001c05b808514f6016c53f81d318a2298a0b6c075010e30f404c8a7f148e05b44fc88610bea043c0db8a2482db01d400380870132291c61e8a7f09ee0f8453d8a63027e157c1a18a8518da083a079c07514fa2594079892910a229ea079c07512ca29f404381c507a61acc53d407581e605b40198075010e001c04288fd120224bc5598c450bf217c402d8ac1071606c202dc05b047105b603a816d01e600cc5598099027e311452885f50bf61804570862103b228140a88c6b180600243048ac883b303cc03a8033156631142fe862b000e021c04c8a51187a2b0402983e1004a1fa40c88af5146906c60198085125e2b0410a848f03c229420b6c07501e605b40b7c92f15762144559416d810e01d40e283d301e603fe55d86b3156503ce4bc8075810a07bc124809b010a021c07f81ef049203cc11c800700a607142a3838107c601d40b68007010e03fc0f780f3010a092411c80530a8e0e040e283e300ea017c0198c810bea2b8430085fd0c721b5c109836f02de112c586839303622adc1638a0883632ee460e81d9145d05be558855f1a3501d63208053007602bc17582b50f46040c506807507761712079c0ff006607bc64085f50c0209240438085047203cc11d8cc5068903ce042808701fe07bc12482390426001c01d81c501e614a43d1810b141a0eec0fa816f03621eb410f81f70c221ec408086c7047a094c13441f5810a021c07f81ef049208e4003810b0f4600cc64085f504260f8410f880d09ee2ae421b8ab083df03fc0198087000e0214133832103ea235c525813f188a17f42fc85fb0dae0f745848239149e112c58784b9124229541c0803b00a607145b9859507c62534081807503de2c6a11ccc3d013507d6190826701fe021c0038085042a34ac04c8d0504722c442498b310f46042c2cd847306b6314468b8caf00422f141bf83bb07c60ad41a982931a3207d4637435b84fa10fc2b9821b101e09b4385432181fe0c8452684eb14950c8607f80871a0a02641ad8321195e30ca1adc0ff010e026468289db064209f42fa8a1e864318041a28321198a2ae21a2c92b196a24b2166cba700b508f6042816f03621ea211dc5ed125903fe11e823b049203fa11ec23b010e021461e81c512ee112c27b823d128e05444b9852b12fa09a41f1816d96e61654122816d084d09a60b7810b0f9108f60438c3d12ee13dc00383e112e625843ed894f0af60d0c0ec8ce68477059c4ab823b1219016e36e801f00b508ee0438d0512ee17bc4a7405b8dba11b45af801900b60df411d843d04d2128c1d982d90a95059e04c895682bb01e41d28c2b068d02e65e98a34810f05740b38087153e2a040198bfb1409021e0b380b902ba08f453b89fb02a230642fa85fb0c022b845848a9b138622ec551800918da021a11eccaf047a29ec60f89f8847b00cc6298bfb0bea27fc3008ae5044208f44fa855f16e6282211ec085042a02641c3891482cf02e40ae800702ce2a0454f8ab300660e84024813f18c22fe42fe85f5029e197c3008cb306b22b9416e8a6d044208f4528834516e62b2211eca81010a085404c898282cf001c05c80af02ba08f453b88f3153623bc63085fd0bf6197c3108c5114ca086c2ba8aa30b2a2efc21380f107ce059c283850d0b122c842eb82d3180e0d6c2ad823b164d08f60ae800701720b3453d8c5114c615ec10d8a6302ba001c53d813f017202bc11e8ca5029e17f42fd8cb30cbe188416e857505f22a1419e8544859b0b3427a8be8859b001c0198c5100920e8413e813d04362e1c5fc85fd0bea17ec0a7865f0c0219dc5848cb301160b742be82cd0af60be40bf80d31452103c1e8836717410b363048ab6817302e40ae837b150200cc02483a115762c5455940b9810a0b340d8815d0172308430185f7195e313c6298a24817302e453b42cd800e0574166824904260dec11e815b14fa2abc630851b027e17f4110865f18a214ea1bdca77153a13ac54d423d8cca308409f8603047a29ea166c15d059a09f409e821b010217d42fd860116120dec0ad8c8318422a6a1bdc08514fa293410a80991a410b360ae89db149a291c5248a13043225020aec97902ba02141bd895712e60b344a381510a5625f42ca8b73048a109c0b680f1177d0b364b680490742001c628896104220d0c2bd8141059a053c65982dd05f2196c32f865d0c021a9c36a808b04422dcc4be84f9085e1c42166c04907423084166860512fa19ec2ca8bbf168e13821bdc96d02ba25cc1bd8947173e0fc4095860316d62e2c695897c86f705744b989651a56276c4a7897d12c202642178b8506f50b361cb8c2082bb25e44ba815d12ae25cc0ad8b7912c20fac1d2896d00922ff430386af0856107c30186d112ca001c261894f041a11545dc8565059a1686628894682bb25d40ad896d1842056c1d286070d5e05744b941d3988e17ec58485f90be217d430085fd0cbe1b5c09f8027007e086c2bd87990726) (ReplayFast.packedGroup 6 0x4fc25380010ce617f44e689bd0dae0c8428e80871389000e0038002813b311c5918c0280070094042809b013a2a0c5638ab5188e17ec31085f50c0217f436b813f0006281c0a88c11021e0e4c0628a368007000c537802f18a22792001ca83010a08540018249013a2b1c55a8c470bf20f7458785fd0dae241c481857b0436038451b4003813a2ad462385fb161204fc5418ac7005e2794217800318362e2c50383670722034c5dd8b7114dd0276012893080eb086c22c822280a700cc1fc40258132030401d809d006601d402f802f01fe240c4848905120e294c5638cfb190217f42fa85fb0c56188451b8455189a01441dd816f1542014c0128add035e2bd40e581cd03aa0a0c2928ac3071e155c2ae867d0cfe03d4611863f06320a3c3228343027a05540c4416f806632042fa86011842053c03a85fd0cbe2fec5038cb318a229d455a82dd076e29ba012c191021e009450340ff8182027402f80ff14a205bc1b78c9708ca294425388d511a20e9c1af80791802284c1eb895305da313402885fd0bea17fc1c786d70c4e10ec33e84bf0ac20eb428f85ea82df0274524803302de2fec62889f482df027413e8a131802254c2fe86d7010e292a07fc03300ea05bc07f81a119ee19ba07fc16f120223f403a81c507a627cc50281c3151a03fa0b7c22b074e00cc03a821302de19bc2328c970341030604e8033005e03044f188c3117e27dc4e6416f97d2317c29b409d813a291c46d88df150200046278a248183001c4f2409d800e2a0a043c45504450126043809d125a24ac48d80310091021e04e8087004e00fc1d380c114f9056e10d81ce81832c5453d4087804e00fc04e83a7005e021c4ef8b1513b9021e013803f013a0e9c0438b07045633dc35f408783620274043816f10a20762043c085042a0e9c5578abb094e29cc623813f140217f42fd8bbb015e314436b865f1612053c5348223043615ec0908367010e103a04ec09d000e2af41d28027007e030207ec21306e1031610c845516b6014456e84bf00ce10040c5409d800e24c2024cc45044e17d2017c137005e0e940ad8bbb005e001c0628931169217d4113892a805f001c09b80c500920dbc04e892911362274498835f169217e42ff83dd125e1a2c495802f078a03f45f5409d818a021404d800701f602dc0628105079a02741c883a715062b1c55a83c517d61d5c2598268813b2d240c780b7079a03ec01f802f0bf217c4034860f0bea18040628105026e1c0404e823d0a3a0534390872504362ea211ec00701f600fc01785f90be201a40e585f50c021bdc1108137016e0314082860f079a063c380809d029e349c1008335084e0fa455f409d82fe053c07d803f016e01e413681750e321d240a4814d060a0c5c090874f013a10045d28a2e831f001c07d803f005e17e42f88069039617ec58486210bea180405b80c5020a04dc393875b05c6063c0a68c890dee0cf4160822104e20c1418883170e8a1d0411e875e85c70e441d38a8308122ad211ec2e306990316003831f068a031404c823c818b11ec5a485fd0bfe1b5c0628a2f11f623dc559835f0092325c232805f06de129c3458219189a115402884bf08760e3c2b08c270cfd03165a485f907ba183c2ff85f506be11ec09b8049038a0f4c02f836f018a2f445f5838f0cfe1a041a98a3511921a2c222845106a10d4e1e2835f074e01e4612844908ae23fc1a88627095a1a3405183b086a30fb41f7864c868b0c7c1a2835117b62faa1a8ca2f156213c45b74345863e289453f82ed15010c7e55a802f188a17e41ee8a3715060f146128ac6858f1e943ec817f0fa1089e3438601074e0b1a111c4a704362bf2060cab5162a2af2024c22301320304494802f044e2fec02483a10446030409b80b713f229ec6228b15177617d453e814f0c022b9411089c1029a046c0778424844f030453b4223818208f20d0caa111e223b44fb8a9e8183021429689c90182085405b8099008e260a060c0c1149603041eb8bea81fb0d4c222845107da0fbc50540c180ea030407e81a1078a2b420d0c0fd068a03045a485f50c0201d40178aab1842053c5fd8075169217e40178137178a183c2fa86770c020d7c05b80790742012464d837d140e088c1a881a08447089c1118903016e01e418f8351813a26ec08d431f8bbe10e418f40fd868a089c11180750182240c5a485fb0c4217e42fa86770c020d7c09b802f00f2084c1a883a1009225041c28c9b06f62f14626844508a20df418f80a306b60de41ec86950d361a5c346864f0d6a12ac07e83490c4e063c2b083ef086213e45ab435b8446240c03c866906b61b14313868d07de28f21bec53d14e10dee1e2807501822ad21adc4a9095619e21a9c369178a112c1c7435180ea0304550434581822d242fa860100ea2b9455040c1969217d4300869913162d242fa860118161a642fe8639153e08ac27784c501810c8662985f50c022ed44e0431f8c1e1784061819701fa1892163c42b07d6056c23184d1186908de11b8cca847b001c540823d15050a4e0038a5113ea291c525888d14a5076e0f081da84d3050c4b1423d948e237c46d86f28477086422683510105038e5c38b0b01c5083e2778263063e2e8a0fbc1d7005617c43148cbd16b107d62778b67068618da0f7c25f098e09920f2c1d70416)))) (q (q (q (ReplayFast.packedGroup 6 0x74308423d8f761f0420987b8846b2e241838bd8846704fc02e41ef921a08cc1dd81ef02da24b2119c22b1a12247c492422789f2337a0b6c90d045624bc0b6822d125224bc11382331252254c2fe86d70456026c5e7892f15d624c2090c121003e2d82119c92f045624cc495855f124108c627c8b50845b2484115c0970255086e09f85b508150516495892f124e04ac0a28097124105164868145043615ec177812b0492085404185fd0dae197c25e8931048e0f22113c4551235085e2ff8c46842b00cc431421186be17e41ee85f5004e01dc1cf864317590826293858283eb314c5cb8b9883df18b449541eb843605140eccca516161c220eacb9718c1070647288e911d6157c44f41ad842613bc2538077004e06b20dac3eb15d906b60d686f88117022c3b241b18fde1fac2d487ec83431d1c41d817d0f6d004e1c380128057075c015820d09de30bc5754035806a075c07d8c29002d065659b8b0e82cf14e41398550828308440fa4013808a2d12007c013001e2f32081c571085e13e45d7879f061e222201ec03b177e2dcc58e83d3038211940ea81030d3a110406d803d097e0eec1c9839906f21a8c206407198a2055409f8c53027606742fc83dd0bfa18e436b845519a612ec26081b1094e15b42b8816700e206d209dc155027611540e9413b813605540d381a1032a157c27b84ef17d604ec51981410882165419b8b1d08de108c0eac1eb000d074e01f816f02aa2fac0ae41cf8d522f1a000c00107510736000899682bf00040af41c9800208c20e2c0010465070e00088ae836b00044ca41b18002263a0d7c0011359069e0008998834700044cd41a1800222aa0cec00113390656000898c831f0004456416f800224e20b3c00113250576000899082b700044db4159800226a20aac0011355054600089b2828300044d1413d8002268209dc001134904ae000890e821f000445a40ff800222da072c0011151038600088b281a7000445840c58856106a060c4e9145a058402b408d83de0994267862680530ef41e185ea802f00a400b408b8ec616a43b04085800226c2001c2130005020600089b480f700044dc40798002269a02ec03f012a24aa01fc001135d001e2aa84a48003001c0008972805f1f043dd85b70f7900962bf8a8e802f03ec061400d946a075c1044007800e00044bc897b094e00344ba8025002e2432012c00112ca00040068975000e25ec4bc84dd02cd005e0ae8964801b00044b2800100ba24fc040807b077a000402e893f06be001c4bd83a712f2129c452894f007201e4116802f121a00fc006894718a225842bd8217004a1b3c36986d50c0217c432e87011936053c60682dd05f60be4142817b05ea005c0d5402f8002017449f802f02cd01e6000805d127e25e4003897b00f600bc4ab8455074e02141f883fb128e31444b0842d0c06000403c40858002017449f8979000e25ec017895706be0e9c345860b00f30264045803f121900be000800712f60e9c4bc84a704562bfc017807880f7000402e893f00f602060a0812b00f101ee000805d127e001c4bd8979129e03940e483f100f316844b0405d8002001c4bd8979078a0174072894e80bb00041af800712f625e425383a7032a251c05b83cd078a04ec45388a1114a228c1f683ef00ba13bc276895712fa0264486810501f6305c3928755170a05341fe83b906ae1d6456b85810e920c543a184330e7e0c6c4a7828905c9017600080b7079a0d7c003897b12f2129c1d381950276228445283ef07da0f1405b88810f3a0ff40a68919110a0bbc1848451088a0c3c41a866110920c6c4cf400d80f200341d3805d00f30fc425383a70ce61a2c004861b117500be017800d00bb004c59a4049870e0daa017c15100f6023200bc4a700f2069c0d1819d0bbe005c3678af30d15009610b8d028007020456f84bc8003000c01280c1005e00044958ab30cda292a000c003004a0004497858f14a1000600180250092236c46f8929148e00046234049800604fc1d3803318c217f42fa85f90cbe18042f883dd1936012401f8bbb17561bdc6448b0f010a053c46a8293045a32cc1ac82dd04fa21c403a857b018901260018025113622740008920805f03040128003074e00bc497892b1252129c6308a730bfa245436b8c510a3a021c48d402f849203040178a7b15660124029c13d195e314413e40498006129c1af88fb11ee00fc1d380250092104403c8c5300a617f42fa85ff13fe1b5c300862718a21bdc28e8617145e11546268bf7097e0eb421d8579046900be01f80c100060e9c623813f0bfa2eec36b815100ba021401788df118a314428e80871191021613c88da80bb000c62383a7027e2eec0a8814f0bf618842fe865f004a0124042890111fa281454080af05d6314410a893d0a3a260c560815b0aea0174564402f8006129c1d38c470bea04fc5dd81510bf20f742fe86d70492030403c802f04fa314410e89f906be189c069844113da0db410c8af281a7129c4f6821908aa31344048401097d00be00183a7188e17d430086f7045a04fc5dd815902aa05440a785f90be217f432f86d7004e00fc01780750af6086c0e980c505ba32cc4fc808713d9031617c82fb068205ec32280690c5e069c0da40c1804a000c1d3802f1226275446188bf13ba278c01f835f18c2) (ReplayFast.packedGroup 6 0x2894523886b15b5022600a8097178a2fac5d48955179e00a44f240379412279c01b8a8481030a1c513407b979e005203cc04703e21bc43ba407192ca25e449f894f12e60e6c4a34001802a0254082804700b600fc1e68001173a25ec4ab897909de24dc3ab4001802a00fc02d8bb10b1a27bc1e68095020a011c0b2841100ee009c038836f0dea2904110846501020474606820302460bbc5bf831700fa17f42fa86df00f602144aa80791752022439787450e361d6c3af869309de0ffc25786570002189a044c4010e9e05fc39840858e5a1d540bf874880f3255404289d100f22ad2042ca8b00f22a22040c015008e009c01f805b079a04140b282e90272053403e811b0bfa007c05a80b30dbe27c4507822103f2119403d87210e4a1fa44aa407b808e2da443786ed00f3129c27784d680e300540b289ef01de26ec4e3405b802a091c00a803f02ca024c5c0802105d2087c5c4404f869e2d3201fc097002900f604a80148053084c4324015807e05bc00a809900520054023811302a900a6070801502a200a40d7803d008e02240aa403d81320052014c13d059a01c200ac15500f20454040855f027e314c2fd8b090bfa197c36b802908f601c407080ff00f600540ac857b0686320c5b382fd010a056c141805b16e606bc122804f008e15145df88b901de00f2027c0c1033900562af807b027e314c2fe862b0dae00a423d804f008e00540ce80e9047206ba027c07105b601c401d80ff01c206746078455189a056c1dd80ab0396013c011819116062474080894d0b2e0ad2027c03b05ce013c24581570192032c05640ab95ba00140c8828305ce15740f34029827e01c405b807918a617f404086d70c7218ac109815101a6043c27b844b03be2c34506813509ce12ac25480290c7a067465b889681371a840ba8181030606143944071807e01c40aa81d308960202038c151010205bc0ae809b028605541e28b5b013231642fd8b090bea2b842fc860f025e069c10983cd039a026c0af809902de01c410f813b100d026e0af8105015605745b183cd02aa05bc023809b078a11ec124808904ce03ec0d7843d0eaa10bc03d4143828605ba0afc03f02aa05740428b5302dd04f604c8014822b084c105813c822724f40b740e58c4618cc0e240b184a21f72055c03f002b043c0ce815b010205bc32c816f0102056c176807b002a020408a815502b60544133816f008e01e410c845515aa0d7c253807717ba313c19685fd0bea17fc1dd83c3077a1b5c3158087097612fc66a856d0ade10041ff85410c4e132421d868d0dfa146405585530aaa02140ac81af02ba087411b864906ae14bc1c180b10a2502ae2ee826d101502a632783f107de0fb405583650a01029e2bb8453097d00560ad8081094e05bc023802700ee1be410984ef16aa2d442fe85f50bf215dc2b786d70c7218ac2f8860f0976083c00a8c0f169e327c17681d7088e098411481c3014e06a40058b5d00d20b0c0b681e10c8a1a3433e83ed15da0e32053c027057204fc0b6864503c218f43468c77077e028c00b40158102056c277816f0426129c02386f90bfa1b5c25d818f002a11140d1401582b604540b780470102084c25384ef0df217f42fa80e50c72083c36b84bb0bf618842fc802716a217fc03b801507da2bb40898b9304ca098c0ee822907ba15dc0138077027e058c0c580a9075e029c30986230d12187422d815f12920da20c5c3ed06c617840cb860d0c4a1b0407c845b03120ef407383b082c70fb4004804100c20a745be84010761044e0b78081008e1be42fa815b094e00541b1807707da189c5768115042613bc5aa85fd15c2039431c820f0dae12ec2fd86210bf217c42f2802716a215c42bb85ff027e0cfc1a4816309a609440f786890bce05b432786230e06187410a800900c6194c349811302bd018e004813f07da153c14e83b1077a100422d818b00c6125a10ac3ed06c6009c03b80690bbe061c1d78c7a82c70d8c10984ef0df217f431c820f094e1b5c25d86df004e2d442bb85f500ee1a3c13082150d76116c1de86b900ca086c0b186c50d96179c10b864e84370d8c38987150bce188c10bc0a70bbd0856361870f02c5083e11281d104c100560ad811502de011c0408213094e13bc37c85fd0bea039436b84bb0bf618842fc85f10dbe18e40138b510ade15dc2f586610c9a1a3435d87150d92058c11482250d7a009c03b813f03de2e4c132845b03ba0d7c30980f9008200540c441ef84a207861a4861302db03e4649416389de129c107826304c20e7c67e4145804e17ac34686bb08b607843478b9300d208a411282c319d104560ad808102de011c08a8154825719f41c641158746129c03b8217068d03a60aa80c197a6022403c40af8716009c622813f06e9011e023812a814b1154273400f8abe10ac0a98c63043603a430c85f50c3e1ab405280a915c2003c0c68cd105c2159432a83f7083a1a5c1ce83da808f243449582331236030449782151a12020c2fe86d71252303c0578046818324bc10a8d09010617e41ee85f512520d7c03b816d0456248c48b8bcd19a62444057c16d125a08b41f58215125224bc0a281ef0426020c2fa8ae11262091c2158115122a0ba40a380af17b22ddc117801d0596058c0604115848e054c6688b25022a0b7407a8bd90402)) (q (ReplayFast.packedGroup 6 0x25c023824d04ce04940fe818703ce074c3a98151057a176a023c0471009025e2e685bb10ea092443c4047852a056c183831702ca081431a879500e6008c00e80d5080d00ae420882710d200ac43a82d702a2079c092824d100a056c0a18165060a06143ca402b90ee21a410688271082152428a82730bba09340cb8097008e06ec0df81b3104e093440282c50a920c7423d849f0a9a056c22086fb0dfa059418082ef0c6218fc182882f051a07140158794812f01cc1304037839600f404b883b102e05cc42185c9017609cc2ee8845049e065c25984ef107a030427b803703d207240bb40c189c6079c0608a990fbe2ab20cbca9715a6262420084948177025c41d803d02e6210c2e48817032e20fc0cc883d090602ec3fe824f096a13fc37f86e48177025c01e883b02e6210c40b85c9032e20fc0cc883d090606fc14a882d037207ac177831703c61e1405d80730e8d07ae23e803e8373025c01e883b02e6210c14a882d057e172440b8197107e066441e85170dfa18fc298883702b60bbc18b80bf0f09066624c845c832f119426581b90902079c092824f0ffa0a5441685e30df61b0c6328467107a10cc6784173902e0544271815103ce049412787fd107e132c16b815b0286059418282e90db61e1204bc03d012e208c0cb81e7024a096c3fc817305ae056c0a18165060a06143be417383ce049412d88251046173c41484810ff2079c09284e3008e056c24f82ef02e6204c18082c90332050a0b9c441105205cc0f181f7016e17e41998b65126e1cf20cbc097104606fc03981870e79025e01e8255063a055c09281df03ce074c0a882730ada0a140fe85db0ace10842d284c30392025c08d8197034607ac0ae42858b9e14d2139c0ad0bba07f20a8c49b02a1098642081870ea502c63e6826101622102130c25304aa1f42106c5cb0b9e170c4224151837e0b5c0a841ab8e9e019c3eb41938faa171c3f641558a161d6a0a0c74b00ce1f4a082ccc309a902f639c873504ba1cca01cc2d10211004e0908c0c800b253c01e810512f203fc106896508aa00e44b988a51142075c009896d039225ec57584ef177a113c0a086d30db2002c0c985f10c5218ec0d5800504c2099405e831d0c7e07ba082c97912ca03fc01e82430729017e02f810482a3017c0aa414380be0542023c05f028500ee01d8046809b01340234145828a062a057c13f015d003e093800e83eb0e8c20c41c18382099a0ecc13f03b104c60fa815681c704c40714271962e055a0cac19502ad09b6449815684d3042c57c42498ba22cea05ac0b5165508be5c1815682cb0594117420182c60802123cba711e908ae5d388f283531a4449b82130d6221aa0abc18b0716055c07f413b827e069a09ac1e70249028609280590dba017c0c580a1045604ea087c18b035204d422a810e84870e2c03c41578486062a092c0ff02ae044c0c58387027e08b443940af988e17ec58485f500ee02bc0928cba848b311c0894243833a014409e4119831628cc58281a28197051c065403192da00c401ec03d008d00c612181d70062082c623811914ee115454f424380be29e468f8cc6844f1be45898226846b00044ef403f807e2db200ac2350029090601f8b2c814300fc050416b82d6005211fcb33002908e601f886e846f2f6400a4233807e191a116c03f07ad08ae01f82f280e700fc039421f9762005202bc057002908765c78014843700fc1204217807e2bba101c03f0ba907f601f8a5483e700fc4e541f193de00520f6c03f12a9079e520801482d305a400a41df97e200520b0c1610029076e5c0801483a71bd400a41cd96c200520e4cc910029070e0fe8014835f2ddc00a41a9807e2982049c0930029023e047801480ab015400a41a7807e29620d1c03f14bd067601f8a50832f00fc52e418f807e29320c5c03f148d060e01f88d6830300fc52d4175807e25620b7c03f13e9059611f801482c7091c00a415f807e0d720aec03f14ad056e01f821e82b3090c00a4157807e29220aac03f03e5054601f81ec809b013400a4143807e07c209ec03f142504ee01f8a16827300fc50a4135807e2862090c165002902460488014823700fc4ad405980b2005208cc5fd197e17e208ac03f14a5044e01f8a4a821f00fc50c895d14b6086409f8372821700fc0ed4101880e1dc207fc03f12ad03be01f82a3055e0d72074cb7b0029038632580fb0c5a277a069cb890029032e00a80910231030601f895e812b00541098c530bf618842fe86390dae17d41af807707462bac277800307ea189c222845116660fcc1a1886680f3005401f8a4f12ee2ac4560821301822ae421583eb09be29ac09f800f140629fc3d1810b16a627840a3809500f1030600a80c1158a2f3c01f801512ee02540238a4f15862b043d18028818300fc5278ab112ee157c56040b5802a059419a81210b0d02ce42b80b310fe16c443d40b38b5616f443e40ad8b821ddc05685c70b7e2162056c77710b6173444a40ab804e073a04cc5b30b5d025e27e86e30dd618c433381c90532121a044c04506ed01c65198d0f0f260ca4038821903b101c609f8968806f261c5678b01152500064ee89d5000200dc4f18455138900de00a8407012a025c023808900e200dc5e28ba90abe2552044c09912c900de00a8097080e00dc03880890133) (ReplayFast.packedGroup 6 0x15c09f800480df026c09f80f280af00f402d80ad02a2079c09285a7093a0b5c015806f0696022c04c809b029e009c03e85f90be2023c27980f3085e033c42580b3152a2b9c02b40b3870e0d9c0f9813306b227f2047c03d024a0d2c4268baf02fa2a9416a8a88811700f402d80ad02a2079c09281cb00560d2c2d3849d00de040c27c885b10aa12dc113859312cd01be03785a70296251411987870f1a170c3c44073855e0a840a1406f80de087c02d85a7007a004c056833502a2058c271406f80de016c2d3803d015a00ec15d854305ae05440398161181901ce15781bd09c6168a02dc05b015a01cc01e85a70436016c0598039011e022c0d8408f80b6023c03380d50b7a16ac3f940d580b61fd2047c08f0ed616c43b3408f8b7a16ac3b44073807a016c2d38331042e01cc04e808f01aa019c43640d580b61f942de87e2811f023c3af407380b601cc06a85c90b861fc4033876681ab016c03980d70b7e1fac0338760813b05544344049988e17e41ee80ab004e0ef45e980af0091022e033808a8133026c04c80f2813725ac1c38970813304fc04e40738ee6170c2df887480b7169c039805b05a60354135832b01260084102405b8b4e016c039806f057606bc2ce407380b60fa401e85a700e602640378a21005605041a580f081330b4c120405b807a169c04c805b00e601bc01e84210056077c092834b028210bc68e8a7a80b7169c04c803d01be044402d811703be03b404d834b01d703fc087819d027a1964089409b805600f40a080eb021203da02dc5a70132058c02d81af043a015c56c802105b207fc182809a822f167c2868503084a0a9c2ac41118b4e026403740df81320a840ac816b1486024c00f801901bd026610d82d3040603541208559085205ac3d0406f813201ba084c0670e99041e01e8125039210bc0ae40f783261f82079caa5070e2a22078c03d031604940e4824281d7170c2e7803d005606ac07681df024a13e4279842f15a1039e01e812509f613cc5198a91130a2f4c55440df824a0a8415880df01e2156406d850707ce00140f889bf02921dc204cc8530131035e3b1887700ce1fb206ac2d302bd0346091811e819f10bc079406f80de02642e385bb113103262dd87d480df026442e85ad10b501b6036806f008a2d0a04ac4a7012903062928c08817f084c5f340bd81f608d205dc46b03cd02c62538230812f049c0884055803e006402a82cb0212035a047c5bd0eb9014603c838b00a101ce07580f080a708d45e689e48077014c01d8123000a23745e28a2311f9014e01e8073053e0aac0a1850f0a12077c2888461011e01ec46e805304ce0d9c0028905005223f2047c03d0a120aa414f855902be07042528243005501ce13388dd118e23bc5e9800480a7099c46e88fd120a03dc463403b850209ec156829f079600ec01e88c1053e0ab4140827b079600ec08388dd11f2001409b86630e4900ee00d80dd021200ea028c38914ed00be015803d03ba019c12981d704b200bc0488053012d00be12c803d03ae094c015806703ba01440bc87af005e1eaa028c259007a075c129802b00ce077408580b1011e02ec03981f90e461e0c3b6815b05de0c4c3c0805f016e0a2c31e863f0e1e1bf4028878b04922cfc3c785a7082d02ee05e87ab0ef2033c3fd80bb05de017c05b80d105161ffc31e858b0d56105440180ed100102ee66d814d03f60322058c7710fee0c5c0ad409781221dc43fb8117062e00fa029c73b0fee056c09182ef06260c1c408881500a60a3414580bf0a4602dc40c881d080e0ed41e740538c7a18fc38786fd00a2207c12480ed1042206c2db8413064900be09181f9023a101c0948945016e0c4c0bc87290f6a1ecc145863d0c7e1c3c37e80510f7e0924076802f0f8208f419240518b921242023c31102b500ae015803d008e21a442087dd02fe061c0c2810b0f8a1d4c3ca80910162209c092831d03be03b443a82730b9a045c0678833105e0bc449a4047805600f4028809700a602c405d8091008e0b1c06081dd04ba07440eb825910761edc3fe884502f2065c3c285dd03f2336c18880ed10620bbc416883904ea0c8c290828d0a7e039c574409780a200ac04b85d9033a02ee0588091058e097412c883b0f6e1ff40bc80730f09025e02880bb0b72025c21781a681772b24028c02b007a035409281df00a6014406080ed0bb602ec0fe40ed81da03c616c810880a300f401580d500a6062c04884e501e207f42ed811902ea014409c4119807a055c08a8079007a04940c581df07a6079c5d3826708e2155407f816903ea063a078c4ed0b7210bc0c04053807a04940ef815700a603c4210833b02e2043421085a517961434352410d839201e2029c03d024a079c0ef8ba7031600b40ab82670056074c06081c7067203b415a82d904e611dc07f805f00a601f443985f908820f74003811881ab13e40588091058e03040ee825d03ae096441d87b70ffa05e43c28073108a07e466d883105de0c442b18323105a1484146863d0bd219443868591075604345a0883680e707e418b8cda805700ac04880c1037a01ca060c0c103421cac0bf8750818303d40d0818702f61f0a05dc2850efe20ea04bc34b0b7216dc4234047841a069201bc12504262d942fc85f117362a82015c03d006e21a442088270056))) (q (q (ReplayFast.packedGroup 6 0x3c532803102f62a7c5e9803101ea2a6c10589530bfa18ac0eb845501fa00440a389fa801f001401e820b12a617e41ee8bc100f217f436b83430046000419e81c9005601045378ac7003a2af41f58c51001e281a020c0050416254c2fe86d7007a17e41ee8bc100f2072401581df07a617d434383430046000419e8c0f14da3144502801d018a2aea00ec1e708e2077c05d803b07be160400e402b9566303c55a4023802a07f44be8a85156e28e463085fd0bf21b5c1ee803d17a62f04551807903922b2c6078ac880170d840228277094e2bb410780a701510026004800b04ba02443e3400b81221e9a004c00904ba09543e74009905609443f04001807a0cf41e6805f0046104400080bd000a04dc00480850e4a04840a440098012008c002803d00022724015800b00760cf40f683c50686299c54d80bb03be079c1ef83e308e21b9a011c03d079a0024016800b000a008c0f689d1042601fc2fc85f100820b5401989dd11f62abc47b8a9b026e072404a8ab4806707b4109802d00fe17e42f8804105aa17d403b835f078a00cc0294041842600b403f85f500ee0d7c07d864b017a230c45f8053009200ce0e489d88047008c11c869104260382011c05f0eae008c55989dd0226084c50684b3026e0d0c39b87590e4a0c5c5334023805a318409f81cf0bf208d40c785f10c1e030c12e8c2880132a0401e802b001625940c58213004e01fc02d80090392079c53d847103be17d403b8791067a017c541800309de15b438e801d002f2f3453e400994f6008c0c58965042600f4013807f0bf217c402d879106920d0c19f860f001611ec02e8043001201ac0eb803313a6027c5ef8017071a1494646867e8067008c14d818b12ca084c01e802700fe17e42f8805b0f220d2419f860f001611ec02e804304a209740eb85f50bfa1b7c015805713aa012c020402393aa29ec46f803d03162594109802700fe17e42f885fb00b61e441a48343067e183c005847b00ba010c004806b03a200cc128825d03ae17f436f85f50056184c02b8023008329f403d8a8280472c2403b80ab085632ec01183c7006a12a43464009831607440eb805d00120114020806514f2274c46c86450ad62f7c31e83c70519010e0b6806d008601a202dc86b0079010e022804300672364322812a8017001401e80790066009c005805b188a17e42f8826914ed016e53c822f1511002e01e802700f2042c019818b067e0d0c1a4879100b6275c47188e701f61c1454485f90be2183c034800b001231c40db8bdf0182005a02dc033150200f40198791004e31142fc860f00ba237c02d405d991e22f202dc0330316084c03c803d09ee09c411081d3029e042c0138c450bf217c40b6836f0f22016c246833f0692010c072405b802a084c27b82710216009c62285f90be205b42fd86210bfa179431c85ff0bea01dc19f83490006129c014823b041e15dc2b7844303de191434686890bce1bec1b183ed042a2f3431384d300c5015e022818b042601dc001802915da0e7c2bb856f07da14dc21a8144806b15bc0cf403380f200f4019838b126e06544bf845f128500ce01e838b02ae04140d481308057001401e8015004a07f4015804d18c217e430785f1027e00cc19f8343069208d41e280fb006a005c12b8c28806b00540fe8c610bf2183c2f8813f0066323c1e28ad501f600d400b80c70012027c2918069051a074431e890b0c89013600a8ab680570094015801516a6279a015c01513d204dc02e801503fa314c2fc860f0be227a451f80fb006a13641b38cc6804b0054542402387d60efc05183d4803b00ec1f18598802b00ac2d3843f002a03a40124015804a00540268163003a005401e802b0b4e0924011826f00e60a5c3bd830903b60522011c02500560054011830d05fe0802026c03d005615b40928157020e02840e48a330346057408d8219111d007601585a7025a00ec03e86cd0ace160c299804d04920054012801d0ef5013601585a7061e0cc410b801a80471dc400ec3170612080200ac02b009a0c1c1898123007600942d3812d00fa00540748023003a1b3406e80d0809b00ec012802b0b4e04b403e820105d203a418186cd0246101c6868014804b00f42d3808b00fa00ac5f9812d009a015c02d808f090a00940ef82b307c900962d3802b17e615b409280e70de21f9c3ee808100e20092047c5a700fa00ac2938b1f04fe0a8c16c847503ce049407386f10fde032404e408b80fa169c0158bf3009a016c2508327041215a4045816508f1022e01585a7064e04b40ef802b0b4e0a9457b405b8056015c2b6821f01d6022c597805b000a2acc01380b0811710bc015856d000a157c26d83f1140901f601585a70a09015e01585a70ace0cd45fa819b0056169c59585870552073402c81250032007c2b38bf50ba602d4026805706260c5c09686cd01ba040202bc5a70056161c1578b2b039a150c15882a9054200840e1404d8056169c02b8b2b0b0e073415782a102860132037c1d519e5016e597802b0ada2b4451e8981151613e4052405780ae016c16b858480b700f40a181bb037a00ac0ff83070409015e2d382cf01de015a015c5a7005603bc02d82cf00af050c01e402b807a016c0e585a7005602b424e815103ce049402b806f09f201f41a5885b10aa12dc113840480fb) (ReplayFast.packedGroup 6 0x3c00880ab08560eec019804f008203d40a7821d003e0064010805501b6011c0694011800204940048a9d15f628c2007c07b0005001e001800700f629f2003c00114ee049400480050df217f431c85f5042601dc01d81d9197612bc0248a248007000c0008125001200ec003800500ee1be42fa801106be0e1c0074007800a000409280090df217d403b803b000e00465418a77036a29f2003c001024a002437c85f907ba084c01d835f160a12545c683bd001e04fc003400f8002049400486f90bea01dc01d8aa1179a2a72003c03b008a09e40038abd120e02ba003c001024a002437c85fd0dae00ec25382110979000e0008125001200ec208800f03e2004400280770df2084c09f85f5002607440eb81dd002a001c24a8b8d088a28ac29f80770002049400486f90bea00542fd8b090bf217c4570803b008a0b5413c80f9019a1a1434d856f07de00d4327800302fa281c16f8096802b0004004803b13f22a0c5438a76802310940a780050002049401d80090df2084c09f85fd0bf618e4310802b00ce00442778d231505003e0008125007600241e98015001e001437c8213150629dc2fe84ef035a18e40278067002100561e98001024a00240038387000a2a844488028800f0004092803b00120e540028213027e1254003848907860ef400980150802000c51b40158002049400486f90bf62c242fa8677086a14f401d813f00ee00b41af804f006a018413b864d0d061b2423f84688027000409280090df217f431c8213006e13bc00840078002049400483950df217d433b8007193228aa007c0050002049400486f9150634a453b400780022a0c550838701110006004803b174e00040c5804b02ae0d7c003807718c204fc2fe85f50bf217ec36b865f15c2183c5848079026a072423881df022a129c5e6818f001e09f4685857b16aa088c043803100860b74009816f02960fc4539812f081a133400a83bb06ce1e6c0b58797182a100a003c0ff00030024000861f0bee1be40024001801200041098004800300040e480170076002400286f9027e17f431c80490022007402b80670442074c0a780410036001c51b401b80121be42fe86d70076008c00d802480030004002401b892a100425e40178076002427b84ef002e04fc03c81c912f5005e002804d03be072401d800909de1be42fd8b091506005c55e8529085618b46418041006629bc0a7815303a6032c5034017801213bc0e48a8306be008c37c85fb161217e430785f50bfa197c31c802700ee079c23881df174e00ec1f1800f14de15ec1e0803105ba0a0c009814b140e0fc40718b95081a014c1dd803f0036088401c80ed0d8e005c01785dc809b002427b807880770014026803b02ae0572026c03b0003002400080788077044c01d8059153500ee0e4804d00122ad40028213000f002425384ef03ce11c40ef86f9005225442fe84410ada18e4008801d0396088400381d300760cec19785d880b3002453d838706de04941ca8a2e8003000405f402f800200ba02bc001047d005600a8290809f00045be404b802a07f201dc03b180d01260008c9e8087000417c404180020632018c00105f900ae000818880470054565401d8002098a00bc00104bd00460008264801b0054551400b802a28e2004c00500120dbc09280b91501002654f800b021a0054000800b048e0014540835f00ee0674004824303ce077c5598ac7159211c463085fd0bea18e4006800f15761c5c0f28a34801f00ec1f1804f0039003600a803b0002067400287e915022acc63085f90be217f431c813f0486079c2388ac903be009c006862d178a2aec220816b07c60ad415b8555000e072c59482cf04be05b40ad87fb044a08a40b38802801b29b40ce80050fd22a045598c610bf618842fe86390bea04fc02c835f00ee003c0a7809304420032007c0010312063403383fb011a097a004cab30002003c0ce80050fd22a04013824b010617ec31085fd0cbe18e44438a6d001a08840e9814f031a100400482f8801b00340ce400f956600540008005001e2a040ce8c530bf217c42fe862b0c721ae44e883bb0022081c2fa835f00ee2b1c03c8a351592079406c87170616007455d4011802a00040028079146a2b2410581d703ce1ff43e5847106aa050a007c00f02760012007ca81000a048c013800f00fe12542fe85f90776274431585f101b204fc51d400f827e2cba005c00502ae2a041c58be280130b7401f4001807a008c19e800500ee00040c58157024a044c0c1824506be01e42fa81c9033a04545e6818f003a09f41168074800300045128343000228740028023007a0004465800919f2254c2fc83dd0bea0d7c03b833d145e28ac51a8b0f00f2072400e8a37179a28c2004c005000200f4004806f145d002601e80050396095c4a985f90be20b540c3817b00110006002803d000208ac5e988e0800300f40eb800504160d0c0078a7b14c62a040008adb00522b740bd8a83032208dc00882f68003003c011803d000a009c10581d70686298c53d8c470bfa2a042fc85f102da18e436b85f5027e236c46f833f069201dc00080b7067a1e8c229844700562a0c00184ef0ade083c00581e114ee1a3400e8363002d00ae01e800514f6311c2fa8077039229dc03d8a7d03b212c465d400f807a00141a1800117a6)) (q (ReplayFast.packedGroup 1 0x4001800d00060014000812517a6002a001c0070002000c028812500120e5403c826d1455000e00081250076002400180050df217ec310813f000e) (ReplayFast.packedGroup 0 0x1e8003004a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17510 : (runProg 6 (evenMask 217) (s17510,get4 s17510 0) p17510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h38 h44 h72 h80 h82 h85 h102 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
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
  have u100 := (R u104 (R u102 (R u72 Z2050 72) 102) 104)
  have u112 := (R u104 (R u102 (R u72 Z2052 72) 102) 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s17510 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5456,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R Z7378 u44 44) u108 108),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,Z2341,Z3382⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z5798 u112 112) u120 120),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R (R Z7751 u44 44) u98 98) u108 108) u118 118),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2652,Z3656⟩,⟨⟨Z593,(R (R (R Z6644 u44 44) u108 108) u118 118),Z593,Z593⟩,Z1531,(R u57 Z2929 57),Z3861⟩,⟨⟨(R u16 Z789 16),(R (R Z7025 u70 70) u110 110),(R u16 Z789 16),(R u16 Z789 16)⟩,(R (R (R Z1814 u97 97) u100 100) u103 103),Z3197,Z5116⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5541,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,(R (R Z7519 u82 82) u118 118),Z1148,Z1148⟩,Z2427,Z3472⟩,⟨⟨(R u1 Z411 1),(R (R (R Z6073 u44 44) u70 70) u108 108),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1379 91),(R (R Z7780 u44 44) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R Z2696 u100 100) u120 120),Z3743⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z6822 u44 44) u108 108),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R u27 Z1564 27),(R u57 Z2953 57),Z4906⟩,⟨⟨Z892,(R (R Z7092 u82 82) u118 118),Z892,Z892⟩,(R u37 Z1971 37),Z3260,(R Z5175 u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5713 u100 100) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1187 85),(R (R Z7561 u82 82) u118 118),(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2541,Z3566⟩,⟨⟨Z480,(R (R Z6206 u44 44) u108 108),Z480,Z480⟩,⟨(R u27 Z1399 27),(R (R (R Z7827 u44 44) u108 108) u118 118),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2779 u38 38),Z3783⟩,⟨⟨(R u16 Z687 16),(R (R Z6911 u70 70) u110 110),(R u16 Z687 16),(R u16 Z687 16)⟩,(R u16 Z1618 16),(R u121 (R u91 Z3029 91) 121),(R Z4984 u112 112)⟩,⟨⟨(R u91 Z973 91),(R (R Z7205 u82 82) u98 98),(R u91 Z973 91),(R u91 Z973 91)⟩,Z2126,Z3277,Z5267⟩⟩,⟨⟨⟨Z149,Z5751,Z149,Z149⟩,⟨(R Z1224 u8 8),(R Z7685 u118 118),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R (R (R Z2592 u82 82) u98 98) u118 118),Z3613⟩,⟨⟨(R u27 Z518 27),(R (R (R Z6544 u44 44) u98 98) u108 108),(R u27 Z518 27),(R u27 Z518 27)⟩,(R Z1469 u21 21),(R (R (R Z2853 u103 103) u117 117) u120 120),Z3825⟩,⟨⟨Z761,(R (R (R Z6985 u44 44) u70 70) u108 108),Z761,Z761⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z3111 57),(R Z5051 u120 120)⟩,⟨⟨Z1008,(R (R Z7274 u44 44) u108 108),Z1008,Z1008⟩,Z2211,Z3321,(R (R Z5399 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5488 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1106,(R (R Z7382 u44 44) u108 108),Z1106,Z1106⟩,(R Z2351 u38 38),Z3388⟩,⟨⟨(R Z322 u8 8),(R (R Z5848 u112 112) u120 120),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1327,(R (R (R Z7756 u98 98) u110 110) u118 118),Z1327,Z1327⟩,Z2661,Z3666⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z6648 u44 44) u108 108),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,Z1536,(R u121 Z2934 121),Z3873⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z7035 u70 70) u118 118),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,Z1828,(R (R Z3209 u110 110) u118 118),(R Z5144 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5548 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1157,(R (R Z7526 u82 82) u98 98),Z1157,Z1157⟩,(R (R Z2433 u103 103) u112 112),Z3491⟩,⟨⟨(R u1 Z424 1),(R Z6113 u82 82),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1383 91),Z7792,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u37 Z2706 37),Z3749⟩,⟨⟨(R u16 Z674 16),(R (R (R Z6841 u44 44) u98 98) u108 108),(R u16 Z674 16),(R u16 Z674 16)⟩,(R u27 Z1572 27),(R u121 Z2974 121),Z4926⟩,⟨⟨Z904,(R (R Z7121 u44 44) u108 108),Z904,Z904⟩,(R Z1983 u40 40),Z3265,Z5202⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5721 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1201,(R (R Z7653 u44 44) u108 108),Z1201,Z1201⟩,Z2551,Z3575⟩,⟨⟨Z486,(R (R (R Z6375 u44 44) u82 82) u108 108),Z486,Z486⟩,⟨(R u91 Z1422 91),(R (R (R Z7831 u44 44) u108 108) u118 118),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2812,Z3789⟩,⟨⟨(R (R (R Z719 u70 70) u80 80) u110 110),(R (R Z6926 u70 70) u110 110),(R (R (R Z719 u70 70) u80 80) u110 110),(R (R (R Z719 u70 70) u80 80) u110 110)⟩,(R u16 Z1623 16),Z3052,Z5003⟩,⟨⟨Z985,(R Z7213 u82 82),Z985,Z985⟩,Z2137,Z3281,(R Z5299 u120 120)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z5770 u100 100) u112 112) u120 120),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u72 Z1233 72),(R (R Z7713 u44 44) u108 108),(R u72 Z1233 72),(R u72 Z1233 72)⟩,Z2618,Z3620⟩,⟨⟨Z534,(R (R Z6558 u98 98) u118 118),Z534,Z534⟩,(R u85 Z1481 85),(R (R Z2858 u103 103) u117 117),Z3830⟩,⟨⟨Z768,(R (R Z6997 u70 70) u98 98),Z768,Z768⟩,(R Z1734 u38 38),(R u121 Z3138 121),Z5055⟩,⟨⟨Z1033,(R Z7282 u110 110),Z1033,Z1033⟩,(R Z2221 u108 108),Z3339,Z5405⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5510,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1110,(R (R Z7502 u82 82) u98 98),Z1110,Z1110⟩,Z2382,Z3417⟩,⟨⟨(R u72 Z334 72),(R Z5852 u112 112),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1331,(R Z7764 u98 98),Z1331,Z1331⟩,Z2665,Z3706⟩,⟨⟨Z642,Z6752,Z642,Z642⟩,Z1543,(R u121 Z2944 121),Z3881⟩,⟨⟨Z830,(R (R Z7046 u44 44) u108 108),Z830,Z830⟩,(R u37 Z1879 37),Z3234,(R Z5148 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5653 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1173,(R (R (R Z7547 u44 44) u82 82) u108 108),Z1173,Z1173⟩,(R (R Z2456 u40 40) u44 44),Z3536⟩,⟨⟨(R u65 Z441 65),(R (R Z6141 u44 44) u108 108),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1388 91),(R (R (R Z7819 u44 44) u108 108) u110 110),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2758,Z3756⟩,⟨⟨Z679,(R (R Z6867 u44 44) u108 108),Z679,Z679⟩,(R u91 Z1586 91),(R u121 Z2978 121),Z4935⟩,⟨⟨Z909,(R (R Z7153 u44 44) u108 108),Z909,Z909⟩,Z2086,Z3269,Z5229⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5736 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1206,(R (R (R Z7670 u44 44) u108 108) u118 118),Z1206,Z1206⟩,Z2558,Z3589⟩,⟨⟨Z498,(R (R Z6465 u44 44) u108 108),Z498,Z498⟩,⟨(R u91 Z1426 91),(R (R Z7840 u110 110) u118 118),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2821,Z3811⟩,⟨⟨(R u16 Z726 16),(R (R (R Z6953 u70 70) u82 82) u110 110),(R u16 Z726 16),(R u16 Z726 16)⟩,Z1641,(R Z3076 u44 44),(R (R Z5014 u100 100) u112 112)⟩,⟨⟨Z995,(R Z7242 u110 110),Z995,Z995⟩,(R (R (R Z2169 u98 98) u108 108) u110 110),Z3291,(R Z5363 u100 100)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z5775 u100 100) u120 120),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1249 u120 120),(R (R Z7717 u44 44) u108 108),(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2630,Z3637⟩,⟨⟨(R u91 Z557 91),(R (R Z6575 u44 44) u108 108),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1501,Z2866,Z3837⟩,⟨⟨(R Z773 u80 80),(R (R Z7006 u70 70) u118 118),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1786,Z3172,Z5074⟩,⟨⟨(R Z1038 u82 82),(R (R Z7317 u82 82) u118 118),(R Z1038 u82 82),(R Z1038 u82 82)⟩,(R u37 Z2285 37),Z3353,Z5415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5533,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,(R Z7510 u82 82),Z1114,Z1114⟩,Z2403,Z3446⟩,⟨⟨(R u104 (R u72 Z398 72) 104),(R Z5871 u120 120),(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨(R u27 Z1364 27),(R Z7768 u98 98),(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2677,Z3722⟩,⟨⟨(R Z665 u69 69),(R (R Z6796 u82 82) u98 98),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1553,(R u57 Z2949 57),Z4079⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z7083 u82 82),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 Z1885 37),Z3247,(R Z5155 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5709 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1178 85),(R (R (R Z7551 u44 44) u82 82) u108 108),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u57 Z2497 57),Z3550⟩,⟨⟨Z463,(R Z6177 u82 82),Z463,Z463⟩,⟨(R u27 Z1395 27),(R (R Z7823 u44 44) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2774 u38 38),Z3774⟩,⟨⟨(R u16 Z683 16),(R (R (R Z6894 u44 44) u70 70) u108 108),(R u16 Z683 16),(R u16 Z683 16)⟩,(R u91 Z1597 91),(R u57 (R u27 Z3003 27) 57),(R Z4962 u120 120)⟩,⟨⟨(R u27 Z954 27),(R (R Z7157 u44 44) u108 108),(R u27 Z954 27),(R u27 Z954 27)⟩,(R (R Z2112 u97 97) u109 109),Z3273,Z5260⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5747 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1214,(R (R Z7675 u110 110) u118 118),Z1214,Z1214⟩,Z2563,Z3596⟩,⟨⟨Z508,(R Z6535 u98 98),Z508,Z508⟩,(R u91 Z1430 91),Z2829,Z3817⟩,⟨⟨(R u16 Z732 16),(R (R Z6976 u70 70) u110 110),(R u16 Z732 16),(R u16 Z732 16)⟩,Z1650,(R Z3101 u108 108),Z5027⟩,⟨⟨Z1002,(R (R Z7258 u44 44) u108 108),Z1002,Z1002⟩,(R Z2193 u44 44),(R (R Z3314 u112 112) u120 120),(R (R Z5375 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z5785 u100 100) u120 120),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7735 u98 98) u110 110),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2646,Z3644⟩,⟨⟨(R u16 Z570 16),(R (R (R Z6630 u44 44) u108 108) u110 110),(R u16 Z570 16),(R u16 Z570 16)⟩,Z1524,Z2874,Z3854⟩,⟨⟨(R u16 Z781 16),(R (R (R (R Z7019 u44 44) u70 70) u108 108) u118 118),(R u16 Z781 16),(R u16 Z781 16)⟩,Z1791,Z3176,Z5091⟩,⟨⟨(R u85 Z1070 85),(R (R (R Z7355 u44 44) u98 98) u108 108),(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2299,Z3375,(R Z5421 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5461,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R Z7379 u44 44) u108 108),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,Z2342,Z3384⟩,⟨⟨(R Z272 u38 38),(R Z5803 u120 120),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1307,(R (R (R Z7752 u44 44) u98 98) u108 108),Z1307,Z1307⟩,Z2658,Z3661⟩,⟨⟨Z605,(R (R Z6645 u44 44) u108 108),Z605,Z605⟩,Z1533,(R u121 Z2931 121),Z3864⟩,⟨⟨(R u16 Z790 16),(R (R Z7031 u70 70) u118 118),(R u16 Z790 16),(R u16 Z790 16)⟩,(R (R Z1817 u97 97) u103 103),(R (R Z3205 u110 110) u118 118),Z5127⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5544 u100 100) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1154,(R Z7520 u82 82),Z1154,Z1154⟩,(R (R (R Z2429 u103 103) u109 109) u112 112),Z3479⟩,⟨⟨(R u1 Z415 1),(R (R (R Z6074 u44 44) u70 70) u108 108),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1380 91),(R (R Z7781 u44 44) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R (R Z2698 u100 100) u120 120),Z3745⟩,⟨⟨Z671,Z6824,Z671,Z671⟩,(R u27 Z1565 27),(R u57 Z2955 57),Z4910⟩,⟨⟨Z894,(R Z7093 u82 82),Z894,Z894⟩,(R u37 Z1972 37),Z3262,(R Z5187 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5714 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1188 85),(R (R Z7564 u82 82) u118 118),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2542,Z3570⟩,⟨⟨Z481,(R (R Z6207 u44 44) u108 108),Z481,Z481⟩,⟨(R u27 Z1400 27),(R (R Z7828 u44 44) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2806,Z3784⟩,⟨⟨Z689,(R (R Z6914 u70 70) u118 118),Z689,Z689⟩,(R u16 Z1620 16),(R u121 (R u91 Z3038 91) 121),Z4993⟩,⟨⟨(R u91 Z977 91),(R Z7206 u82 82),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2134,Z3278,(R (R Z5270 u100 100) u112 112)⟩⟩,⟨⟨⟨Z150,Z5752,Z150,Z150⟩,⟨(R Z1225 u8 8),(R (R (R Z7690 u44 44) u98 98) u108 108),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R (R (R Z2593 u82 82) u98 98) u118 118),Z3614⟩,⟨⟨(R u27 Z522 27),(R (R Z6545 u98 98) u110 110),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1470,(R (R (R Z2855 u103 103) u117 117) u120 120),Z3826⟩,⟨⟨Z764,(R (R Z6986 u70 70) u110 110),Z764,Z764⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z3112 57),(R Z5052 u120 120)⟩,⟨⟨Z1011,(R (R (R Z7275 u44 44) u108 108) u118 118),Z1011,Z1011⟩,Z2214,Z3322,(R Z5400 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5491 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1107,(R (R Z7385 u110 110) u118 118),Z1107,Z1107⟩,(R Z2353 u38 38),Z3390⟩,⟨⟨(R Z323 u8 8),(R (R Z5849 u112 112) u120 120),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1328,(R (R Z7757 u98 98) u110 110),Z1328,Z1328⟩,Z2662,Z3670⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z6651 u44 44) u108 108),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,Z1540,(R u121 Z2939 121),Z3875⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z7036 u70 70),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,Z1834,(R (R Z3210 u110 110) u118 118),Z5145⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5568 u112 112) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1158,(R (R (R Z7532 u44 44) u82 82) u108 108),Z1158,Z1158⟩,(R u16 Z2439 16),Z3495⟩,⟨⟨Z429,(R Z6114 u82 82),Z429,Z429⟩,⟨(R u91 Z1384 91),(R Z7794 u118 118),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u37 Z2708 37),Z3750⟩,⟨⟨(R u16 Z675 16),(R (R (R Z6863 u44 44) u108 108) u110 110),(R u16 Z675 16),(R u16 Z675 16)⟩,(R u91 Z1580 91),(R u121 Z2975 121),(R Z4927 u100 100)⟩,⟨⟨Z905,(R (R (R Z7130 u44 44) u98 98) u108 108),Z905,Z905⟩,(R u57 Z2067 57),Z3266,Z5211⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5732 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1202,(R (R (R Z7667 u44 44) u108 108) u110 110),Z1202,Z1202⟩,Z2553,Z3577⟩,⟨⟨Z488,(R (R (R Z6376 u44 44) u82 82) u108 108),Z488,Z488⟩,⟨(R u91 Z1423 91),(R (R Z7832 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2813,Z3792⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u110 110),(R Z6930 u70 70),(R (R (R Z721 u70 70) u80 80) u110 110),(R (R (R Z721 u70 70) u80 80) u110 110)⟩,(R u16 Z1626 16),(R Z3073 u44 44),(R Z5005 u112 112)⟩,⟨⟨Z989,Z7229,Z989,Z989⟩,(R (R (R Z2164 u98 98) u108 108) u110 110),Z3282,(R Z5317 u100 100)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5771 u100 100) u112 112),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u72 Z1235 72),(R (R Z7714 u44 44) u108 108),(R u72 Z1235 72),(R u72 Z1235 72)⟩,Z2623,Z3632⟩,⟨⟨(R u91 Z544 91),(R Z6566 u98 98),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u85 Z1487 85),Z2860,Z3832⟩,⟨⟨Z770,(R (R (R Z6998 u70 70) u98 98) u118 118),Z770,Z770⟩,(R Z1735 u38 38),(R u121 Z3144 121),Z5056⟩,⟨⟨Z1035,(R Z7311 u82 82),Z1035,Z1035⟩,(R u37 Z2278 37),Z3341,(R Z5412 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5511 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1111,(R (R (R Z7505 u44 44) u82 82) u108 108),Z1111,Z1111⟩,Z2388,Z3425⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z5857 u120 120),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1345,(R Z7765 u98 98),Z1345,Z1345⟩,Z2666,Z3716⟩,⟨⟨Z643,(R (R Z6757 u44 44) u108 108),Z643,Z643⟩,Z1544,(R u121 Z2945 121),Z3882⟩,⟨⟨(R u1 Z833 1),Z7051,(R u1 Z833 1),(R u1 Z833 1)⟩,(R u37 Z1880 37),Z3240,(R (R Z5150 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5668 u100 100) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1174 u21 21),(R (R (R Z7548 u44 44) u82 82) u108 108),(R Z1174 u21 21),(R Z1174 u21 21)⟩,Z2488,Z3539⟩,⟨⟨(R u65 Z443 65),(R (R Z6142 u44 44) u108 108),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1390 91),(R (R (R (R Z7820 u44 44) u108 108) u110 110) u118 118),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2764,Z3757⟩,⟨⟨Z680,(R (R Z6868 u44 44) u108 108),Z680,Z680⟩,(R u91 Z1591 91),(R u121 Z2979 121),Z4937⟩,⟨⟨Z936,(R (R Z7154 u44 44) u108 108),Z936,Z936⟩,(R u121 Z2093 121),Z3270,Z5236⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5737 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1208,(R (R Z7671 u44 44) u108 108),Z1208,Z1208⟩,Z2559,Z3591⟩,⟨⟨Z499,(R (R Z6466 u44 44) u108 108),Z499,Z499⟩,⟨(R u91 Z1427 91),(R (R Z7841 u110 110) u118 118),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2825,Z3813⟩,⟨⟨(R u16 Z728 16),(R (R Z6955 u70 70) u82 82),(R u16 Z728 16),(R u16 Z728 16)⟩,Z1643,Z3089,(R (R Z5017 u100 100) u120 120)⟩,⟨⟨Z999,(R Z7248 u98 98),Z999,Z999⟩,Z2170,Z3294,(R Z5366 u112 112)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z5776 u100 100),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7720 u110 110) u118 118),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2639,Z3639⟩,⟨⟨(R u91 Z558 91),(R (R Z6576 u44 44) u108 108),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1504,Z2868,Z3839⟩,⟨⟨(R Z774 u80 80),(R (R (R (R Z7016 u44 44) u70 70) u108 108) u110 110),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1787,Z3173,Z5077⟩,⟨⟨Z1040,(R Z7318 u82 82),Z1040,Z1040⟩,(R u37 Z2287 37),Z3359,Z5416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5534,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1115,(R Z7513 u82 82),Z1115,Z1115⟩,Z2404,Z3449⟩,⟨⟨(R (R u72 (R Z400 u70 70) 72) u80 80),(R (R Z6001 u44 44) u108 108),(R (R u72 (R Z400 u70 70) 72) u80 80),(R (R u72 (R Z400 u70 70) 72) u80 80)⟩,⟨(R u27 Z1376 27),(R (R (R Z7776 u44 44) u108 108) u110 110),(R u27 Z1376 27),(R u27 Z1376 27)⟩,Z2682,Z3724⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R (R Z6799 u44 44) u82 82) u108 108),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R u27 Z1554 27),(R u57 Z2950 57),(R Z4095 u112 112)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z7085 u82 82) u98 98),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R (R u37 Z1888 37) u38 38),Z3257,(R Z5156 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5710 u100 100) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1181,(R (R (R Z7554 u82 82) u110 110) u118 118),Z1181,Z1181⟩,Z2511,Z3551⟩,⟨⟨Z471,(R Z6179 u82 82),Z471,Z471⟩,⟨(R u27 Z1396 27),(R (R (R Z7824 u44 44) u108 108) u118 118),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R Z2776 u38 38),Z3775⟩,⟨⟨(R u16 Z684 16),(R Z6906 u70 70),(R u16 Z684 16),(R u16 Z684 16)⟩,(R u91 Z1598 91),(R u57 (R u27 Z3012 27) 57),Z4968⟩,⟨⟨(R u91 Z964 91),(R Z7167 u118 118),(R u91 Z964 91),(R u91 Z964 91)⟩,Z2117,Z3274,(R Z5261 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5748 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1216,(R Z7676 u110 110),Z1216,Z1216⟩,Z2565,Z3598⟩,⟨⟨Z509,(R (R (R Z6541 u44 44) u98 98) u108 108),Z509,Z509⟩,Z1446,Z2830,Z3820⟩,⟨⟨(R u16 Z733 16),(R Z6978 u70 70),(R u16 Z733 16),(R u16 Z733 16)⟩,(R Z1653 u80 80),(R Z3102 u108 108),(R (R Z5038 u112 112) u120 120)⟩,⟨⟨Z1005,(R Z7262 u118 118),Z1005,Z1005⟩,(R Z2194 u44 44),(R (R Z3315 u112 112) u120 120),(R Z5376 u100 100)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5786 u100 100),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R (R Z7748 u44 44) u98 98) u108 108) u110 110),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2647,Z3645⟩,⟨⟨(R u16 Z576 16),(R (R (R Z6631 u44 44) u108 108) u110 110),(R u16 Z576 16),(R u16 Z576 16)⟩,Z1525,Z2877,Z3858⟩,⟨⟨(R u16 Z783 16),(R (R (R Z7020 u44 44) u70 70) u108 108),(R u16 Z783 16),(R u16 Z783 16)⟩,Z1811,Z3178,Z5104⟩,⟨⟨(R u85 Z1079 85),(R (R Z7363 u44 44) u108 108),(R u85 Z1079 85),(R u85 Z1079 85)⟩,Z2330,Z3376,Z5432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5469 u100 100) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R (R Z7380 u44 44) u108 108) u118 118),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,Z2345,Z3385⟩,⟨⟨Z300,(R Z5812 u120 120),Z300,Z300⟩,⟨Z1318,(R (R (R Z7753 u44 44) u98 98) u108 108),Z1318,Z1318⟩,Z2659,Z3663⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z6646 u44 44) u108 108),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,Z1534,(R u121 Z2932 121),Z3866⟩,⟨⟨(R u16 Z793 16),(R Z7032 u70 70),(R u16 Z793 16),(R u16 Z793 16)⟩,Z1821,(R Z3207 u110 110),(R Z5138 u100 100)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z5546 u100 100),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1155,(R (R (R (R Z7524 u44 44) u82 82) u98 98) u108 108),Z1155,Z1155⟩,(R (R (R Z2430 u103 103) u109 109) u112 112),Z3483⟩,⟨⟨(R u1 Z417 1),(R (R (R Z6075 u44 44) u70 70) u108 108),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1381 91),(R (R Z7784 u110 110) u118 118),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R Z2699 u100 100) u120 120),Z3746⟩,⟨⟨(R u16 Z672 16),(R Z6826 u118 118),(R u16 Z672 16),(R u16 Z672 16)⟩,(R u27 Z1566 27),(R u57 Z2956 57),Z4912⟩,⟨⟨Z896,(R Z7094 u82 82),Z896,Z896⟩,(R u37 Z1973 37),Z3263,(R Z5198 u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5715 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1189 85),(R (R Z7636 u44 44) u108 108),(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2547,Z3572⟩,⟨⟨Z484,(R (R Z6267 u44 44) u108 108),Z484,Z484⟩,⟨(R u27 Z1401 27),(R (R Z7829 u44 44) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2808,Z3786⟩,⟨⟨Z691,(R Z6921 u70 70),Z691,Z691⟩,Z1621,(R u121 (R u91 Z3040 91) 121),(R Z4995 u112 112)⟩,⟨⟨(R u91 Z979 91),(R (R (R Z7208 u44 44) u82 82) u108 108),(R u91 Z979 91),(R u91 Z979 91)⟩,Z2135,Z3279,(R (R Z5273 u100 100) u120 120)⟩⟩,⟨⟨⟨Z151,(R (R Z5754 u100 100) u112 112),Z151,Z151⟩,⟨(R Z1227 u8 8),(R (R Z7698 u44 44) u108 108),(R Z1227 u8 8),(R Z1227 u8 8)⟩,Z2594,Z3616⟩,⟨⟨(R u27 Z524 27),(R (R Z6546 u98 98) u110 110),(R u27 Z524 27),(R u27 Z524 27)⟩,(R Z1473 u21 21),(R (R (R Z2856 u103 103) u117 117) u120 120),Z3828⟩,⟨⟨Z765,(R (R (R (R Z6994 u44 44) u70 70) u98 98) u108 108),Z765,Z765⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z3118 57),(R Z5053 u120 120)⟩,⟨⟨Z1022,(R (R Z7276 u44 44) u108 108),Z1022,Z1022⟩,(R Z2219 u108 108),Z3326,(R Z5401 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5495 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1108,(R Z7386 u110 110),Z1108,Z1108⟩,(R Z2354 u38 38),Z3403⟩,⟨⟨(R Z324 u8 8),(R Z5850 u112 112),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1329,(R Z7759 u98 98),Z1329,Z1329⟩,Z2663,Z3684⟩,⟨⟨Z618,(R (R (R Z6724 u44 44) u70 70) u108 108),Z618,Z618⟩,Z1541,(R u121 Z2940 121),Z3879⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z7039 u82 82),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,(R (R Z1839 u40 40) u44 44),Z3211,Z5146⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5598 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1167,(R (R Z7536 u82 82) u118 118),Z1167,Z1167⟩,(R u16 Z2445 16),Z3496⟩,⟨⟨(R u65 Z434 65),(R Z6115 u82 82),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1385 91),Z7796,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u37 Z2714 37),Z3752⟩,⟨⟨Z676,(R (R Z6864 u44 44) u108 108),Z676,Z676⟩,(R u91 Z1584 91),(R u121 Z2976 121),Z4928⟩,⟨⟨Z906,(R (R Z7138 u44 44) u108 108),Z906,Z906⟩,(R u57 Z2070 57),Z3267,Z5216⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5734 u112 112) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1203,(R (R Z7668 u44 44) u108 108),Z1203,Z1203⟩,Z2554,Z3578⟩,⟨⟨Z496,(R (R Z6389 u82 82) u118 118),Z496,Z496⟩,⟨(R u91 Z1424 91),(R (R Z7837 u110 110) u118 118),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2814,Z3799⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u110 110),(R (R Z6948 u70 70) u82 82),(R (R (R Z723 u70 70) u80 80) u110 110),(R (R (R Z723 u70 70) u80 80) u110 110)⟩,Z1628,Z3074,(R Z5008 u120 120)⟩,⟨⟨Z990,(R (R Z7231 u44 44) u108 108),Z990,Z990⟩,(R (R (R Z2165 u98 98) u108 108) u110 110),Z3283,(R Z5330 u100 100)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5772 u100 100) u112 112),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u72 Z1241 72),(R (R (R Z7715 u44 44) u108 108) u118 118),(R u72 Z1241 72),(R u72 Z1241 72)⟩,Z2626,Z3633⟩,⟨⟨(R u91 Z548 91),(R (R Z6573 u44 44) u108 108),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1496,Z2861,Z3833⟩,⟨⟨(R Z771 u80 80),(R (R (R Z7002 u44 44) u70 70) u108 108),(R Z771 u80 80),(R Z771 u80 80)⟩,(R Z1737 u38 38),Z3158,Z5062⟩,⟨⟨(R Z1036 u82 82),(R (R (R Z7313 u44 44) u82 82) u108 108),(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R u37 Z2281 37),Z3351,(R Z5413 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5521,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1112,(R (R Z7506 u82 82) u110 110),Z1112,Z1112⟩,Z2389,Z3441⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R Z5869 u120 120),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R Z1355 u82 82),(R (R Z7766 u98 98) u118 118),(R Z1355 u82 82),(R Z1355 u82 82)⟩,Z2667,Z3718⟩,⟨⟨Z644,(R (R Z6772 u44 44) u108 108),Z644,Z644⟩,Z1545,(R u57 Z2947 57),Z3883⟩,⟨⟨(R u1 Z840 1),Z7052,(R u1 Z840 1),(R u1 Z840 1)⟩,(R u37 Z1881 37),Z3245,(R (R Z5153 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5676 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1175 85),(R (R (R (R Z7549 u44 44) u82 82) u108 108) u118 118),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u57 Z2490 57),Z3545⟩,⟨⟨(R u65 Z450 65),(R (R Z6143 u44 44) u108 108),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1393 91),(R (R (R Z7821 u44 44) u108 108) u110 110),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2766,Z3760⟩,⟨⟨Z681,(R (R Z6871 u110 110) u118 118),Z681,Z681⟩,(R u91 Z1592 91),(R u121 Z2980 121),Z4955⟩,⟨⟨(R u27 Z941 27),(R (R (R Z7155 u44 44) u108 108) u118 118),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u121 Z2100 121),Z3271,Z5247⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5739 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1210,(R (R Z7672 u44 44) u108 108),Z1210,Z1210⟩,Z2560,Z3593⟩,⟨⟨Z506,(R (R Z6467 u44 44) u108 108),Z506,Z506⟩,(R u91 Z1428 91),Z2827,Z3814⟩,⟨⟨(R u16 Z729 16),(R (R (R Z6956 u70 70) u82 82) u118 118),(R u16 Z729 16),(R u16 Z729 16)⟩,Z1645,Z3096,(R Z5022 u112 112)⟩,⟨⟨Z1000,(R (R (R Z7250 u44 44) u98 98) u108 108),Z1000,Z1000⟩,Z2181,Z3297,(R Z5369 u120 120)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z5783 u100 100) u120 120),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7721 u110 110),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2642,Z3641⟩,⟨⟨Z565,(R Z6592 u118 118),Z565,Z565⟩,Z1507,Z2870,Z3840⟩,⟨⟨(R u16 Z778 16),(R (R (R Z7017 u44 44) u70 70) u108 108),(R u16 Z778 16),(R u16 Z778 16)⟩,Z1788,Z3174,Z5082⟩,⟨⟨(R Z1041 u82 82),(R (R Z7336 u44 44) u108 108),(R Z1041 u82 82),(R Z1041 u82 82)⟩,(R u37 Z2290 37),Z3372,Z5417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5536,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1123 85),(R (R (R Z7515 u44 44) u82 82) u108 108),(R u85 Z1123 85),(R u85 Z1123 85)⟩,Z2405,Z3463⟩,⟨⟨Z406,(R (R Z6003 u44 44) u108 108),Z406,Z406⟩,⟨(R u27 Z1377 27),(R (R Z7777 u44 44) u108 108),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2688,Z3739⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z6800 u82 82) u110 110),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,(R u27 Z1558 27),(R u57 Z2951 57),(R Z4107 u120 120)⟩,⟨⟨Z885,(R (R (R Z7088 u44 44) u82 82) u108 108),Z885,Z885⟩,(R u37 Z1969 37),Z3258,(R Z5161 u120 120)⟩⟩,⟨⟨⟨Z88,(R Z5711 u100 100),Z88,Z88⟩,⟨Z1183,(R (R Z7555 u82 82) u110 110),Z1183,Z1183⟩,(R u121 Z2516 121),Z3563⟩,⟨⟨Z475,(R Z6193 u98 98),Z475,Z475⟩,⟨(R u27 Z1397 27),(R (R Z7825 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2777 u38 38),Z3776⟩,⟨⟨(R u16 Z685 16),(R (R Z6907 u70 70) u98 98),(R u16 Z685 16),(R u16 Z685 16)⟩,Z1606,(R u57 (R u27 Z3014 27) 57),(R Z4969 u100 100)⟩,⟨⟨(R u91 Z967 91),(R (R Z7181 u44 44) u108 108),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2122,Z3275,(R Z5264 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5749 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1219,Z7678,Z1219,Z1219⟩,(R (R Z2588 u98 98) u118 118),Z3602⟩,⟨⟨Z510,(R (R (R Z6542 u44 44) u98 98) u108 108),Z510,Z510⟩,Z1447,Z2831,Z3823⟩,⟨⟨Z739,(R Z6980 u70 70),Z739,Z739⟩,(R Z1657 u80 80),(R u57 Z3106 57),(R Z5039 u112 112)⟩,⟨⟨Z1006,(R (R (R Z7272 u44 44) u108 108) u110 110),Z1006,Z1006⟩,(R Z2195 u44 44),(R (R Z3316 u112 112) u120 120),(R (R Z5378 u100 100) u120 120)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z5787 u100 100),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z7749 u44 44) u98 98) u108 108),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2648,Z3652⟩,⟨⟨(R u16 Z577 16),(R (R (R Z6642 u44 44) u108 108) u118 118),(R u16 Z577 16),(R u16 Z577 16)⟩,Z1526,(R Z2884 u40 40),Z3859⟩,⟨⟨(R u16 Z784 16),(R (R (R Z7021 u44 44) u70 70) u108 108),(R u16 Z784 16),(R u16 Z784 16)⟩,(R (R (R Z1812 u97 97) u100 100) u103 103),Z3181,(R Z5105 u100 100)⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R Z7367 u118 118),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,Z2332,Z3378,(R Z5454 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5477 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1095,(R (R Z7381 u44 44) u108 108),Z1095,Z1095⟩,Z2348,Z3386⟩,⟨⟨(R Z321 u8 8),(R (R Z5847 u112 112) u120 120),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1324,(R (R Z7755 u98 98) u110 110),Z1324,Z1324⟩,Z2660,Z3665⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z6647 u44 44) u108 108),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,Z1535,(R u121 Z2933 121),Z3868⟩,⟨⟨(R u16 Z796 16),(R Z7033 u70 70),(R u16 Z796 16),(R u16 Z796 16)⟩,Z1822,(R (R Z3208 u110 110) u118 118),(R Z5141 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5547 u100 100) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1156,(R (R (R Z7525 u82 82) u98 98) u110 110),Z1156,Z1156⟩,(R (R (R Z2432 u103 103) u109 109) u112 112),Z3486⟩,⟨⟨(R u1 Z421 1),(R (R (R Z6076 u44 44) u70 70) u108 108),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u91 Z1382 91),(R Z7791 u118 118),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u37 Z2703 37),Z3747⟩,⟨⟨(R u16 Z673 16),(R (R Z6832 u44 44) u108 108),(R u16 Z673 16),(R u16 Z673 16)⟩,(R u27 Z1570 27),(R u121 Z2973 121),(R Z4914 u112 112)⟩,⟨⟨Z898,(R (R Z7111 u44 44) u108 108),Z898,Z898⟩,(R u37 Z1974 37),Z3264,(R Z5201 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5716 u100 100),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1190 85),(R (R (R Z7645 u44 44) u98 98) u108 108),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2548,Z3574⟩,⟨⟨Z485,(R (R (R Z6374 u44 44) u82 82) u108 108),Z485,Z485⟩,⟨(R u27 Z1402 27),(R (R (R Z7830 u44 44) u108 108) u118 118),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2810,Z3787⟩,⟨⟨Z703,(R (R (R Z6925 u44 44) u70 70) u108 108),Z703,Z703⟩,(R u16 Z1622 16),(R u121 (R u91 Z3041 91) 121),(R Z5002 u100 100)⟩,⟨⟨(R u91 Z980 91),(R (R Z7209 u82 82) u110 110),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2136,Z3280,(R (R Z5294 u112 112) u120 120)⟩⟩,⟨⟨⟨Z161,(R Z5759 u100 100),Z161,Z161⟩,⟨(R u72 Z1230 72),(R (R (R Z7712 u44 44) u108 108) u110 110),(R u72 Z1230 72),(R u72 Z1230 72)⟩,Z2616,Z3619⟩,⟨⟨(R u27 Z531 27),(R (R Z6547 u98 98) u110 110),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u85 Z1475 85),(R (R Z2857 u103 103) u120 120),Z3829⟩,⟨⟨Z766,(R (R (R Z6995 u70 70) u98 98) u110 110),Z766,Z766⟩,Z1726,(R u121 Z3132 121),Z5054⟩,⟨⟨Z1025,(R (R Z7277 u44 44) u108 108),Z1025,Z1025⟩,(R Z2220 u108 108),Z3327,(R Z5404 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5497,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1109,(R Z7501 u82 82),Z1109,Z1109⟩,(R Z2355 u38 38),Z3415⟩,⟨⟨(R u72 Z332 72),(R Z5851 u112 112),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1330,(R (R Z7763 u98 98) u118 118),Z1330,Z1330⟩,Z2664,Z3703⟩,⟨⟨Z640,(R (R Z6741 u44 44) u108 108),Z640,Z640⟩,Z1542,(R u121 Z2943 121),Z3880⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z7041,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,(R (R Z1843 u40 40) u44 44),Z3233,Z5147⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5613 u100 100) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1170 u21 21),(R (R (R (R Z7546 u44 44) u82 82) u108 108) u110 110),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u16 Z2451 16),Z3508⟩,⟨⟨(R u65 Z437 65),(R Z6131 u98 98),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1387 91),(R (R (R Z7818 u44 44) u108 108) u110 110),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2755,Z3754⟩,⟨⟨Z678,(R (R (R Z6866 u44 44) u108 108) u118 118),Z678,Z678⟩,(R u91 Z1585 91),(R u121 Z2977 121),(R Z4930 u112 112)⟩,⟨⟨Z908,(R (R (R Z7152 u44 44) u108 108) u110 110),Z908,Z908⟩,(R u57 Z2074 57),Z3268,Z5224⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5735 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1205,(R (R Z7669 u44 44) u108 108),Z1205,Z1205⟩,Z2557,Z3579⟩,⟨⟨Z497,(R (R Z6391 u82 82) u118 118),Z497,Z497⟩,⟨(R u91 Z1425 91),(R Z7839 u110 110),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2816,Z3810⟩,⟨⟨Z724,(R (R (R (R Z6952 u44 44) u70 70) u82 82) u108 108),Z724,Z724⟩,Z1636,(R Z3075 u44 44),Z5010⟩,⟨⟨Z992,(R (R Z7241 u44 44) u108 108),Z992,Z992⟩,(R (R Z2168 u98 98) u110 110),Z3284,(R Z5333 u112 112)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z5773 u100 100) u112 112),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u72 Z1244 72),(R (R Z7716 u44 44) u108 108),(R u72 Z1244 72),(R u72 Z1244 72)⟩,Z2627,Z3635⟩,⟨⟨(R u91 Z554 91),(R (R Z6574 u44 44) u108 108),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1500,Z2863,Z3835⟩,⟨⟨(R Z772 u80 80),(R (R Z7003 u70 70) u110 110),(R Z772 u80 80),(R Z772 u80 80)⟩,Z1765,Z3166,(R Z5066 u112 112)⟩,⟨⟨(R Z1037 u82 82),(R (R Z7314 u82 82) u110 110),(R Z1037 u82 82),(R Z1037 u82 82)⟩,(R u37 Z2284 37),Z3352,(R Z5414 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5532 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1113,(R (R Z7509 u82 82) u118 118),Z1113,Z1113⟩,Z2392,Z3443⟩,⟨⟨(R u104 (R u72 Z389 72) 104),(R Z5870 u120 120),(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1356,(R (R Z7767 u98 98) u118 118),Z1356,Z1356⟩,Z2672,Z3719⟩,⟨⟨Z647,(R Z6794 u82 82),Z647,Z647⟩,Z1546,(R u57 Z2948 57),Z3886⟩,⟨⟨(R Z852 u21 21),(R (R Z7061 u44 44) u108 108),(R Z852 u21 21),(R Z852 u21 21)⟩,(R u37 Z1883 37),Z3246,(R Z5154 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5708 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1176 85),(R (R (R Z7550 u44 44) u82 82) u108 108),(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u57 Z2493 57),Z3546⟩,⟨⟨Z459,(R (R Z6144 u44 44) u108 108),Z459,Z459⟩,⟨Z1394,(R (R (R Z7822 u44 44) u108 108) u110 110),Z1394,Z1394⟩,Z2771,Z3763⟩,⟨⟨(R u16 Z682 16),(R Z6878 u118 118),(R u16 Z682 16),(R u16 Z682 16)⟩,(R u91 Z1596 91),(R u121 Z2982 121),Z4957⟩,⟨⟨(R u27 Z945 27),(R (R Z7156 u44 44) u108 108),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u121 Z2106 121),Z3272,(R Z5258 u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5741,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1212,(R Z7674 u110 110),Z1212,Z1212⟩,Z2561,Z3594⟩,⟨⟨Z507,(R (R Z6468 u44 44) u108 108),Z507,Z507⟩,(R u91 Z1429 91),Z2828,Z3816⟩,⟨⟨(R u16 Z731 16),(R (R (R Z6975 u44 44) u70 70) u108 108),(R u16 Z731 16),(R u16 Z731 16)⟩,Z1647,Z3100,(R Z5025 u120 120)⟩,⟨⟨Z1001,(R (R Z7251 u98 98) u110 110),Z1001,Z1001⟩,Z2188,(R (R Z3311 u112 112) u120 120),Z5371⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z5784 u100 100) u120 120),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z7734 u44 44) u98 98) u108 108),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2644,Z3642⟩,⟨⟨(R u16 Z566 16),(R (R (R Z6629 u44 44) u108 108) u110 110),(R u16 Z566 16),(R u16 Z566 16)⟩,Z1513,Z2872,Z3841⟩,⟨⟨(R u16 Z780 16),(R (R (R Z7018 u44 44) u70 70) u108 108),(R u16 Z780 16),(R u16 Z780 16)⟩,Z1789,Z3175,(R Z5084 u120 120)⟩,⟨⟨(R u85 Z1069 85),(R Z7347 u110 110),(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u37 Z2291 37),Z3373,Z5420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5539,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1147 u70 70) u82 82) u118 118),(R (R Z7516 u82 82) u110 110),(R (R (R Z1147 u70 70) u82 82) u118 118),(R (R (R Z1147 u70 70) u82 82) u118 118)⟩,Z2406,Z3470⟩,⟨⟨(R u1 Z408 1),(R (R Z6062 u70 70) u98 98),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1378 91),(R (R (R Z7779 u44 44) u108 108) u118 118),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R Z2694 u100 100) u120 120),Z3742⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z6803 u82 82) u118 118),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,(R u27 Z1560 27),(R u57 Z2952 57),Z4904⟩,⟨⟨Z887,(R (R Z7089 u82 82) u110 110),Z887,Z887⟩,(R u37 Z1970 37),Z3259,(R (R Z5174 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5712 u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1186 85),(R (R Z7556 u82 82) u110 110),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u121 Z2529 121),Z3564⟩,⟨⟨Z478,(R (R Z6205 u44 44) u108 108),Z478,Z478⟩,⟨(R u27 Z1398 27),(R (R Z7826 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2778 u38 38),Z3780⟩,⟨⟨(R u16 Z686 16),(R (R (R Z6910 u44 44) u70 70) u108 108),(R u16 Z686 16),(R u16 Z686 16)⟩,(R u16 Z1614 16),(R u57 (R u27 Z3015 27) 57),Z4982⟩,⟨⟨(R u91 Z971 91),(R Z7182 u110 110),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2124,Z3276,Z5265⟩⟩,⟨⟨⟨Z141,Z5750,Z141,Z141⟩,⟨(R Z1222 u8 8),(R Z7682 u118 118),(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R (R (R Z2590 u82 82) u98 98) u118 118),Z3603⟩,⟨⟨Z511,(R (R (R Z6543 u44 44) u98 98) u108 108),Z511,Z511⟩,Z1463,Z2850,Z3824⟩,⟨⟨Z750,(R Z6981 u70 70),Z750,Z750⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z3110 57),(R Z5040 u112 112)⟩,⟨⟨Z1007,(R (R Z7273 u44 44) u108 108),Z1007,Z1007⟩,Z2207,Z3317,(R Z5379 u100 100)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z5788 u100 100),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z7750 u44 44) u98 98) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2651,Z3653⟩,⟨⟨(R u16 Z582 16),(R (R (R Z6643 u44 44) u108 108) u118 118),(R u16 Z582 16),(R u16 Z582 16)⟩,Z1530,(R Z2885 u40 40),Z3860⟩,⟨⟨(R u16 Z787 16),(R (R (R Z7024 u70 70) u110 110) u118 118),(R u16 Z787 16),(R u16 Z787 16)⟩,(R (R (R Z1813 u97 97) u100 100) u103 103),Z3188,(R Z5111 u120 120)⟩,⟨⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R (R Z7377 u44 44) u108 108) u110 110),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,Z2335,Z3380,Z5455⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17510 ok17510)
