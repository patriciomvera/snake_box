import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s14360 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 122056126218266) (lf 57349) (lf 57349)) (lf 12953575583) (lf 70926084202601) (lf 8486529186987256873000)) (node (lf 7822122132367603810436) (lf 7315496973) (lf 14093889002893577273406) (lf 9298276011418640646208)) (node (lf 8191210140627843104910) (lf 105181121531399715726983244) (lf 3473729) (lf 127552879132686)) (node (lf 8781505959783715618958) (lf 130307497435301) (lf 3309953) (lf 120958090969136))) (node (node (node (lf 4630683653) (lf 114360215797796) (lf 4630683653) (lf 4630683653)) (lf 141300197695665) (lf 2007251) (lf 9298185929530488422446)) (node (lf 828750302635278484) (lf 12396716473473078755400) (lf 70926889590849) (lf 1144031961552912470)) (node (lf 864779649745649816) (lf 53332690001951) (lf 3178833) (lf 130851816718356)) (node (lf 101167217803412) (lf 57731273498665) (lf 1008892085954936860) (lf 122059079008326))) (node (node (node (lf 94568470126724) (lf 122059750096976) (lf 94568470126724) (lf 94568470126724)) (lf 1026937276696404100) (lf 16443547861) (lf 1144013269855240244)) (node (lf 51129505521685) (lf 1540282755446358038) (lf 3318163) (lf 1144040757645934694)) (node (lf 8412526040113757855876) (lf 123710025212065) (lf 3318163) (lf 108862389141536)) (node (lf 8120639513) (lf 66527500509225) (lf 8264979101420431556638) (lf 129757271130206))) (node (node (node (lf 5436219405) (lf 8781695110963702595632) (lf 5436219405) (lf 5436219405)) (lf 15638012101) (lf 2072701) (lf 8265042170506912530496)) (node (lf 121506572181645) (lf 16711950489) (lf 3408153) (lf 122055186694156)) (node (lf 7315267629) (lf 15504007331) (lf 3457393) (lf 129753378816036)) (node (lf 3959857197) (lf 139104127590573) (lf 1026907583976079390) (lf 8560027918612425900046)))) (node (node (node (node (lf 1106053) (lf 8560027928508030550048) (lf 1106053) (lf 1106053)) (lf 17114325179) (lf 70926084202545) (lf 9150620980841263448104)) (node (lf 5838675991) (lf 1712271) (lf 1148555359906676926) (lf 9371954905720602493000)) (node (lf 18144022470681) (lf 105181121517887267174711324) (lf 3260741) (lf 84672327663636)) (node (lf 7583703087) (lf 9003074083391570215076) (lf 9371810764144247308312) (lf 130853695766576))) (node (node (node (lf 13221601413) (lf 120958090969136) (lf 13221601413) (lf 13221601413)) (lf 1153027620231053472) (lf 2007157) (lf 9150422829054728552500)) (node (lf 102265185861787) (lf 117661972979858) (lf 70926621089857) (lf 1135030259722092640)) (node (lf 1008911880453079192) (lf 1843297) (lf 3293521) (lf 96767358402586)) (node (lf 1564857) (lf 66527500755017) (lf 9298275991627431346204) (lf 140750776959046))) (node (node (node (lf 1171471) (lf 127558113624156) (lf 1171471) (lf 1171471)) (lf 12027664485213765386246) (lf 1693423836756607032) (lf 900822187572265018)) (node (lf 51129237020685) (lf 999917328870719638) (lf 3195149) (lf 9372081032898448162936)) (node (lf 15503581351) (lf 17248821469) (lf 3391845) (lf 127554087092256)) (node (lf 16711622837) (lf 128108474212521) (lf 9371783745845017919518) (lf 130857453863016))) (node (node (lf 1812111379) (lf 876621) (lf 8389501021) (lf 9150593972437638709312)) (node (lf 18144022454287) (lf 1117015867118911640) (lf 3195163) (lf 140746884644876)) (node (lf 7315234829) (lf 59930430971941) (lf 3252619) (lf 1605700)) (node (lf 8389140533) (lf 138554371768492) (lf 9372080983420424912926) (lf 140747018862606)))) (node (node (node (node (lf 1335431) (lf 129753110380576) (lf 1335431) (lf 1335431)) (lf 1581121) (lf 62129722499121) (lf 9150395804158429397038)) (node (lf 7895918115861830975622) (lf 1958111) (lf 70927023841345) (lf 1035937872975020104)) (node (lf 53330676293663) (lf 139103322218653) (lf 3211591) (lf 96766955749396)) (node (lf 106114751783081) (lf 1071984270166999238) (lf 8412471988117571960860) (lf 120959433146436))) (node (node (node (lf 4764852231) (lf 122058944790596) (lf 4764852231) (lf 4764852231)) (lf 1613893) (lf 8389566517) (lf 9150548929844295155764)) (node (lf 18143888236565) (lf 12544308434414017740820) (lf 141304359002361) (lf 1035953266137808996)) (node (lf 55528894308389) (lf 70925010329681) (lf 3178845) (lf 120956614574106)) (node (lf 1564823) (lf 62129454227529) (lf 6862972508620426952734) (lf 130855843250256))) (node (node (node (lf 2214715405) (lf 130856782774366) (lf 2214715405) (lf 2214715405)) (lf 57729259987013) (lf 17249018041) (lf 9150593969139103825978)) (node (lf 88521223397517) (lf 16711868617) (lf 3326221) (lf 87970325725196)) (node (lf 101716705222821) (lf 141302345474209) (lf 3244397) (lf 1343524)) (node (lf 12416524441) (lf 8255299691) (lf 864777997390446622) (lf 140753461313646))) (node (node (lf 46732801155093) (lf 6241787981) (lf 139104664527069) (lf 1026926275673751616)) (node (lf 88521357615247) (lf 8255168603) (lf 3309861) (lf 90169483231246)) (node (lf 130303739076749) (lf 107598678076773038304280644) (lf 3506553) (lf 1818718)) (node (lf 11658900736126092673052) (lf 69826572574767) (lf 9371783751342576058408) (lf 7231862348601457147924)))) (node (node (node (node (lf 1409392645) (lf 8560172043696106668064) (lf 1409392645) (lf 1409392645)) (lf 96718788228421268019740704) (lf 111225898279995991730552880) (lf 8412580084404233699374)) (node (lf 1261038684137005078) (lf 1712209) (lf 70927023743073) (lf 1144024264971518024)) (node (lf 6510092321) (lf 138553499295900) (lf 3195211) (lf 120956211920916)) (node (lf 105564995961000) (lf 1071983720075411622) (lf 8264979100320919928860) (lf 130855037943876))) (node (node (node (lf 122891) (lf 140750642741316) (lf 122891) (lf 122891)) (lf 97926681115943859833552900) (lf 16712114357) (lf 9371954894725486215220)) (node (lf 1946378253) (lf 16443416773) (lf 1157564759124213952) (lf 1144039658134306916)) (node (lf 125906229502117) (lf 53332555735073) (lf 3293533) (lf 140747824168986)) (node (lf 3825639449) (lf 57731139051561) (lf 8486313008707584557086) (lf 129757136912476))) (node (node (node (lf 5436088335) (lf 140753327095916) (lf 5436088335) (lf 5436088335)) (lf 128106595147973) (lf 8523833403) (lf 1116994970223247418)) (node (lf 121506572230797) (lf 14295834777) (lf 3227925) (lf 107761535320076)) (node (lf 1044936280432255140) (lf 141302345375905) (lf 3211631) (lf 114360215797796)) (node (lf 16778748058) (lf 110016382146554406048989228) (lf 1008893185466564638) (lf 87970459942926))) (node (node (lf 83418980840616371454885892) (lf 7315497029) (lf 1153060609204256988) (lf 1035933474928508992)) (node (lf 122606352326807) (lf 68725718605853) (lf 3326269) (lf 108861181181966)) (node (lf 97318524477583) (lf 130307766132901) (lf 3359103) (lf 2097280)) (node (lf 8523341883) (lf 62129856946281) (lf 8412616109902717845544) (lf 122055723565076))))) (node (node (node (node (node (lf 155655) (lf 9445669799132769419290) (lf 155655) (lf 155655)) (lf 17114341567) (lf 62129856913489) (lf 1026913081534218280)) (node (lf 7822230220957885309074) (lf 1712327) (lf 141304358756543) (lf 9372062987713613070400)) (node (lf 8191210140627843072142) (lf 105180088500219139439820828) (lf 3178821) (lf 129751902421006)) (node (lf 1071961176664227982) (lf 9003074085041039229092) (lf 8412426949922274918424) (lf 122057602613296))) (node (node (node (lf 4630814725) (lf 8707863092075386617892) (lf 4630814725) (lf 4630814725)) (lf 141300197630113) (lf 2056419) (lf 1144009971320356910)) (node (lf 85232590831888008332066826) (lf 15034097864) (lf 70926889525345) (lf 1026943867859796064)) (node (lf 1008894837821505688) (lf 69825498701855) (lf 3211601) (lf 140747421515796)) (node (lf 134152768102564) (lf 66528037642343) (lf 1116978477548830748) (lf 127556637229126))) (node (node (node (lf 10470137988) (lf 130855843250256) (lf 10470137988) (lf 10470137988)) (lf 125358554259588) (lf 16443547829) (lf 8265006138411358617658)) (node (lf 2214830093) (lf 1540278906820018198) (lf 3514795) (lf 1135043453861691504)) (node (lf 11745435815) (lf 141302345490641) (lf 3342687) (lf 114359947362336)) (node (lf 12953526453) (lf 108807751488355205487820872) (lf 8412553054010376405022) (lf 130856782774366))) (node (node (node (lf 5436219425) (lf 8191345268403510935620) (lf 5436219425) (lf 5436219425)) (lf 15638077641) (lf 70926889492573) (lf 900825486107148352)) (node (lf 990879889489084564) (lf 16711753881) (lf 3473689) (lf 127552744914956)) (node (lf 3020201997) (lf 1876069) (lf 3482023) (lf 130852890460196)) (node (lf 3959857181) (lf 16913375460) (lf 9298185920734395400222) (lf 8707601871202370748430)))) (node (node (node (node (lf 1204357) (lf 8707601881097975398432) (lf 1204357) (lf 1204357)) (lf 12819226783) (lf 62129856716849) (lf 1116985074618597416)) (node (lf 10671562903) (lf 1827015) (lf 2105473) (lf 1026930673720262728)) (node (lf 2214846489) (lf 105181121531399715324264476) (lf 3293509) (lf 87970862596116)) (node (lf 7583834161) (lf 9003074085041038983332) (lf 1026904285441196056) (lf 140749300564016))) (node (node (node (lf 11074183301) (lf 130853695766576) (lf 11074183301) (lf 11074183301)) (lf 1153027619828400288) (lf 8121131109) (lf 8265006135112823734324)) (node (lf 102265051635858) (lf 1744981) (lf 70926620958785) (lf 1144037459111051360)) (node (lf 1008911880453062808) (lf 53332690051153) (lf 3391829) (lf 107762474844186)) (node (lf 1515687) (lf 66527500754985) (lf 9372080982320913285148) (lf 120960238452816))) (node (node (node (lf 3154370575) (lf 140752253354076) (lf 3154370575) (lf 3154370575)) (lf 12027736542807803314182) (lf 1693419988130267192) (lf 9150548933142830039098)) (node (lf 6241361941) (lf 14430150857) (lf 3244301) (lf 78074720927756)) (node (lf 57727649128485) (lf 15101304993) (lf 3309929) (lf 129753110380576)) (node (lf 12953526441) (lf 1117020816129425608) (lf 8265006123018195828766) (lf 140753058660456))) (node (node (lf 10403094675) (lf 876635) (lf 141304224768221) (lf 9298167925027583557696)) (node (lf 52229017165851) (lf 6376104027) (lf 3277083) (lf 81373390077966)) (node (lf 97318390243469) (lf 57731139018789) (lf 3375481) (lf 1622086)) (node (lf 8389140525) (lf 1957999) (lf 7084333443002902364200) (lf 8560172033800502018062)))) (node (node (node (node (lf 1335443) (lf 130852622024736) (lf 1335443) (lf 1335443)) (lf 4362477601) (lf 70926084153425) (lf 8264979110216524578862)) (node (lf 1253401) (lf 1826959) (lf 70927023808625) (lf 9150620998433449492552)) (node (lf 6509830173) (lf 139103053717661) (lf 3227975) (lf 107762072190996)) (node (lf 106114751766697) (lf 1071984270166999206) (lf 8264916049926136627228) (lf 122058944790596))) (node (node (node (lf 4764917767) (lf 127556503011396) (lf 4764917767) (lf 4764917767)) (lf 55531042054213) (lf 7852564533) (lf 9371909858729212428340)) (node (lf 15944730714125) (lf 14832804037) (lf 141304359002337) (lf 9150621013826612281444)) (node (lf 88253503491431971867082756) (lf 53332689952801) (lf 3195229) (lf 122056126218266)) (node (lf 1368215) (lf 62129454227497) (lf 6862999530218191224862) (lf 140751448047696))) (node (node (node (lf 3288457229) (lf 140752387571806) (lf 3288457229) (lf 3288457229)) (lf 57729796874311) (lf 1153058410180968632) (lf 9150611983537613340730)) (node (lf 121506840682651) (lf 15101239497) (lf 3211535) (lf 90169349013516)) (node (lf 128104984289445) (lf 17248821457) (lf 3260781) (lf 96768029491236)) (node (lf 16711622825) (lf 1941613) (lf 9150449838557864919070) (lf 7231844329804901122060))) (node (node (lf 46732801187861) (lf 7315529805) (lf 1153060609606975708) (lf 9150611986836148224064)) (node (lf 105014166282395) (lf 6376087579) (lf 3457321) (lf 1163278)) (node (lf 129754184655012) (lf 128108474425541) (lf 3187075) (lf 1900648)) (node (lf 4362592303) (lf 13503584177088541573222) (lf 8412580081105698816040) (lf 8191093040436098662420)))) (node (node (node (node (lf 2483134469) (lf 8707745996286051516448) (lf 2483134469) (lf 2483134469)) (lf 106115691323553) (lf 1666398940121808978) (lf 8486367060699206123566)) (node (lf 10805780631) (lf 6510223433) (lf 70927023743041) (lf 9298185950421209350228)) (node (lf 106113677910173) (lf 138553297895580) (lf 3260747) (lf 122055723565076)) (node (lf 105564995944616) (lf 1908841) (lf 8265006121918684200988) (lf 140750642741316))) (node (node (node (lf 221195) (lf 122059079008326) (lf 221195) (lf 221195)) (lf 125358554284229) (lf 16980549861) (lf 9298185932829023305780)) (node (lf 51129237069837) (lf 14295802005) (lf 1157564758855778496) (lf 9298276031209849946212)) (node (lf 8412526040113757855906) (lf 70925010313249) (lf 3342685) (lf 1310752)) (node (lf 8120639541) (lf 66528037642313) (lf 810734801861902366) (lf 130856648556636))) (node (node (node (lf 5436219407) (lf 140753461313646) (lf 5436219407) (lf 5436219407)) (lf 128107132035271) (lf 17114833147) (lf 1135009369001164858)) (node (lf 88521223348365) (lf 16711852185) (lf 3277077) (lf 108861046964236)) (node (lf 1417261) (lf 9445746397716005126304) (lf 3244399) (lf 120957285662756)) (node (lf 4362559541) (lf 110016824881924623630434348) (lf 9150593953745941037086) (lf 8191075022739054264334))) (node (node (lf 83418980840616371656237060) (lf 5167947789) (lf 2089087) (lf 1116998268758130752)) (node (lf 105014166282383) (lf 68725987057749) (lf 3350935) (lf 114358739402766)) (node (lf 131403519221927) (lf 134705812644037) (lf 3383707) (lf 107763951239216)) (node (lf 8523341871) (lf 70926084202605) (lf 8486403086197690269736) (lf 130851816718356))))) (node (node (node (node (node (lf 286739) (lf 8560289133987883630618) (lf 286739) (lf 286739)) (lf 12819325103) (lf 62129856913457) (lf 9150611973642008690728)) (node (lf 7822230220957885309060) (lf 1827025) (lf 1153061709118554334) (lf 9372081002112122585152)) (node (lf 8191210140077751713934) (lf 105181121531399715726983196) (lf 3195205) (lf 130851414065166)) (node (lf 1450033) (lf 8707908163813707907236) (lf 7084333434206809341976) (lf 127555160834096))) (node (node (node (lf 10000375941) (lf 9445795905419894161444) (lf 10000375941) (lf 10000375941)) (lf 1153027620231119024) (lf 1859795) (lf 8264979113515059462196)) (node (lf 85232590957988797898440714) (lf 5839167571) (lf 70926889525313) (lf 9298185957018279116896)) (node (lf 8265006124671624773784) (lf 69825364418591) (lf 3244369) (lf 87971265249306)) (node (lf 134152768102548) (lf 62129454243913) (lf 1134992876326748188) (lf 129755660517446))) (node (node (node (lf 11543879812) (lf 140751448047696) (lf 11543879812) (lf 11543879812)) (lf 1630279) (lf 16443416757) (lf 864793390553235514)) (node (lf 6241394717) (lf 14430134471) (lf 3383707) (lf 1144050653250650224)) (node (lf 15503532199) (lf 141302345490593) (lf 3375457) (lf 120957017227296)) (node (lf 12416622761) (lf 108807456308923179341512744) (lf 837756399626174494) (lf 140752387571806))) (node (node (node (lf 10035389090458612383756) (lf 9445723872015111913552) (lf 10035389090458612383756) (lf 10035389090458612383756)) (lf 1044949476249747652) (lf 8658067565) (lf 8412724209487914467392)) (node (lf 990878240020267148) (lf 1117015867253227672) (lf 3490073) (lf 129751768203276)) (node (lf 7315234853) (lf 59930162520133) (lf 3359091) (lf 140748495257636)) (node (lf 8389091381) (lf 15906668716) (lf 1134993975838375966) (lf 114358739402766)))) (node (node (node (node (lf 1335429) (lf 122056528871456) (lf 1335429) (lf 1335429)) (lf 17114325167) (lf 70926084186217) (lf 1144006672785473576)) (node (lf 10671546515) (lf 1958087) (lf 70927023841401) (lf 9150611991234194735176)) (node (lf 4362346527) (lf 139103322218709) (lf 3342661) (lf 90169885884436)) (node (lf 97318524526761) (lf 1892455) (lf 9298185917435860516888) (lf 108864805060676))) (node (node (node (lf 13221666949) (lf 114362363281476) (lf 13221666949) (lf 13221666949)) (lf 565315) (lf 8121131093) (lf 864790092018352180)) (node (lf 102265185853586) (lf 51132995510293) (lf 70926084087873) (lf 9298276029010826690656)) (node (lf 2617548835) (lf 70925010329693) (lf 3490133) (lf 108861986488346)) (node (lf 1515671) (lf 57731273269289) (lf 6862945487022662680606) (lf 122059750096976))) (node (node (node (lf 9961448981879698046982) (lf 127558247841886) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 1646665) (lf 17249018089) (lf 8486511182484352008250)) (node (lf 6241361933) (lf 15101255881) (lf 3260685) (lf 81373255860236)) (node (lf 10920940896786848227366) (lf 141302345474257) (lf 3178861) (lf 130852622024736)) (node (lf 12953526425) (lf 1117020815994978472) (lf 8412580075608140677150) (lf 130857722298476))) (node (node (lf 1220629) (lf 12175328519691929403402) (lf 139105067180253) (lf 9371954901322555981888)) (node (lf 52229017165839) (lf 6241869851) (lf 3326235) (lf 84671925010446)) (node (lf 130304007577765) (lf 64328745918533) (lf 3408249) (lf 1704016)) (node (lf 3557138461) (lf 69826572574827) (lf 783718701655769128) (lf 8707745986390446866446)))) (node (node (node (node (lf 89070240841860) (lf 140748226822176) (lf 89070240841860) (lf 89070240841860)) (lf 8657575985) (lf 62129454063665) (lf 9150422825756193669166)) (node (lf 10330428900450345598996) (lf 1958031) (lf 70927023808609) (lf 1117002666804641864)) (node (lf 4362346521) (lf 138553499295956) (lf 3293511) (lf 108861583835156)) (node (lf 97318457409704) (lf 1044962122311188646) (lf 8264952078723155656732) (lf 127556503011396))) (node (node (node (lf 11208351879) (lf 129755526299716) (lf 11208351879) (lf 11208351879)) (lf 97926090784102505085681668) (lf 16980582645) (lf 1008905280094470196)) (node (lf 1946378261) (lf 16443482325) (lf 141304224751841) (lf 1117018059967430756)) (node (lf 88255274414894044227608580) (lf 70925010329633) (lf 3244381) (lf 127553684439066)) (node (lf 104465954029718) (lf 66527500738633) (lf 7084360459103108497438) (lf 122060555403356))) (node (node (node (lf 5435940877) (lf 129757942218856) (lf 5435940877) (lf 5435940877)) (lf 57729796874309) (lf 2056315) (lf 9298185936127558189114)) (node (lf 86322065875085) (lf 16711950549) (lf 3457297) (lf 1146892)) (node (lf 1044931881915957412) (lf 15101206689) (lf 3309933) (lf 107763145932836)) (node (lf 12752216218) (lf 110016824881924623630630988) (lf 9298023791147809767454) (lf 127552744914956))) (node (node (lf 83417800140907063963435012) (lf 5436448781) (lf 1153060609606910172) (lf 9298185939426093072448)) (node (lf 122606352326811) (lf 1810525) (lf 3424565) (lf 96766553096206)) (node (lf 129753983254668) (lf 130307497681093) (lf 3219847) (lf 1933420)) (node (lf 4362592287) (lf 13503521126143666995246) (lf 8486367057400671240232) (lf 9445471637450629873684)))) (node (node (node (node (lf 4630618117) (lf 8781532972581023940640) (lf 4630618117) (lf 4630618117)) (lf 141300197744817) (lf 2056437) (lf 864786793483468846)) (node (lf 10805780629) (lf 7583965257) (lf 70927023611969) (lf 1144030862041284692)) (node (lf 106113677910169) (lf 1135030266232471708) (lf 3293515) (lf 127553281785876)) (node (lf 3557072917) (lf 62129454243941) (lf 8486403079600620503068) (lf 114362497499206))) (node (node (node (lf 1155085) (lf 127556637229126) (lf 1155085) (lf 1155085)) (lf 116561655931012) (lf 16980549845) (lf 1116991671688364084)) (node (lf 6241361947) (lf 121510330671253) (lf 1157563659344150720) (lf 1117019159479058534)) (node (lf 8412490009117514285188) (lf 70925010214945) (lf 3162463) (lf 96767761055776)) (node (lf 8120705081) (lf 66528037642281) (lf 9150395795362336374814) (lf 140752253354076))) (node (node (node (lf 3288604685) (lf 8781532981377116962864) (lf 3288604685) (lf 3288604685)) (lf 14027399365) (lf 16980598971) (lf 1144016568390123578)) (node (lf 121506840682645) (lf 16711950537) (lf 3326229) (lf 114358605185036)) (node (lf 3288703013) (lf 6913040483) (lf 3285391) (lf 122056797306916)) (node (lf 4362559533) (lf 110016824868412175078228012) (lf 9298167906335885885470) (lf 8781370833098833657870))) (node (node (lf 99516339658901) (lf 7315628109) (lf 70927023726687) (lf 1135012667536048192)) (node (lf 122606218076303) (lf 53332555767837) (lf 3375425) (lf 120955809267726)) (node (lf 105015240155279) (lf 128108474179749) (lf 3473791) (lf 108863462883376)) (node (lf 12953575611) (lf 62129856946257) (lf 900812291967615016) (lf 87971265249306))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7231862355198526914592) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12819325087) (lf 70926084202577) (lf 1035920280788975656)) (node (lf 2080579607) (lf 1958097) (lf 1153061708313116862) (lf 1008916275210747976)) (node (lf 1318945) (lf 105181121531399715726917660) (lf 3227973) (lf 140747018862606)) (node (lf 4362477615) (lf 9003056068993060733092) (lf 864774698855563288) (lf 129754184122416))) (node (node (node (lf 11074117765) (lf 114361021104176) (lf 11074117765) (lf 11074117765)) (lf 1153027620231119008) (lf 137455329886418) (lf 837768494254080052)) (node (lf 86871888846994) (lf 6107603027) (lf 70926621089889) (lf 1117015860944175200)) (node (lf 1008911880453079196) (lf 12913288357932669026334) (lf 3260753) (lf 1261594)) (node (lf 134152566636692) (lf 62129454243881) (lf 1144000075715706908) (lf 130855172161606))) (node (node (node (lf 11544002701) (lf 122060555403356) (lf 11544002701) (lf 11544002701)) (lf 12027736550504451858498) (lf 2039929) (lf 9150449853951027707962)) (node (lf 1946329101) (lf 14967038103) (lf 3178765) (lf 1144052852273938544)) (node (lf 15503515811) (lf 15101305041) (lf 3514795) (lf 122056528871456)) (node (lf 12416622745) (lf 128108608659657) (lf 9150422816960100646942) (lf 129757942218856))) (node (node (node (lf 1204243) (lf 9445732879214366670928) (lf 1204243) (lf 1204243)) (lf 745549) (lf 8658067549) (lf 1008911877164236864)) (node (lf 1302559) (lf 1117010369560772760) (lf 3162395) (lf 130851279847436)) (node (lf 59926403915789) (lf 59930430971973) (lf 3506547) (lf 1441840)) (node (lf 4362510381) (lf 16913375404) (lf 1144001175227334686) (lf 127552879132686)))) (node (node (node (node (lf 1204359) (lf 127554087092256) (lf 1204359) (lf 1204359)) (lf 17114325151) (lf 62129722695761) (lf 1144008871808729132)) (node (lf 10671546503) (lf 1630351) (lf 70927023841393) (lf 9298185943824139583560)) (node (lf 6509830175) (lf 123709890928797) (lf 3162439) (lf 1212436)) (node (lf 106114751783085) (lf 61029942616135) (lf 1143997876692451352) (lf 114362363281476))) (node (node (node (lf 13221798021) (lf 120959433146436) (lf 13221798021) (lf 13221798021)) (lf 581699) (lf 8121131061) (lf 8265105214304626065460)) (node (lf 1286173) (lf 12544308438262509879316) (lf 116061638510497148122693696) (lf 9372063005305799114848)) (node (lf 1351717) (lf 53332690051105) (lf 3359063) (lf 114359544709146)) (node (lf 1564839) (lf 66528037642341) (lf 7084306415907579953182) (lf 127557308317776))) (node (node (node (lf 95668115988614) (lf 129757271130206) (lf 95668115988614) (lf 95668115988614)) (lf 44535120453701) (lf 141303956185273) (lf 1008908578629353530)) (node (lf 88521223397525) (lf 16711950551) (lf 3293453) (lf 84671790792716)) (node (lf 97318121824421) (lf 123709890896033) (lf 3195245) (lf 140748226822176)) (node (lf 16711688377) (lf 7449976939) (lf 8486367051903113101342) (lf 140753327095916))) (node (node (lf 46731190542357) (lf 5436448837) (lf 141304224653533) (lf 8486529200181396406336)) (node (lf 52228882915343) (lf 6376087635) (lf 3195173) (lf 87970459942926)) (node (lf 130304007577741) (lf 59930162274341) (lf 3449251) (lf 1802332)) (node (lf 8389042205) (lf 69826572574823) (lf 9150422822457658785832) (lf 8707908115977032499214)))) (node (node (node (node (lf 1089541) (lf 7231916398394055458848) (lf 1089541) (lf 1089541)) (lf 8657575969) (lf 70926083956785) (lf 9371783754641110941742)) (node (lf 1261038683667218452) (lf 1071978771065127054) (lf 70927023808577) (lf 1135017065582559304)) (node (lf 6509830169) (lf 123160135106716) (lf 3162443) (lf 114359142055956)) (node (lf 105564995961004) (lf 1071984270166769830) (lf 9371756723147742019612) (lf 129755526299716))) (node (node (node (lf 106507) (lf 130855037943876) (lf 106507) (lf 106507)) (lf 97926681079912863791333380) (lf 16712114389) (lf 9150593965840568942644)) (node (lf 51129237069845) (lf 14832803989) (lf 141304224751809) (lf 1135032458745348196)) (node (lf 125905424130211) (lf 70925010313297) (lf 3277149) (lf 130852219371546)) (node (lf 4362543157) (lf 66527500738601) (lf 8412526032412612132894) (lf 127558113624156))) (node (node (node (lf 3288604687) (lf 130857453863016) (lf 3288604687) (lf 3288604687)) (lf 13490512069) (lf 8389615707) (lf 9371972912422530613306)) (node (lf 121506572230805) (lf 16711852233) (lf 3195157) (lf 96766418878476)) (node (lf 1044936279962468516) (lf 17248821409) (lf 3342701) (lf 108862657576996)) (node (lf 16778772667) (lf 110016824881924623630630956) (lf 8412724190796216795166) (lf 84671925010446))) (node (node (lf 83418980732527781374738436) (lf 6241755205) (lf 1139548161054703836) (lf 9371972915721065496640)) (node (lf 88521357582479) (lf 68725718605909) (lf 3309885) (lf 107761669537806)) (node (lf 61026184060943) (lf 130307766132933) (lf 3416479) (lf 1949806)) (node (lf 8523358271) (lf 13503584177088541573166) (lf 864783494948585512) (lf 107762072190996)))) (node (node (node (node (lf 2483200005) (lf 8707908125872637149216) (lf 2483200005) (lf 2483200005)) (lf 106115288670369) (lf 2007267) (lf 9150449847353957941294)) (node (lf 12416458905) (lf 7584096337) (lf 70926889590897) (lf 1008923971792142422)) (node (lf 123708011454621) (lf 1826911) (lf 3342667) (lf 129752305074196)) (node (lf 11363716797751741415444) (lf 66527500755045) (lf 954848890426392604) (lf 120959567364166))) (node (node (node (lf 81000834017453136196747268) (lf 140750776959046) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 125357748953220) (lf 16980549813) (lf 1135006070466281524)) (node (lf 2214830101) (lf 9003002017000365523092) (lf 3227907) (lf 1135033558256975974)) (node (lf 8412526040113556504708) (lf 12987084341976450695200) (lf 3211615) (lf 107762877497376)) (node (lf 3825541145) (lf 62129453998121) (lf 9371756724247253647390) (lf 127558247841886))) (node (node (node (lf 5436088333) (lf 8781641067768174051376) (lf 5436088333) (lf 5436088333)) (lf 128107132035269) (lf 17114816699) (lf 9372062984415078187066)) (node (lf 121506840682637) (lf 15101141145) (lf 3375385) (lf 120955675049996)) (node (lf 59926672416805) (lf 15504023779) (lf 3309935) (lf 127554355527716)) (node (lf 8389140539) (lf 110016824881924623227781164) (lf 9371954882630858309662) (lf 7231862345302922264590))) (node (node (lf 117110136348821) (lf 6241755149) (lf 14093889002893577404478) (lf 1144019866925006912)) (node (lf 8191075032088930599054) (lf 68725987057693) (lf 3440961) (lf 122055320911886)) (node (lf 131403519221903) (lf 134706081079493) (lf 3277185) (lf 114361021104176)) (node (lf 12953575599) (lf 62129856946225) (lf 9150485872852442087464) (lf 114359544709146))))))
set_option maxRecDepth 524288 in
private def p14360 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11b418a4933805e24ca4a2c32b0541250e1078488926b0cdc20382a086930d2449a4397804e0e5a103c2071199157e06e855e81c30d2c070494181a60c5a070c223089a11bc25e4041804a0384020493d805205bc1bb893c927f037c488493d8082090c18983e8813f027c04d81b484db09b443c8300917b033c07a88bc92770ddc2b34939844604aa49bc223033524d62378314918f0e0446349338702239228fc0690a3d03f607e88bc8273110c09c492182be0f3c28b8920926323ac11b45178aaa145a11cc02306de08e2497c02501aa010a09cc1390345249615d8924925b09dc15684270a6e23b219dc46306760c2a471c36711c524ae13c8234923b146c29848ff80d22472213c02111fd0dfe0b7804486eb0dd41bf8426925321e413649278566249612b823c924700a41cb492186de21ca48fc4d1007d21ce1e788729217242c01f44dd89ba14ea476c32f11d92476075891b85e6028a296c3490629106e296841a918f05b400642098412231a48cc2bb0479245e01581a28ac7035c2b14915865a0c02489c377110524460b780468a9303bc2a4490f856e020a486c3510631091e1c78246921715bc11b4909888a068a059c0690166151a483c46f07cd02161c088dc81070214005808290d703c443548ff84ee23fa482c2511201240e23783e292030dac11b48ff855a08d247ec16f03f523ee2268357097923e60178381048523de1ab88f5897a12ec479c45b0911117e104845f091123c615d824289d713ac13648ef86c60f9228fc2f30a3e13b405148ed85d60c0a125c36b04a2092a475c50f0a05092e11b838f0a06143c12548b386ee0f920b5c02702d60102047c069016e028a046c1b5002b023404780149163233445848a381be011a220c02500810afe22082be913f007c09a807906c60aac121456984fa15a2435c0cf1179160611181988aff032400c803e8aef00b41214575819e158a2b9c2ad047115a6452851905f20f6a28ac2ed014b01a405243f5871e092a1bdc24b07ea0dec28a4567805a0af4121456380d602021e2c22d0789157601b88b28a93006444f45478076228a11ac22d046908e61168238846f08b411b40a580760292123c22f048d092e117824a89f70e7c43540a38076028a026c039009909261178248807f00dc01f44f989f613e2276c4fb09d9137627d84dc8a3315d428c44ef8aea13ba296c5470a5913562b184d48a8315dc2a4453d8a82160227bc54109ed14762ae857e800f15a400345138ad2144a25fc573097d146e2b9853c8837159c20d426d8a3609b228cc51904d9145e28e826c897f145c1364007897e001a471c27911c523a60688042913f00dc0598069113e00fa462c34b1189239e12b88b48abf0d2c461437b8a82157a1b9c37306f6109a472c2b304850fde23e83f691c708dc470c88707b10506159802f047904ee2348306801b0504006813a91bf22dc1ee48cf8972233c25d44e98aea13a2264c57509912376017823e8a6f14dc2ae850891b711a41ed48d986b2235e13182a291ab0cec18348d38606153e29985228a57153c2ba852289af15d426b44d98ad21362270c4e10a55234620f842308ed233e21a8476919b11740eb48cb89ce1532464c32d060d231e22f81d689a313ec26848c585660c5a461c2b7062d14ce2ba8532918321e418348bf80520df411f48bd80d6029a45dc0df00850f161e2823689d7157427548b987b622de2aa8538899f133c1ed48b5805a0af411e40f781ee03ec0da48b38502006401f84cf07b115562a0855491630d2c18c48af835a06a408248ad86820c6228fc51f04d922ae28285229153081c0ea48a785560c52452c5750a9d15ee27e85798af615e2451c2f301de028a450c11f045114162ba8504913f028c27384c68adf134427d850c89eb15bc27a40a1844e06c4050456183a615822b5c143030514be2b5852e913b116c242489b8986025a449c201044d10f621e84728ad715ec2b547af887611ca2b8c04b0ddd026604c84c3898615c23cec1c30349040602f889a81ff03fc0d881008acb10e40e4845289c315dc27044c5898a159420d44df9126137a1cac35f0729158621a845289e71e7412887ae89c7158c2b041bf8e9a017c373414d837e053404c84f30ac6138a44dc0550ddd2266077872489cb083424344c38986139244bc24f0ed51b5e02a86d6912b1b74029877e912715ec29744db8dba1b6412786da88f30d2c04e80dd025511d6284838b8aba136a1c2c479083a11d20ecc45d03b10e0e21d847708460e0a1b0c43d08ed051e0a38361072508ae1c2841f071508a611581a90451224633686ab09521aba447c1a9035e055a361c67b0d861244362488d81ba0af418b488b81be222601480428a97036c01280428443088410e81b4878b142c1e284c18982152a0b8c171004e0112443c5510a0f15a42834225835e0892442c02501c2010a441c029047d07ee014804483e707cc0fd8588872f05ac0224159828a0e5a0aac15503560562440c35f072521fe13c836707b121f6183887b899a21e62ae853690ef08b413c836f004608da43ac50b09e31504278450f8ae6143a439c3ff07b1139e2b984e6899f15542a084ce90e30da41ec42c1854a0b02088c1f502220862437c149073121b643586bd07661822435c39d0742182a434c1450725) (ReplayFast.packedGroup 6 0xfec4d243dd87f6265a1acc4650172133a18ec523114a236216dc89507ba15143b98367122e0b6c0b4801d04f608dc28684d1007e15fc057822306b204ac04e870e85b705a43c6835906ce007413d82370a1a13442858555044600fc057812b050e0b6c1e789b30f750b6e1b3887f135a0fe423087bb063a0b6c25e43dd849a23a217cc0370a16140c2868555097e13441ee82f9007d23a63c6876c91b30f3c1fe83da91ab0f3c1fe83d8912b0154379478d86b20a8a2b4c44d11e9151637988d9112913161fe84b9819a1e32241c46311a9115e39082ad0f750f4624184ba867f0ff44cb4121842202bc09042ff879e0fe443f42fd84f600741b3897485ef0d5c25c42f1889a0d5c25d40a981a602a2163c2ad05d6253a092c34b056e0c72041c09d0696037418e81250386020a0afc15f0ed9017602e8742854f0f4417884be81230b1c048415f82be093c474892082bf23a43c3815f07fa0a543c4415f91d2057c4db8787052a1e240b483cf04f6007411688e106da0d94153868b0a161434283855509a214941ed803f0542118417f80af06520c643c042a7879e041c01b82ab05fa00fc26784c7099211844ad8523054e0bdc22b82a10f0213141948545063a034c2328729119a0cfa17ec2ab006e02bc2b4852305420ca417e83170f0115a605788a50ad20f6c3c0846106960c724dbc8e902be26a602f873c91c7103c47148e980c2057e0af876c8f4b26ec474415f93521b540af824f0f4a2486147877c8f4b2704127826f136e009c4dd82930f4a0a3c3d087a70e5a24843ab49b79382093c47488bb0f4a0a3c208826f045a1e7c3d3872d079e26844db47a5849e0a3c3d249c1849e26fe146876a937b22dc1df499d87fa26724ddc00b01e20344053452b8a560a820afc9a90daa057c3b349b9851e1daa0afc775052a10444dc80270eee057c3a849b9882209bc11688e911760a4c3b8876f128a14843bb89a10e4d26de2a68994936b058423483be93670b6418b49b188d202f418348ff91fe109a4d7c42f010526a64d4876c935b09e411b888707b926ae4d486dc8407080c24349a9934e1d9a073c0e7064d269e031873a934300ec4d049a5879e0f6a4d1c3290541268617683b882bf0f3c0af499f8a1615541df451f8076147a404c36f06ce20224cec36f132d057e011836f02be23824cdc0231201266628783f4932f0f3c470499582c2236a437c23306111d264378748924300ec179822d1241264e298868c9323018c3be498f8aaa0f72275c03b05e613ac05848b98d1a11a445c498d81820ab447648cd807623324c5c36f02be0f624c4c4f30f47095412787a290df018c3c243938eda09543b9425b90de096c1c9487b90f600fa4c3c2ed01760c1a4c2c16d06f20f924c1c0b9018e1c22458c0f101a6029c054800f130222c22b7c03f0ade08d24c0c17d01f6013a4bfc2ed05d61cca4bec32b066e1f124bdc4270ade15fa4bcc7b505161e7a4bbc4030541233617984be81572334055444383fa23320d1c4430345072e20e8423070d06560ca81970396055a4bac251046d25ce1c7840108fa1b023c6c1690f1915261798548877309cc4ad409583820252125c02304950e961d283b8920b008c4824573804215ca11cc279047115fe13f857e91c309e4470823692e300a411e496f849a0a8a4b6c25107e907fe1a382a2830307fc0c0421b869e0a8a093c32d12a903ce079821b024d25ae1a08316925b09bc201890511ff22ac15043c5818224b207ec38f078902c605888fe81ab035407e48dd86fa23724b4c22f12b9259e1b1823a91e300b4478496586ee18224b1c0d311892586175830892bf00a4159823c92bb0bac25f48e3845a238a09dc32b12b614c409d49598416060a2bdc57b0901070e0e1842f887e068a0ddc42f0375245e379889580aa1db20e4c1b3030506960e481a490eb072421c81a28fdf036407f47ed842a119c25741c7838e06823f5c03107e91f8e2a783068fc3058c01f435f86be0e423efc1c503411e3623483cf099d1b5e1378427115624d2349c0590e051a36062832f02770bac13e813a8d1709ec00e82348c130984159823a8bff05f40bc809f01ef03dc09445fb88c20f522fcc353054511264ac803e837706ec224406b810601ac21c81c9122e02022b6c283050a0b222a0c0290485073622585410ad902860e680a08b2301a42a343df841e121a1ebc3d70fbe1f841b387e287af0f5c1b5836f0fdd0f5e3f683690fd50ee61dc85ff074617ea1dfc3d704d20f7a1ddc3bf0f1d04d643a8134827f04fc1dd8894809b00c402643bf84aa094c3c643bb80b61b5a1d8c3b10bf10ee61de83a70d250e961d283bb077e18221dac0b50b210ec61da83b9077e0ec430243b9876a182c1dc86b4876b0eec1e083b50c0517e62fc868d0d160edc34a468d87660ef434645f98bfa17fc1d785f88123002c004809092b70f3c25f495990f60c0a4abc0d900860c6400582078156081c053495588fa0c9a4a9c00b008507460e88156899f0a04267803e849300c4124495186aa0a8a28ac51500f20794184494f88d20c22047c2ed011d14ee29b830889f313e429d494d89da14ea4a5c2350a6e0c0a4a4c149072524960168924827f1b2c37a80610df500460048011027d130e06f8316812b10b404a84c30891232617588c8928f)) (q (ReplayFast.packedGroup 6 0x4920f6c3630a8107861c183610485062e13f898681e703cc2ca41898312062c334849b0d5d062e24c84ad0d05062625484a7092619b2079c1e103da1662055c0d9069622ec18c80f30155061e0c3818b031217aa0c3c5ed030e17da18ec0dd013a243a006c16d02a60de400642ff84c222fa160c37707c5091e0f481df0c4d09061308912846b09643d941478006051a062c0c50f19088612c88dc828f017c36d40d5844223d2001c73b0006051c44280d503f6056c3b68159057625c4126831d0edd03560a380030eda00941bf80d50ee90566012837f0ee9035611788f704e60ff40ac83390542148c290853313421a343b880d50e4d0566442876e80030f7417f8001133215320a3c76d00be1b5209ec15906be051c09e41bb805a0aec130824082270e0447840338a3a149a001c73b046a1db443283490a261d44471870f0046093c1378773071e100c125836b120a24b408b80030066142c2818509067a0ccc08984c10a1e0e2c1e1824700ea01dc0dd852f0581144e38788650eda08d41a4875110ce144c45c88650eda08d41a488670ea2144c3b4876f03f6056c18e45138a260934129895f0f29144e13987690ee622241b4816501b2235439385510aaa01a426c85290a26045c4bb4867849e23921a4c86510ce0d24471c91703f61da21a4c70f0eda093c1a483c511fd0d261a4876e917309341398769111207ec4b88883015e056c1558363052623542a988790ede23b43b8486790ca1db41a4886707fa09cc1e7876903f60a4c0ad876f11721dc218ec27307fa0ce4234831d0541219e387824f04e60ff4471876e86931db44328867069123de127876890cf093c433434990ca1db41a4826f04e6247a1a4c70f10ca23dc1a4891f8eea24f43b4434991ee21941a48047122f05bc3ba434991ee21941a485230042141411b83630eea0fb60b783e48693219405788f7046a1db41f682a1067a045c3a88021033a01ec155877506921de21f6c0d907da23fe149877087db0ccc393822f09d60fb419348f790ca1db411a88e510cf219c3b448e58df605943a846fb8df61d42471c33911fd21ee155897090cf0acc1308970846b0e5c432407b80f608d2017c02f11c90df61be860890cb1db4421c33f0da917ee1b185fa900709c449a47e185660d22193c0eb01620bcc19347bd84c21ece1bb823a8aaf247c2ab435984fa0d623d1c46313651e36234830a8ecb02e42ffc01b0fc1150e0ce863889db13b42a1455b86d217fa289c01f017e067403a43f58ab2156c2828513046e00041fa46fb80462672193c4e90a7e0c9a07ec36b01f904d64cd836b02691a5620989748d23088c1a8812a8bff059c1e783f90ab917f61d286950d220eac2fe42db85b61dd22c0c1630ea114360d5850c87271dcc379891710fe0e4a286c1a9030513ce4be87b506621ef2268c0dd12d512e613d801d089f033443d841b88ce23221c9c0510e750db617980ef12a90bbe1e7881285b70b6c14482ee83ff098c0ff42db85b60144379436584c617e219fc05f0e750bbe3b6805f05b701ac39d417f80aa1c1a0bac6fb00a21d0a035c2db051e0bbc126806b02ea1e8c279878d067d05d643f82db02fe0a3c177806b07a600f41b282230332054c1118175032d0d963d9824f0f5105fe0bf82ef049a25441c9433f8f9609443d4417f85b605f40bf836d04460d5c226829311e90be620e81a685df0b6c14a877705de05a400e83dd0ee50bbe43f82ef05f2054c2c0836c85f30b6c177829302d20be41118197007a0f4c0ba42f9879e01ac16d801d04f608b43b2836f10ee0cfc28182f910ce233443288b110050bbe16d828905de05a41b2876c87bb0f3c1b383f911c10d961e7801d11c61dca177c2db02fa0db4111829306ca0bba1b6c06b0ef10d9622788f685df088c1ab85fe854f088c0cb406b85b60a240354233934a0f72035c2db00d6210c03582a705b608cc157c28d0eed08ce12782950f4d01ae153824d091600741f5823302d201aa119c3cf05b609ec0b482af04660bbc2a689c6855f093c0b482af124225e2177c24f045a2334147879f11621cb2157c3fb079e0b6c00e829313750a9e4e1801d07f612e400e816907ba0d941b683fb079e09ec01b822d138a119428684d10a9a154415384bf0a0e0bbc495841b055d271e23284d0938b0b6c00e816907f60f3c14987b51377157c4dd4843852a210a4e1c2db13830a543bb49ad86de26b24ddc50d0e3526de1b7875092eb0cc4150494f86de0f62490c01d12410d6623184d080d70f3c3d9894f07f6119428683590696133c38b872f015e027415b806a80f714241c5807a908b0154382440d80aa1bc2035c06b05d10b6e16d824d12a2245a136c87f0ee508ce23183cf04f600dc116832d05d62574136854d046626ca1dfc9a10a990b6e4ba82db003a09ec0b483bf0ee60d9c11b80550a16155417f840d0fa20a1c422440d803a09ec3b9836708190efe0b482db003a09ec4db8367046e142c2aa83bf0fd126de4ba870093670f3c1fd83d4935f0f3c1fc83d4881b08dc2858555077f103423283be934b0dbc1b3875e860309ac180499f807e03343ad4997813a037415b89af024925d643f8916929f1eac3d8892187f612e2055c00b015523a61fd83cf0a1921fe13189508a8b0dbc4cf88768a1b119406384ce89a3) (q (ReplayFast.packedGroup 6 0x4c4012837f072e08c41158065125e152c025818d0d1e042c0cf85e28217043c08586a505be16320cfc28508410636098802506fe0e5c0c6404b826200941bf8397046208ac032892f0a96012c0c6c9a50ec20dac3e3404b849a0114144828501fe178c086810f021619d4352858d031e064c17086210762012c3f34131850a04c20a4c27910ee0524284826b1181052601189ac82630194012892f008a22141bf854b0506056c1b2833d050e0a2407f813102921ddc0c6883b109e211c400822f079e0d6413e82ed0076145a0c6c47d033e085c0c6419f81da03ac3eb418d8bd2080c2ea4149902603fc3fe87d9101a204407783fb0bc904c640a885b10721fa442c8853107e212c13b8039085d03a60ed865a80cb00944978045110a0dfc1cb854b070a0a1403281e102920d9402480ff11a20e141c1813101d20a1c1418391031a064c25b825f10da1aca0c6c5cf0096186a074c287071a0e144688383026203a40c984b70506097c27d81f481d30e0c02480ff030a0c840c6839d01d2187c02585d281d3012407f838509160a6425884b50546233c171845503e6203c08b80e90b95063630c804b0b9904c624581d9030a0a640c7818d050e16640cf81f710ea04c41088671074217da098c04901fe1d7c098880e83ef19ec3418647042207da0cfc04901fe252433c85f50cde173c1d980e9101d0526012837f110a23440f08065008a0e5c0fc818f031a067c1c1814906460a1c4a485f50cde0ecc10c432387060524108821985121f9a0fbc3ef03ed08461d3839d0be5052646883850cf619c42fb84b505460a1c14481490fce0e8433c41f983c20194442802506fe067c012837f110a23440fc8283050e0e420fcc289050e0e5c442802506fe0e0c1c28285008a24bc2a580ff0fce07e419e83d683f307d425884b7096a19dc30c85cd0ce219941f8810f0fb907d635a86730d66064c1d3860483c30194442802506fe0a14022892f072e152c0fa8383050e084423b81e1083e10fc141839104320a241eb87e703f2064c33883a30cdd08661c1804901fe08640c6834303f2203a10cc04901fe0e0c191880f0646086442b4343831e06340fc875f026303a42d785cd026216d210cc219064707e40c9832107460ebc33743218ba2012c30e421980722134424821910a908461438397110a00941bf81f507060a14022854b084608440c9828905060e440fc87e704bf00e4407884d1092215442b8219907a09f421740e981da03a440241f983f20864301839f0c0d08661db83ab0d61084622d8885004a0dfc22384b283f30ef41d183af0c0107ce2c485850b0e07cc27141f783f2116420c406580ca07d6442802506fe067e1b2838480cb01942238211110a00941bf8385033e11dc22d8428833f01942238211110a00941bf8385072e10740cf828509760a1c2448599036f06bc0d481570331067e012837f110a0d4c1c241118712202c1b5881a80cb2214012837f070a122c49781d9008a0e5c2a5806d007a04441a184770846115422d857b096a21d414282a3050e0a2412f8065033e043440681b70c720c94168862e836f0b443a38323064218ca0cfc03d00da152c0128045125e0764442837f070a122c23b842308aa116c25a828505460a1c1448283072e097c03280ff10ea061414c85bf0b6616dc0fc844d072216e41ce852e80cb03fc03281db036e06142e185c10b9210cc08c81f7043213fc27e84f50af2067c23f813107e216b40c685b080cb06dc0c2829903ea043410c81db09fe13f428084f50af21354032804b0902195c30b8433031a067c09885f0890311fc24083ef0646184c0a4864c8af7116c1088885004a0dfc259c38508530d4c25d4421851203fa1a1c1d9070a1084214841d087610d421f857b0c52194c1a1811906a619421a1c1b704220e142458185053200f425988cf0cbe0d0c0fb821909fe140427a84d5033e019409880490bde03fc0c685c700961852259c4b3050a19441438289091216644a181b10c2a171c2b6804b0afa192a2bdc43f086a1074210838503b615ec25982850c6e0a1c1448119091216644a181b10c2216f42b6804b0c6215f619087da8af708441a988ce87130d9c1b48806822307640888435087e19640ed863c82230e141a9847708b61154108838503b20e5c14284bb051221d407f81110c8218d42dd811906462032088c48b030a06dc0ed85c50cba193c0fa8111064615ea12fc47708460e0c12f83888a5f0fbc20c44e387e2106623f841909c615f2217c2eb0a5e264a0e2c1c5085d166610688f286930d8436183490cfd0d8623d83608b2b09f43d1400184a200022bfc22f119915d613988d48ae709cc46c405d80c201722a8c0611351020e15b808284b709c44a241498292096a1a0c34109850aee13b8572827709c409d402d805a027415d85748a5f08bc4ad42f784460bda293c2370a6e0c1a06dc0db02d5110606d84408a3b03444444513879e145c43944c1849a17e2256c5030a1e25b219ec02d0679129e1558316893309744af448f819221f42bf446f86921b0c1e1c34907850d8623786c306920d82237c4930936123c34043c3894a1b221a4c4a9092e0d221b0c493091a19f21a4c4a10d8d0cf612e8918866709dc4c6431d856e0d1c06bc0d7062d0c66237890c824b11e406e831d0386) (ReplayFast.packedGroup 6 0x190a0efc62503be18aa074c24701d218fa1b0c36b0dc50d260c488910d4e125c333417f82fe1ba2108c36104220d241de849f0d0512d60148926891f01a405a84e71235122639d80590df105e61468178878f016c37942b5878e018c15a443b819605ea183c271060d0eee230848886d701843c2435980c21df20bcc1790ed50aee13b82ba85cf040c44942bb857614dc18142c5855a0b120bcc29502f21db4164c73b00b21bca0fec16303f905e63b68295112a05e415fc1710da9074e455869482f70ab401083ba82f30a543b68179091e1bca0bcc76d02f2152c259417986b209141b5826502f205bc49f83e507ce072c21d8473070e088c49b8425032e0afc0bd815703a206b40e9829105920b9a0bcc76d06b209141b581790daa01542c086f10dd60e4c37b80c703f912ce44a86d486d71db444a88fd0da907f61b5827b03f9057613884670fc60cdc20982a0826b052c0ae819d026912c61d686ea80bb01744d544938e220184366435986b210be14a86f286d3018436a43598eda016439d84930936152c0b7837f085e244449f83e507ce005c1b480af01a20d8c23082910ed2093c11b84b10e661c6c1ac87b48963142443c850309ce0c1c39885910e31126e3b680550da9124e3b6848f80b61d9a22ac0cb042a119c46484f908a9122613f8960888b069c2228471063504de0768898800b135c2778004811b04dc046448381ba0af41a5831683ef033438c40bb818602ec0fb446b88d614b2240c08505a623e206bc2ed1361020e15b80d701050f461b1810a81f30d5c49c409b80d202d403c4091813603e40484207840e0c340058242843b0d1410e83d088ff088c1ab856888ef0ddc481446f81a205aa231c2eb0dfd0da6138826f0f210c063aa83690f2d04c619c873a800b007c065815d033a00140ae819d113d020e0988083115e265a0afc6f302be1da20e6c4690602073217cc2f90909116637580030e21084e10982170f150316234802912e208fc155836311be031212fc16504bd11560ae819d08ce07c2225c255120110fe0b38436887302d4392443784e6103c438414988d205940a442e985d60bfa0a4c149053e151215ac6ef00b61cf203ec1a710ea01f415a82e8886b137403c4303855a0c0a183c2eb06560c1a07ec02301f910ce175832b077510be0b788b2885b220c169854087b711a4139852b07b510a6222879c830302dc1ac4097812e06021d8c689040619821cac3b1072a067a036c01900da00fa210c7c902961d8a20cc6930e950fc63d6824f0f41089611c888704490fbe0b0874a878f0f1c39e41fd803a242a0ebc1fd03ad0f5e3f28177104d0f1e02c86f4829b088c47d408b81160cea08ac115011205321e1c1a509790b1e06582c686f309f41bc43bd89360f0a1ccc0190731042e00e810a854b070415243a3886a0e8a09dc2eb027501ee010807a826b008c09a43bb84ee252a163c27d058d0ece13f848e818b09f4062439982d223a21b8c27d0905089613c898a839b09f44ca4145839a0dc204bc1ab044901c60dc8071012d04ce0a28398800b00140994099811202621d7c3cf134a23821d6c0b504ee00841ac43a98566095c11d40f381e6164a1d3c03112d90e9602a86fc858b09dc29d82ba8553002c16282a8874712dc0e743a1928202cc396439d851e0992184c27d12e2220c1558363137a0c221c8c1c111360a92158c3c706bd0a96216844a812f0a9404b84e105610e3621b81ce8713198c34b81df0c91030e03680af0e120e2439780c3071a0d3c46143898712017c392438987120e360668730871301b42af8708870b1a9c35484a10ccd01b6036898281fb052c07e437386e61822081c1ad0352040a1c1c245071e0d7c35e437985d6118c48a435980d20bb415684270a061424273838b10f214521a1c27707ce0f9423083630a4d01f603e81c6867708040814323855a0c0c29a850711de0aea190c27909d50c3e155896685ff09c446982a0841709ec12541cf839e114a046c20b01190bee187835a834b10e40d240978112025a161c089054a01c416184df012d0b8e44e83e684bf11a42b941ed855607b2113c35504330974151421186c211bc34241f388fa0cd42ef417383f60bfc0b94101820207ca0fcc59f0b420bec2d2417982f226241dd405d8aa201743bf40c381861ff20fbc73101721b7a0fac6fd00b61eaa0eac1d5093e12342d3417587261f52080c10102e907ce36586dd00b21b420f0c379079907562d285a9092616aa0cfc19f0bfa0e941d483c10c0d067e2fe83a50d7a0eb4305417993121e5201ac03502f2013a0c7c25b0606093443d4027804e010a0acc27d067504c615b84d08223009c45d410b84f608da04ac75b0f6e052c3c04045910a01140ac84690edd012e0d681b1044d01160258045026200941bf8397067a01fa043c0870cd604342ee40878232043c2ea407f8f2e1e541b4875480cb044440c404b809601140988025110a0dfc19e882f106a09f4032855310f21a34142883080cb20cc4d78287106d012e2a5873a808b152c1cb802506fe04c4025818d046208ac0328043125e011408585e303aa19540cf818f0d6e19d403f81db0c7501fe036807f00fa21d434d858d0d76021c254809483ab0754102819f8c420a242b8418d84622024088881e821724bc2a5819e8097)))) (q (q (ReplayFast.packedGroup 6 0xb5416e897080bf01040bc8417080e1e22020c3310066122c0bc81050082025c084805f0d5611f408f405f806604140bc805e821325941ad405f880e047a020c105066200cc2458179021a04e423e80d906b6120402f889d08da0c442d38109038619040f18040821305e4245889d0cfe085c39d405f87ce05bc08080030e76017c0844139820a00cc0bc811f91fa06fa086c179070504161988033091605e40f5847d080e04141bb80970d5604e4086893b08e20c4418685a7040e23e40ec81a70cba078c320410d827205e42458033012e0ddc24087bd04c206ec15c82d5087a0f3445981a708ba064c320865d03b619fa082c1eb080e11f4198817901b20d2c0f5847d080e05e4245833101b2041444e8033083e1204086811f0386169c32081e308861972086c47d080e122c08686c5046205e41e9867f037a06dc35c81450d8225244348198828b10ac1ae839f028906de203847d07c20712086c5610746066c1f0811c820b122c0bc810504060b8c191816d0219068e1c081a2820b1b1c019848b090201c4108821f023e04140f78641034624242bb81a080e308c42b282e105aa0b3c320858f0d3a1a84218807081b3122c3558203113a03620c6c3230aca0b8416a82cf0c82163c34e818d0d4104ce0198377091605e420f87bd04c20b541e583cd051e04ca09cc2c10065047616a82dd0475043624581790422121c27281b681d7122c1c280d98646091a054c8450dcd025e44e82c0806700cc3b84089806602243d6404183ae1972019c76d0082018c019873a808300cc2458179021a010439d809708fa08a4109867f090e117c44e82e303520f8c09c81ca808302a4198803302f203ac044816f0082011c06c828f0e761ddc23e80030e2a0c9c3964109851e1b6a044c0890da903ae08680a90066122c0bc81d302de0104171811d08fa1cec10b81c10cfe03ac07680a10b1e04242d380d90dd9074e01981008397085c0f241c18bce0b9c33f410d82f2101c3bb40a981120cc4019848b02f20d6c05481c103961cec086878883970cc4245873b021a0cc4373816f06fe011c01280af05f10706198848b0382205c42e847d0426079a0e0c331091607043cc810d88fa1aac0f38487041e04342ec41c1891620743e9847d02de0b8c355411d81321d32054c033011205e420380a90f12101c409829d0dce1eec1bf83c5004a1c82054c4070f31026602c8704811300cc19f408380be1bba019c0330ee101be0b781d480671db40f5847d02f20cc4203806f00660d2c041403380de07ac203848b02f200cc243845f040622740d480610daa152c0b881a10919020e245821503cd00ce3b4806f03d6020c23e8331080e09bc355828f020e0184019854b02e20224127869905be0b7416982cd04ca163c362869d0d420e6c0e08099054902263cf871508aa1d5a019c33109b61b7c3f6803304b501be3b3876903a604bc0f584070106122c0bc806f08be080c242889d09ca0f5c0cc828f03960f2444b838880df020c0e98769004609bc08e812f03d6101c198847d0d5601bc36a891102de02a2037c3310d5609bc2c0828f112e25d434c852305be0b7416982cd0992163c362869d0d4200fc03780890721074e0bc839d057e1d4c24586d3122205bc17181d2857f0e7415f43d7913a0f8a1cec7690ea21d9c0b68985003a09d40f5840708fa020c24581790ee609544ba85230a0a08dc1b183e9113a0e7434c433780c21b9a0f5c1790eed025e0bc882a81070cdc3d6833701060fac0f5840908fa0f5c2458179042a107427280970cfd107631182030c390fae2118337878e07ae041876683cf1aac10186668107020c49f89110a9605bc05781e70f1e1eb43d5871705d60cb40ea41e78106122c0bc816f05c624442a5893f069207ac3b8848b02f205bc1718911015e152c49f83490662079c198816f05f31eec39082eb03a907ae19b87930f32079e203847d0d56183c08f819b0cfe1f7c0f3864083a70cc43b1840708fa1aac054c60f023e19fc0e281eb0d8d020e05486dd01520fac0e986e102f20d24373808308fa101c198848b0d9a0d2c0ce86ab05f218d20e9c0a906921b4a054c3eb069222540e987590f5a1f942458349084611f405480838696020a054c27b0e2e058c0bc819d018e152420e848708be083c05487fe883b1ffc069841c884705e43d8441d888a165a0e9c8950f1d0716307819b038a19fa08ec25503a60472209c01b02c6113a1f5c4130dba104c3d687ab08261e3c1a483eb0eb1104e20986d4838b079c0e2864088270d2402a86f10dee1bfc37e83eb82c612e21cac17906460e1416a82dd04790d260b88394864b1aac2ec83250d3d06260c4834907d612ac24e86c487d70d240c4867f092a19ea1cac4b30ed90cde19b833110c50e0e20984070f91041608285a28647121c24281a9083a114a181c277060502ee01e80ba83ef031c0fb42c387360e520c0c021030107a613d81e881af09f406b411d84de112a045c11d0115075613b832283730fac1c1418d83720b0a082c44703a901960c68064802b0054082441f883e108c239448d842a07921b5c6a706d61aa21dec021003a1b321c2c6ab0d521244333436b891a1aaa0f2c6450c5a079433e4247870a091c35684a90cd5091e25284a3093e19a20f4c01d0add077e0ef81e903ca) (q (ReplayFast.packedGroup 6 0x94c3bc86950b0200b200dc2990eea0a4c23b877100821de2008c7770ede12cc14980110ed61b5400d896309060f3c1fe82730ea200bc1b1816913060f642ae854d0e1215fc38d401b92c60f3c00d40118ede12cc149876b0daa00441be87508023258c008402d8a461324036401b808e00b400d404784e61cd40618152805b09cc023401b84e61ccc01687be8023059c00d83cf07fa004406184cf08c211940a6873880230f3c1398011008f15fc26387648023059c00d83cf07fa09cc3b280b90022132c267871b09b211842328069033a1f1403c8351114d010e02a8702805b02e40a94011916a0934008400d801a001c25a876e801b0a34003876f005a003414780830da9003600686d511ce210c12b814112c6260c021828f0dd61c1438087030ab61bc2021c28f01b21bac382870307321c1a016c299000e1dbc024802d0202015400686e4806f01a407780a309da0db2016c0490532001c3b7810100aa00b44b186e305161b8437383cf11ce1b34367806904ae05043698165016a10dc4658546805b0a2c37086e711ce1b3412c82210da6249c15980d9118a0d2c15483150dd201f41b9845b066211f42a1401184e600442aa852913462232008c0dd057a159c2fd831a801b0acc49383a906960aa4159894706e9001e3b382990ed2003400380110ed600b400189c0805b0a5428e8029008602bc0fd815b11fa1dd43bb83fd05260252008c007052a1dac00382990022000c0df40118ed6001c00886d5045e00b43bb829305ea02ec01b877502761dc2016c6d505260bd405d80470eee00b43a8404782da021447c811305b20b4c07280f9024604ac27988a9085203ca016c771065609c42ff805d099a13243bc872710f2148c0c5815d08c205343b940118ed608bc00382f50daa0a4c008816910d607dc02340118eea001c14980f1005a05b4042838111f2044c16c82d3025210a446380110322013a016c02d06561dc2016c77105d61604078875100ba00b43bc80710e1e088c1ab845f0766077c0e3812880e30bac3a8870f00ba0ecc3bc846105ed011e23480470f861c84175832b0765011e01b813b00e21312003c6f30132001c19582910ee1001e14c809902f212cc3b58923016e016439d854b0eea11a401880390052010c05781fb02b608bc39387510e1e0bb406b801f033a01a408485390a6214d4003804709e213dc28784d9025a103c0f8824900ea045444f40b78a3a0b2204cc4b301321dac117892311fa1dd43bb8727016e1d4204cc4b304e20a6428e873b0262058c04c805911fa248c0fd892f0e061164378815b07fa0f3c023824d0189058e28e848882bb094c4bb400d8ed20a3c1578271001a00a447e81fb0086056c057815d08320f3c1fe81630dde11a419c80c5049a047a0b1c0590e75057628e877507fa0a2c04ac771065625fc138809506c61dd42ba85530aaa21e4294818e82a7006c0b38557087d003649282710daa01543758019098a1c0c0a98403053e1c0414584630019054e02a815305161bfa0a9c0550dd60a64080832b05d6095c04286f1033a01740b1817f0766088c1ab8461078618d2006c2f503ee096411a800d0b020aac22440e3911e15aa05bc3bf04bd023e05b808e808f11a40658165023d00960b7837f008e0094071400d82a607840d2800c828b11a413b836f04720514285826b131d051613b853b047104e619582e881fb05dc07e8031071e09a41bd40fd84a203f2099c24f0dad047e13983db04d61f8c150408f81de023c4a68306823b11f42d3411b86560bac127817a821b094421388eb0fd50426126829d061104161e7822481d70b1c29b842681d3032c16240d9924e0acc15482b308d60dca04bc88b134d025644185410556093417f408b936a07b40e6407384b6153c183407180321c6a02fc08b0ce1017613f8412808300cc24581790082017c02e889d012e01c404a8109027e11f4099893b08e20c4418684930b4e23e434e8073034e1902038c033012e05e4245805d113a017c0208070812f010402e809701b2122c019805d012e0254020836108fa05e444e805f0902055430680e90d8a0eac1db83c10d821ae434c825706bd03a623e848b031a0474122835f12e5036601980950219025e0bc848b00ba227402f8041066200cc04b802903f622241f0824311060b5c0c4822902360b2c192409782f20cc402f80d908fa01040844095885a0f840fd405d80660b0402e407186621aac23e82410211017602f8041066200cc2458179012e11f406c805d00522224450807106b60bec4af89270a820ac439d8213132219e41c7874880e3122c0198889114200a40b881791116152c1ca8211090e117c0d481a1091a03a433e84671051017602e817901b20d2c0bc80d90066122c240807102aa03ac10186c70c1a119c04a40eb827e0d8424581790422121c1eb81af051e220407581b9071e19e425086be81d70d6436d4071864601c43634097808205e404b873b00c61e2204bc3310082017c019848b02f20434014888b02e2222405780eb1142055404b8211090e117c27281af03520f8c0d18881023e0a3c09c82c3049a0414198885f05d6057209cc48d10c1047e108845f052e123412b819f10c103ae24580d901d611ec08d836b064a0e34168823c821b05e4084c3370f1104162108186812f) (ReplayFast.packedGroup 6 0x271a017c3ff0209009e013802e8007000c38b404780061ec2021c0030ed90106001882c8077000c420403580061eaa019c0030e8500be0018820805b066c07181968037000c36e401586ce09e41fa401388ea026a008c165055a032c0a2400783620722002c5d907be1aaa001c0030ed2000c00380610daa000c00380970ede001419588ff005900160018007012e1dbc00180070022001420883d3030a09cc0b9877304a60a842918533114a022a008c0110006001c031873b1112034405781fb02b6025c00284110f3e1cb423482ed0212047a008c003000e061414c828f051604fc0018007030a00bc0028003000e104414c805b03ea07ec44486ff02b602bc1758469021201ca002c7750006001c14c81790036018c02d873b002205c401a8033002600543b786f30052152c00180070ea21dcc387825302960014291825b11fd00d600180070022025c3b440338022090400a401b80361daa017c88b056900b600183c7000d005600187688027000c003840b082a1f22004c34b01ba11e415b809d024a00ac04081230ac6004c10080148007000c02d80090532000c0c2823102bd002614c81790eee000c02d86f3002200b400180630e760a64118829300660022016c02d005e004400187a5078d00be016801102e2000c2a5805b005e093c3b780430022152c001840b02e200bc3b78293049e09bc38784270a0e149412d81810e6500be00d879f0e5a1d5c38a8035008e0bb4011819d055a01a414d8435060500b64d38002801300243bc401b80060a3c1e3401186d2000a004c0df0631000e3b3800900221cec02c86f3052a0a64001401180121cec02c828f0de5003e1b782ba80131d9c0038009005a003c05588b1002222c40698319053208c400d400f80121d9c01788a302b6037c0b5802d000e01041278771001e1c9c03882f3007609bc11689b7079e145c2ba400f801e1d9a020c0070ece0024016802f0082221406f816b127e1dc439380070eea1bcc077875110ee140c247870e8083228c0ad80df02d624fc14a8041049e015402e804f051e1cb2027c93f00761dd4179804e80bb0a3c3d3404f81be05ac137822d07fa0f3c1dc854d009e0a3c3ab405585320a3c1f840418eea1bec3bb402f805a00243b380070daa010412a806b0eea0a64017404180aa0a6402e82db0692010202ec06b053201743a8877500da019c393406d853207aa033c98502da0a640bc805504de08c4033877308060d2c48387710e1e1de4179833108fa25d4291828f099213a4132806d014a07741d84067930a05b40bc80dd00560a3c09e82650b3a1dcc1c7876a80bb015403581fd0eea00be017877280ab02e4061402f84620384017404f82ca253a020c39303fa1032016c009000e013c01688a31176037c1a0829102b622b400b82ab08c201043bb892b110e15ca027c0090ece00b4007c93f0ee9002600780090ece001c02a804f0ede11bc3ba854b0ee20bac3a8836f08d203a4387404f8ede1dd4027854b0e4e011c234805d0eee0a543b884690de6023c387404f80ea013c03340758e4e036c05e81490ea1019e38480eb0e650156007805501a203d44a980a680ab0024003800f0ede1dd402a8067049e01c64df877680cf11a4033804700ba1c9a033c24f08d208b4220815b0ae60a2c2a689a10e5901761e783fd04de08b417689a10a9a14c443783d480ab152c393804f875a1c3a023c0bd01961c22021c4b10dd9004636a806b0085003e36a8009000e1d9c0358774801b05942a240098ece001c007801106fe0024118817102de0a640bc800d053200cc3bc400d844624dc0cb8143001a14340c18157041a0bc2006c3570446260404f800d01ed00460078767000e1dbc0088041849e0a2c3b5401186fe0a4c48880d102e2152c0b7829902f2024400880410e6e0eb439040418ef21b5c38740358e5a0eb438a4011844624dc0cb850d028606d40ab844d0439003e00387670daa003c0088894803702240bf4011849e26e2007c29902f209bc0088047001e00d436f86e70dc20cac175843b0d9a033c175832b013a03e43748803080e11f429185290a4214cc29e851b01ce006a01ac3a507260a640bc80cd00aa02a437f840306560bac020813900e610ec0bf82ab08c21bac1ab80cf03f1003e0238011051e21ac1de800f0dbe1b8436686db0196046a007c76f10d607dc14c8179001e1f0c22b8432801f0a3c007803500821de201ac7a10e3604cc3e2400f81e200d411183570252027c4c0817d001e065c0cc80ad02da074410482f0808f004414c817904de22f407a83bd052602a444a86df0d9a109c06582ad0dae1424374838b04460d14094809300f601dc0ce80670da602b40b6819b032e050c102809e8023004436a404188ce101c03940118ede2254016829902f21ddc1188299002200be044877880231c9c1ab829902f208c41d6870f0ee20044195828f0ee609942018686805b1b5402a82930de5006e233841b024212ba008c22308fe0d5c04e80fb025100360d581ad06ae114406a40078ece1da4003800d0ede0044445873b00360164217401b91160a6400d80038ed6000c3bb401b91160b22008c011052a12ca008c00d053212cc008873b028e06fa008c007001a00443b784b30ed61b5400d84830eea24cc149877112c609d438787730fc2))) (q (ReplayFast.packedGroup 6 0xc7c02480ed0426015c3c58347066a02fc2e587ef0b35003e00e804303fe009c00e8043000a0c7c02483470932255c07f802b1072003c39f402b81021e62007c0ed0102003a014c00b06de09e40148316804f007400280431146056c45d80170222222c04a8769069e25bc013402985560f644438238804f002c1ee887f001602043e587c904661e52012c72500fa147a00ac02f004d001624d800700321b7c00281ff0006014414185f900160064126825d0dc61b6c36c87eb04f200841b38930800b020400c86e7068e001446b803f08fa002c1fd83cf00321b8c36882830db60e3c1f98015007a1b62002c0190dd203b41a3831f001602041fd847d066a0012007c335063e07cc101889d0646172c04384a10bb5000e00c86cd001e000c1cb871080071c340148003004a12643fb400f800600a403c81070222003c3864029800e1c62012c025068e235c141800b04f2018c38a824b0e39009604087fa801f0204390800f001612641a3870b0e26037c253802e801f0064366400b8102003c083801d0eea010c018800b025e01240128083001d00961a388d7110a12640b78911120e0f9c1f2802d08e20c4c0e780a1070e0b94212804b0ad9003e39d8031003a1dd4021800b012a0d1c24c88d7050624fc3b3876b0ed21dcc202800e803b001c3b74011800e01b2007c25101f9002e3a8803102e200c41cb80070f721e1c0888088800f010c0188061008a0e5c003870d0016001c018804300c20e5c04a80550182003c12e88fd050a25c42fc88230556209419780ed08ce007448e8058801f002c00380310086018402a8397050a1d5406083970eba1d84175832f00dd002e0218285012a0f3c13e80070062010c0308397008a015401c800b0fe603b400787f1045a25744c9400f84ba17e402987f4801702541e7827d0062010c02a800b065e003c12e81fb02b60312007c007006201841cb8095007200ac3aa400b800e00c403083970eb9001e0218031012a01540058007005209741428971047e22242fc82ab06c602bc007805b10a5001e008800b000e010c14287c08023002c02182850f26010c0188061050a002c02280110ff1008e351810f0232023c02f85e080170154197804300620254005825d03f6056c007827d079e0312007c0070ee9002e02a80ed000e010c0188061008a025401c800b05d61c7c389827d079e0dbc11680230a3212fc29f8503003a08dc26087228017015419782eb000e00c40218061072e0254060800b06a617e41b2824d045605ec02e87948017002c02a80c1065e0bac00387cf001e1e6a005c055018203b41758007012a007429f853306660dc43cb4007806201840b783e7006e010c01880610102015408382f500920dfc005816f050a0e5c0168443004a001c0ca81b300cd001e142800700cf0cec0564037808600c4030837f001605bc142808100aa041c17a804904c60d9415183ed07ce0ca4033806b05d601840188043122202bc02280950ef21c9c01b870e80d71ebc22e80ad0206224c0cb819b02862562033c043050a1dc202dc05b02b1018604180558e76015401880430506152c1aa80810eee08643b4876b021a1c3a02ac73b04da010a029c0530a360072029c5310a9a1654187837880a3006404086e6807f0064374403180321b52015c2eb04ee08b41e78929058d006602182850031007617581268033010c00c82830ed5002600482830e81006600c801d006200ac3cb833d0e3d00ae018803f067a01dc018803f067a1e4c015804900a200243c84051867a0f3c140803912d2153443f80610f2900fe0188019007e1c4a01ec25d043500c60158049003a0e4c03382db00a90076035876900a21cec029803d0092007443f8174803b01d4018802b0092082c4b682510a221324282810b06c61d9c13d801d00120f940ad816d133d01d603580310056006438980530e220144385895110fe093438e820b0fd61c34288816d0a0a0f441f2406b80320cf401fc25d12a201d2015c08100d600fc00c80490f861c84023833d0f32007402980510f121d344a8887f013a0d54004824d0f921eec17580cd03fa1d8c015816d07ca0d0c19687d1044624dc1538129029e0544046406b8102011c00c8721067a1e6402980510f1201ac3a6401980a21cec03d80190ed101ee1138042807f02043e6401980f60b6c02180c706aa0a0c1428099012e09ec00c809b0556027c2638503007e042c0ad88ee813f01241c9809509ce143c3f587a107421e7a04dc283050a0264024809707260254040868b03d2140c0ad84e70a1e1fac3d0879f0166241c39687a905c6034c200811c8133012404b8393012a0ab4064897b084e056c28185090a1e21e43f58043050a0a0c1f383bb0f41025e12689510085019e03382fc812b02043bb409387fe0fe43c2409185660d02006c2510019023e35181170b15022e39682510e69022602b874a810b0a14021408380ae1d9a040c287008501f605f843880f7014c3b3407980ae1c2a019c057006501de028873e80eb0144385406d80da1e02039c18502aa08ac3ca83010e561c4c0a583b480e3015c3c4406d80a61b7a034c8850069019e01884ac802b094400a406380621c52030c27f079e0fe40b488da80bb1e5c18083f90d45016e45b859480b30c2c133830480ab014c3c3404f87de) (q (ReplayFast.packedGroup 5 0x64142801a8007000c002800900160244020400b8012003a001c005050a003400280030016003c06f834105560052007c03300050036040804700130a14002c00101021f0c007849900021e4c001800b02c200340028008801b003c1a3800300160ffc1e7800101be0444014875c800b015c001c003000202143c14003810a00c400e80010016003400182ab056e0acc0088397006e1e4c38d8733000a1d72006c085003a00040ff803a8007021400e800100060d1c01d40038062007404280030002002c18a8461002212641cb82830f7e1e4c3ae87a107f20032008c085001f000401d400980021d1a002c19d003e004c11c4003800202044288081050a011a000c003000e00d400088850009000e0028001110a001400080450006001c3c04005800e006436f800109360cf40058081003200e418e83470db21b9c367822d04f20f3c17985190a220a0c36d83a711ae1b8a001c0010032000c19e801b067a001c0344003830a000418f800b0102006401c804900060014008831d0db21b9c367822d04f20f3c0bb80ef05e6146402b84d3009a0022002c49b0007000c000854b000e015c3a24003910a0006002801d000200dc0214001800a010c00e84990042003c00080031176228c088828306ca005c0ad800b01021cac39b808b01260eba001c0010e4a015c00080210e5100060028043003a1264010800f0006002c04082f30002008c3c4877b0e7a0f3c11683208047000c0028043003a003c01082f3000203bc24c800b00460f3c02b80250e7d008e001800500860074007802105e6000404080710e99000624c800b01020f4c451811101be0a0c1b2815b0002009c13c80230f921d8c3d382510269009e03987548047002c01c822d04f226942894001801602043c4877b0efa00043c2402180860074007834d000a0a8c12683970006002c1e9849911ae008c013872500ca1cfc13c8021046e140c27380b50b21009e06f869105b2130a011c0050086007424c800b07a60e5c007834d11ae08ac18f8027005601fc005804900460fe43ca4027800a010c00e849900160f4c1cb800f069a235c11582a3049a000c18f8081009209e401089a5046e008c28184e701621cd41fc8736801f00740218005063e002c1e98049004e003c118802d072e00dc07f8137005e0d1c46b89a50456175c08c81170b9a02842c14037868e255a017c027001602041778027026e000c007800b004b09e41168024805b00bc01680270e7900be016800b005e0f3c0078279004e0f4c1ff8177006e0fdc2ac88a5009d00de01680270e9d00be0168081004e204a016c027003a001411480430006) (ReplayFast.packedGroup 0 0x2182890de6001c001801100020a143da40038006000400c86e10006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14360 : (runProg 6 (evenMask 217) (s14360,get4 s14360 0) p14360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h68 h85 h94 h102 h103 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z5977 u4 4) u21 21) u68 68) u85 85)
  have u89 := (R (R (R (R Z5978 u4 4) u21 21) u68 68) u85 85)
  have u59 := (R (R (R (R Z5979 u4 4) u21 21) u68 68) u85 85)
  have u123 := (R (R (R (R Z5980 u4 4) u21 21) u68 68) u85 85)
  have good : Claims4 f s14360 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7327 u21 21) u85 85),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z1585 91),Z2864,Z5403⟩,⟨Z507,(R u37 Z1915 37),(R Z3234 u59 59),Z5750⟩,⟨Z774,Z2350,Z3617,(R (R Z6744 u4 4) u68 68)⟩,⟨Z1199,Z2586,Z3891,(R (R Z6823 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7493 u21 21) u85 85),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1650,(R u121 Z2933 121),Z5575⟩,⟨(R Z612 u68 68),(R Z2032 u39 39),Z3277,(R Z5834 u120 120)⟩,⟨(R Z824 u72 72),Z2389,Z3689,(R (R Z6762 u4 4) u68 68)⟩,⟨(R (R Z1354 u89 89) u94 94),Z2651,(R Z5174 u120 120),(R (R Z6851 u4 4) u68 68)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z7607 u21 21) u85 85),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R Z1762 u97 97),(R u121 Z2980 121),(R Z5649 u120 120)⟩,⟨Z684,(R (R Z2193 u44 44) u59 59),Z3326,(R Z5865 u120 120)⟩,⟨Z935,Z2465,Z3756,(R (R Z6784 u4 4) u68 68)⟩,⟨(R u27 Z1404 27),Z2667,Z5251,(R (R Z6875 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z369 8),Z7683,(R u8 Z369 8),(R u8 Z369 8)⟩,(R u108 Z1858 108),Z3158,Z5710⟩,⟨Z715,(R u108 Z2268 108),Z3433,(R (R Z6726 u4 4) u68 68)⟩,⟨(R u30 Z1110 30),(R u121 Z2529 121),Z3829,(R (R Z6803 u4 4) u68 68)⟩,⟨(R u30 Z1505 30),Z2797,(R Z5299 u120 120),Z7091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z7407,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z1592 91),Z2868,Z5409⟩,⟨(R u27 Z522 27),(R u103 (R u101 Z1988 101) 103),(R Z3263 u123 123),Z5773⟩,⟨Z778,Z2354,Z3637,(R (R Z6748 u4 4) u68 68)⟩,⟨(R u8 Z1211 8),Z2592,Z5011,(R (R Z6827 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7572 u21 21) u85 85),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1656 u94 94),Z2946,Z5595⟩,⟨(R (R Z668 u69 69) u109 109),(R (R Z2112 u97 97) u109 109),Z3282,(R Z5848 u120 120)⟩,⟨(R Z828 u72 72),Z2435,Z3694,(R (R Z6767 u4 4) u68 68)⟩,⟨(R u91 Z1379 91),Z2655,Z5190,(R (R Z6855 u4 4) u68 68)⟩⟩,⟨⟨⟨Z300,(R (R Z7619 u21 21) u85 85),Z300,Z300⟩,(R Z1787 u39 39),(R (R Z3075 u44 44) u59 59),(R Z5668 u120 120)⟩,⟨Z689,(R Z2222 u123 123),Z3373,Z5872⟩,⟨(R u91 Z980 91),(R u108 Z2473 108),Z3776,(R (R Z6789 u4 4) u68 68)⟩,⟨(R u91 Z1424 91),Z2689,Z5257,(R (R Z6879 u4 4) u68 68)⟩⟩,⟨⟨(R u1 Z411 1),(R u37 Z1876 37),(R u30 Z3178 30),Z5735⟩,⟨Z726,(R u108 Z2275 108),Z3443,(R (R Z6730 u4 4) u68 68)⟩,⟨(R u30 Z1115 30),Z2554,Z3854,(R (R (R (R Z6808 u4 4) u21 21) u68 68) u85 85)⟩,⟨(R u30 Z1513 30),(R (R Z2805 u102 102) u120 120),Z5312,(R (R Z7106 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7420 u21 21) u85 85),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1606,Z2875,Z5518⟩,⟨Z560,(R u103 (R u101 Z1998 101) 103),Z3268,(R Z5779 u120 120)⟩,⟨Z787,Z2371,Z3644,(R (R Z6752 u4 4) u68 68)⟩,⟨Z1232,(R Z2641 u123 123),Z5082,(R (R Z6842 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7592 u21 21) u85 85),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1712,(R u57 Z2953 57),Z5629⟩,⟨Z672,(R Z2141 u44 44),Z3291,(R Z5853 u120 120)⟩,⟨Z898,Z2443,Z3742,(R (R Z6773 u4 4) u68 68)⟩,⟨(R u91 Z1388 91),Z2659,Z5223,(R (R Z6861 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z355 8),(R (R Z7625 u21 21) u85 85),(R u8 Z355 8),(R u8 Z355 8)⟩,Z1821,(R u108 Z3097 108),Z5690⟩,⟨Z699,(R u108 Z2257 108),Z3380,(R (R Z6716 u4 4) u68 68)⟩,⟨Z1026,Z2477,Z3813,(R (R (R (R Z6793 u4 4) u21 21) u68 68) u85 85)⟩,⟨(R u91 Z1428 91),(R u37 Z2714 37),(R Z5264 u120 120),(R (R Z6883 u4 4) u68 68)⟩⟩,⟨⟨Z475,(R u37 Z1907 37),Z3201,(R Z5739 u120 120)⟩,⟨Z752,(R u37 Z2290 37),Z3495,(R (R Z6734 u4 4) u68 68)⟩,⟨Z1140,Z2562,Z3863,(R (R (R (R Z6813 u4 4) u21 21) u68 68) u85 85)⟩,⟨(R u30 Z1526 30),Z2815,Z5362,Z7205⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z7449,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1631,Z2884,Z5536⟩,⟨(R (R Z590 u4 4) u44 44),Z2011,Z3272,(R Z5785 u120 120)⟩,⟨(R u8 Z797 8),(R (R Z2379 u102 102) u109 109),Z3663,(R (R Z6758 u4 4) u68 68)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z2646 u123 123),Z5131,(R (R Z6846 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z7596 u21 21) u85 85),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1737,(R u121 Z2976 121),Z5637⟩,⟨(R u30 Z679 30),(R u108 Z2157 108),(R Z3314 u120 120),(R Z5859 u120 120)⟩,⟨Z927,Z2450,Z3747,(R (R Z6778 u4 4) u68 68)⟩,⟨(R u27 Z1397 27),Z2663,Z5242,(R (R Z6871 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z362 8),(R (R Z7631 u21 21) u85 85),(R u8 Z362 8),(R u8 Z362 8)⟩,Z1847,(R u57 Z3118 57),(R Z5702 u120 120)⟩,⟨Z706,(R u108 Z2264 108),Z3415,(R (R Z6721 u4 4) u68 68)⟩,⟨(R Z1041 u68 68),Z2481,Z3820,(R (R Z6798 u4 4) u68 68)⟩,⟨(R (R (R Z1498 u85 85) u89 89) u94 94),Z2776,(R Z5294 u120 120),(R (R Z7069 u21 21) u85 85)⟩⟩,⟨⟨Z484,(R u37 Z1911 37),(R Z3210 u94 94),(R Z5743 u120 120)⟩,⟨Z757,Z2339,Z3604,(R (R Z6739 u4 4) u68 68)⟩,⟨Z1180,Z2580,Z3880,(R (R (R (R Z6817 u4 4) u21 21) u68 68) u85 85)⟩,⟨(R u27 Z1566 27),Z2860,Z5376,(R (R Z7222 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z7376,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z1586 91),Z2865,(R Z5404 u120 120)⟩,⟨Z508,(R u103 (R u101 Z1985 101) 103),Z3247,Z5751⟩,⟨Z775,Z2351,Z3632,(R (R Z6745 u4 4) u68 68)⟩,⟨(R Z1200 u85 85),Z2589,Z4931,(R (R Z6824 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7558,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1652,(R u121 Z2939 121),(R Z5583 u120 120)⟩,⟨Z640,(R (R (R Z2063 u72 72) u102 102) u120 120),Z3278,(R Z5839 u120 120)⟩,⟨(R Z825 u72 72),Z2392,Z3690,(R (R Z6763 u4 4) u68 68)⟩,⟨(R (R Z1355 u89 89) u94 94),Z2652,(R Z5187 u120 120),(R (R Z6852 u4 4) u68 68)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z7610 u21 21) u85 85),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,(R (R Z1763 u97 97) u102 102),(R u121 Z2981 121),Z5656⟩,⟨(R u30 Z685 30),(R (R Z2194 u44 44) u59 59),Z3337,(R Z5869 u120 120)⟩,⟨(R u91 Z967 91),Z2469,Z3757,(R (R Z6785 u4 4) u68 68)⟩,⟨(R u91 Z1421 91),Z2668,Z5252,(R (R Z6876 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z373 8),Z7754,(R u8 Z373 8),(R u8 Z373 8)⟩,(R u108 Z1861 108),Z3172,(R Z5713 u120 120)⟩,⟨(R Z720 u94 94),(R u108 Z2269 108),Z3436,(R (R Z6727 u4 4) u68 68)⟩,⟨(R u30 Z1112 30),Z2541,Z3830,(R (R Z6804 u4 4) u68 68)⟩,⟨(R u30 Z1506 30),(R (R (R Z2800 u102 102) u117 117) u120 120),Z5301,Z7092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7408,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z1596 91),Z2869,(R Z5412 u120 120)⟩,⟨(R u91 Z544 91),(R u103 (R u101 Z1995 101) 103),Z3264,(R Z5775 u120 120)⟩,⟨(R u8 Z782 8),Z2355,Z3639,(R (R Z6749 u4 4) u68 68)⟩,⟨(R u8 Z1221 8),Z2593,(R Z5043 u120 120),(R (R Z6828 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7576 u21 21) u85 85),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1658 u94 94),(R u57 Z2948 57),Z5601⟩,⟨(R (R Z669 u69 69) u109 109),Z2117,Z3283,(R Z5849 u120 120)⟩,⟨(R Z829 u72 72),Z2437,Z3708,(R (R Z6769 u4 4) u68 68)⟩,⟨(R u91 Z1380 91),Z2656,Z5192,(R (R Z6857 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z308 8),(R (R Z7622 u21 21) u85 85),(R u8 Z308 8),(R u8 Z308 8)⟩,(R Z1788 u39 39),(R (R Z3076 u44 44) u59 59),Z5684⟩,⟨(R u30 Z690 30),(R u108 Z2251 108),Z3375,(R (R Z6713 u4 4) u68 68)⟩,⟨Z1002,(R u108 Z2474 108),Z3799,(R (R Z6790 u4 4) u68 68)⟩,⟨(R u91 Z1425 91),(R Z2694 u120 120),Z5261,(R (R Z6880 u4 4) u68 68)⟩⟩,⟨⟨(R u65 Z437 65),(R u37 Z1885 37),Z3187,Z5736⟩,⟨Z728,(R u37 Z2278 37),Z3446,(R (R Z6731 u4 4) u68 68)⟩,⟨Z1133,Z2557,Z3858,(R (R (R (R Z6809 u4 4) u21 21) u68 68) u85 85)⟩,⟨(R u30 Z1515 30),Z2806,Z5329,Z7133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7421 u21 21) u85 85),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u30 Z1620 30),Z2876,Z5525⟩,⟨Z565,(R u103 (R u101 Z1999 101) 103),Z3269,Z5780⟩,⟨(R u8 Z792 8),Z2374,Z3645,(R (R Z6754 u4 4) u68 68)⟩,⟨Z1238,(R Z2642 u123 123),Z5095,(R (R Z6843 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z7593 u21 21) u85 85),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1726,(R u57 Z2955 57),Z5631⟩,⟨Z676,(R u108 Z2154 108),Z3293,Z5854⟩,⟨Z904,Z2444,Z3743,(R (R Z6774 u4 4) u68 68)⟩,⟨(R u91 Z1390 91),Z2660,Z5235,(R (R Z6862 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z356 8),(R (R Z7626 u21 21) u85 85),(R u8 Z356 8),(R u8 Z356 8)⟩,Z1824,(R Z3100 u123 123),Z5695⟩,⟨Z701,(R u108 Z2260 108),Z3384,(R (R Z6717 u4 4) u68 68)⟩,⟨Z1028,(R u108 Z2478 108),Z3814,(R (R Z6794 u4 4) u68 68)⟩,⟨(R u91 Z1429 91),Z2753,Z5265,Z6936⟩⟩,⟨⟨Z478,(R u37 Z1908 37),(R Z3207 u94 94),Z5740⟩,⟨Z753,(R u37 Z2291 37),Z3512,(R (R (R (R Z6735 u4 4) u21 21) u68 68) u85 85)⟩,⟨(R (R Z1143 u85 85) u94 94),Z2570,Z3866,(R (R (R (R Z6814 u4 4) u21 21) u68 68) u85 85)⟩,⟨(R u27 Z1558 27),(R Z2827 u39 39),Z5367,Z7210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z7450,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1640,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z5537⟩,⟨(R u108 Z598 108),(R u8 Z2029 8),Z3273,Z5805⟩,⟨Z806,(R (R Z2380 u102 102) u109 109),Z3666,(R (R Z6759 u4 4) u68 68)⟩,⟨(R (R Z1253 u72 72) u120 120),Z2647,Z5141,(R (R Z6847 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z7600 u21 21) u85 85),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R (R Z1759 u97 97) u102 102),(R u121 Z2977 121),Z5641⟩,⟨Z680,(R u108 Z2158 108),(R Z3315 u120 120),Z5860⟩,⟨Z931,Z2451,Z3749,(R (R (R (R Z6780 u4 4) u21 21) u68 68) u85 85)⟩,⟨(R u27 Z1398 27),Z2664,(R Z5243 u120 120),(R (R Z6872 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z363 8),(R (R Z7632 u21 21) u85 85),(R u8 Z363 8),(R u8 Z363 8)⟩,Z1850,(R u121 Z3132 121),(R Z5703 u120 120)⟩,⟨Z708,(R u108 Z2265 108),Z3417,(R (R Z6722 u4 4) u68 68)⟩,⟨Z1095,Z2485,Z3821,(R (R Z6800 u4 4) u68 68)⟩,⟨(R u30 Z1501 30),Z2777,Z5295,Z7077⟩⟩,⟨⟨Z485,(R u37 Z1912 37),Z3211,(R Z5747 u120 120)⟩,⟨Z758,Z2341,Z3613,(R (R Z6740 u4 4) u68 68)⟩,⟨Z1181,Z2581,Z3881,(R (R Z6819 u4 4) u68 68)⟩,⟨(R u27 Z1571 27),Z2861,Z5377,(R (R Z7225 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z7388,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z1590 91),Z2866,Z5405⟩,⟨Z511,(R u103 (R u101 Z1986 101) 103),(R Z3258 u123 123),Z5752⟩,⟨Z776,Z2352,Z3633,(R (R Z6746 u4 4) u68 68)⟩,⟨Z1201,Z2590,Z4968,(R (R Z6825 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7565,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1654 u94 94),(R u121 Z2942 121),Z5591⟩,⟨Z643,(R u57 Z2067 57),Z3279,Z5841⟩,⟨Z826,Z2401,Z3691,(R (R Z6764 u4 4) u68 68)⟩,⟨(R (R Z1356 u89 89) u94 94),Z2653,(R Z5188 u120 120),(R (R Z6853 u4 4) u68 68)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z7611 u21 21) u85 85),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,Z1765,(R u121 Z2982 121),(R Z5659 u120 120)⟩,⟨(R u30 Z687 30),(R u108 Z2198 108),Z3341,(R Z5870 u120 120)⟩,⟨(R u91 Z971 91),Z2471,Z3758,(R (R Z6787 u4 4) u68 68)⟩,⟨(R u91 Z1422 91),Z2670,(R Z5254 u120 120),(R (R Z6877 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z377 8),Z7807,(R u8 Z377 8),(R u8 Z377 8)⟩,(R Z1867 u68 68),(R u30 Z3173 30),Z5732⟩,⟨(R Z722 u94 94),(R u108 Z2272 108),Z3437,(R (R Z6728 u4 4) u68 68)⟩,⟨(R u30 Z1113 30),Z2547,Z3833,(R (R Z6805 u4 4) u68 68)⟩,⟨(R u30 Z1507 30),(R (R (R Z2802 u102 102) u117 117) u120 120),(R Z5308 u120 120),(R (R Z7099 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7418 u21 21) u85 85),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z1597 91),Z2870,(R Z5414 u120 120)⟩,⟨(R u91 Z550 91),(R u103 (R u101 Z1996 101) 103),Z3265,Z5776⟩,⟨(R u8 Z785 8),Z2367,Z3641,(R (R Z6750 u4 4) u68 68)⟩,⟨Z1228,Z2594,Z5045,(R (R Z6839 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7589 u21 21) u85 85),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2949 57),(R Z5604 u120 120)⟩,⟨(R (R Z670 u69 69) u109 109),Z2135,Z3284,Z5850⟩,⟨(R u1 Z833 1),Z2438,Z3713,(R (R Z6770 u4 4) u68 68)⟩,⟨(R u91 Z1381 91),Z2657,Z5196,(R (R Z6858 u4 4) u68 68)⟩⟩,⟨⟨⟨(R Z326 u39 39),(R (R Z7623 u21 21) u85 85),(R Z326 u39 39),(R Z326 u39 39)⟩,Z1818,(R u108 Z3095 108),Z5688⟩,⟨(R u30 Z691 30),(R u108 Z2254 108),Z3376,(R (R Z6714 u4 4) u68 68)⟩,⟨(R Z1014 u4 4),Z2475,Z3810,(R (R Z6791 u4 4) u68 68)⟩,⟨(R u91 Z1426 91),(R Z2699 u120 120),Z5262,(R (R Z6881 u4 4) u68 68)⟩⟩,⟨⟨Z459,(R (R u37 Z1888 37) u39 39),Z3192,Z5737⟩,⟨Z733,(R u37 Z2285 37),Z3449,(R (R Z6732 u4 4) u68 68)⟩,⟨Z1134,Z2558,Z3859,(R (R (R (R Z6810 u4 4) u21 21) u68 68) u85 85)⟩,⟨(R u30 Z1517 30),Z2808,(R Z5336 u120 120),Z7134⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z7422 u21 21) u85 85),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u30 Z1621 30),Z2878,Z5529⟩,⟨(R Z588 u44 44),(R u103 (R u101 Z2000 101) 103),Z3270,(R Z5783 u120 120)⟩,⟨(R u8 Z794 8),(R (R Z2376 u102 102) u109 109),Z3649,(R (R Z6755 u4 4) u68 68)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z2644 u123 123),Z5120,(R (R Z6844 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7594 u21 21) u85 85),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1734,(R u121 Z2973 121),(R Z5634 u120 120)⟩,⟨(R u30 Z677 30),(R u108 Z2155 108),Z3302,(R Z5857 u120 120)⟩,⟨Z909,Z2445,Z3745,(R (R Z6775 u4 4) u68 68)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2661,Z5236,(R (R Z6869 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z357 8),(R (R Z7627 u21 21) u85 85),(R u8 Z357 8),(R u8 Z357 8)⟩,Z1830,Z3105,Z5696⟩,⟨Z702,(R u108 Z2261 108),Z3395,(R (R (R (R Z6718 u4 4) u21 21) u68 68) u85 85)⟩,⟨(R Z1038 u68 68),(R u108 Z2479 108),Z3816,(R (R Z6796 u4 4) u68 68)⟩,⟨(R (R (R Z1494 u85 85) u89 89) u94 94),Z2774,Z5266,(R (R Z6967 u21 21) u85 85)⟩⟩,⟨⟨Z480,(R u37 Z1909 37),(R Z3208 u94 94),Z5741⟩,⟨Z754,Z2329,Z3566,(R (R Z6736 u4 4) u68 68)⟩,⟨(R (R Z1146 u85 85) u94 94),Z2573,Z3868,(R (R (R (R Z6815 u4 4) u21 21) u68 68) u85 85)⟩,⟨(R u27 Z1559 27),(R Z2829 u39 39),Z5368,Z7214⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z7451,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1641,(R u121 Z2931 121),(R Z5538 u120 120)⟩,⟨(R u108 Z604 108),(R u8 Z2030 8),Z3274,(R Z5813 u120 120)⟩,⟨Z809,(R Z2381 u102 102),Z3668,(R (R Z6760 u4 4) u68 68)⟩,⟨(R u30 Z1324 30),Z2648,Z5152,(R (R Z6848 u4 4) u68 68)⟩⟩,⟨⟨⟨Z247,(R (R Z7601 u21 21) u85 85),Z247,Z247⟩,(R (R Z1760 u97 97) u102 102),(R u121 Z2978 121),(R Z5647 u120 120)⟩,⟨(R u30 Z681 30),Z2161,(R Z3316 u120 120),(R Z5863 u120 120)⟩,⟨Z932,Z2455,Z3750,(R (R Z6781 u4 4) u68 68)⟩,⟨(R u27 Z1401 27),Z2665,Z5244,(R (R Z6873 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z367 8),Z7650,(R u8 Z367 8),(R u8 Z367 8)⟩,(R u108 Z1855 108),(R u121 Z3138 121),(R Z5704 u120 120)⟩,⟨Z710,(R u108 Z2266 108),Z3420,(R (R Z6723 u4 4) u68 68)⟩,⟨(R u30 Z1106 30),(R u57 Z2490 57),Z3823,(R (R Z6801 u4 4) u68 68)⟩,⟨(R u30 Z1502 30),Z2778,Z5296,Z7080⟩⟩,⟨⟨Z497,(R u37 Z1913 37),Z3219,(R Z5748 u120 120)⟩,⟨Z765,Z2342,Z3614,(R (R Z6742 u4 4) u68 68)⟩,⟨Z1182,Z2583,Z3884,(R (R Z6820 u4 4) u68 68)⟩,⟨(R u91 Z1580 91),Z2862,(R Z5378 u120 120),(R (R Z7294 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z7401,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u91 Z1591 91),Z2867,(R Z5408 u120 120)⟩,⟨(R u27 Z518 27),(R u103 (R u101 Z1987 101) 103),(R Z3262 u123 123),(R Z5770 u120 120)⟩,⟨Z777,Z2353,Z3635,(R (R Z6747 u4 4) u68 68)⟩,⟨(R u8 Z1209 8),Z2591,(R Z5008 u120 120),(R (R Z6826 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7570 u21 21) u85 85),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1655 u94 94),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R Z5594 u120 120)⟩,⟨(R (R Z666 u69 69) u109 109),(R u57 Z2070 57),Z3281,(R Z5847 u120 120)⟩,⟨(R Z827 u72 72),(R Z2406 u39 39),Z3692,(R (R (R (R Z6766 u4 4) u21 21) u68 68) u85 85)⟩,⟨(R (R Z1358 u89 89) u94 94),Z2654,(R Z5189 u120 120),(R (R Z6854 u4 4) u68 68)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z7618 u21 21) u85 85),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,(R Z1786 u39 39),Z3052,Z5660⟩,⟨(R u30 Z688 30),(R u108 Z2203 108),Z3372,(R Z5871 u120 120)⟩,⟨(R u91 Z977 91),(R u108 Z2472 108),Z3763,(R (R Z6788 u4 4) u68 68)⟩,⟨(R u91 Z1423 91),Z2676,Z5255,(R (R Z6878 u4 4) u68 68)⟩⟩,⟨⟨⟨Z406,Z7811,Z406,Z406⟩,(R u37 Z1875 37),(R u30 Z3174 30),(R Z5734 u120 120)⟩,⟨Z724,(R u108 Z2273 108),Z3441,(R (R Z6729 u4 4) u68 68)⟩,⟨Z1114,Z2553,Z3840,(R (R (R (R Z6806 u4 4) u21 21) u68 68) u85 85)⟩,⟨(R u30 Z1511 30),(R (R (R Z2803 u102 102) u117 117) u120 120),(R Z5309 u120 120),(R (R Z7103 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7419 u21 21) u85 85),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z1598 91),Z2871,(R Z5505 u120 120)⟩,⟨(R u91 Z555 91),(R u103 (R u101 Z1997 101) 103),Z3266,Z5777⟩,⟨(R u8 Z786 8),Z2368,Z3642,(R (R (R (R Z6751 u4 4) u21 21) u68 68) u85 85)⟩,⟨Z1229,Z2600,(R Z5053 u120 120),(R (R Z6840 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7591 u21 21) u85 85),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2950 57),Z5625⟩,⟨Z671,(R Z2140 u44 44),Z3288,Z5851⟩,⟨Z883,Z2439,Z3716,(R (R Z6771 u4 4) u68 68)⟩,⟨(R u91 Z1387 91),Z2658,Z5197,(R (R Z6859 u4 4) u68 68)⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z7624 u21 21) u85 85),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,Z1819,Z3096,(R Z5689 u120 120)⟩,⟨Z698,(R u108 Z2255 108),Z3378,(R (R Z6715 u4 4) u68 68)⟩,⟨Z1016,Z2476,Z3811,(R (R Z6792 u4 4) u68 68)⟩,⟨(R u91 Z1427 91),(R u37 Z2703 37),Z5263,(R (R Z6882 u4 4) u68 68)⟩⟩,⟨⟨Z472,(R u37 Z1906 37),Z3198,Z5738⟩,⟨Z739,(R u37 Z2287 37),Z3489,(R (R Z6733 u4 4) u68 68)⟩,⟨Z1137,Z2560,Z3861,(R (R (R (R Z6812 u4 4) u21 21) u68 68) u85 85)⟩,⟨(R u30 Z1519 30),Z2811,Z5360,Z7167⟩⟩⟩,⟨⟨⟨⟨Z35,Z7424,Z35,Z35⟩,(R u30 Z1622 30),Z2879,Z5531⟩,⟨(R (R Z589 u4 4) u44 44),(R u103 Z2009 103),Z3271,(R Z5784 u120 120)⟩,⟨(R u8 Z795 8),(R (R Z2377 u102 102) u109 109),Z3661,(R (R Z6756 u4 4) u68 68)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z2645 u123 123),Z5126,(R (R Z6845 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z7595 u21 21) u85 85),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1735,(R u121 Z2975 121),Z5635⟩,⟨Z678,(R u108 Z2156 108),Z3303,(R Z5858 u120 120)⟩,⟨Z913,Z2449,Z3746,(R (R Z6777 u4 4) u68 68)⟩,⟨(R u27 Z1395 27),Z2662,Z5241,(R (R Z6870 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z361 8),(R (R Z7628 u21 21) u85 85),(R u8 Z361 8),(R u8 Z361 8)⟩,(R u108 Z1846 108),(R u57 Z3111 57),Z5697⟩,⟨Z704,(R u108 Z2263 108),Z3413,(R (R Z6719 u4 4) u68 68)⟩,⟨(R Z1039 u68 68),(R u108 Z2480 108),Z3817,(R (R Z6797 u4 4) u68 68)⟩,⟨(R (R (R Z1495 u85 85) u89 89) u94 94),Z2775,Z5292,(R (R Z7055 u21 21) u85 85)⟩⟩,⟨⟨Z481,(R u37 Z1910 37),(R Z3209 u94 94),Z5742⟩,⟨Z755,Z2335,Z3603,(R (R Z6738 u4 4) u68 68)⟩,⟨Z1158,Z2579,Z3875,(R (R (R (R Z6816 u4 4) u21 21) u68 68) u85 85)⟩,⟨(R u27 Z1560 27),(R Z2830 u39 39),(R Z5369 u120 120),(R (R Z7217 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z7483,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1649,(R u121 Z2932 121),Z5539⟩,⟨(R u108 Z610 108),(R u8 Z2031 8),Z3275,(R Z5819 u120 120)⟩,⟨Z819,Z2382,Z3670,(R (R Z6761 u4 4) u68 68)⟩,⟨(R Z1331 u25 25),Z2649,(R Z5161 u120 120),(R (R Z6850 u4 4) u68 68)⟩⟩,⟨⟨⟨Z272,(R (R Z7604 u21 21) u85 85),Z272,Z272⟩,(R (R Z1761 u97 97) u102 102),(R u121 Z2979 121),(R Z5648 u120 120)⟩,⟨(R u30 Z683 30),Z2168,Z3321,(R Z5864 u120 120)⟩,⟨Z934,(R Z2458 u44 44),Z3752,(R (R Z6783 u4 4) u68 68)⟩,⟨(R u27 Z1402 27),Z2666,Z5246,(R (R Z6874 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z368 8),Z7676,(R u8 Z368 8),(R u8 Z368 8)⟩,Z1856,(R u121 Z3144 121),Z5706⟩,⟨Z712,(R u108 Z2267 108),Z3432,(R (R Z6725 u4 4) u68 68)⟩,⟨Z1108,(R u121 Z2516 121),Z3824,(R (R Z6802 u4 4) u68 68)⟩,⟨(R u30 Z1504 30),Z2779,Z5297,Z7085⟩⟩,⟨⟨Z504,(R u37 Z1914 37),(R Z3233 u59 59),(R Z5749 u120 120)⟩,⟨Z772,Z2345,Z3616,(R (R Z6743 u4 4) u68 68)⟩,⟨Z1184,Z2584,Z3890,(R (R Z6821 u4 4) u68 68)⟩,⟨(R u91 Z1584 91),Z2863,Z5379,(R (R Z7324 u21 21) u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14360 ok14360)
