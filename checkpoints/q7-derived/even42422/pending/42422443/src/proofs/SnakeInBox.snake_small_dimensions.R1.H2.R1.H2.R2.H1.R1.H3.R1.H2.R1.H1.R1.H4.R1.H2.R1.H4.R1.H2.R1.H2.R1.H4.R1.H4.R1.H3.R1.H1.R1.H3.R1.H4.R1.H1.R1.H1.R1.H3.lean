import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s19410 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117010363386036310) (lf 155653) (lf 155653)) (lf 103915728511141) (lf 14832853147) (lf 9445881521099734106302)) (node (node (lf 96217938911367) (lf 5460875833932270125068) (lf 96217938911367) (lf 96217938911367)) (lf 2023591) (lf 15906676963) (lf 3162439)) (node (node (lf 102815008776339) (lf 7305757407988951777294) (lf 102815008776339) (lf 102815008776339)) (lf 1153027620231119024) (lf 1925347) (lf 7896107267041817853976)) (node (node (lf 8412490009117514285188) (lf 12617187388) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 16040714439) (lf 16712114405) (lf 963862686750916648))) (node (node (node (lf 2483134469) (lf 16577052686) (lf 2483134469) (lf 2483134469)) (lf 16040468655) (lf 123709890977949) (lf 141304359002337)) (node (node (lf 14161207443) (lf 122055186694156) (lf 14161207443) (lf 14161207443)) (lf 16711622809) (lf 9076870068535266394278) (lf 3244381)) (node (node (lf 51131384569877) (lf 8707863079980758712334) (lf 51131384569877) (lf 51131384569877)) (lf 98531217821735768226848834) (lf 138554371768492) (lf 9150611964845915668504)) (node (node (lf 97318121824421) (lf 15570108504) (lf 97318121824421) (lf 97318121824421)) (lf 981902380739747986) (lf 113643749955258445950812216) (lf 9297969755648862617644))) (node (node (node (lf 9597689991) (lf 2023512) (lf 9597689991) (lf 9597689991)) (lf 864788446912544936) (lf 123710025195735) (lf 3244301)) (node (node (lf 6641530511650192507012) (lf 8707854071681992327180) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 68723839311925) (lf 62129454227529) (lf 3342701)) (node (node (lf 990895282651824268) (lf 140747421515796) (lf 990895282651824268) (lf 990895282651824268)) (lf 1646791) (lf 1144045712428351662) (lf 9150611967044938924060)) (node (node (lf 8560118009301034107016) (lf 130857722298476) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1108007568553951382) (lf 16846119099) (lf 9298194940028278063156))) (node (node (node (lf 7379454317793297612932) (lf 8559919828922833928200) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 6936804533563976614036) (lf 70925010313305) (lf 3162395)) (node (node (lf 48929945346057) (lf 103363622961166) (lf 48929945346057) (lf 48929945346057)) (lf 12953575583) (lf 128108608659625) (lf 7895909108658213191704)) (node (node (lf 1368227) (lf 120957285662756) (lf 1368227) (lf 1368227)) (lf 1925339) (lf 2007251) (lf 8412580081105698816040)) (node (lf 59927477755949) (lf 66526426865689) (lf 9445872513900345131228) (lf 8486529204579442917448)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117019159479058534) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 130304812916909) (lf 14698569883) (lf 2105473)) (node (node (lf 113261375897743) (lf 8190993956846249820172) (lf 113261375897743) (lf 113261375897743)) (lf 4362543129) (lf 15638241445) (lf 3293511)) (node (node (lf 981886983952629915) (lf 8117459183229922230286) (lf 981886983952629915) (lf 981886983952629915)) (lf 811075) (lf 110016824881924623630630988) (lf 9150485864056349065240)) (node (node (lf 11342766243) (lf 129754989428796) (lf 11342766243) (lf 11342766243)) (lf 16040714383) (lf 16980549845) (lf 1026913081534218280))) (node (node (node (lf 11074084997) (lf 12013699092) (lf 11074084997) (lf 11074084997)) (lf 131403519221903) (lf 139103053717661) (lf 141303956119745)) (node (node (lf 83418980732527781374738436) (lf 140746884644876) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819341499) (lf 1908841) (lf 3162463)) (node (node (lf 121506572230805) (lf 9445777878926756741134) (lf 121506572230805) (lf 121506572230805)) (lf 127008023060679) (lf 69826438324327) (lf 1134990677303492632)) (node (node (lf 101716705222821) (lf 122060555403356) (lf 101716705222821) (lf 101716705222821)) (lf 121510330785941) (lf 1153058410315284664) (lf 900814490990870572))) (node (node (node (lf 10134610055) (lf 16577708126) (lf 10134610055) (lf 10134610055)) (lf 105564995944616) (lf 123710025162911) (lf 3162383)) (node (node (lf 2080579607) (lf 5682263785514463297550) (lf 2080579607) (lf 2080579607)) (lf 139100906021045) (lf 57731139051561) (lf 3539315)) (node (node (lf 105014032031887) (lf 108861986488346) (lf 105014032031887) (lf 105014032031887)) (lf 13490512009) (lf 62129856946225) (lf 8486403080700132130846)) (node (node (lf 15772115117) (lf 8707655926492527198244) (lf 15772115117) (lf 15772115117)) (lf 66526426882133) (lf 70926889492573) (lf 1116998268758130752))) (node (node (node (lf 122891) (lf 90169080578056) (lf 122891) (lf 122891)) (lf 1515699) (lf 17248821471) (lf 3293467)) (node (node (lf 84122774184073) (lf 122055320911886) (lf 84122774184073) (lf 84122774184073)) (lf 17114325179) (lf 1049465172316979368) (lf 9150287705672744402968)) (node (node (lf 88255274378863047984037892) (lf 130852890460196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7315496973) (lf 2023635) (lf 8412616109902717845544)) (node (lf 59926403915789) (lf 66526426767385) (lf 9335178535360133824700) (lf 9150620998433449492552)))) (node (node (node (node (lf 1204359) (lf 1144050653250650224) (lf 1204359) (lf 1204359)) (lf 130303739076749) (lf 105181121531399715726983244) (lf 70927023808625)) (node (node (lf 3288440841) (lf 84671790792716) (lf 3288440841) (lf 3288440841)) (lf 12416622761) (lf 9003074085041039229092) (lf 3244363)) (node (node (lf 15944730714125) (lf 8781541969884674048014) (lf 15944730714125) (lf 15944730714125)) (lf 15369674885) (lf 110016824868412175078228012) (lf 9150539907251877609496)) (node (node (lf 15503515811) (lf 120959567364166) (lf 15503515811) (lf 15503515811)) (lf 1835214) (lf 16443416757) (lf 9150620980841263448104))) (node (node (node (lf 1155205) (lf 16577232932) (lf 1155205) (lf 1155205)) (lf 16040452239) (lf 1135028616763703452) (lf 3514795)) (node (node (lf 86321931657363) (lf 9445471633052583362572) (lf 86321931657363) (lf 86321931657363)) (lf 138001394393243) (lf 57731273498665) (lf 3539297)) (node (node (lf 103914386137229) (lf 103364025614356) (lf 103914386137229) (lf 103914386137229)) (lf 1035941177416278150) (lf 110621361578709332567638062) (lf 8486258964412544385052)) (node (node (lf 101716705222793) (lf 140752253354076) (lf 101716705222793) (lf 101716705222793)) (lf 16443416725) (lf 17114833147) (lf 7896017207143898185774))) (node (node (node (lf 13356032135) (lf 16577822828) (lf 13356032135) (lf 13356032135)) (lf 1466531) (lf 8265145767599913156766) (lf 3522833)) (node (node (lf 14429659287) (lf 8559955861018387841038) (lf 14429659287) (lf 14429659287)) (lf 9298023808194401697964) (lf 66527500509225) (lf 3506553)) (node (node (lf 855771350710796430) (lf 127553684439066) (lf 855771350710796430) (lf 855771350710796430)) (lf 15638012041) (lf 70926084186217) (lf 9371909846634584522782)) (node (node (lf 128655344124076) (lf 8707854091473201627184) (lf 128655344124076) (lf 128655344124076)) (lf 53332287348761) (lf 68726792364093) (lf 9372062987713613070400))) (node (node (node (lf 94568470126724) (lf 9127526408) (lf 94568470126724) (lf 94568470126724)) (lf 2023609) (lf 15772459235) (lf 3391803)) (node (node (lf 101165338640532) (lf 140747018862606) (lf 101165338640532) (lf 101165338640532)) (lf 70922862567473) (lf 7449976939) (lf 7822176175558769311768)) (node (node (lf 125905424130211) (lf 11811881008) (lf 125905424130211) (lf 125905424130211)) (lf 7449862223) (lf 2056371) (lf 9298059825442386935848)) (node (lf 11879686285) (lf 103972048137830297584074776) (lf 141304358985967) (lf 8265105231896812109908)))) (node (node (node (node (lf 872488965) (lf 16577003528) (lf 872488965) (lf 872488965)) (lf 61026184060943) (lf 105181121517887267174711324) (lf 70926889590849)) (node (node (lf 10134659219) (lf 103363488743436) (lf 10134659219) (lf 10134659219)) (lf 12953526425) (lf 131407277777095) (lf 3178841)) (node (node (lf 51129237069837) (lf 8191345238716696985614) (lf 51129237069837) (lf 51129237069837)) (lf 125358554284164) (lf 138554371817700) (lf 9150548914451132366872)) (node (node (lf 26940786647049) (lf 130855172161606) (lf 26940786647049) (lf 26940786647049)) (lf 14295916691) (lf 2023655) (lf 9298275998224501112872))) (node (node (node (lf 1105927) (lf 16577331248) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 69825364451359) (lf 3293449)) (node (node (lf 117108525703317) (lf 8560181039900245147660) (lf 117108525703317) (lf 117108525703317)) (lf 35738222026805) (lf 66527500755017) (lf 3195245)) (node (node (lf 846763051944411276) (lf 122055723565076) (lf 846763051944411276) (lf 846763051944411276)) (lf 57730333745223) (lf 1144045712696983758) (lf 7379508363183486566428)) (node (node (lf 8560118009301034123428) (lf 140752387571806) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 122609976631495) (lf 17114816747) (lf 1116988373153480750))) (node (node (node (lf 79791760605869319544422404) (lf 1153057309863182440) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 103916265447589) (lf 9371950412022486253726) (lf 3277077)) (node (node (lf 14429708439) (lf 84671925010446) (lf 14429708439) (lf 14429708439)) (lf 4362592315) (lf 108807751488355205487591464) (lf 3309953)) (node (node (lf 999903581552427150) (lf 96768029491236) (lf 999903581552427150) (lf 999903581552427150)) (lf 876635) (lf 111830139851395718072385586) (lf 9297969753449839362088)) (node (node (lf 33538393350181) (lf 8781695135152958406748) (lf 33538393350181) (lf 33538393350181)) (lf 53332287332425) (lf 141304224719085) (lf 963880278936961096))) (node (node (node (lf 94568470126724) (lf 129751499767816) (lf 94568470126724) (lf 94568470126724)) (lf 1564839) (lf 1053968771944571042) (lf 3350935)) (node (node (lf 85232590957989897477251082) (lf 8781388847497343172622) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 106115557171377) (lf 1941739) (lf 8486258962213521129496)) (node (node (lf 125906229502117) (lf 129754184122416) (lf 125906229502117) (lf 125906229502117)) (lf 1827023) (lf 9224480056518695862450) (lf 954855487496159272)) (node (lf 15906218149) (lf 6376087579) (lf 141304358756543) (lf 1008923971792142422))))) (node (node (node (node (node (lf 286727) (lf 1035953266137808996) (lf 286727) (lf 286727)) (lf 97318390243469) (lf 14967070931) (lf 9445881521099733975230)) (node (node (lf 95668115988614) (lf 78074720927756) (lf 95668115988614) (lf 95668115988614)) (lf 2023575) (lf 15369789605) (lf 3211591)) (node (node (lf 120409073901723) (lf 8560136005003482988558) (lf 120409073901723) (lf 120409073901723)) (lf 1153027620096901296) (lf 2056427) (lf 8265042148516679974936)) (node (node (lf 8412526037914533249156) (lf 120958896275516) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 13893165199) (lf 16712114389) (lf 9150548923247225389096))) (node (node (node (lf 2483200005) (lf 999897533097164814) (lf 2483200005) (lf 2483200005)) (lf 97318524477583) (lf 121510733455517) (lf 141304359002305)) (node (node (lf 14161240211) (lf 127552744914956) (lf 14161240211) (lf 14161240211)) (lf 9150449853405299277976) (lf 9076843046387410583718) (lf 3277149)) (node (node (lf 51131384569869) (lf 8781650056275731136526) (lf 51131384569869) (lf 51131384569869)) (lf 98530627489893313900199942) (lf 1957999) (lf 1035911484695953432)) (node (node (lf 97318121824393) (lf 15838576728) (lf 97318121824393) (lf 97318121824393)) (lf 1744981) (lf 141303956185273) (lf 7084387488397454164012))) (node (node (node (lf 10134560903) (lf 14765416540) (lf 10134560903) (lf 10134560903)) (lf 97318457409704) (lf 140202833862875) (lf 3260685)) (node (node (lf 7822122132367603810436) (lf 8781695091172493295628) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 95509714830349899919622172) (lf 62129454227497) (lf 3162479)) (node (node (lf 1302559) (lf 90170288537626) (lf 1302559) (lf 1302559)) (lf 15638012103) (lf 9372022478413690945710) (lf 1035913683719208988)) (node (node (lf 12550791341) (lf 140753327095916) (lf 12550791341) (lf 12550791341)) (lf 1108003719927611542) (lf 9372081034554964132026) (lf 1144013269855240244))) (node (node (node (lf 900812294652502150) (lf 78074452492296) (lf 900812294652502150) (lf 900812294652502150)) (lf 9002857885867424759972) (lf 1585337444088922204) (lf 3195163)) (node (node (lf 48929945329673) (lf 108861181181966) (lf 48929945329673) (lf 48929945329673)) (lf 17114341567) (lf 128108608430249) (lf 8412417942723020161048)) (node (node (lf 1859747) (lf 122056797306916) (lf 1859747) (lf 1859747)) (lf 15705260238) (lf 2007219) (lf 864783494948585512)) (node (lf 59926672416781) (lf 66526963769417) (lf 9445872513900345131196) (lf 1026930673720262728)))) (node (node (node (node (lf 1106053) (lf 1135033558256975974) (lf 1106053) (lf 1106053)) (lf 130304007577741) (lf 16846119067) (lf 70927023841401)) (node (node (lf 1006739465) (lf 8559928838321111941132) (lf 1006739465) (lf 1006739465)) (lf 8120705081) (lf 16443613413) (lf 3342663)) (node (node (lf 981886983818403986) (lf 8191246159524894654478) (lf 981886983818403986) (lf 981886983818403986)) (lf 15369674953) (lf 110016824881924623630630956) (lf 7896161310237346398232)) (node (node (lf 11745435815) (lf 130854501072956) (lf 11745435815) (lf 11745435815)) (lf 15034073288) (lf 16980549813) (lf 9150611973642008690728))) (node (node (node (lf 1122437) (lf 12013748250) (lf 1122437) (lf 1122437)) (lf 11745419407) (lf 1135030266232520916) (lf 1157564759124410560)) (node (node (lf 83418980840616371656237074) (lf 6493992581253686394892) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 138001528627387) (lf 62129454243941) (lf 3211615)) (node (node (lf 103914386186381) (lf 8781713106670514438158) (lf 103914386186381) (lf 103914386186381)) (lf 127008023044231) (lf 69826438291503) (lf 1143997876692451352)) (node (node (lf 97318121808009) (lf 127558113624156) (lf 97318121808009) (lf 97318121808009)) (lf 14295916693) (lf 1121531563521933496) (lf 963864885774172204))) (node (node (node (lf 11208351879) (lf 15570722920) (lf 11208351879) (lf 11208351879)) (lf 483379) (lf 140202833862863) (lf 3211535)) (node (node (lf 10268893331) (lf 81373390077966) (lf 10268893331) (lf 10268893331)) (lf 139100906021021) (lf 66528037642313) (lf 3252619)) (node (node (lf 122606218076303) (lf 10335485978) (lf 122606218076303) (lf 122606218076303)) (lf 128106595147913) (lf 70926084202601) (lf 8486466131094915432478)) (node (node (lf 15772115119) (lf 8707709969688055742500) (lf 15772115119) (lf 15772115119)) (lf 48934106603545) (lf 70926889492541) (lf 1135012667536048192))) (node (node (node (lf 221195) (lf 96766150443016) (lf 221195) (lf 221195)) (lf 1564857) (lf 17248821469) (lf 3195173)) (node (node (lf 101715094446217) (lf 127552879132686) (lf 101715094446217) (lf 101715094446217)) (lf 12819226783) (lf 1117020816129196200) (lf 9297861658262689251352)) (node (node (lf 88255274414891845003001860) (lf 140748495257636) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 6375989319) (lf 2023603) (lf 8486403086197690269736)) (node (lf 59927477723149) (lf 103972048137830297584173128) (lf 9445872510601273245884) (lf 9298194951023394340936)))) (node (node (node (node (lf 1335431) (lf 1144052852273938544) (lf 1335431) (lf 1335431)) (lf 130304812884109) (lf 105180088500219139439820828) (lf 70927023808577)) (node (node (lf 149536802701320) (lf 7305604284502109274124) (lf 149536802701320) (lf 149536802701320)) (lf 12416622745) (lf 1892455) (lf 3260747)) (node (node (lf 33537051025429) (lf 9445624756539425865742) (lf 33537051025429) (lf 33537051025429)) (lf 15302557896) (lf 110016824881924623227781164) (lf 8265105198911463276568)) (node (node (lf 11745419399) (lf 122059079008326) (lf 11745419399) (lf 11745419399)) (lf 1835208) (lf 991351) (lf 1116985074618597416))) (node (node (node (lf 11074183301) (lf 11811577904) (lf 11074183301) (lf 11074183301)) (lf 131403384938639) (lf 1826911) (lf 3178761)) (node (node (lf 117108257235091) (lf 6936768482219049484300) (lf 117108257235091) (lf 117108257235091)) (lf 12819325083) (lf 66528037642343) (lf 3228009)) (node (node (lf 121506572181645) (lf 108861583835156) (lf 121506572181645) (lf 121506572181645)) (lf 1035945575462789254) (lf 110621361578709332299202606) (lf 756690506821730332)) (node (node (lf 128105521225897) (lf 127558247841886) (lf 128105521225897) (lf 128105521225897)) (lf 1098999269653364884) (lf 16980599019) (lf 9297969756748374245422))) (node (node (node (lf 7305658333200028598407) (lf 15973376110) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1466515) (lf 9371954918371161194654) (lf 3178773)) (node (node (lf 10671546515) (lf 8707529813608332689422) (lf 10671546515) (lf 10671546515)) (lf 9298023808194401632412) (lf 108807751488355205487820872) (lf 3187075)) (node (node (lf 999886538786652302) (lf 129752707727386) (lf 999886538786652302) (lf 999886538786652302)) (lf 15638012041) (lf 62129722695729) (lf 1008893185466564638)) (node (node (lf 128655344107682) (lf 8781641067768174051376) (lf 128655344107682) (lf 128655344107682)) (lf 66526426882121) (lf 141304224768237) (lf 9372081002112122585152))) (node (node (node (lf 10470137988) (lf 120955406614536) (lf 10470137988) (lf 10470137988)) (lf 1564851) (lf 15369789603) (lf 3522875)) (node (node (lf 101165338640520) (lf 6936714440123032567822) (lf 101165338640520) (lf 101165338640520)) (lf 11806492703664705601592) (lf 16040960235) (lf 7895963151853741735960)) (node (node (lf 125906229436579) (lf 120958090969136) (lf 125906229436579) (lf 125906229436579)) (lf 6375989263) (lf 1859795) (lf 7896161319033439420456)) (node (lf 15906250925) (lf 1794139) (lf 141304358985919) (lf 8486466160781729382484)))) (node (node (node (node (lf 1409359877) (lf 12013633548) (lf 1409359877) (lf 1409359877)) (lf 11879702695) (lf 105181121531399715324264476) (lf 70926889525313)) (node (node (lf 10403094675) (lf 108861046964236) (lf 10403094675) (lf 10403094675)) (lf 16711688377) (lf 131407143526599) (lf 3277145)) (node (node (lf 51131384569883) (lf 8781641049076476379150) (lf 51131384569883) (lf 51131384569883)) (lf 15302557828) (lf 130307833233580) (lf 9150593950447406153752)) (node (node (lf 57727649128485) (lf 140750776959046) (lf 57727649128485) (lf 57727649128485)) (lf 14698602707) (lf 2023639) (lf 6862999537914772619308))) (node (node (node (lf 1006706695) (lf 16577429564) (lf 1006706695) (lf 1006706695)) (lf 4362477609) (lf 105785658228184424664186958) (lf 3326217)) (node (node (lf 117108257235077) (lf 9445624755439914237964) (lf 117108257235077) (lf 117108257235077)) (lf 68723839311931) (lf 66527500754985) (lf 3244397)) (node (node (lf 990878240020267148) (lf 127553281785876) (lf 990878240020267148) (lf 990878240020267148)) (lf 48933166964745) (lf 1144045712696983726) (lf 864776897878818844)) (node (node (lf 8560081976655523119240) (lf 129757942218856) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 122609976631447) (lf 17114816731) (lf 7896107282434980642868))) (node (node (node (lf 756688309476966532) (lf 5239505895649074839560) (lf 756688309476966532) (lf 756688309476966532)) (lf 103916265447573) (lf 1843297) (lf 3326229)) (node (node (lf 14429642887) (lf 6051225688587089690638) (lf 14429642887) (lf 14429642887)) (lf 4228341791) (lf 108807751488355205353373736) (lf 7084252369413516525592)) (node (node (lf 1335331) (lf 103365099356196) (lf 1335331) (lf 1335331)) (lf 99740291233317385855844362) (lf 2023669) (lf 8412553059507934543912)) (node (node (lf 26941055082509) (lf 8781713149551467921500) (lf 26941055082509) (lf 26941055082509)) (lf 66526963769429) (lf 141304224653533) (lf 9150548940839411433544))) (node (node (node (lf 1171471) (lf 130851011411976) (lf 1171471) (lf 1171471)) (lf 1564823) (lf 1876069) (lf 3408193)) (node (node (lf 85232590957988797898440714) (lf 792711605648752654) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 141300197695665) (lf 16040943843) (lf 756688307798474776)) (node (node (lf 125906229436549) (lf 130853695766576) (lf 125906229436549) (lf 125906229436549)) (lf 1958095) (lf 8389599349) (lf 9150539916047970631720)) (node (lf 12684992653) (lf 14967087323) (lf 140204578824415) (lf 9150593984532266614870))))) (node (node (node (node (node (lf 286739) (lf 9150621013826612281444) (lf 286739) (lf 286739)) (lf 130304007577765) (lf 16846151899) (lf 9445881518900173848766)) (node (node (lf 113260302033030) (lf 639588118806249484) (lf 113260302033030) (lf 113260302033030)) (lf 9076653869361316282518) (lf 15906709733) (lf 3227975)) (node (node (lf 837756402579759250) (lf 8781496933888400261134) (lf 837756402579759250) (lf 837756402579759250)) (lf 581699) (lf 1941613) (lf 8486403077401597247512)) (node (node (lf 8412526040113556504708) (lf 122058407919676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 16040845519) (lf 16712114357) (lf 9150593959243499175976))) (node (node (node (lf 9463472261) (lf 1112511163281424398) (lf 9463472261) (lf 9463472261)) (lf 105015240155279) (lf 139103322218709) (lf 141304358772929)) (node (node (lf 1220629) (lf 129751768203276) (lf 1220629) (lf 1220629)) (lf 1531963) (lf 9076870068535266164902) (lf 3293533)) (node (node (lf 86322065875085) (lf 9445732842930482954254) (lf 86322065875085) (lf 86322065875085)) (lf 98531217785703672605851654) (lf 69826572574827) (lf 9150620972045170425880)) (node (node (lf 128104984289447) (lf 15972810840) (lf 128104984289447) (lf 128104984289447)) (lf 51133264076821) (lf 1153058410315284712) (lf 9297996777246626889772))) (node (node (node (lf 11208302727) (lf 16577691740) (lf 11208302727) (lf 11208302727)) (lf 105564995961004) (lf 123710025195679) (lf 3293453)) (node (node (lf 7822230218758660702340) (lf 9445777877827245113356) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 95509714830349899516968988) (lf 66527500738633) (lf 3285391)) (node (node (lf 52228882915343) (lf 96767358402586) (lf 52228882915343) (lf 52228882915343)) (lf 13490512009) (lf 62129856946281) (lf 9150620974244193681436)) (node (node (lf 15772016813) (lf 140753461313646) (lf 15772016813) (lf 15772016813)) (lf 1108007568553853078) (lf 2072701) (lf 9298276004821570879540))) (node (node (node (lf 900812294652502148) (lf 81372987424776) (lf 900812294652502148) (lf 900812294652502148)) (lf 9002857885867424759956) (lf 15101321437) (lf 3244315)) (node (node (lf 10330428896601853558792) (lf 9530179598) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12819325103) (lf 136904835899561) (lf 8486204919017992585240)) (node (node (lf 1351717) (lf 127554355527716) (lf 1351717) (lf 1351717)) (lf 7315628109) (lf 2056439) (lf 9298023796645367906344)) (node (lf 33538124849165) (lf 53332287234073) (lf 9445872513900345000124) (lf 9150611991234194735176)))) (node (node (node (node (lf 1204357) (lf 1144040757645934694) (lf 1204357) (lf 1204357)) (lf 103915460010125) (lf 9224371956933029675162) (lf 70927023841393)) (node (node (lf 3288457229) (lf 81373255860236) (lf 3288457229) (lf 3288457229)) (lf 8120639513) (lf 15906676901) (lf 3162443)) (node (node (lf 981886983952621714) (lf 8560181040999756775438) (lf 981886983952621714) (lf 981886983952621714)) (lf 14295834757) (lf 110016382146554406048989228) (lf 8265096191712208519192)) (node (node (lf 11342766215) (lf 140750105870396) (lf 11342766215) (lf 11342766215)) (lf 15034073288) (lf 16443547861) (lf 9298185926231953539112))) (node (node (node (lf 10000375941) (lf 16577151002) (lf 10000375941) (lf 10000375941)) (lf 16040452263) (lf 1008927827197329564) (lf 3195139)) (node (node (lf 83418980840616371454885892) (lf 6936714439023520940044) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12685107355) (lf 66527500755045) (lf 3277151)) (node (node (lf 121506572230797) (lf 84672327663636) (lf 121506572230797) (lf 121506572230797)) (lf 1035945575865450695) (lf 110621361578709332567834702) (lf 7084306414808068325404)) (node (node (lf 101716168319113) (lf 129757136912476) (lf 101716168319113) (lf 101716168319113)) (lf 16443482325) (lf 1153058410315186360) (lf 1035922479812231212))) (node (node (node (lf 13355835527) (lf 16577790056) (lf 13355835527) (lf 13355835527)) (lf 1482931) (lf 140202833862815) (lf 3326223)) (node (node (lf 10671562903) (lf 7305577264003856629774) (lf 10671562903) (lf 10671562903)) (lf 106115557073053) (lf 66528037642281) (lf 3424633)) (node (node (lf 122606218043535) (lf 120956614574106) (lf 122606218043535) (lf 122606218043535)) (lf 1908937) (lf 62129856913457) (lf 963857189192777758)) (node (node (lf 102266259734690) (lf 8707709976285125509168) (lf 102266259734690) (lf 102266259734690)) (lf 53332287348809) (lf 70926889361469) (lf 1144019866925006912))) (node (node (node (lf 1155085) (lf 103363220307976) (lf 1155085) (lf 1155085)) (lf 1515687) (lf 140752589668572) (lf 3227941)) (node (node (lf 828746454143238280) (lf 129751902421006) (lf 828746454143238280) (lf 828746454143238280)) (lf 17114325167) (lf 1117020815994978472) (lf 9371648634557661675544)) (node (node (lf 88255274414894044026257412) (lf 103365904662576) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 7449731143) (lf 2056419) (lf 900812291967615016)) (node (lf 11879686309) (lf 103971162662587912732344344) (lf 2089087) (lf 1117002666804641864)))) (node (node (node (node (lf 1335443) (lf 9372081032898448162936) (lf 1335443) (lf 1335443)) (lf 8707709976289488437388) (lf 105181121531399715726983196) (lf 70927023743041)) (node (node (lf 1204243) (lf 90169349013516) (lf 1204243) (lf 1204243)) (lf 16711622837) (lf 61029942616135) (lf 3293515)) (node (node (lf 51129237069845) (lf 1044913185855569934) (lf 51129237069845) (lf 51129237069845)) (lf 14228717700) (lf 139104127639781) (lf 8486466127796380549144)) (node (node (lf 15503581351) (lf 127556637229126) (lf 15503581351) (lf 15503581351)) (lf 14430150867) (lf 2040055) (lf 1134999473396514856))) (node (node (node (lf 1220741) (lf 12013928496) (lf 1220741) (lf 1220741)) (lf 131404458745999) (lf 69825498701915) (lf 3211529)) (node (node (lf 86321931657349) (lf 8707655913298387664908) (lf 86321931657349) (lf 86321931657349)) (lf 16845856923) (lf 62129454243913) (lf 3309929)) (node (node (lf 121508719730837) (lf 9932832788) (lf 121508719730837) (lf 121508719730837)) (lf 1035945575865442438) (lf 110621361574202983892762670) (lf 9150341751067296202780)) (node (node (lf 128104984289417) (lf 129757271130206) (lf 128104984289417) (lf 128104984289417)) (lf 1761367) (lf 16980599003) (lf 963865985285799982))) (node (node (node (lf 1122313) (lf 16577839214) (lf 1122313) (lf 1122313)) (lf 1482805) (lf 9371954918371161129118) (lf 3195157)) (node (node (lf 14429642899) (lf 8781316789903305113614) (lf 14429642899) (lf 14429642899)) (lf 9298010295745849426076) (lf 108807456308923179341512744) (lf 3219847)) (node (node (lf 999903581552459926) (lf 130852219371546) (lf 999903581552459926) (lf 999903581552459926)) (lf 745549) (lf 70926084186161) (lf 1035914783230836766)) (node (node (lf 128655344124066) (lf 1071986461069115480) (lf 128655344124066) (lf 128655344124066)) (lf 48934106505241) (lf 141304224768221) (lf 8265105225299742343240))) (node (node (node (lf 11543879812) (lf 122054918258696) (lf 11543879812) (lf 11543879812)) (lf 1466535) (lf 15772475619) (lf 3277117)) (node (node (lf 101165338624136) (lf 7305649321597894688782) (lf 101165338624136) (lf 101165338624136)) (lf 106115691421873) (lf 15906726115) (lf 8264898033328603856920)) (node (node (lf 125905692598437) (lf 122057602613296) (lf 125905692598437) (lf 125905692598437)) (lf 7449731087) (lf 1859763) (lf 8265096200508301541416)) (node (lf 12684992677) (lf 6376104027) (lf 141304358887647) (lf 9150548947436481200212)))) (node (node (node (node (lf 2483101701) (lf 16577036300) (lf 2483101701) (lf 2483101701)) (lf 12819243183) (lf 123709890978005) (lf 70926621089857)) (node (node (lf 14161191059) (lf 9395961868) (lf 14161191059) (lf 14161191059)) (lf 12416524441) (lf 131407143297191) (lf 3178845)) (node (node (lf 33537050976269) (lf 9445723835731228196878) (lf 33537050976269) (lf 33537050976269)) (lf 1630279) (lf 138554371817644) (lf 8486529178191163850776)) (node (node (lf 57727112224777) (lf 14764703832) (lf 57727112224777) (lf 57727112224777)) (lf 14430134419) (lf 2039929) (lf 7084360466799689891884))) (node (node (node (lf 4764803079) (lf 13289021510) (lf 4764803079) (lf 4764803079)) (lf 7583703081) (lf 105784551419033653416149022) (lf 3178765)) (node (node (lf 117110136316053) (lf 990868890010189836) (lf 117110136316053) (lf 117110136316053)) (lf 68723570860085) (lf 57731273269289) (lf 3260781)) (node (node (lf 990895282651873428) (lf 129752305074196) (lf 990895282651873428) (lf 990895282651873428)) (lf 57729259986953) (lf 1076488969238724782) (lf 8486403079600620503068)) (node (node (lf 8560118005452542083208) (lf 130857453863016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 122609976533143) (lf 17114816699) (lf 963869283820683316))) (node (node (node (lf 900803497552822404) (lf 76974940848136) (lf 900803497552822404) (lf 900803497552822404)) (lf 101716973625493) (lf 53332690051161) (lf 3424537)) (node (node (lf 7895918115861830975622) (lf 90169483231246) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12953575611) (lf 136904835916005) (lf 7379400274593406222360)) (node (node (lf 1351843) (lf 108862657576996) (lf 1351843) (lf 1351843)) (lf 1794255) (lf 2056437) (lf 837761897184313384)) (node (lf 59926672416805) (lf 53332287332377) (lf 141304224653501) (lf 8486511190180933402696))) (node (node (node (lf 3154370575) (lf 140746616209416) (lf 3154370575) (lf 3154370575)) (lf 2023615) (lf 59930430971941) (lf 3440961)) (node (node (lf 102815008792731) (lf 8191147080333092323342) (lf 102815008792731) (lf 102815008792731)) (lf 869299194305118384) (lf 16846282987) (lf 9371702677753190219800)) (node (node (lf 6641602578041397330052) (lf 140749300564016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1695887) (lf 8121131093) (lf 9298113868637915480104)) (node (lf 15906349229) (lf 14832853203) (lf 140203773386943) (lf 9298185951520720978006))))) (node (node (node (node (node (lf 548883) (lf 1117018059967430756) (lf 548883) (lf 548883)) (lf 103915728511117) (lf 14967070875) (lf 9408965512754617893054)) (node (node (lf 113261375774854) (lf 8117206980551277395980) (lf 113261375774854) (lf 113261375774854)) (lf 1515577) (lf 16443580645) (lf 3260743)) (node (node (lf 981871590655615122) (lf 891790797451083790) (lf 981871590655615122) (lf 981871590655615122)) (lf 680003) (lf 68727060930667) (lf 900803495874592792)) (node (node (lf 8412526040113757855876) (lf 127555966140476) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 14966972559) (lf 16980549861) (lf 8486529186987256873000))) (node (node (node (lf 10000343173) (lf 1153057303823384590) (lf 10000343173) (lf 10000343173)) (lf 131404458762415) (lf 123709890928797) (lf 141304224751841)) (node (node (lf 83417800140907063963435012) (lf 130851279847436) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11585104751533025091634) (lf 9076870067985174806694) (lf 3342685)) (node (node (lf 103914386186389) (lf 8781695092272004923406) (lf 103914386186389) (lf 103914386186389)) (lf 98531217821735768159698950) (lf 69826572574823) (lf 1116976278525575192)) (node (node (lf 128104447402121) (lf 17180917848) (lf 128104447402121) (lf 128104447402121)) (lf 14832804051) (lf 9445854497302812360888) (lf 9298023798844391161900))) (node (node (node (lf 13355786375) (lf 14899634270) (lf 13355786375) (lf 13355786375)) (lf 105564995961000) (lf 140202833862871) (lf 3326221)) (node (node (lf 7822230220957683957892) (lf 9445804899425009385484) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103916399665309) (lf 66527500738601) (lf 3309935)) (node (node (lf 87421577519247) (lf 103364428267546) (lf 87421577519247) (lf 87421577519247)) (lf 15638012103) (lf 70926084202605) (lf 1116978477548830748)) (node (node (lf 12550774947) (lf 6936768495413189017636) (lf 12550774947) (lf 12550774947)) (lf 53332287348821) (lf 68727732019293) (lf 1035933474928508992))) (node (node (node (lf 106507) (lf 84671522357256) (lf 106507) (lf 106507)) (lf 9002857884217955877012) (lf 141302345490653) (lf 3277083)) (node (node (lf 10330573028832560988180) (lf 120955809267726) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 12819325087) (lf 136904835670185) (lf 702645112269930520)) (node (node (lf 88253503491431971867082756) (lf 129753378816036) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6241755149) (lf 2023651) (lf 7896107275837910876200)) (node (lf 59927477723173) (lf 66526963769369) (lf 9445872513899808129212) (lf 1035937872975020104)))) (node (node (node (node (lf 1335429) (lf 1135043453861691504) (lf 1335429) (lf 1335429)) (lf 130304812884133) (lf 1810525) (lf 70927023841345)) (node (node (lf 3288457225) (lf 8559955859918876213260) (lf 3288457225) (lf 3288457225)) (lf 12953526453) (lf 16443547813) (lf 3195211)) (node (node (lf 1286173) (lf 8707754993589701623822) (lf 1286173) (lf 1286173)) (lf 15369576581) (lf 110016824881924623630434348) (lf 954846691403137048)) (node (node (lf 15503532199) (lf 13288276038) (lf 15503532199) (lf 15503532199)) (lf 1687752) (lf 16443547829) (lf 1035920280788975656))) (node (node (node (lf 11074117765) (lf 12013830180) (lf 11074117765) (lf 11074117765)) (lf 12819226767) (lf 1135030266232520860) (lf 3318163)) (node (node (lf 83418980840616371656237060) (lf 8707601870102859120652) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 16845873339) (lf 57731273498697) (lf 3318163)) (node (node (lf 121508719730843) (lf 96766955749396) (lf 121508719730843) (lf 121508719730843)) (lf 963883583378350214) (lf 110620845065368920025317422) (lf 8412471988117571960860)) (node (node (lf 128104447385737) (lf 130856648556636) (lf 128104447385737) (lf 128104447385737)) (lf 14832803989) (lf 8389615675) (lf 7084360467899201519662))) (node (node (node (lf 13355901063) (lf 15839158380) (lf 13355901063) (lf 13355901063)) (lf 1532083) (lf 9371954918371161194702) (lf 3440913)) (node (node (lf 10268893319) (lf 8191020979543525720078) (lf 10268893319) (lf 10268893319)) (lf 139100905906333) (lf 62129453998121) (lf 3449251)) (node (node (lf 122608365592719) (lf 122056126218266) (lf 122608365592719) (lf 122608365592719)) (lf 1646729) (lf 70926084202545) (lf 9298122870339612098590)) (node (node (lf 128654538801314) (lf 8560280138883256778800) (lf 128654538801314) (lf 128654538801314)) (lf 66526963769431) (lf 68727329366109) (lf 9298276011418640646208))) (node (node (node (lf 81000834017453136196747268) (lf 108860778528776) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 1515671) (lf 15504023779) (lf 3260709)) (node (node (lf 84122707067016) (lf 130851414065166) (lf 84122707067016) (lf 84122707067016)) (lf 17114325151) (lf 1925227) (lf 7379409281792660979736)) (node (node (lf 88255274414894044227608580) (lf 108863462883376) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 5302181903) (lf 2056403) (lf 9150485872852442087464)) (node (lf 12685025453) (lf 103972048137830297584173080) (lf 70927023726687) (lf 1144024264971518024)))) (node (node (node (node (lf 89070240841860) (lf 12013600776) (lf 89070240841860) (lf 89070240841860)) (lf 1433647) (lf 105181121531399715726917660) (lf 70926889590897)) (node (node (lf 1812111379) (lf 96766418878476) (lf 1812111379) (lf 1812111379)) (lf 12953526441) (lf 131407277777123) (lf 3342667)) (node (node (lf 33537051025421) (lf 1152999578523074574) (lf 33537051025421) (lf 33537051025421)) (lf 15302459524) (lf 139104127590573) (lf 963853890657894424)) (node (node (lf 1384489) (lf 129755660517446) (lf 1384489) (lf 1384489)) (lf 14698586323) (lf 2089207) (lf 1144006672785473576))) (node (node (node (lf 1351813) (lf 11812134960) (lf 1351813) (lf 1351813)) (lf 8781505959783715618958) (lf 53332690001951) (lf 3227913)) (node (node (lf 99516339658901) (lf 8117459182130410602508) (lf 99516339658901) (lf 99516339658901)) (lf 9224227824150620029082) (lf 62129454243881) (lf 3178861)) (node (node (lf 121508719730829) (lf 120956211920916) (lf 121508719730829) (lf 121508719730829)) (lf 1646665) (lf 140203773485231) (lf 8486276978811053899804)) (node (node (lf 128105521160329) (lf 130856782774366) (lf 128105521160329) (lf 128105521160329)) (lf 52232775721031) (lf 16980598971) (lf 1035923579323858990))) (node (node (node (lf 2751668233) (lf 17181335680) (lf 2751668233) (lf 2751668233)) (lf 33538661720085) (lf 9371954918370892693662) (lf 3227925)) (node (node (lf 10671546503) (lf 9445399576558056931342) (lf 10671546503) (lf 10671546503)) (lf 1564735) (lf 108807751456828358694338600) (lf 3416479)) (node (node (lf 999903581552459918) (lf 140747824168986) (lf 999903581552459918) (lf 999903581552459918)) (lf 876621) (lf 70926084153393) (lf 810740299420041256)) (node (node (lf 1417261) (lf 8707908158857985982556) (lf 1417261) (lf 1417261)) (lf 66526426882073) (lf 139105067180221) (lf 8486466154184659615816))) (node (node (node (lf 11544002701) (lf 127552476479496) (lf 11544002701) (lf 11544002701)) (lf 1466519) (lf 15504007331) (lf 3309885)) (node (node (lf 85232590831888008332066826) (lf 8191093037137563779086) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 141300197744817) (lf 16846266603) (lf 8412471985918548705304)) (node (node (lf 125905424130181) (lf 127555160834096) (lf 125905424130181) (lf 125905424130181)) (lf 1695943) (lf 1728691) (lf 8486457129393218813992)) (node (lf 11611185293) (lf 6241869851) (lf 141304358887615) (lf 9150593983432754987092)))) (node (node (node (node (lf 1409392645) (lf 12013649934) (lf 1409392645) (lf 1409392645)) (lf 11879702671) (lf 139103322218715) (lf 116061638510494949099438144)) (node (node (lf 10403111059) (lf 120955675049996) (lf 10403111059) (lf 10403111059)) (lf 16711622825) (lf 9076870068535266394310) (lf 3195229)) (node (node (lf 51129237020685) (lf 8560289127390813863950) (lf 51129237020685) (lf 51129237020685)) (lf 56630687899719) (lf 1135037413930598572) (lf 1026904285441196056)) (node (node (lf 57727649128457) (lf 14898937944) (lf 57727649128457) (lf 57727649128457)) (lf 14698569875) (lf 70926621024345) (lf 8486313016404165951532))) (node (node (node (lf 4764852231) (lf 1466456) (lf 4764852231) (lf 4764852231)) (lf 7583834161) (lf 105785658228184424395685918) (lf 3195149)) (node (node (lf 117110136348821) (lf 8560280119092047478796) (lf 117110136348821) (lf 117110136348821)) (lf 68723570860077) (lf 66528037642341) (lf 3309933)) (node (node (lf 990895282651873420) (lf 130851816718356) (lf 990895282651873420) (lf 990895282651873420)) (lf 57730333745161) (lf 1144045712696787118) (lf 1026906484464451612)) (node (node (lf 8560118009301034123400) (lf 140753058660456) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1108007568553951430) (lf 16846250171) (lf 9298122882434240004148))) (node (node (node (lf 900812293645844612) (lf 7305541231908302716936) (lf 900812293645844612) (lf 900812293645844612)) (lf 103915996881045) (lf 70925010329689) (lf 3490073)) (node (node (lf 1253401) (lf 96766553096206) (lf 1253401) (lf 1253401)) (lf 12953575599) (lf 128108608659657) (lf 7822122132363240767512)) (node (node (lf 15235063971) (lf 11006574628) (lf 15235063971) (lf 15235063971)) (lf 1925327) (lf 2007267) (lf 9297996775047603634216)) (node (lf 33538393350157) (lf 48933972287513) (lf 139104127525053) (lf 9150593976835685220424))) (node (node (node (lf 81605370723245044522893318) (lf 8117459179931387346952) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 1368215) (lf 15638241507) (lf 3547567)) (node (node (lf 120409073885339) (lf 8781442890692871716878) (lf 120409073885339) (lf 120409073885339)) (lf 1153027620231151792) (lf 1958123) (lf 7379508360984463310872)) (node (node (lf 8412526040113757855906) (lf 108864268189756) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14966972615) (lf 16980582645) (lf 8265105207707556298792)) (node (lf 15906218125) (lf 16846135515) (lf 9445881521099734106334) (lf 1035945569556414550))))))
set_option maxRecDepth 524288 in
private def p19410 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18b234ac6d30d851a4e36986a88ab31b242ac435b8d260d6a348c69106b51a3e347835a8d1b1a541ad462d8d1a0d6a004c62d001129ce0158316940716545014a4f8b32293a530c39d14c1291e2cb8a46949716645254a1d8b2a287214dc59505351c462ca8710943f166450f41c18b3207022ffc5970bfd181e2cb86068c03165c30045ab8b2a16aa2d2c5950b4918162cb860484cb093413244a38b32128a253c599094d127e2cc849e93bb16644ee44a18b321282252c599094906ce2cd81b2877f166c1df43c18b360f021e2c59b078908ce1c482328ad715ac5394a4586fa29ea51fc1f9148913962728a3e960701341c189fa8d5b1b143564a5580ce044404b8a5500dd2c060f68a4295ff00dc1d6848f06352bf62f7881095bf0ffc56f4afb8052057400b4af9876e0d6c191868f0daa1a0a57bc35d0859088e11182848d8f1abc3634af588fe121c2bc4af38bde14c2538c38914e12bc610e8aef808601141424aed89e214c2269c49509a52bae0f880768c77009403940658cf218ea031c06300160192574c5870bc52b9e27f8221039d2b962358390830f174420b417f830e003c0bf4233809608cc0434ae38b0e17a2570c39708192b7e1fe8578836f06dc14246638daa198a56ec231156d2a762808a9c89db13b4275846f094d2ac6203814b15612b6e44c89830232251a31fc6d50c7d2b660ba81ba95af00dc18b49e1849e278256ac3fb08592ac6558810695a716ec3014ad18ba2143a117c22f05090ade12782e7056d2b3e17082fd04de0552566cacd0246046c4484acd913e045c4a64acb8026278a3c1c5950f052b262b684fd0946150a563c09110f12b1612782b6958708c427f81ce958309540624abf8a0615e255ec1f7157705740e943c38b360f0a55cc3950af12ade27f853e956b00b4092809b018d2ace0868ab180220212557caa10af12ab6066829c94ef052c53b46358c6a195636a865495570d341c54aa984f60bf2553c42b075a2a961d38a808caf1b2c32b4aa382ba060a550c50106c52a7e28185010af12a0627d836294a7166c52944fb89fa13ec2bc415787f62a040ab8454953b058c0ea4a9b8bea14fa54cc02f03ee01e254ac4ff15292a5e27f8362952b07dc5214a9382ba05f2548c01314f12a3e02089e2951b0d3c5324a2d83ee28b2542c02f02ba2a12545c46907212a2635e82c30ceb1b1433a46478cf2191a543c231010d1a7e36a869e950b07dc0be4a8387f61152540c3fb0bea119c22a4a7f846213fc5214a7d8062122418b45eb813617aa53dc041010929e627f81d494ef026c203810694eb166c2cb844e94e709d42ba84a094e308a404346678d8a199a537c6bf0d4929b61298251002d29ae4f3850e94d3067c3b64a6789320d0c1984a65806a0ebc18a429d80be017414e80f094c70da400f806f13ce143235fc6af0d7d115e14e80f288a7115c1ae845288a30d7c1b0845094c303541e04a498b2e0ba452446038b2e180a52fc897023225ca34bc69706b516a62ca85a89447165451146378d9618da2d6c5950b592976045886a8d731b5435c4a038542280a52dc26f04d605422d3c595053e169a52cc3f9028a03da52bc6810d6d295607b86610c79288e2738a2294a70e541e14a518232219a527c18f09451b46176853c8d9f165c2d885fe8d9b022c46c467d8cfa1b3c36646318c621b42133c24d04cd055e2d885e282a7054c13d8156949b0454448465d8d9e1972525c46f094529262de86028cbf046449b46318c62197a131c24d04c50a9e2d7824b84960a9a523c5b10c01291627c8a4382ba073a32cc6c50cb117ae200810684c3093413045e78bd615742f34a418b3603441ca83c0947f16542c08710947b161c2f48a3b8ada124251bc595146d28e62c485e88ef716543bd43038b32064423b84a081eb15742b783b281df03d413780ee85ff0c0c13582fe946f0a7c2c185aa946b09ac13c81bc8c1f1f24407860f102128ce04d8106946300c40394a2f853a06fa35ac0b9005a01ca14cc29901e50bee17d82f7050918be31786b4945b00bc03a4a2b805a04cc039429b853616b2514c031062d289e2ca8a22944b00c403a4a23853e16b23c2c78504f61812510c20300e91e162cb83c10ade17fa0e0c18f094906ee0dd826d03811c4614f85aa8e1b1c343888719078e1c6a3c1c2a10b591dee15085aa87b70f6c3c18785078e1dea1edc3db0efe0f243ba43db879e0f6c3b9470d8e161c4c1e4870c8e170f3c1ed870a943f065423784a0943b16042d24a1b844214f250cc417142f190c351c6c50d45285627c8362942713cc1b14a11880615e2507c4f30a352836105807494170ddc1c74a0986fa0e3a503c40706c5281600789fc940715fc2d44a0183fe01d24ffc37d13f527f60f8807493f7087c04349f98026003c4fbc1b500bd27d602f805d13e70a740dc46818da61a024f8c013001e017a4f7c5490a1927b60d5805e835f06bc02f49eb86f60e3a05ac2ef0b6202d24f4c2050a35192636986488cc31b4c330464b8cc61b5432549e78d7e1abc32249e58c8219b6365866c93c70df404340b58b2e11343108602816302c405a801693c30ba42de82b682ef05c40bb801693bf277c40484c30f21277e25584b10f2512be25584af0fd927760c784a08367063c2718329094506960d981a50509) (ReplayFast.packedGroup 6 0x11fc24b8b7c82df066c12b816e8ed3035400b471b8b32165c2a147138fea22ca384c1eb03d2271a381c703139a07944e4470383be076c4e543e583b222ba1f1c2eb05ce29e21e6c3cd07c60f9438183cf0e110f961eb83d10fbd0f8e1e687d50e020f9c3ed43cd879a0f9438983e30e310f961f483e50ff50f361e683d307aa1c6a03fc03f06de01fa264c4c90ed122b60f181dd03c222b2455c4bb0e851e4626684b70fd1133e25a84cb099e1e423fbc5990b2e14e23fac1e711551fc602783308f7709dc0298a6c8e1b0edc12b87ba8b431c342d087f107a20f2c3fb47f18fea0f743fd45a187c216841eb87f097cf137c52544c997ce132426784c10f1513265f387930992201a5f3c4cb09a213143c447698ed22f9c3f184c70fd92f9e26184cd0fc91da63b6876f097e1da25f2c37b0715104e50b841297c70d8408181d481af035c066805c941b00945064be186fa0e325efc37907212f7609b820700ed29ae1b48a6b00dd2f6e1db8bd9807e0c8a07bc3f701ed2f5e27c81d297ab07fc5124b4d874a2c82388c63d00dd096e075825b018119f6085801503a506de1be81b68c63026c2dac2ad0215139e27387108b6716cc2da83628b6f002c009818486970d2c02381b08633139451b83188b2713fc58042dd85ba2b122c5c04d169915f64dd89bf0b9226aa073c57d07c2039c318859285e7162c2db8ac504d60b9451f82628517186414585930cfa0bca5e9c4f30a392f462d88602979f0fec5e6c38506c502561828094979713543178688979316dc0e94bc785de181a510c02f14412eb65d68a32978b0d8428d4b3380920bea233c46716652c361d88b0c974b10040854b33870a2cca5b3c11907ee104a1adc35b0d461042290c5210a3616cc5b34ac196420fd45d244f5842e02220b5c4f709ea0eb41d38578812b29ec2788684801319ac004816b012a2b025c3c48d170d2f0e1fb868e978311cc237801706660cc41bf8a60977f0dfc5204bbd86fe0cc25adc40702b12c7e27f8b1e82f300c40bc4add89fe2d6a346cadd0d192eee2db8ac4829b05340424bb98026073a5dbc4050a060d8a55ac40508062e9a348c6bf0d191a16342869082f3026c55a817900f12dce1a88b72976b04945184bb3804a04b60968072976300944fe4aeb825a2baa5d7c38702962c3a5d6c2e702152eae1b281dd13dd2ea62058409174f12042458578974b1a8c1ad4aad955a01721ecc3d9078e0c8a5d1c12d14612e863428664973f03641e249ef89e227ba0dbc04113f5069e0d381b6973b161c2484b9b86e218b2111c0850446021a5ccc29304c92e5e0f6817c972b196c3534b9382ba07e40c0422f845608ba111c2eb04452e461ce83c2971f050c22c4b8d8252026c085442b87f610aa1ddc3bb07412e2e04e83b9074119ce30d86ea8ab319cc2ac4b8984d6055253dc36d14f52e1e102817e96d32da41b14b8581d62bba5c1c4fb163d2e06028828495f7057457d4b7f89e62c7a5bec16308f127a624689e896f7123452a4b79839e074c0c582e5046d06c61c081b096ef12145144b758cae1992369c1450da52dce2428a7296e30edc1904b6f892a1f5a5b6c21b039d2dae1db8b2116c20c861b6849506412da627b8b6789ea15e257ec59f15f92d962c7826696c7025c08886c496c31a143504b5f876e0c8a5aec1f30a352d6e11881d496b3123456b4b5789f207cc0e745158902122c1858adf086214541b14b55881215e25a9cadf06c527a627989e8967313e40f98b3896a313e428d4b4f804a28025a6c383010d2a1e1c48a86966b00ac59a45d98bb215e25a5c2910b220992105c20b14492d2601b848d06350ba617485bd0c0d2d1e23784a0968b0d7c28d4b43872a0f025a0c02500e92c861fa8b20967f0b945624b3d887a1ab43434b3b8b121792319c6810c652ce6242851a966f00b40634b35868a011c02e4b338bea113a07bc097022a03da598c5c1056d2cbe14280d301ae005a596c3650b9215542894b2b80220172594c1f115cd2c9e24c832c964b043c5184b238b7615e2590c45d08252c7e1c28a06963b2b1454e4b1b862a2c662c68490962f008c0b780ad08f60e8c18d4b1586ca17242aa850e82f3030c2c781790526098a02dcaef00b52c4e32d86c0962307c4512467b86c214e2338c2f30ce219ea587c21f01112c361d585789617047c00f806e961300d418d4b0786b2105a582c483091e15e257dc1ed03012b76363852e959300ac023834500bd2ac633083f7156203da07dc66107ee03ec558c0070c592a6e1fb809701f529ee24a832494cf0c94531c52f14b31b1c3444a55806a0ebc18d478586be073a298c4f1043214c20d8c4990661068e0d181b105091c2e1c1804d01091b660238afa82af0e140ab46d78aca2b2236ac06714c51b4e00f8a548d970e1454546c9870a2a6a362c06b14b1197e088865e8d87165c3c245a187ce1c2a2c9c5930b410c9e182832681f701ac07d40f980d603e2190c30506410c961828324895f12b425740f780d603da03fc06900fd0c8e182832280df019c03746b387122b7233fc387156119e61c08a668ce719fc33946518cfe194232dc6790cb5193633c864c8d1f1b5434740098daa0022335c6d50cd519c636b86708d5f1abc36c46778d5e19da34dc6c50d351aa636586b28d0b1b2c342462d8da6)) (q (ReplayFast.packedGroup 6 0x12640d887f10bee06925e0cb3f0219168e0918bc083630e0424c81b109d61fc402885a3050a17de11385f70a7531de2358be4957f075454e8abe885711942154711822231dc38840998132324a650c11f0b9229aa0d7c041035d057e0af8016993f0934062473f898e1cfa64ec1950949326e292843a9933140c0e7428f851e0a1263bc37118ed29be071811501511a36278868c86af29bc1ab4a7f83c217441ab450b846205742858a7e948f174408d84168c47188c5234c97807a2d7a64ac4f106da18b2347c4f106da1a3a285c1f50a1629e2038c02d026207ec0384c9381360552648c133085911e60af84788a1f0bc42874c8f82ba07d412c8184991b0e242cb85990a8708c427f854298170094605409f813e005a0c1c24d04a2060a645c68d08722032117c127021504060ae8c8a81bb005c04c822e81a703a404c80dc8107021c1af8387002e075404180d30201322e0fa8bf6991304d42164c81805206b464048b383ea22ca559c1e115a12a261c3814b1565155608181d48a1f07842aa85cb1512143a643c25f05a1321600280ac84ab09540574c8382ba0ab40fa81cc990309740be4c0d83f6303263bc06b18ed30b62038c2c85fb0b8417e410185ce04040aa4b8d88022e3263fc22501120b84122465f8cbe31fc08f894c98ff197c496414d8092053263ec3f70232105a111c04b044531ee112808896bb13e45ae4c798412307263bc3f90c5905fe0d4817e98eb094c127810a98e7057428f4c718136049c019825f018d2cfe2058b548a3f074c59f81ce85930614164851e916700cc12f88b298df1254531417f84b205fa616c09b0219098e2c7826297a317745e84bf38486091414b81bc95e70dc457942f9892a152c2f7880c84930be41244beb86a60e3a5edc36d18592f060f58bf282df008c0b74b8f8ace2f0207dc06b01f52ac60358ab08da70dac5f5428d87f21b4a073c28d01cd05e60bc88b48a631524298470986de2f6a289c1e30e11133e267851284b7009c12d47bb84ea1eea4fcc35313f1271e1bc89c6892f07d45c742f38a02125a164c2c905e52c2e1b38b0a9537045454d4bef89f22fba501c627140531b6018831496fb14045be4a618b362982635c35f0a3931a619b8a0a98cf011c1a489ec868f0d1c5054c6586a627aa625c3791895318e147830098c31524297443d87ea10f262fc37706920e3a62ec22117e11b46368853898b711bc27089dc97ef00cc5fb4079806201e22f5c1290bd531661a28a7298af0d3c5394c5588d60e2a629c1ef055208740e64c51842601d2627c1e900dd3136279853c989711941c849ed805227b20d7c029035d31261a98a0a8b5316a42af8581094e13a2623c02b13ef0d444fb4c4586ee0cba4e4c025008e0ddc4e4441f883e0d8a621c4ff03a131062c185a495030e9c20e8a80987f0d342444a1b89fe286a244c48915ad30f618283f506d618b261dc34d13d530e629e853b05de13f42268602986f0cf404a4c35869a121418b4c3386ee0d041c74c3189f2073a598c02b068a0c52081c103166130be0168078985b01a401f8339012930ae21d83271853149c2864c27872a0efa612c34f071d2e6e1fa8b9a958b0cf453d4a8f89e215142864a45869e27aa36bc6d7158903ae0208a4501d62a3a2a0c0970c9514ee2a0835f0a75308e04d810496bf0dac5af4adb81a203c22c9c2210b252b364a381451309138e5668ada8367138c2b981b289c7138c19481c10bea0efa273c58309cd27962bf85a48af70bb4302416d93ca05b2145c57b05150a562c28c2284cb0a541324c23852a16aa610c2950b0a098a60fc5dd0a3930762ef851c98370da403740eb85d6017402f80d7155a03ac0c582849833160c3bd464b828a1b14325807e859b0b3417f4c17805209640d6817c8b6b10042da4c1187f60de46084c15880204bc6074c13850a08bc15481cc8c63049c3184c1188ca1152607c2ad021130360958076805f00bc606420d805e083403a4c0d841a01e2605c1f700e90b0e17882c284c30a4c1304c0985660732603c03f14f50fb61d283ec980b08a42c5478583ca01ba0f8c1f10f09300e009830306612e061b68b8094c70db45318b8095f700a457d4c01893e12942b68a9d154209e42038ac497ff0ddc1a4804706612ff6237849e8c6b016431a80a68c6718cc02c4bfb839a005408542c38b9a0b0a5fcc29104c12fde12f817c948707d45214bf5824e29da5f9c5d109e229aa5f8c2ad03a12fbe0fc8aba8f0b087c03a800b001e1e140434bed80822ab45224beb867600f41db8b3d06452fa601281fb00e92f661a88a72977b0d041894b8f82ba0ab40e94b81807a0c9259bc46507192c9e0ae81cc939b1afc28449cb86820c524e4c34900ba0cbc068829c8147028c1d049c788d20e2a209c41300dd16262c483b2809f013c5c048b580620c6a459c15d030922be2f68b8e8ff701341c1832e8f4f0e0459347a586f20e323d1c37d07211e86015831a8f3b0dbc5ec479b884a16242f04791889a0bbc30240bb87862ef41e040b3817602cc00b476f960a1dae01b831a8a271e443b784b30ed50cd61e0833485831c0c45a42bd857a1e9c3d082b90f490af616087a3057a1e72160c2bb05821e6a285c9e10a85032e06780cb002d0d5e28583570a251fd61268253166d1f7e0cd8788892f) (q (ReplayFast.packedGroup 6 0x62c11b4d63806e057458081ed19321404582876f0af216440c24a138712284a385c70b010a01241e24d6189f2074228fc5c10a3d357e01689fc9abb1ad46364caf869a282251dc55d14752f2e2248b9e8ae715cc2b6840c960f1a7c35c8b068f1732bc35e478786d62f2a263c4b70f1512ee3c384bb0f1212b43c744bb898e12ec4014787899a12cc25f8786959b2b344704d5b86ee0d8a109c13104252da655a8b689ab30eac1d88520978b2ad45e24bcd89e62f326abc53f0a7206542514c2f86ee0d041c64abf806a2e9c18b451586ba1452524c5250ffd102e24a87228813102c2048af48427084c61747cd83f604f2309ca4914f10a46126829105090ad615a8abe8b870d741af85c28c1f183430786130f993556023834500562cd402f8a4118b60cca59ec02b167931f60ff8c7c9aa70e1c5454d5189f21462678ccf10d1101860158345008e01826a7c199033e2592306c5ed0c1914261b28508969b0d9c5a64cb983de32e20bcc12502f114c61ba85309a9b0dec54b4bad81362eb2653cc8719cd2e2e2018b8a9723057465341af86a606ba069c04301a52cae27f8b2a81ab03545c84635803618d204ac36d0129352e2dc83628c7318bc31c4c978676325a67ac01d19e935261d58af49a8f0edc5b7c33916dd0fb622e83ec97970cec5e54d45860a32526a1c09d160906c61a181b0966729c41198b329a830d3c1c9469189e21a444f744918ae612420b4c1dd02d134fe29c86d115a534f60188c349a770d7c28c4d39808a010c0318cbf09d934de1bd83909a6b0d04504455f8ae6157c1d94d33869a0e3a698ca1d18822c22697c34d17c9040e1be8a8709fe08c400983630112040c53c4d2d875e34ae01a89ca9a530d345324d27869e0e32692c42718d9348e235839298bb03640864b43865a1fc45a14b2b83de3172006c00d16552aee0fa8aba9433047c50c8b0a9a43048c3c24d1f8bda10ea5b5cc07102b2964297c545092a13c41b6852e90270fdc22e814506e51f3e22e83728f970ce45b54703801a004402f45138a261c0a30ec2e503a51866309860f0c23184c30c460d8c1a183c30987ca8c1b184430a860d0f9d186e17582368c33186c40a46138c3a184c30c47cb8c22182c3e546198c32204a5c7c2770aee0f02216c401025210b2117c40b045d2cf662c8345008e2e3c59e4079916a01e428b84309a3b07ac08e86d48937126c58c4d1b86fe3466023833118b6017a644c46519110e862bc83ab0741345e0058051168e0c5a68ac34f166d344e27c850109212ace27883650a922aca59bc379166d34462c185aa98fb01d4007851e97c311a45f24b3d98b22c6459847fb8e162f8422487fa88ef0d9c63e412b825600ba0c8c19108ee128a583cb070a2103760ae80dc86e70dcc1db8b3d0f39343e2c183950765033e2468c56819b0334067808499c30df4572444b8896110c1b14251837a338414241cd84a2093c0f681cc9a1b01341c1833095bb09441278adc9a17121428c4d0983fa2f5e128824f17ad341e0fd8a249a0b09d41398251049e07340e984ff046d1fd61d787f49a07081c09e4cb581e6030263ac251049e32d25adc27304ee093c129810516b631d2680c251049e07cc5eb4cef828a20aa626c229071231323fac1330fe92a262038a88990f010467740c381860a4c063422f81360ac41174bfb8402321a5c3c21f03de2fea0e0c1c117fa0c0c0c0452d8a5a1a2212acb49170e0e8c12a4ac5807a2b1267fc21f03de0ab40e64cfd890a0c4a67dc36d076e325c2f78cf98d0e1ab421d4c2d829630b267bc09b045d30de01e836d186d2f2e18283f50d0a325a284c5c90a112e0624a8545067a067423e8bcb170133d619e803d033a18cc53d4a5794f6295c2864bfb880204bc5fd4cf387ea1b4a678c62f09b12d3608f8b0b142e2d32677c02b14d933b61b685ef08be0edc21f4ceb9462009c02e80b918d91e16010878499d3167c3f44b7186722dc2673c02b069e03aa2f1c56f0bc5337e23e8cde84930824124416d823a095c0b6806e829b0e1c0a64b57843e2d5a672c49519c7167c2a588088cdf1964337426184c2018a670c2e1048d0cd62bb856b066914b6363852c99bf07a427885450da933760f781ce99b711a45ef4cd199a22192666cccd11cd336626787ed0fce12ec3b64cd796b6042a0d0c1a903420a12604c21d18110afe15f8418988b011c1a48c4499ab09fc13680f099a70de41c74cd1823a21b25fdc2ad17f52f265e4851e999f07cc28e4ccd82462382665c361086116a61c984eb08d627ac2d484ec999305840ea4ad588ca2b52663c08b10ed331604588689987101c31840e981d2016a660c08b10f129465288872970b009c02f8b8500c532fe15080f0997b042c08382e702b1327e1298c9e99770de422c44eb8b3216542754cb9843a0bd412045b5825e16d2573c1ef15cd32de2368390851f09341474cb5844229e255bc221156d2fc6340863c95cf18c41b08bf0856f2b9c1148a790d6607bc2de82b682ff08040bf4cb389321e9c3f885390da20f042b78602996307bc5734b998b1e2e62657c6a308310cce0238332995b085c6414afb83562bea284c4f10a8e1422655c4f10a8a1422654c35d071d329e0f681d2994b151c27885cb023a29aa651c11d00dd324e08786d4887b0edc21e41b18702) (ReplayFast.packedGroup 6 0xed42f68cba8aeb28c45ec848706a231b44a481651a2a29941d38137129e24b4133894b077e1c344a3456b811e23621f7c0b5128a0fbc244c09110cd108e61d895487df02d44a2882d1056339c128c08d11b1032e06580f0847b0d442444207884e108c2148aa6816b20b441580b512a608f44a18c331292081c1f7895108fa15d4588889106d207a41a7894b10ce162c4aa837b011615ac46c8229046629c40448049171209422b5c0b512a630cc4a48575047a250c588889103d20da41f7895108fa081c4a5858b12aa0dec1a7886701160e4446c8229046615ac0444575807e00f446c81b710cd158e5128d0314610fbe1a6820798662524182823d128602d44a9882d040e219c0db88d900d200fc2b1889106d207a45228c5700560c544aa847b074613c42ba8a65129625342c58951036a311c1c9838f00c6011422d837901be13b44a7859d17360edc34c83ee8b1713c42a2833914ad15d605a8953040e219c522895509e2315c23d823d1286158c44881e906d230cc4a481b711b200fc416892d0aea254466f85450cbe143459b86b7129e252c340833916bd15d652281b51a72311a2b1c2071762219a103ca0911b2158c6af8c6d144a28c410383928a770eb45404207840e109c09e42ef940a2ca211ec23d1866252211ec23d12aa2884448837b063a30fc52288670722022c46c8229046629c404480490ad60ba60aa82ef0a760ba429f456b86f611a4271c44518720d8c174c475094508f661f85231442224411e894918ce219c1a08ad70d9a343450f858a847b02d44a989510a8a13c4416882b092a0ba40f684e311b206dc433833d14c6085c11e44e392a207b424a831d016a254c2a2852314422244416882b006e0704271894702ba314c2b5834f13da305c57744e39442224405a895303d61eb2174c1ed016a2884448895106fa00dc1bc815306be12541b68305063a254c2a285230382253c278852306d2019c3aa8b9116020ba410b8c8a816b169c43380b5019e250a05ac5a710ce28342ba837712920de405a89550d2e254424a834f18ae00ac1c9848b17fa0c540f98891129e31ac187842512ae17744a384e3027e079439b46978b4e17fe5b988668b4f15d41be88d90416158a2bac575041622422bac57511b216165ab821f159515d6612856b8116219a2b1c08b112102d605a8a4510cd02d61bd820b13d622441a0808b11b202d43d14243869a0c5a11fc19d12cd08f60438049048631fc0d0423b847e08f411d873a847f1ccc11f872c81bb00cc06e44bd85c62b4a132c2650066308225cc2eb165d09962c2826481b7036c3b444af872a02ea1c1c2cb17750cd62ff86cf0a390c3e25485230c12152c2f786cf0fde203425c84bd1022169c3cb427388be0c3a0acc4f106ea1a5a076c83501da2914619883d10a60d3c1c7837902b220fc1db884682b3094c127834f19520e3c1bc8277036e09cc5228c3302b204342b886070aee0f0c13a8575094e1d2c40f8cef108d0c3e19d8cfa81db20d4076830f066a1d32187ca09069a212a076c30f01d90cd640f808b102d03b625485750ac609d4134827704a616ac61984a300a60cd419b80ed095e05dc0de433584ea09dc6198053070629b2187c835066a0c3c2b582290b1620f22b5c83f071208a42ba84a904ea0c7425188170e9a02241c8853d09de14ec033844d1086211c1b38786861f0cd441a874d0aee09dc1be8c33072228241e18337061e29b401c883d102e158c13484a90b5620fc421836708b612a42b5806710a6125453d86870d5a1c64423846919c6215a38cc36d07ea0edc3c38a4908750cd641a883f1896205c25483350e3220f21c1c575095209d4251856304d216ac01b81bd061e336219ac277009a0e0c53883348e332e3c423803d067e2d7c343869b076e158c13484a90b5609dc126825319c22824079830f10ae167c38c83eb01c60e8c0628828861f0d3c1a6827504d200dc18781bd1a491d36588881a8e971d343a885270e95186630686190fa5349625485750ac609d413483410b56128c1944d0d8682343266bc341145119e631d8d27069e349227ec67900160d0c3d384fd062a0c5c5b4c39515e92d562458b68949b022c46e49df808a017a455cd1303a1201e2038cf6900b0b8c30148038cbe200c44f45698ad20eca401ca4d11191f863f089728fcb21cc04588e68fc3227c04888728e8b33dc1178b5489a313444a8473192ee023447544d189a226aa111c2810445134608c88a2896b012c04242159aa20852257c4af0969133e1708154816f0a4c05b41a383462e12265c1ed164d1316199832f07020c0a076c0ed19b2133c25c84d10f1d130626084c50e6212cc39944c5899a22aa260c7350e8e12dc3a240ed99b2133c40484bd0f2502de05b80ec895f12bc26087e9097e1f9a25ac4c5096a200c2658804896b12e425a8806898b1f943f084b30fc5130626084c51011131e66b8104865312ec4ef8807098e2012041c1610096020a0c6c329078506260c6818894df006c1d28a6e9a37346c6aa45378a96167c408445186c21164228853705da11a43004c9189fa0d8a555c469155511de23085c908ed31361d78c90816b13cc1198229189a2f9c044853f016a14622bfc5a5143a15fc28c4c438442310a0c4c189002d17fe2dc85fe87d70edc22f83ea9acb)))) (q (q (ReplayFast.packedGroup 6 0x75c4038111125d201e497834f0c460da400f806f0c82195c00f80630746037c054809701691f3e0f7819713a21f3c0f781d7100e251420389da8fdf315c3f7862293b724bc4b98975169a25c24a2c1ef03ea25644a281ef021e24bc66f8d4d12f525160eb81ef03ea0ab440381fd0212050c49788df13b62c2c4b948078b6a0d3c38147cf83de25ba082c9d703de07d44e78c4513a207ec0eb8945055a33dc04d85b5024e041440383f3028625bc46f897312ea25c419c87ce93b718f4324807f042e2a7462b8b190c4525166228c570c460d3c1d7847b13b225144b7836912b2237c4b98971004200fc19c858b00de204c4bd864312ea1a8c5f0847712f9276652f80b493af07bc0fe897893a70da454749d19072329a4e7c1ef12ed254e0fa8d4f03de254c4bb432f86ee0d041978d170659254e0f781f512a5255e56a895586f220aa4a9cd4f033a2562210c1e7084125464a889d713a215344ed495192a2273c2a289d292a315242a989d88ce309bc554435183c20d421f2c09111290b66071897084970b64338824a8583262428983e50581253e137827f037d2536047887a9287023442e45af85ca2fba125c5af05b20aec125461b8316186a33ec89f0ba222620b6c02302d9185627c867c898b082460f422b808e1312041c22b0105184630a86108ed30fec6444625803e250a107c379155506be10781ae8c470d3c3b444bd8c4a12f2028c38100a10b8e171862292970e046594711803e1c420b6c1e502d9252600f8ca089db13ac276494786ce28624a1c1eb19491a3e182868e82df07640b7492d828a02d20b3c09110f90016002816691b302444be489180de285c20c486796c62e8438440e5870e101464840c98192039241ec04700860f0a416c11d0f0920ae1fd83ad074e1eb22f1c5610bc51b5e11086d68cfb0ab40fe867c90530dec0cac195149614e240ac4a317fa0dec0ca480d8d2e0c5a23ac4a3094a11d42fe83850a7d0a4e1678292802b042c00a81d486af0d946368a29074611ec1ab84188f4f0d0c3d344df86da299a149c429167506b60ae81f5182d05f60d6802900c627c4149817c813f010c04f42e189be2ff216fc2e105be02223f7c55f1631145e28b8ae28fa710a451c438381fa0b9c1c144bd888612f217eca5b05f9065629c81950a7d1f26246851a8f5b2edc55747a9807a038c02c479d811a25e23b4c02b06291d461fb811b03ce0d5c20b46d789fe29e466e89e10dad10c61ff85b308611cee50e8c4106351cde5fe87d68e5b20545b843eb8b3e0faa088c11101691c662f783710a5b12542968ac48e1b13e40fe8c1c8d9f166c2cc832c8d9b167c22f83f08d332b7c55242d184d609bc07e8154857b0b4415e896c8d2f2ad45e6402f826200ba2ffc31d092a2ff440445dd86ee0d2468c416182c208ac61841af89f2125c0d745a784f209ac0df435b87ea0dc41ad456b89e615fa24ec09714dd12260d08246884700ac68d442183ba25b21f7cbc90a390ea60c58423037d0d4610388a503ae2892103c1e3040e2b1c427885119ce023447642518a060abc55d4135813a00cc09a825f0752031a103c1d7040e076c246825085930de4201836284a32f5c4188091011a21a467388dc840f075c5a840b5816a075c1f78a25112106be27c8bef02ba123401b82c8816b02d44a281af112220b41038ca70911081e0d78891016a09444a241af816a25141a8834f10ce15ac0d78951016a25141a8834f10ce067c19b8c33129200c403a820712aa153456284950d1218bc51681ff09aa250c23e8952840f00c403a807306fa0d444a5834f10ce30cc4a481af0466081c4a984f318a20d8c69b894707e6108422d849d19b6253c2b9836b192e0edc25186870a721ab468f449d9296254405a894512ae0b342bf85570b3e0bc43e44207806201cc1be81af12a202d44a2882d1056154c24e88b5040e2534619894906a20d3c433894b006201cc08783a306ca15d44a780b5128a06bc4a885530a0a0df41c88cdb12ae31042cf85c9101e16762d9879a8aeb325c5b08b20893b00c403a837d035e254405a894506a20d3c433819f129630cc4a48ad90722116c24e8cdb15ca253c4a683f50da60edc0a1870b0f0112764a5895112ae28741dac59f0f250d460d78951016a25141a8819b07690d465148c33129200c40d78951016a2514416882b06a203ac5a08a4511b225545fe854d092a08643c787b702ea062c0dc842384d608da1a8ca29186625240d78951016a2514433833d06a215344f5895486a31ea456c876c80a3014424e8330835f06bc43380b5128a108c1a883b4835f0d444a18c0b06a2250c44880b5128a02340d788d8876b28b44a1435186a2254c2ff80b5128a0ed4211c09111210ed61a88d3d12a50d461a883b510ce0cdc50589490676252a1dac3ef11220d4431d833718da0ed41b2894d084e0e4a1dac3ef11220d4419b8a2908f631b46328955016a2514415882d004a03ac46c821900d231244a4830513de1adc3248695192a01fc29883f3028617b421c894f06f22edc5b4845886a30d4443380b5128a0d340478a0911b10d4621183ef11220d44018882d10560ed407588d8876b13c41f7889117b211ec1a38949060a02d44a28069043215d44a6836513de1adc32486810d2a32545cd807f0f3a14c41f9894f0286) (ReplayFast.packedGroup 6 0x22b43894345835600a457d81ed17322a4a199c08d12e50aa60f782a9188508ae5b28267075a1e82068c345005608ac1998adb01a209b425084ae86670ccc3c78b468457300c5df822a8f1f09b4065430386062db45a346d7818e147a362c03501720c520fac15d010607d46478c128ccb025c0b744cd934a038c49f416183f22fbc51f8b93099a0584172829087bf1a4c1ef42dd87c61b5a120cc9909960b7412043df87ea326c5cd425d96ae004c4fd41138bb6098a06ec033147e133412e80dc815b14ec3b540a783d62512011c0970046095c08986c50cca195c05683df014d000658980008c6b067431a46ff84ae1bfa3b1c0e319e91d765308c5d078118d604b811304ae18d2216c3af08591b462c38b088c83046c05a45cf92e2038c49745c1803222aa1d4c037147e12340fc815d075206022dfc11f10c914e65e28a1484c713e466740c786fe2eda061c0351612030c13180c689fb16fc2e044e98ec6268a24cc3ab07810e162b68b1c87030eac5c5434383e613e43e4404f82ba314c0f788b30f1e2fdc008804e847f08fc4dd41b18b661f4c51e88b4834b06941c083430d9e06c20d2c38506861e9c24c86cf077a0ee427e85390da217ec0d28af509d106c61a181b10eb9171e5a4848d1ab11566241864116090a9e15385cf0b8e1562318c1f31ac1125e24b83610c6117062e08362948f075c5a644af868a011c19984af1661200623d8369100105b61b4816c93b71c245d086c48feb007c0b645d794b22bca28ec5d70a390fa610c8a1687ab0fa41ea87f48b37174418283f713b618b4341869d0b35285e19c8b6a893f2ff424f855f0635283624a83b70ffd27ce01081db00dd252e32b849c928b007c65148ab8a8a168a40ac36b0d0a325a400c3a302d90e761cd839d02151f7e2a987de8ec7038c49e45698ab615a20b4c19b08fa05a23aec4fd12951c2e5cf870a8eaf1d5c3ae82b90ec503de07b849c8f1f00dc5244561805631b42af8952892315842484423892a1e3a1a5cb3118b22894564834b08451f7e23e87de8feb0f4c393434b82ea0d2a3e8c68316e11ea652584e113bd1d1e2138a3088230fd41b2845d082115d61b2857488231744208474187122a5a39fc2570f7d05b608e816c87d31f6438b83e910011cbe05e80ca8c3311bc58c461781ea147a2cdc59b07b21062307cb950831148611c80ed040a2bfc2468a0d0a4117f662c8423166116be245851884c71234131456f8b5e359211ac389046a17f2161c35d1a7d077e0ef82c287df07e41f7418786ca061a296c36d0a590ade03689d8856b323415b424f8ade0ad20bdc24f02f518361b0860c8b370d94523451f8b362512144c3610a3d032614480c888070cec307422384ea088a050c403014117fe29185fe861f10cc1874611993a30022b2c46f102902ae1b280aa856b159415a447584f211d2307c01b0f51108e185842282b301a40ac422384fe088a228cb27115507360e68d6287770d7c22840a181420eea1cfc271050206fa12cc02900be05f4577417b8b820e7c2bc417384b205cc0bd8b2e8c1b170463945d98576176431544cd82ba07e40c241a98e5e06a4266873e83531d1c261874082ef183430c860f0c22185c3e8404f8352013c0bb40798fea01e24e7cd4f12ed20b6432863110d919065868b8a86970d2c320478580420e940b640e981d20a1206bc0270cd5034e01380d701a519be577866a8c830d1459a8ac900a227ca0dcc1230f0a285c590416d84ae20b40b689cf0c8105be011825702de19bc0564189831206e2209c36707ee046420941cf839e08c43598a8713c22a42074c02701d1073e2798a8703fa004c0e7425384a6093413b826919690f1606d83c494bf069c5c242c382460b0a52dc2ad02811cd62d886210bc919ae04d801684bf195433580048423084412f473397520d8a07bcb7501ed1cbe399872f097e1cd22dbc27914961b4212fc48d141d08be5be8b0c82bf026c11c80ed006e080412f822f02be120c2db4a5783d6078c4b645a1995a25b2117c22f161a31c206ac0d50b4129260ae82511166350c00b450b89fe0e242854a4787ee291a506c3a7169113de27b8a0c9483167c26c4a1f88022a5a50cc69f08210aee2e9862a84970aec1254a11875a11fc34c45fd8bfa14fa0ecc4ff179d0016011812103b2095c00281d904ae2c5a1f7c15d07dd283620283628c2b10040978614924f2dcc4934a0b875608bc57a49ed870a2edc4f64a0581be095c00041cf8462073a4f6c3850fee28441b142c583b2095c2e682c493b701ac5e142af8412175c5e941d1855e07424ebc119016927461db88a084c32fe4130480588fa162a2deca0112f107860f085d106ad147e28f81d2856f08a41c4808914e2004c1f184ff03aa01240d28ab7056e091c2de814b16662012081ca71002632c4081451583f6040a1f7c4f907dd119e4f08c4283cf07a40f3889887fb274458f89e081470ff41d380a282670fec233407994ca0ebc0998a550a2a01e20c3c123030d27461c28ab689c3063c2708a4a939f195c6424953963629ca4a2c58d15711d466228bff18ae188c62d8a4100c102be1b28b06815717443a84001815e0004055480795a6352c30147cf860a0fd457c410592a604140f7886a820b04140f781fb112d041662289cf032e07bc4eb81050f9e)) (q (ReplayFast.packedGroup 6 0x442da411d822e0e0c207816b07aa008408e893b1376261c62b88010c45047659e811d126224f449981e50911047659e802b0a460d3c62b86231a2a254c23d8bfd184e11cc04f829d007204e40f38cdf06d204742c5897e8273265c6a389b4822f0e0c207816b022e04e42ef8209045731ac6124139967a02d409c893b137634541b481e9051a26ca09cc139126624f401f836903d2201209cc0b50222337c4cb8d150672219c4da41178706103c0b581390a460d3c62b862300c208ac68a847b17fa0e8c613811707ab0f5413141178042045c49d89bb02da261a08bc0b50942044466f8117131112864998d471271045e08b8cdf04ae26d4011873889130da423e83c1807e162a1c1c9650a4600ac1a78c570c46018468a87a912ba258c198cc271a8d0b8e0f58c1a8597036c1e0421d86f234ca10dc37706622d0c00589ca81ab189c17285c2816f0ddc1a08ad7006e0cbc4e58483072a0f0413f84a10fe10286232837907f629d401b8aff03da05743d6882b12ae02843b5842b0596087410d81a100a62a4c00b8295016e0352165c379176e11941fd8a7509960e0c1658a8315d217e41718488868b018c4f880cb035a0d12212c34d071e0e4c242864d084a34ea326c34d19f9192e2358753173e1fe231cc63910be0cfc45c463986760ce443043e9803a0fa2319c46b0ff118c64aa86228b530d4c62f81b500c63354150c4ed054216a230fc339180d0f561a78623084a0e4a074c15d03da3204120821d043603a2120c15d03da0902130c54b09a5024e049816b0c3e239c588897304320d345bb803104860c544d6808f0a9221cc5a08c4913220f5449b8d0704c10f56624899100620d3418a8243133a35741d58ceb00c620f4272838f07aa0de43ec83b7135109864c1847f090e30fc4b0834d10862674052825701ea0ecc130851f0c6618c44d44633930625cc10782c913620bfc0e282f10f5d18c61db87bc8c3f227c0b5c16b0125185e438808f12e105ae0b585eb869a0e4c3a38c6c88df357c01281b508de27da0b5c16b18d205ac44e889b067621745b988a50a460cdc5328533112e1524441821918ae207440d8623074e2bd461f889503ba2cdc4508c27076e0e3c1c987b50f5611ac212857b0386170a0b5c16b1105176e04788968ac3312c450416b9036227440e834d14ca30fc44688950ac222945b9848510ba03bc189808f01c60eb40b5889718f2226413386fe8ac30d34532888d113a148c2b0837718aa22a42a385d710ba03bc07187068baf0d3459b87508ac30d34532888d113a158442e80ef01c61c1c2a38d231151158644d84f1069a299444e85230a66225c10c8549166e0e4c450846b0e12175c4544533869a06d4623846f80c601140218cbf09d902c602e8c030161118e19e833910e110a6437833f131d03464b8833912dd01865ff8a8d1662316462d846f01a201821aeca9f1ab504b62a58afc8253335c1978031139603262af8616812730cc09680930192239c4d5889f1322267410c802d142e01d40ff89ac819328ac441889b114622741ba8219007e153424a833914f61a2434586c70c9a14cc03f85ed028617ac608892d1141024e0968093113e357c4b94093825a029451584291106226c4518897113a00fc24a8c4b067229ec45086830d121a1c34583b70cc618bc357869b0d5a1934094835d08b611ac454859f0a9617bc3668ced09b2187c02b80930c9e1974064435d9896228419c839106ba2bdc21783a30bb618e2094c10f025202d449683f901f201fc15282170c610fa62cf8462825b04b45ea8561025a227c5ea889b0a460fa4442888111160ce424a864b0c66216a325c88b110a0ce468a85f7076e22221f4c523011e228c44e885d092a345419c88a102df0edc2fb412d8ac204b40b783e912122894047887f03ee10da1f4c9ab11ce26741f489ac8a8328b421b416f910e22fc46088bd07d222da096c5610a82226c4718933132a00c45128a31011e04b4087813710de02d44bf862318ae025c1d1847b02de07dc4ae45418ac219442a0893b11d600c4518808f043204b40878877016a345404b864b136515060188a25146204b40878137016a07dc2a0866510c623b45c088dc8ccb023c10c8879142e21c22a0c5230c460d3c62b8d150746309c23d8bfd0a82232c46e866511c1150610c86b1126a15044cf46b196de285c1db89b48ca31584452888311460fa444e4633958a00f400d80e3033e18ca31cc3eb115115862b0863917aa227a31cc5610c72226c105896e8c7315845ea88a3112e18e419c889c8c73158462584950a46207444e888d114214841db88950bee1d8c42e45f78c460d3c62b8c270e6d15862148712886f0d3c2b044298f1e10a421b85f7162225ba2fbcb110b9717dc5124437886e226a231c19d08fa016431c84da886f2294441885d1146225c44e88a109e2151450b8b810a5a085c44a85ef11522c041af8ae488531e3c02a80930ca21ac43d0863b026e2ecc2918623069e315c613842708522ff421b8bb112dd10de2318437176225da21bc495067210da231cbb112e110de0a987eb0fae1f743a48437159a26d42e584628f43226c2918c5717fa188c613834f114622746a388a08f1f312c389c89f162225ca2fbc97712f221ac5c081f712b111d60468976844f089c23a85f6895f) (q (ReplayFast.packedGroup 6 0xc2406a879d074606e41b3806909e207a40468b4d01da25b441c896f125e282c61e82b70d3a2c8206ac623184e315c23f802b069a08e469981b50a6627dc076839301a613ac06a43098c46309c62b847f00560d342918847109202344ba8d33036a14cc4fb839301a603565c28b0d008a11b417d85f309da035412342b18a460ac43a8838c85630ccc4d48845108626441db838d069a148c62b8623005627e40da853308fe309c4fb8ca90726034c5c28063161a011423682fb04d61b142f984a7048e12e45d6892d0e950a9e4b082a712ce2dcc66242a792c6148c24484f108ba0fd41b3882f10620dd4034852312ba1a3c6a287870d561a74434808d087a061c62b862312b224b44ad8a0b0a650a860498139053a04241a682a110ba0a9c4528c350c9a00d4077888d01c60d1c450889b184e0edc19d8700854f04e40348093053a22841b28109054221742788787068e226a150c8a108ba0fd440d881d06ea01a42918b730ea2315c31188a511360e8c1b284f1060a1a3c6a2835b0d561a7433e843d1642050c496810f0812303a09cc29d0212105409c82a105620c24663808d14ba30cc153430389f22d740f98302854f0d7c20d845d07ea0d9c30f808b023a0a9c34184ef0bde18fc43e816d098a21b21afc08b10e90c2609c82a1071a0ac6291834f0ea2315c3118bfd0746309c1588309136606e44c3873106630d3c612839306be131423641b986ce06e2184c3670a461d443118c2707460d3c1c18c2507260d7c23684c50612264c0dc897e8613187c5b78683076e18fc0b68984856326ac4d48d4713210a86662896312ca148c1a7875118ae188c198895c8273122c24c8367027211d404682a112f225d459e83f517b625ba09cc13905430a8420d808b10f221d40f48b4d05622192150c36700d20fb44d989bb054221da09cc23901da0d9c1ba80690fde2cf41a78c570c4600ac3d4847b184e2c64069856708e6068c09c89b3137626541fa845d09e207a401f83b70d1e30f4184413986ce008409c84f103d215142d1850d0d6e1a0430f8c5312fd126629189ab135a13c41b481e90a8a11f428687e50d6e17f4340861f1321122e291896112ca259c4b1836709e20fd408e895d09131d446624415853a024c44a84150912225c047844110b9122645088a3088221742448c331135122622e83f51036207464b849519ea1b4c3418689028624b434f862f09122ea45ae448981c6223419f819d1466043c5ae826308f6171426b83e10225110645088a30a460d3c3a88c570c46226c198cbfd0661105645083f5114622941b28bdb1136228c44a88a508fa15142918b3d068221740ce833f0fc61db462d821a853b087414e43d9811e25ca1e0c977011e21da1c6c08b10e50a761e0810906aa0f643f2829d071a1054619841a882b0de4663823901da187c341863f02da022c4368819041214e21c6c523082a106c1a0832f198e33041b3802106f207a423e88ab151e022c360838d0c8e11045858c1b105a294220dc08b10dd105666383ed8c3e1a0c35c808b10f207a423e89d287b30d5466243d587e60d8a1e0c89511460d5442e833f033a336c454854b0b3e0f0444d83410eda289c3f643c18c3e0e7624a8cf086ab0de461240db81b61262158c03505610cae5f8816c86131adc34186ab18550c1e24583b116110b6e24a833916de1fa41eb870485630ddc1a089cb062e18645a142a786ea187c1db8cf8854313c43c3428d8c3e07961db86870d360fb20b6c3671a41056620c83d9082d04761ba8069060a1a1430f411388360d5420a40fb89e20d941d28375093a0fdc32986570cb6056407d8ab10d420c2418382db054e1062084c1091a52044a08bc02713ee06d41a98c5f008a0a8403141138212103c0b58113151a0a72089c40f02d6022c08b852314ca29545468d2d05c221dc4378c4b03e6044c43a833505f221f208bc40f02d6022c207816b14aa2a34696847b10ee21a443c886f06d207a41e04109881e05ac045840f02d6045c0848264822f042408b840f02d60f540458869023a109443c411d869a2cdc43a81e906d20a3405a8347072621bc23583b710fa151c312886d182a07bc5e587aa8213103c0b581e5021202344974109881e05ac0f2811716e6315c23d811d0c460e9c1d185230bae0d4c59b816d011a121c23f8b73005620d44b78979107225d418284f106d207a457a8adf0e2202d409782b10212042c0088aac82db0474046801f12da05b44bc41e5822e148c2d44117881e05ac08b81e5053b022c132c08d10d5079608b8489022e103c0b58cc7073a045c207816b01160a74207816b0e1a148c436825703ca0d041978377166e29846018c5510ea086c43e86c30bde0cac2a5859f002e1f0c132881083cb21b40f2852310de12540f98b5d17fa2d943cf439d822e0e74244c40f02d60f560458864873b045c207816b198e0a74207816b07aa08e4076808b0a46206443c81e908fa337c4e9810f02221adc20086810c3e21bc1568957065e0e743ae43d5811621e46688cde853b103c0b58a4d10d1029e1b480a6822f103c0b581170e62103c0b5852318ae01845fe808d0c460d3c41a88390c62309c14e4383811a0a764b78d4712e904760468958822f045c08e8615005604bc200834f18ae34544a98473013e0a740088cbc83cf) (ReplayFast.packedGroup 6 0x35c31d8125016a0fdc5a081d7021e2fa405b840f00360dd40348c570c460d3c1a5847b07460eac35a8ceb00c6010c41e819306ca0e0c348830512fd064e1a78c5709ca0f342918c5b00f6213c428899705b626ec57a81a708de26d40a9846d125a07ba098c06910f215241b2807110da0d4455985d10d6e2ed405a864107ee0d5c6a2811d868221ba06bc0b700f60354000808d10ba207440d8c570c4630fc241844108de2c3205bc001003621ac01380b70b7a02dc000801b10d618ec09280b5026225b4087837500d213c41a7834b19d625bc01c837e816f006c44b836700f60354000886b0a46064c4bc80d7016a0fdc00d807b0a46064c4bc84f1000221ac41c883518ae188c61f848312ee2c3408e846f016e25ba06bc15d06ce026c24b80d70db2295c01c896f18ae30fc23d858b12ed099e57780d684a32cf4030810881e3335411b827b04d603c2102c0351869080604d8127055a2d6c3a2828304fa131a0f7c3b70be61d2a0e8cb4118ae188c1a781750d6a018a0e0c379140d04861288a568153023c04588968003023c000400786760cfc4ca400183822f540e0807b0116024c20780550036148c4bc800112b230fc00381090b9625ba003c01b12f200044ac84f1038201ec045809300760dd42918069176a00bc4b68c3f107220d405a864106fe25bc0fb80a9016d0006278801b106620dc0e0803100f6022c04981cd03a224bc2e78007074a02d4606836512da10842e8812104ae000428841d189e2070403d808b012600ec00d837500d228c45da8071021e02d44b6837f186625ba0e6c47b08fa090c4bb41c18116006c2ed41b586ca27ba0becc3f08e904e61bb86cf167e0d7209ac1ef03a1045e4f389d2820306ac4f88063005207b4549817d0e5d03a60da823901da0b9456485328193335403140c7822e16a205ec2090a39028e25483110abe343c4ee84c881430d044e580c9062d006e00d808b003601b403d80d5047203b405080a3019e081440c85c68147006c036807b01aa30fc05e887710f2206405180a1014a08e4076852301d221bc1a080b7018e156456b40e980360d9c50b861f17b6085c34183f70d7202d409c82b6817b006c036807b01aa02f405040a38142006c036807b01aa028c0678b7b10e5028e050801b00da01ec06a8c3f0146206443c887710e60da46968a5510de11ec01f8a170b16085c0f581cd026a21b2051c0a1003601b403d80d5047203b4546884501d1028600d806d00f603541a18523003601b403d80d50142103c0848367187e0d1443c887710ca21bc2788545003e285c08e85a3042e0fdc080886c8143006c036807b01aa028406788190a4221ca050c1c110ca21cc40c801b00da01ec06a8c3f006e08e4076852301420ddc05b882b1395028600d806d00f603540ae8c3f10ee21e440c8037047203b4291886f01420ce450b8875078a085c43381cd014602d20e0c01b00da01ec1a280d48203320c05a401b8036082c00d807b012608e40768415103a0a8461f820516b2228c2e3833706822234080889b01c6152c14688a919b62282054c15d051202a208acb6504ce164445a401b96220702003c0e300360e94278837500d20fdc08a8006838322943a683ef006e01ec049836509e2148c40e8c3f1146151408081c10402057c05a83f7023a226c1bb8341139602dc1978c0315ae0ef45fb84830a3e068417a82ab0b662fea0e0c3ef187e1d3401b807b0126103c291867d03820d044e580b7065e2b5c24186d683830fbc61f88a30a8a040440e874d006e01ec049836509e21054034852311361e1c30f81ed11421a0c0e0846f0d7208bc23d8caa8203105461f88a3006e01ec049840f00aa148c077888d0212038c205889a81d306ac01981ed02ba04040748c09190219ba20cc2050b8d105620a8a210832217405ec0330356188c1a7806313e202f45cb446f86f22eda172c34d006a0c541d5824308fe121c69981b513ee317c654839306f2018c38184eb008a010c41e83a108da2e1427685f305f6280c17285c2887b0de41648b548837125419c873c85cb0b941234419882a28841a2885c821330fc08480b68817127c2054345835600a41a78344882b1054588885c882b2ec41f743ed98be0fb21f7c07b01a90fb61a9846e832700cc5f78a3f02ba0b942b782370202064c33583ee871b13e463e438386ca2acc2e8878a870313c4630437f86ca166a1afc30510290bc6274887885870dac21e42b1823e0ac207dc2f101f5086e1a0821a856b0d84161424f95ba0ad2126c571049d088e136822282e709340b94309875a1a62162c36b0f9d0ac61b3878481f704841624007800e03ea117c22f0ed50a9e2d985e0853b310450e876a830306045a5818482730d9c278854503d62b42084cc3f006e0d0419789cb15ae0ee424783b281530e041bf80c70ede2a84586400786ca174409084190d3a1a843168657000e02a206ac2a102720a7408482a7056203542428c350c9a00d41d18b3909f20c24685851b07ea11740dc85c503ae07f44a3893081ab042414e813905420ac41a380d4856f2194573886c81ab0a9c06a82b6864f023c4bc4309811a25d215bc35f198211741fa836703d22d3404584f106ea01a44378865007e0edc3478d45006a1a0c35586b704860c9c21d847b185103562918c570c46))))) (q (q (q (ReplayFast.packedGroup 6 0x1df41d2892f176a1034365897d143a167c3cc405389fe00c40fb8a9502ba2af454c822d01fe18341638a85030a253c1cf8483091e014c0bd8016812f291409b8d4d07e6048c177802310e621e4437886b06de00fc2a98a2d10d211f41b28a311a0e043c04b886c8247291409181218266022c0904123948a05f409b8123011606320c9c09112e5063609b81230952063444a847d113635341bd80230152088455b8a1b00fe27ac1c884bd0cfa110c23682471142188427081b3076e1ff20c6c1370246164c0544123948a0564254802310e621740c6886903d211f4437803f06de0dec046886b143601fc1c8849310da116c19281230ba202bc341418d948a21742c9826482fb33044524159867210a20a8c59f0aa21c9a09bc34113d502de61d8976812f174453f86b70d7a1a04351815880c307cc50d8191186100be01780b680a321f40718940807717242a889cc80470004030805100460fec1bc84650cf2313443d893f0076133407d85eb14422bac5ee89bd12d202d44c5833f0c69008e0308a2b00a200044db802310f605f407d402380a2000449f8061176618ec4e480b5021e04dc4cc80971316276c19c8023137a08f44b440fb811e25ea028c1d900c228ac03085eb01f60154077806102fa2e8c028800702a202d40308a31021e06344ed808f012e24ba0c6c08f12dd01461bd805506821b3c63b8051031a09a4425885701da06fc19f855714d105f6588806081f701845158061006203ec1bd8a45069a090c40b8819142231b207dc06101f6291440b881910ea03bc4328ba3016a025c0c6886f08c605f20c6c37b00620d0466b89cb18ee28741d383090a760f3423982ca82fb2c944ed40fb948a21da030c00101f6229c0308163811621ea030cc4b000203ec45389b700c2055e046897a80c3000407d8029137a0d3c31180610746266419c87090d0e1a6c0ab8d231389055e19c83ea824330ec43b40fb83b203ec522808b10ea027c05a892d07f227ac19b837b18660e44090886e82a3023c4ba40fb8266291442e833f1896027c05a8a4510ba01ec0a988a1125a0fe40a8889b01f61b4a0a8c85d1a5a0d04077888d01c61bba099cc3b114504c62008362821b02d44ba896f125a0fe4086412188b60dca086c37301f7116c69b40f181e204fa03cc37b09e60d8c3fb80790ae60c1c69e8213021a355c39a80fa821b13cc1bd87f700f211b41b18d2b075610342e980fb83fe2f4a078c4f3141e0b3c28c40d980622914279837b06c61fdc1fd80d5116a272c3dd869681ab0e5c06a40d78c060ad413c8a4a81ab16242d783b28137026c093825b16b60ab41008c230ace058c54e82eb04cd03461bd82ff0ce20bf42fa846917c2114c22a839b031a19ea05bc1f702ba2a6454b81250511006e1db801a81630fec232837b075e29542168d290ed210ac2c38157016204cc22785fb15d102c606c81510786089c2f1409f86f6287a03fc22109fe33740c88a1a80b70cfc2a883e8808b0ecc1cb8d4c80870a9c4074039806a0d341218d49062900a663280c6804b00d41bd83411a561b3c18b83b107562e0c24d821a80370c8c343869b07e1000603d802501260234014807b004a024c03680d50002006c067886a805301ec0128093011a006c000802900f60094049806d0072188c62b847b06660e9c29180d5187e0944241848f106a20e44bc897712de15e41b4803f0242162a014c01b00f60094049800104ca2a341994025804a2f5401440258052011460580430052011431d840f17d204f45a089c900d20dd400d805b0432148c03d843718ae188c1a7847f090e2d9407a856914720ecc2bb8395073200944b3893d132e262412b807f136a0edc3d880f10386018c30d8bc080ff070410781c5138617343d940258c46010c2078c57090e0ecc1cb83990aee15a41d1847b069e00a431d8be9027a2d040eb810f139208640128365036a1adc35d86bd0c92195c33a86a3164202c403f8143021a071c15981c9013e069c164806312c624e4502898481632574499899312fe083c07d899a80b7103c4978979139218ec1d284f106ca25bc0878a2d060a2b044ba837917d610da022c029145a000443c8365003621ac10c88170052010c207837500d221a40ee8031008a21bc1828a1710ee0d341218c6d08f611fc07a89ef0d22147c35b83f307ea192434a887500fe14c41bc88ae808b00c466b83770682028423d832d13de124c35b8695070100e64a1886a805301ec06a80430036148c0ae803909f207e451f861d16f234140788237050209b4014807b0a46006c000804301aa00e451f80f1128628fc0ae81f909f2187411b826d050234145bc886b005300a402d4039881e010c01c880302760004058894300f603542918c57069e042461f808d17fa228c20d889a807301ec06a8001008602c44a1802902ba103c2918c570c46042461f847b091e120c2b483b30aee0e6400b8039008a02dc06882ad035a320c25c8bc081a3023444c40b786a20234452889b11460d942c540b18036010c03d80d5081e0004291886b125e225c08f80b10276315c1a78109187e2ff40be841b12dd02c600d8979112e010c03d80d5125e007c2078523021205f44b788ab01a216845b5404381ae00b45008042808f18ec0168c4906ee0d2402380b08087035c05b80010262) (ReplayFast.packedGroup 6 0x11ec1a68a7d12be0234278836500d230f435b89fd175625c2023c0a90002008c4d0834d18da0e8c018824308f602341bc820f1622269c4b885c90a12023c35e88710d4618ec06d8d26804702a400080b70046023402383f5133e2c444b8821916d60cdc6694047800202dc011806906de141404684950a8a0c141b284a90152103c61b868d10e2086405885408047008c25480a9081e000441f898f0252357c0238124816f00044d180a904162d3c09240b19abe25c2054c02101a1029627c81fd183d00860108120814734b405840a1868200e601a812f157d00860008021148a2692013c45b0825008605b85230042031c0744021804e0d3c010402780022682010c623004202dc08080d4804300e431183ab0762009c05b852318ae1774546823901da0084612848106f20e4c61380a108da034c5d381a30be609ac17b85ab0bb100866698039004e05944a9856718ae0084051862307620e8c29180b70bba2a3411c80ed184e034c0d1826b0b560b5c2918bfd000201a41c9845b08da0bdc4c7899d1346267c18284950bfe0d9c45584f106b60a2c3e340a38072188c1d583b1004e02dc2918c570bba2a3411c80ed000215141c9838f06f2309c23680d30142068c13582f70b56268c5d385f3057502860008840807300e406b408d8002008c4d2408b883e02a203ec4a9065e0ee41a0823901da028400583bd01760ddc3678b5501462ef201cc08b0072000462f88708073022c0008871016e350404680ed02a600044c7815708b600e4232899f08d6269c4d08a4518ae2ff403e40399342210400f80a5133a047c1a780cf13461fbc2a280390356260465c81ed04b1033e31183a318ae11ec1a7899d06ce0e3c067837912be0cc43fa898082af2914052853280fb152c24a82f90f2215ec3aa807d0f6d054e5228001134905162ae824c826f13c42a28718826b0fdc08f83670ca6196432b86610c861a8454d82bf161504ce2e98262822f00840f4847d022e01ba07dc3f906bd0376071833b03ca325a06cc36716cd00ce5a4848d006e06bc0fc815d030200cc06e804902c101fe1bd84ff044214f429f844b1a5e0e2c1a0807f03220ff453c402382660362007c09f1a9a0dec55b85bb19622cac03f800f0045027e1bd8ab7143613fc110871b18ea027c07d89e1153a332453c83090946003c4e540fb86f613fc03f80fb068231da06cca4501b20492099ca45024104be1d58314824b000430b412389e61fdc39941218002022c43840c58b1e0312086c4af058103ee55b8221055204d430140db821e116c08940d985de034206bc0011269005609782ad00290356000895e81a3000444e40b7811a00044b840af806a0d041bb8d2b065e300c06d40a980f2146204bc56d0b62355a03cc37b09e61214030c1950b6e201a02dcc41143a22d2029c3a50c1e127201fc0e300b500e62e881eb05c629ac32183590d46061a011cae11395000600080530072008c453820b12f625340008053007200fc011c00100a6058c011800100a600e40ab80cf12d2188c1d189af184a0de44db83310372262a01fcb4f114d00e60298001007221ec01f88a7162203ea01fc0530002058c01cc053000201844de8c3f12d227044298855004626bc62b80e908f625ec0ee8079114e18ec624810f133200fc01c8071024a11bc4c580b5136e174422e8145015e1aac161403f807e00040298061137a01e44538c4913322d0462b847f0046188c61f89691382214c4d7893f01ea147c5f4898b16ca145c2e882570f7e0f4c18f87c509ba1f0201fc00100a601844de8c490c460d3401f89c080f300040298061137a008c074815680c30004029806110f603ec588807880c300040298061138101e600080531382000402988a702c601860008053069e188c2fe8999067200fe0008053133200fc1d18023135e0d94034838f07260de422d89b7184e0fd41db8709058a1f6434185071431014e522805300c201e41058d3d078101e60308a45024101860298061041600c403c84a909e60dec3fb807b011e28945188d3718a203b404b8b7f01b21b2c22580d1087a13dc584856b12fa0a4c0bb409780f2023c0768053186613cc1bd806106c6082c19f87f7004604345da873301aa22d2030c4a900a60dec09b80970442018204bc0a900f312a40298a450046205c04b820b042221ac434819b00f20564029820b006213cc522837b004601ec69b8c51016e2dfc06c86cb089613dc06883070ad621f42f28176816f2914018805318a221b4011881700f221bc1088869041621ac439887510261c2405a8683176a097c432407989e60dec1b180310fee0d0466b89cb07162034399807901a9025e52284a910ba30cc0ac8265148a014c619886f1a9a205c279837b0fee2adc0f98b5d012e16ec5e280d6812f291402989e910d22174011887309e61b2c262887510da0cac3844053812e014c09182ef011e02da07fc3971645025e0298d4d09fe04dc03d8a45024600c43dd837b004621cc40c887910ee21bc1a682f3048631b42438409072e0ecc4f680b502a62bd41df807110ea16cc43683b7028a17443a7405382460bbc04b8327012e023c0118a4502460bbc09b8159012e01ec6a684a900a60f640dd8959033a0bbc4ac847d095235341bd8a311a0e25b40d885d10ee21e3418584911476)) (q (ReplayFast.packedGroup 6 0x2a2c0f7854b1481095606b810100321064109811f01c6100c0cb825480fb069c03e8184849f092c118825684972f540d9800504790926515825684630244019420b8b2a16042d58269153d080e2528c9d0096278a00aca9f002907e61a087fa83ef336c1be822304520224271839083eb0df44fd8013043e02240f08cdd0aa907861be836283bf08c454384ff0a2a2ee20eec54d084506660ce819f12b1028601985fd02f901f60cc840f01da05f4058834106f21b3c03e84f7014104ae033869d0d4e04ac3238c4e80a70fdc02941d58ec21e34125875a839f1d7c3ac82b90ec9072e51c86d10bd1014602a8051134d008e1be83610776008c22c41c18b0e203a0dac30506d62b020a7c5ed011904762f6882881f3053c63d403383ee0df41c881b5006621d407c887b03ee0df408e85ef10fa2b94439820317aa217208ec45b023a21dc1a681c0823b21c40e080f910f600cc43a81f706fa04741b883b7092a2dc434486870d8e1ab421d843f06b2050c27a8534838328240fb41b583ee0df41c78341041621c4019887510de0edc07c887b10f207dc1be870b0952151424a872d042e021c02584a50ffd00ce07c887b036a21740198c4b10e506d65188d0703ee07c4435837d176e043c0a580b500d603e443d886d071a21e46258873027a0fdc559836507061adc1d18d451a5621ba0a5c37d02962a240e081cb0111010e30485c90aa2167c2d2804281f313fc0fb8231036a21d4364887d179e21cc1be8a870112002c00981430296075456180b5039e093c15281d710f221ac07c851510b903e61b283f703ee053440c881703ba03e433486670d7e19dc3218b2d03be27cc23d886d03ea21a20dac1f706fa10cc54b819b84622a1c044801300920f8c5f18154806707dc1be8d3310ee07dc69a886f08c612540f0886b0a9a21c40ee81b506ce0df440c8817142a00cc2038869016a27cc0cd86450c7a190c31786810d46136419083cf079203620f0c1f7036a0774207806d19b621f443881f706fa088c1c78523195e30cc43b886f094a152c2cf84950e86202451185ad1a6209240a041b590f2078443e81b503f102de300814f016d080e0fb837d071e080c105c34d10ed080e0f0887903ee206440b8871186621bc5b886830c7e0294019886d02da21a20f0c1e103f321d41fa81f706d2019c6578c3310ee21bc34787d110e107866a981f683bb043c4eb8a770b7d06d629181f706fa18242a385c9036a21ac504822306820d34438886f094a21dc24a859f1012279440541b58a8e0da427881f7040e252443281b514ee30b45fa810f054a143c43641b5840e13c458a86bd0d4602d423b887083332f54048825682732f54002818c825705646a28152825324bc4bd897710d625644b782d919e902361b5808c81772f1c30380b785da0222057c0af00ae02ec39540af8f2e1e4c305879480631bf437c85270df5001604980b70a4602bc01881f701ae00140ab8a21187e04ac058816103562acc35b8681158a05f44e5832f0682335c1ca848f090604e2002c0af181a001458880b0800b02bc01881ab0202035c05b81f70126066455986bb0d7a195c33686a3000a084c0bc81eb07460eac1d88411153e07040ca411b83de336c0ca40af812602bc20780b11abe158a057c0b50236024c1fb816106ca01ac05b81f7186e05f406b80af081e148c09440af81260d9403580b703ee0fdc0b08c3702fa148c057834119a5046e2a48093145a341c0da81dd0356174405a83f702360d341ab41b5841607e408d83f7069a0782049c06d012502de291806d016e0fb40498d5f1682080c282840f0fdd02de1a780b700da024c5f4834f145211ec63683a30c76043c5a081d700da0d940da86bd0d46097c0d5426780da0996207809284bf024c0f585d102262c8422d87a50329006e1b5801a84b71254372424f8712087c1118b0313f6093c044801305b90006000892684b3000466642578002220a128c00110450936000890e847b00044764237800223ea116c00111ad089e00088d284370004467421980022322109c001119508460008910841f0004482420b8002236a100c001119907fe000890683f3000447941f78002218a0f7c00111e107ae00088e483cb000446841d9800223520e3c001124506e600088fe8367000447741b18002246a0d7c001120106b600089028357000447041a78002242a0d1c00111f9065600088e88323000448f418d800224820c3c00112490616000890c82fb0004471417b8002244a0b7c00112550596000891482c700044944161800223aa0acc00111f1055e00088dc82a7000447a412f800223da092c001122d048600088248203000441040db8002209a06bc001103d035609d88030981034e008800b018102ee394860b0e4d01a605b806901760e4a068c00116e623aa067c00116e6247a063c00116e6243205dc54f000211ac47840b7941202c600088de815300044848c57069e188c29184a9092a2ff4054846902de2462054c00109522474047cc4119d101a60348872811b0edc67c8b5e80f7000447340698002239c4228ca68043129c62d89de80030004010807b01260232023c4f10a8a14b2011c4051a9500060008023134202a40238d3d1345011e00080231342011c1a3898e808f0004023899f0046268405480310486) (q (ReplayFast.packedGroup 6 0x34ac0128020804f005c2c9804e80430e4c1d180270169005e11e801703d6103c000862318ae0e8c1d8847b0042172423080b1040e2cb435e86a30226096404d89d6804307bc1a780b1138e01f40ca83f5040e315c23d834f06ce019c182836b0d2227ac0d9401784aa00ca00ac2490003005c0008379184a0004019801504ae095403f8092802b0004010816103d600cc19f821301c603bc1d2801517aa08f402280b119b62884619805b011600f401f4045833e154c37d870f0e0e139c2af830b06821c9c38f8a4f095a1c8a010c02106a6334c0004021800230ec0494017802a01ea000c01500f6005c000400f86f6340455b81f3001e048c2334017842607ac00b8033032a037403e4017802a188c62b858d0089000600a804f0ea2188c015855f0002127c02384a6800300040e3813904ae013c10d80ad0ea2069c62b847b03d6005c0c684f10042064461f812f03d21b542a48533034500860c6834f03d6007e24a83390a8a1f9a00bc13904ae315c23d834f0c462d645b980cf025e125419c82b1130a029404781868003013c3a881eb0c46309c015834f002a005c000801f0402089c1db8b73093e2dbc0f2401f8002005c0f5804f0c4600542af801f04ae2f5411e401f809e02b462b847b0ea2188c61383a300560d3c0338367169a075c010801f049a031c5ac8b7302a60ac40d7822b014a0cd44f280bc803f2c8434e869306e211741fa8305076e06d41ef843b0a521ffa000c01703d611740278623002a315c23d8751184e0d3c0ec821102de0edc5ea8b590002095c0ac833905621f5410780a508d9005e1fa804f0c4600540f58c570b1a0ecc1cc85770ea2309c07a8569074600ac1b2806903b208441db80ad16421a9c32380d104ae019c00f8b4d014e06d409581d703c6083c277815d1486305c0dc8af1002d03460ec8505009e188c31d8d07145a1f4c08a820f02b2174439f40ad821e047c31d825680d30d940f5845d07ea013c311801518ae16341d98399072e1d44002825700ce01a4087811f0232080410c868f020e1aac0a182c280d3001412b806709e20d94027862303d60e8c3a881b502f900a61108613156d005600a8c3b0051018612881210af100a6619817d00d20584030802903d6315c019803d08d600541bd810101ae02b401fc21302ae07bc01f823c80c330cc0348c4b002a11ac1bd84ff00c1022e100817b049a038c0a840699a6e0052014cc33002a312c014834f01b613cc1bd846b011500a61bd84f306c631dc5f28079083a0c4a00ac1b304ca312c00a87510011005600a81b304ce037a00ac17d1896188c613834f18ae06cc00a84a917fa06546a381ea802b084c0f581b3081e05ac0d9836d18ae11ec31183a7069e0154625840f032a0edc00a845b08be040406b80d102c207bc57a823d187e00a42ea83ff09e2055c0588069085e076c649401598ae11ec31183ad074e0d3c02a81b31896103c08080d7032a03440b08af5047a30fc01483ff09e20da40ab80b100d234740ed863303561b5428681ef02221adc2f7869515da085c00a410997aa037e004825681b72f5412b8d37001103265ea825504ad025638e84b30e41011e0c7835304f209d4140827f14be0322004cc3300660244058817d008e025421280330032019c04981b3060a00f40ca810103d6058400383b7192e148424a86830d12055c3178cf5033a037c0718213006a29941d78a5508f60b8426b800907c2056c1e287f2812b013c03d4047986600cc02781b3008e01ec11e81eb02fa058419d8d29069a03bc109839301c611ac383854703dd011e027807b0066024c0d98067032a08f40f5817d09e20da42a2835f026e0edc02381ef087210d43254093809e06cc049825718961f92027c0db02360494019824b04ae00e412781b3003222ac1b3806701da055c08081ab012a057c05a83f7186e013c0be4095806607ac19f824b04ae00e40d98019115606ac2a284f106ce019c207810902fa00f404a849507ee137c65680b4824b093c058411b849600cc12b8a4d187e058206dc0db036600e427880330496095c00c81e9023617242a389490b4629ac0d5819513ae330c109411b8236036e0d980390496095c01981eb00ce13c41fa836706be01f6619817c807300e401981b30496095c11e807d043a05b46198163014a07f427c857f08660cd428d8565017a024417c897c817b07fc096817a807300e411e807d086608740b68303068202941048335006606cc0b1817d05f207ba01cc23d02da00cc0d9824b04ae01f410e816309f20294684830316ba098c05e8587061e036c0b1843306ce103c0928039045a047c1d287cb02fa11b46174163986606141fa80a502c609cc0b2416d9866092c12b821d04da06b411e807d0066061411b896502da18f43408c9702c909b60d5824b036609b46198257006609f413d863c84fb05b40ab427b8d022b140be426d843a08f411bc3430751087611e807d0866092c12b83670066019c0d9834d0c9a087418e8c2704da024459c823684db00f41fa845d076e0cec3c387d904bf1494046421d840a12141a6821d068e0e3c1008a47168908761a381fe80fb065411e821d00f9095604880b080fb00cc0d9824b04ae30cc03e819502c20de40488ac5092a0cf434186890d161954317806503d602c412a8157033a) (ReplayFast.packedGroup 6 0x1c7a031c4ab096e1bda026ca09000100a60008005009a0df453880130051018619e8c6e803700f400d404d800232bc0264053800201240a38084809b08e4076800106fa2c3c029804d00c2018c07e8001043e132a031c00106fa04c401f843119961dac0008b8715d10136000837d009a27ec000800506fa088c0db808117e6008c236813103922e32026c00100a6051c02280050c0a00fc1be8223036e00cc07780610262013c005804d06361cec2388d13173a156c0bb8285052e02bc028c0510a9615444e04051937a151c4dd404d800206dc0198051009a26fc4e2896b19ea266a030c001000a0df465b4053800200141be8223036e28241c8830b061a11b42138a550262013c008801301022e9402981c903022fca029c00106fa00141c8846d03ce013e4ff8000808f12ac25f8724808b00041be82250292022201fc585000100e624684850375007e0cc89ce802f000410f8240801f00040a68009070e007c007867f1532005c0fc8039187e00cc304802f053a08e411180f903ee03b425288411342068406a400f8002003c0a5820d027900e666d89a6803f00244ce8001001200e400f867f13460d9400b81f9146200cc401802f195e07dc4af889d134a045c4d0401f8002007c007c00f027500e6000838704ba002400b8bd5006600be4b880911139007e0a5802e8013000400e8009003e0e1c042800b00ea1f34039402f805e28c200fc01f00120074017cd07027900b61e386f280471e8c000401f80021e8c0008009070e01cc005808700ee11140e281e08013000400e8015070e200c09d8bdf08d2007c01183a30c4607e401980ef005e050c224802d0dc232bc0fb83c90dd20a7414d89e50dce002433986da805f00041d184b5010a002c18a831b069a2f9c50e86e70dca1ba4259888f074a22fa011c001003e2f7c234814d003a04ec4018015070e005c0fc80ef0dbe157c529802f096a0214044800b00460b2422583b30b121bb42c685830dd61b8c12186e90c16128c46284ad0dc900be000801d1006007c09d801701de1b7c2af81f917be11a400a838702861134376802d044632bc0fb84a30c72310437286dd0dd20c2c37386e3097e149c461402d80661f8405a80f71119007e00a8021003d009e44b819f114500960008d4d1a5e110c359402181c6223200ec14b0001005600a801d003f005c019401d800201b409d865f070e00740718091125e088c6578cdb1a6a24ec02881f71266129449f854b092a1d0a00ec05501de01b409d865f003a1f840008387044632bc69a89ab132207dc4d784a504b50076000805501de02d4036813b0cbe0e1c048801d0446007c1d28caf1a6a24ec49981f7094a096c49f401f8002197c036813b016a024400e814d070e088c02a80ef0dbe157c6578d3519b631040038a5309461ba436e86e10dca0c2c1e786e301b212b4350894b12750076000836700320e1c4978839074a03dc24e80530286194c32c81350b8a1984321896d153601bc15281d705a6053425a82d505be0a3a00bc001069e00ac5f6401580da003e0008a8914b619fa006c14d0785002645d88c5116233d44634005975e0002001c513021900060028003040a0002002c005001a000c5ea825700022a34004400d800a0dec00184f300020c1c52a84810fee2d4c00083af151a00d413b826901e6327a002c00500f601f4522837b000613cc3fb831d001a08e4076800f002e0abc1048a0f002a20a200bc0030d960dec27987f7087a000c279837b00fa0c740008b090a32025c59d400f801e000c5ea825706ce2914019801909e60dec00083d5003a082400b8b090a320e8c2e282591121005e001801d04120dec279823901da01f43fb831d1052048c00b85f100f1005e0018481047203b45ea8001002e2e9a00ec23901da0dec00184f30fee01f418e8bd500022f4c5078097105216dc2408123174e2f4400bcb0d013a04fc061400f847203b4001807d148a0dec27987f7063a075c5e98a0f012e20a400780158002000c5d3809d09020c1c55a83a1088e036a006ca45001900160b080151a82001200ac07d063a000c5ea8257002a2ff462b8008802b07ac03e831d00062f5412b8339002a06c40548008802b01f419c8001006a0c74001850500720d3c311801508660edc61385f70fb212dc259876706321f6a00ac0030a0a00e403e8339002a0d540e34015869e01f424a87e70a96153400a897d08d2068a00ac0010c460eac0018c5709020c1c612837900c204cc4dc400d8066032400140058212000e0008003000a2a340048005001a000400a8d29013e02c200ac0050002003405180b0801b000c0008005151a08c2001c003002a01ea002c07b000700142548001002e095c0168d5f00062fa40e8834f12a62ed46ae800d00c606241358385148a3592001c23d06ca00140f58001002e095c6af8033009e0cfc1bd80b10aa6067c00f81ab0ba200bc54b815707e611f400e8a7f0d761af431b866d0d521a8c0b484db000628c402c810f07ce105a00fc0710001001611e801704ae00140b08c3b0365005e0f5823d000200d400b840f004201541a78c57148a03a42ee87a90366028400f81608043009c00b804f06f600cc00c815703d200840be833b007a34dc22d8ab700fe35342f6819507e60232010c017047203b400081a50682)))) (q (q (ReplayFast.packedGroup 6 0x18ac2d9822e8053181c2dc805280270a5451b8aa28023000c516802918ae01bc019400b945a000e002800b12ee00040028023009e11ac234800b18ae06ec0078d3500d600cc1be8329052a18a4313805116123064688806304de09ac0018071176a2f54512896d02aa02240e180570eae073c4a885d112f1000e000800506fa008c027846918ae06ec0078d3500d60ca414a800b00a200d45848c191a2209ac034828707620eac31386290b2a1c2c2358609106a00cc001808500262df40088a9f161a078427e8b3f03a604fc01f895912f207340ea4003800a0b4402281271aa2085400182bc80d3000406980c101320212028c005006603bc028404f800200140058c570376003c69a806b0066013c19487831a6201462e78062809f002c014c00512ed002e000800500e6315c0dd800f1a6a01ac01183290016004627c8d510c4e15fa005c00500020df462b81bb006601cc008800f004634d4028800b010a050c035832900521e0c698804f00c500a622d846908d600a43ef83e4801700040078d3500d60ca414a8c570066008c005831b07463064620806308d211ac3138d51009e034c087809100d101ae101800080a32f5451288b500d601442a685531381014619f8d4f0f0201444b4895d00da0edc25d896303f61842028c33f0fbe265c4e0806d07ae33d2008c00500e6315c0198d4f0376003c0288bd500221e244af847d134501ce0008d35132a315c019800f00e601bc5ea89bd0a9226ea039c0050002008c1be8c57006606ec6a789a11a6a02444518bd5116a28c403584270f020edc4d984690afa16743ca406f8122228a036c39d158901ae0008a53029a309a016c02d0de901761ee83d10ee500b601686f08007001400140538002078423c80fe80970004025818b13c5009613a8024809f0014027402180420146002802e801f13fc007404f8b9e00bc010c09100410126071893a801f00040f0837d001e066a023c0470e461c9c256871e808f011c04a4025800a0122007c0250002077c007404984d206fc0c1400f800200140118469163e013c620846501ca315c007803507560ec41198051017202fc078879b00a60e7c0df8269052e13ec22581770091014e0008add000200140a6823308d20df402980010546017427d8235050901762cc8597065205dc42c405385be01b41804051800200142348c4108ca2c7c019837d04a6014402e806f00a60b7c6314053800a014c11d806b09a2067c1da802e80df00144bb800513b206a202ec001029a0174079806d84e213ec22586b280d708ec2ab84d080a70014029405d8002034c543405391b222a2028c00500020534119837d0b4e0e7c517829109f6034c0f084450109003e232800e809f1194584800e809325f40b388a8807f353c082401f800a007a01dc001000a321c015804101d6315c3118271050201744fa81710166032a00bc9d11135005600289708023154c2a689d4800b00042c28001007e005c1b48067000a06dc0198caf186602d401d80111342263c61b83f707f22674625899e80230004657837d044600140db821f13f602240248011008a055417384cb037a013a008c00103ea1404281836106fa27ec024800b0022087c044803b1866088c657806b094a08e40768017007e336c05b8c4b002a34c40298051072201b45e5806f109a2c341d080c5161101be2cf8ce30a6e14ac3dc40538002001405a803f06d2019c0db80331362266c02989be8077000400280b500d630cc11c80ed195e00fc00b836900ce06dc01989bd134a26640fa84ef0a06140407d89b719b62714625885506d200544d78b0d08ee2c24352847b007501ae0818000802f00045818001002e01ac657807a802f005c00081b7006627044cb8ac5195e26ea00bc00106fa088c4d1806f000a06dc01982390d1218bc07689c1132e26d4428833b029a03e4657828519b626ec4e184950a96167c26984d908f6065c11f817f002d01be4d1843300de01ae0008caf00d501be4e08997000210cc1be870b044601cc1fc803f00ce06dc019803d067609cc4e18caf19c21e8c4dd84a5135a116c506836704be0b12029c3f7186d00fe00081f1007e22940298061995e0002029c001160601bc66d8b1111460004029837d044601bc03d84a500f213c403a8b11036e00cc2a28495067a01843f38217001e02241c88d31179601dc40487ff07ae2272029c00100de01ec03c8075162200140db88931172014c45b407b800230140fb40799622229a037c06f16222282027c00106fa0014027407780020cdc1be81b70066298c3918217019a01b203acb110ac201be0008caf00dd01ce00280b480df000410f806e80c31514030406f800210cc1be8005036e278c0448049099e0554123824503da28d2035c00106fa088c002822914e2022402482e880a70fdc0358365006630dc44d404f93c6091c0448049099d01161378b88800b000408180048053265c4da8cf313590016027801100260004014837d047203b46578ce1000a014c01f8045044606dc01981f1043e07d467f814506c202ec03782fb050a091c122829f039218ac08581cb028101be422883b10a2207442685c110a9006e1db801b0e2e12cc38a406d800206dc14c8457048d01a6452889f114215d444d406380d2018c37c84c30e3901a639186fb0962) (ReplayFast.packedGroup 5 0xc18580130066007c0dd837d068200545ea8491001a0064007845b14760cdc17080bb003a03bc00589bd009200c2005c0ef0066002c1788997003626d200ec00317aa28ec248801c801700140dd8033003e03bc094800b0aa61e041e586fa803b00040028a2503f62f54001837d145605e40e5846d081a0d8c10581c50c562b3c04440098002001402680030616004c019801f03760df41a0801517aa12440068019001e116c51d8a31144a11ec00e846508d2002405a805b059a01c40ef85e7016e05dc4be89b1138626fc4b5898d0aa602aa00cc001002a2f540268341002600cc4d0898f1346257c5c081df1349003e1ed85810ef600b402e800f0ee90036000800d0e1500560008005002a004c019804d0682001c44d803d113a228c44b81bb003e0cdc001837d0722116c00c82e103ba229a00cc0010902226c40d881d09e61a5c5098d5711420fcc0a74015800201341a080130066001c44d88a3112a0df44528b81114e0e44359874109fe112c0cd401380020df4020834f0056017c5f5803a800f02440008005003230ec69a8015000e25bc01e801312f234dc22d80208027000400285050046006461d8d3512de00540038977000608cc525837d0722116c00989750d96312c50e897d0326167c02185c90381004e000803d00260fcc3a04013811a17b400940238002001400c8c3b1a6a25bc01e8015000e25dc033800306fa0e4422d802112f20da42a8897d0d962b944ba819307ea1e1c04684ef02390086000800512de20e441a8003142613cc34b83f31052053c4ba40198002001400a801900aa000c23d837d12f6018469a806b12ee001c4b78495007a2b14344868b0c5e0194010802309ae016420184d501c2039c2a2838f12f20c2c01c8776804700140008977158a1a2436386830d7220e423d8197003e00dc247848d12f2274c29781d714ae085c2288a930106022417381728043167c130401581220052009c543000100460028026801f0f2c3bf400b800a1bc43bc80490b9e1534266400380020df46998001000a003c62b80331a6a01ac00180370ed600440098329009628bc023800b0b9e009400280010046000c56b8011001e34d403580370ed6004c19481970016315c19b803308d225f400a80050b3e25ec4b7854b00d9002e00080050022008c001800f1a6a01ac01b876b0026315c019800b004211a4048802f0053229c4548ce51135008600080050016315c0018011001e34d403580370ed6004c194894f0066115c0238021004b00040028c570046000c008800f1a6a01ac1be80370ed6004c194804b037e0a5c1cf85a7004a29541d8846d0052)) (q (ReplayFast.packedGroup 2 0xcc00382e1145a00a44514005800201340018009091a0d040098033000e0df4385800b05c228b400288971146226c45288a1114e154c506400b80020014026834106fa1c2c0018009091a004c01980070016225c4518011114a005c2a9878102ea05c4561400b945a0026000801503be00140008009009a) (q (ReplayFast.packedGroup 1 0xdf400280030721001600480130066001c516889c80070004002804d000600241a0800b04662c7c525850a80170134004800508d20a7400183410026) (ReplayFast.packedGroup 0 0x8caf0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19410 : (runProg 6 (evenMask 217) (s19410,get4 s19410 0) p19410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h80 h85 h98 h102 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s19410 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5832 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1132,(R u101 Z2311 101),Z3259⟩,⟨⟨Z343,Z6884,Z343,Z343⟩,(R u91 Z1391 91),(R u98 Z2573 98),Z3642⟩,⟨⟨Z656,Z7119,Z656,Z656⟩,(R Z1657 u80 80),(R u101 (R u85 Z2745 85) 101),Z5013⟩,⟨⟨Z932,(R (R (R Z7437 u16 16) u80 80) u108 108),Z932,Z932⟩,(R u101 Z1996 101),(R u121 Z2974 121),(R Z5393 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6112 u16 16) u80 80),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1178 85),Z2359,Z3293⟩,⟨⟨(R u65 Z447 65),(R (R Z6941 u16 16) u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u91 Z1430 91),Z2642,Z3745⟩,⟨⟨Z690,Z7164,Z690,Z690⟩,Z1786,(R (R Z2805 u102 102) u120 120),Z5044⟩,⟨⟨Z1016,(R (R (R Z7470 u16 16) u80 80) u108 108),Z1016,Z1016⟩,(R Z2112 u97 97),Z3075,Z5441⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1248 u72 72),Z2409,Z3375⟩,⟨⟨Z506,Z7024,Z506,Z506⟩,Z1513,Z2659,Z3817⟩,⟨⟨(R Z723 u80 80),(R (R Z7201 u16 16) u80 80),(R Z723 u80 80),(R Z723 u80 80)⟩,(R u104 (R u98 Z1845 98) 104),(R Z2857 u120 120),Z5180⟩,⟨⟨Z1041,(R (R Z7486 u16 16) u80 80),Z1041,Z1041⟩,(R Z2219 u108 108),(R u121 Z3150 121),Z5645⟩⟩,⟨⟨⟨Z191,Z6727,Z191,Z191⟩,Z1354,Z2447,Z3441⟩,⟨⟨Z574,(R (R Z7071 u16 16) u80 80),Z574,Z574⟩,(R u91 Z1585 91),Z2677,Z4913⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z7405 u16 16) u80 80),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u101 Z1901 101),(R u121 Z2933 121),Z5367⟩,⟨Z1110,Z2239,Z3205,Z5774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5863 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1136,(R u101 Z2320 101),Z3264⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z6896,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,(R u27 Z1400 27),(R u98 Z2583 98),Z3649⟩,⟨⟨(R Z668 u69 69),Z7139,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u37 (R u1 Z1678 1) 37),Z2774,Z5018⟩,⟨⟨(R u91 Z964 91),(R (R Z7441 u16 16) u80 80),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u101 Z2000 101),(R u121 Z2978 121),(R Z5404 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6174 u16 16) u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1184,Z2374,Z3309⟩,⟨⟨Z481,(R (R Z6945 u16 16) u80 80),Z481,Z481⟩,(R u85 Z1475 85),Z2647,Z3750⟩,⟨⟨Z704,Z7169,Z704,Z704⟩,Z1799,Z2817,(R Z5052 u120 120)⟩,⟨⟨Z1026,(R (R Z7474 u16 16) u80 80),Z1026,Z1026⟩,Z2150,(R Z3101 u108 108),(R Z5469 u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6332 u16 16) u80 80),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1253 u72 72) u120 120),Z2415,Z3382⟩,⟨⟨(R u27 Z518 27),Z7037,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1533,Z2663,Z3841⟩,⟨⟨Z764,(R (R Z7298 u16 16) u80 80),Z764,Z764⟩,(R u104 Z1851 104),Z2863,Z5272⟩,⟨⟨(R u85 Z1077 85),Z7509,(R u85 Z1077 85),(R u85 Z1077 85)⟩,Z2226,Z3172,(R Z5747 u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z6779 u16 16) u80 80),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u91 Z1378 91),(R u104 Z2469 104),Z3447⟩,⟨⟨Z593,(R (R Z7077 u16 16) u80 80),Z593,Z593⟩,(R u91 Z1592 91),(R Z2696 u120 120),Z4918⟩,⟨⟨Z906,(R (R Z7409 u16 16) u80 80),Z906,Z906⟩,(R u37 Z1915 37),(R u121 Z2937 121),Z5376⟩,⟨Z1114,Z2243,Z3209,Z5780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5870 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1140,Z2350,Z3269⟩,⟨⟨(R u8 Z365 8),(R (R Z6917 u16 16) u80 80),(R u8 Z365 8),(R u8 Z365 8)⟩,(R u91 Z1422 91),Z2589,Z3665⟩,⟨⟨Z676,Z7143,Z676,Z676⟩,(R u98 Z1758 98),Z2778,Z5026⟩,⟨⟨(R u91 Z977 91),(R (R Z7455 u16 16) u80 80),(R u91 Z977 91),(R u91 Z977 91)⟩,(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120),(R u121 Z2982 121),Z5409⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z6296 u16 16) u80 80),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,(R u85 Z1190 85),(R Z2380 u102 102),Z3337⟩,⟨⟨Z486,Z6958,Z486,Z486⟩,Z1483,Z2651,Z3764⟩,⟨⟨Z714,(R (R Z7191 u16 16) u80 80),Z714,Z714⟩,(R Z1814 u97 97),Z2830,Z5083⟩,⟨⟨Z1032,(R (R Z7478 u16 16) u80 80),Z1032,Z1032⟩,(R u98 Z2163 98),(R u121 Z3132 121),Z5513⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6340 u16 16) u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 (R u91 Z1295 91) 121),Z2430,Z3399⟩,⟨⟨(R u91 Z548 91),Z7049,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1548,Z2667,Z3863⟩,⟨⟨(R Z771 u80 80),(R (R Z7303 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u98 Z1860 98),Z2870,Z5291⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z7675,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,Z2230,Z3178,Z5751⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z6786 u16 16) u80 80) u108 108),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R u91 Z1382 91),(R u121 Z2519 121),Z3591⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z7081 u16 16) u80 80),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,Z1621,(R u37 Z2703 37),Z4943⟩,⟨⟨Z913,(R (R (R Z7427 u16 16) u80 80) u108 108),Z913,Z913⟩,(R u37 Z1972 37),(R u121 Z2941 121),Z5380⟩,⟨(R u85 Z1124 85),Z2248,Z3239,Z5789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5972 u16 16) u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1158,Z2354,Z3277⟩,⟨⟨(R u65 Z434 65),(R (R Z6935 u16 16) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u91 Z1426 91),Z2626,Z3725⟩,⟨⟨Z680,Z7158,Z680,Z680⟩,(R u98 (R Z1762 u97 97) 98),(R (R Z2800 u102 102) u120 120),Z5033⟩,⟨⟨Z1001,(R (R Z7459 u16 16) u80 80),Z1001,Z1001⟩,(R u121 Z2100 121),(R u121 (R u91 Z3040 91) 121),Z5415⟩⟩,⟨⟨⟨Z88,(R (R Z6304 u16 16) u80 80),Z88,Z88⟩,Z1201,Z2398,Z3357⟩,⟨⟨Z498,Z7005,Z498,Z498⟩,Z1501,Z2655,Z3811⟩,⟨⟨(R Z718 u80 80),(R (R Z7197 u16 16) u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,Z1826,(R Z2853 u120 120),Z5117⟩,⟨⟨Z1037,(R (R Z7482 u16 16) u80 80),Z1037,Z1037⟩,Z2207,(R u121 Z3142 121),(R Z5581 u120 120)⟩⟩,⟨⟨⟨Z165,Z6700,Z165,Z165⟩,Z1344,Z2434,Z3417⟩,⟨⟨(R u91 Z557 91),(R (R Z7053 u16 16) u80 80),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u27 Z1554 27),Z2672,Z3891⟩,⟨⟨(R Z775 u80 80),(R (R Z7399 u16 16) u80 80),(R Z775 u80 80),(R Z775 u80 80)⟩,(R u37 Z1885 37),(R u57 Z2929 57),Z5350⟩,⟨⟨Z1106,Z7838,Z1106,Z1106⟩,Z2234,Z3195,(R Z5764 u120 120)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z6790 u16 16) u80 80),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u91 Z1387 91),(R Z2537 u97 97),Z3613⟩,⟨⟨Z642,Z7093,Z642,Z642⟩,Z1643,(R u101 (R u85 Z2736 85) 101),Z4947⟩,⟨⟨Z927,(R (R Z7431 u16 16) u80 80),Z927,Z927⟩,(R u104 (R u101 Z1986 101) 104),(R u121 Z2945 121),(R Z5386 u120 120)⟩,⟨(R u85 Z1128 85),(R u37 Z2291 37),Z3247,(R Z5819 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5853 u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1133,(R u101 Z2313 101),Z3260⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z6886 u16 16) u80 80),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,(R u91 Z1392 91),(R u98 Z2577 98),Z3644⟩,⟨⟨Z660,Z7124,Z660,Z660⟩,(R Z1658 u80 80),(R u101 (R u85 Z2746 85) 101),Z5014⟩,⟨⟨Z933,(R (R Z7438 u16 16) u80 80),Z933,Z933⟩,(R u101 Z1997 101),(R u121 Z2975 121),Z5394⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6150,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1180,Z2362,Z3294⟩,⟨⟨(R u65 Z450 65),(R (R Z6942 u16 16) u80 80),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1446,Z2644,Z3746⟩,⟨⟨Z691,Z7165,Z691,Z691⟩,Z1787,Z2806,(R Z5047 u120 120)⟩,⟨⟨Z1021,(R (R (R Z7471 u16 16) u80 80) u108 108),Z1021,Z1021⟩,Z2117,Z3096,Z5443⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6326 u16 16) u80 80),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1250 u72 72) u120 120),Z2411,Z3376⟩,⟨⟨Z507,Z7032,Z507,Z507⟩,Z1524,Z2660,Z3818⟩,⟨⟨Z724,(R (R Z7293 u16 16) u80 80),Z724,Z724⟩,(R u98 Z1847 98),Z2858,(R Z5183 u120 120)⟩,⟨⟨(R u85 Z1070 85),(R (R Z7487 u16 16) u80 80),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R Z2220 u108 108),Z3155,(R Z5649 u120 120)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z6733 u16 16) u80 80),(R Z192 u72 72),(R Z192 u72 72)⟩,Z1355,(R (R Z2459 u16 16) u40 40),Z3443⟩,⟨⟨Z580,(R (R Z7073 u16 16) u80 80),Z580,Z580⟩,(R u91 Z1586 91),Z2683,Z4915⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z7406 u16 16) u80 80),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R u121 Z2934 121),(R Z5369 u120 120)⟩,⟨Z1111,Z2240,Z3206,(R Z5775 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5864 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1137,(R u101 Z2322 101),Z3265⟩,⟨⟨(R u8 Z354 8),Z6897,(R u8 Z354 8),(R u8 Z354 8)⟩,(R u27 Z1401 27),(R u98 Z2584 98),Z3651⟩,⟨⟨(R Z669 u69 69),Z7140,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u98 Z1752 98),Z2775,Z5021⟩,⟨⟨(R u91 Z967 91),(R (R Z7442 u16 16) u80 80),(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R u104 (R Z2058 u102 102) 104) u120 120),(R u121 Z2979 121),Z5405⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z6234 u16 16) u80 80),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,(R u85 Z1186 85),(R Z2376 u102 102),(R Z3312 u120 120)⟩,⟨⟨Z482,Z6947,Z482,Z482⟩,Z1477,Z2648,Z3752⟩,⟨⟨Z705,Z7170,Z705,Z705⟩,Z1811,Z2824,(R Z5053 u120 120)⟩,⟨⟨Z1027,(R (R Z7475 u16 16) u80 80),Z1027,Z1027⟩,(R u98 Z2152 98),(R Z3102 u108 108),(R Z5484 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6334 u16 16) u80 80),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 (R u27 Z1267 27) 57),Z2416,Z3384⟩,⟨⟨(R u91 Z541 91),(R (R Z7038 u16 16) u80 80),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1536,Z2664,Z3854⟩,⟨⟨Z765,(R (R (R Z7300 u16 16) u80 80) u108 108),Z765,Z765⟩,Z1854,Z2864,Z5287⟩,⟨⟨(R u85 Z1083 85),Z7519,(R u85 Z1083 85),(R u85 Z1083 85)⟩,Z2227,Z3173,(R Z5748 u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z6781 u16 16) u80 80),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u91 Z1379 91),(R u104 Z2475 104),Z3489⟩,⟨⟨Z605,(R (R Z7078 u16 16) u80 80),Z605,Z605⟩,(R u91 Z1596 91),(R Z2698 u120 120),Z4919⟩,⟨⟨Z907,(R (R Z7410 u16 16) u80 80),Z907,Z907⟩,(R u37 Z1969 37),(R u121 Z2938 121),Z5377⟩,⟨Z1115,Z2244,Z3210,Z5781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5871 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1141,Z2351,Z3271⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z6923,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,(R u91 Z1423 91),Z2594,Z3666⟩,⟨⟨Z677,Z7144,Z677,Z677⟩,(R (R u98 (R Z1759 u97 97) 98) u102 102),Z2779,Z5029⟩,⟨⟨(R u91 Z979 91),(R (R Z7456 u16 16) u80 80),(R u91 Z979 91),(R u91 Z979 91)⟩,(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),(R u57 (R u27 Z3003 27) 57),(R Z5412 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6301 u16 16) u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1193,Z2382,Z3351⟩,⟨⟨Z489,Z6971,Z489,Z489⟩,(R u85 Z1487 85),Z2652,Z3795⟩,⟨⟨Z715,(R (R Z7193 u16 16) u80 80),Z715,Z715⟩,(R Z1815 u97 97),Z2831,(R Z5084 u120 120)⟩,⟨⟨Z1033,(R (R Z7479 u16 16) u80 80),Z1033,Z1033⟩,(R Z2166 u108 108),(R u121 Z3136 121),Z5519⟩⟩,⟨⟨⟨Z139,(R (R Z6342 u16 16) u80 80),Z139,Z139⟩,(R u121 (R u91 Z1296 91) 121),Z2431,Z3412⟩,⟨⟨(R u91 Z550 91),Z7050,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1550,Z2668,Z3866⟩,⟨⟨(R Z772 u80 80),(R (R Z7304 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u104 Z1863 104),Z2872,(R Z5294 u120 120)⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z7676,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,Z2231,Z3186,Z5752⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z6787 u16 16) u80 80),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,(R u91 Z1383 91),(R u121 Z2523 121),Z3596⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z7084,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R Z1629 u16 16),(R u101 Z2729 101),Z4944⟩,⟨⟨Z918,(R (R Z7428 u16 16) u80 80),Z918,Z918⟩,(R u37 Z1973 37),(R u121 Z2942 121),Z5382⟩,⟨(R u85 Z1125 85),Z2276,Z3241,Z5791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6042 u16 16) u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1175 85),Z2355,Z3279⟩,⟨⟨(R u65 Z437 65),(R (R Z6937 u16 16) u80 80),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1427 91),Z2632,Z3729⟩,⟨⟨Z681,Z7161,Z681,Z681⟩,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R Z2802 u102 102) u120 120),Z5039⟩,⟨⟨Z1002,(R (R Z7460 u16 16) u80 80),Z1002,Z1002⟩,(R u121 Z2102 121),(R u121 (R u91 Z3041 91) 121),Z5431⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6308 u16 16) u80 80),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u8 Z1218 8),Z2403,Z3359⟩,⟨⟨Z500,Z7008,Z500,Z500⟩,Z1504,Z2656,Z3813⟩,⟨⟨(R Z719 u80 80),(R (R Z7198 u16 16) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,Z1827,(R Z2854 u120 120),(R Z5144 u120 120)⟩,⟨⟨Z1038,(R (R Z7483 u16 16) u80 80),Z1038,Z1038⟩,Z2209,(R u121 Z3143 121),Z5609⟩⟩,⟨⟨⟨(R Z188 u72 72),Z6713,(R Z188 u72 72),(R Z188 u72 72)⟩,Z1345,Z2435,Z3420⟩,⟨⟨(R u91 Z558 91),Z7054,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u27 Z1565 27),Z2673,Z4910⟩,⟨⟨Z830,(R (R Z7400 u16 16) u80 80),Z830,Z830⟩,(R u37 Z1888 37),(R u121 Z2930 121),Z5357⟩,⟨⟨Z1107,Z7840,Z1107,Z1107⟩,Z2235,Z3198,Z5765⟩⟩,⟨⟨⟨Z300,(R (R Z6791 u16 16) u80 80),Z300,Z300⟩,(R u91 Z1388 91),Z2541,Z3615⟩,⟨⟨Z643,(R Z7111 u108 108),Z643,Z643⟩,Z1650,(R u101 Z2738 101),(R Z4948 u120 120)⟩,⟨⟨Z929,(R (R Z7432 u16 16) u80 80),Z929,Z929⟩,(R u104 (R u101 Z1987 101) 104),(R u57 Z2947 57),Z5387⟩,⟨(R u85 Z1129 85),(R u101 Z2304 101),Z3251,Z5820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5854,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1134,(R u101 Z2316 101),Z3262⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R Z6894 u108 108),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,(R u91 Z1393 91),(R u98 Z2579 98),Z3645⟩,⟨⟨(R Z665 u69 69),Z7126,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u37 (R u1 Z1672 1) 37),Z2753,Z5016⟩,⟨⟨Z934,(R (R Z7439 u16 16) u80 80),Z934,Z934⟩,(R u101 Z1998 101),(R u121 Z2976 121),Z5400⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6152,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1182,Z2367,Z3300⟩,⟨⟨Z459,(R (R Z6943 u16 16) u80 80),Z459,Z459⟩,Z1447,Z2645,Z3747⟩,⟨⟨Z702,Z7166,Z702,Z702⟩,Z1788,Z2808,Z5048⟩,⟨⟨Z1022,(R (R (R Z7472 u16 16) u80 80) u108 108),Z1022,Z1022⟩,Z2130,(R Z3099 u108 108),Z5452⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6328 u16 16) u80 80),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1251 u72 72) u120 120),Z2412,Z3378⟩,⟨⟨Z509,Z7033,Z509,Z509⟩,Z1526,Z2661,Z3823⟩,⟨⟨Z739,(R (R Z7295 u16 16) u80 80),Z739,Z739⟩,(R u98 Z1848 98),Z2860,Z5184⟩,⟨⟨(R u85 Z1072 85),(R (R Z7488 u16 16) u80 80),(R u85 Z1072 85),(R u85 Z1072 85)⟩,(R Z2221 u108 108),Z3158,Z5650⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z6749 u16 16) u80 80),(R Z193 u72 72),(R Z193 u72 72)⟩,Z1356,(R u104 Z2463 104),Z3445⟩,⟨⟨(R Z586 u16 16),(R (R (R Z7075 u16 16) u80 80) u108 108),(R Z586 u16 16),(R Z586 u16 16)⟩,(R u91 Z1590 91),Z2688,Z4916⟩,⟨⟨Z883,(R (R Z7407 u16 16) u80 80),Z883,Z883⟩,(R u37 Z1913 37),(R u121 Z2935 121),Z5371⟩,⟨Z1112,Z2241,Z3207,Z5776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5865 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1138,Z2325,Z3266⟩,⟨⟨(R u8 Z356 8),(R (R Z6902 u16 16) u80 80),(R u8 Z356 8),(R u8 Z356 8)⟩,(R u27 Z1404 27),(R u98 Z2586 98),Z3661⟩,⟨⟨(R Z670 u69 69),Z7141,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u98 Z1753 98),Z2776,Z5022⟩,⟨⟨(R u91 Z970 91),(R (R Z7443 u16 16) u80 80),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u121 Z2980 121),Z5406⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6236 u16 16) u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1187 85),(R Z2377 u102 102),Z3319⟩,⟨⟨Z484,Z6948,Z484,Z484⟩,(R u85 Z1481 85),Z2649,Z3754⟩,⟨⟨Z706,(R (R Z7173 u16 16) u80 80),Z706,Z706⟩,(R Z1812 u97 97),Z2827,Z5077⟩,⟨⟨Z1029,(R (R Z7476 u16 16) u80 80),Z1029,Z1029⟩,(R u98 Z2160 98),(R Z3103 u108 108),(R Z5499 u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6336 u16 16) u80 80),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 (R u91 Z1284 91) 121),Z2418,Z3390⟩,⟨⟨(R u91 Z544 91),Z7044,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1540,Z2665,Z3860⟩,⟨⟨Z768,(R (R Z7301 u16 16) u80 80),Z768,Z768⟩,(R u104 (R u98 Z1856 98) 104),Z2866,(R Z5288 u120 120)⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z7640,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,Z2228,Z3174,(R Z5749 u120 120)⟩⟩,⟨⟨⟨Z247,(R (R Z6782 u16 16) u80 80),Z247,Z247⟩,(R u91 Z1380 91),(R (R Z2484 u80 80) u108 108),Z3491⟩,⟨⟨(R Z612 u80 80),(R (R Z7079 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u91 Z1597 91),(R Z2699 u120 120),Z4920⟩,⟨⟨Z908,(R (R Z7423 u16 16) u80 80),Z908,Z908⟩,(R u37 Z1970 37),(R u121 Z2939 121),(R Z5378 u120 120)⟩,⟨(R u85 Z1122 85),Z2245,Z3211,(R Z5783 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5872,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1147,Z2352,Z3273⟩,⟨⟨Z406,(R (R Z6932 u16 16) u80 80),Z406,Z406⟩,(R u91 Z1424 91),Z2600,Z3668⟩,⟨⟨Z678,(R Z7154 u108 108),Z678,Z678⟩,(R (R u98 (R Z1760 u97 97) 98) u102 102),Z2784,Z5031⟩,⟨⟨(R u91 Z980 91),(R (R Z7457 u16 16) u80 80),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u121 Z2093 121),(R u121 (R u91 Z3029 91) 121),(R Z5413 u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z6302 u16 16) u80 80),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,Z1194,Z2385,Z3352⟩,⟨⟨Z496,Z6979,Z496,Z496⟩,(R u85 Z1493 85),Z2653,Z3799⟩,⟨⟨Z716,(R (R (R Z7195 u16 16) u80 80) u108 108),Z716,Z716⟩,(R Z1817 u97 97),Z2832,Z5085⟩,⟨⟨Z1034,(R (R Z7480 u16 16) u80 80),Z1034,Z1034⟩,Z2170,(R u121 Z3137 121),(R Z5562 u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z6344 u16 16) u80 80),Z141,Z141⟩,Z1307,Z2432,Z3413⟩,⟨⟨(R u91 Z554 91),Z7051,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1551,Z2670,Z3868⟩,⟨⟨(R Z773 u80 80),(R (R Z7305 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u37 Z1875 37),Z2874,(R Z5303 u120 120)⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R Z7830 u108 108),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,Z2232,Z3187,Z5761⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z6788 u16 16) u80 80),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,(R u91 Z1384 91),(R u121 Z2525 121),Z3602⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z7086,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,Z1634,(R u101 Z2732 101),Z4945⟩,⟨⟨Z922,(R (R Z7429 u16 16) u80 80),Z922,Z922⟩,(R u37 Z1974 37),(R u121 Z2943 121),Z5383⟩,⟨(R u85 Z1126 85),(R u37 Z2278 37),Z3245,Z5793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6044 u16 16) u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1176 85),Z2356,Z3282⟩,⟨⟨(R u65 Z441 65),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1428 91),Z2639,Z3742⟩,⟨⟨Z688,Z7162,Z688,Z688⟩,Z1765,(R (R Z2803 u102 102) u120 120),Z5042⟩,⟨⟨Z1005,(R (R (R Z7468 u16 16) u80 80) u108 108),Z1005,Z1005⟩,(R u121 Z2106 121),Z3052,Z5432⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6314 u16 16) u80 80),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u8 Z1220 8),Z2404,Z3372⟩,⟨⟨Z501,(R Z7016 u108 108),Z501,Z501⟩,Z1507,Z2657,Z3814⟩,⟨⟨(R Z720 u80 80),(R (R Z7199 u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,Z1828,(R Z2855 u120 120),Z5152⟩,⟨⟨Z1039,(R (R Z7484 u16 16) u80 80),Z1039,Z1039⟩,Z2214,(R u121 Z3144 121),(R Z5628 u120 120)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z6716 u16 16) u80 80),(R Z189 u72 72),(R Z189 u72 72)⟩,Z1347,Z2436,Z3434⟩,⟨⟨Z560,(R (R Z7068 u16 16) u80 80),Z560,Z560⟩,(R u91 Z1580 91),Z2675,Z4911⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z7402 u16 16) u80 80),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u101 Z1895 101),(R u121 Z2931 121),(R Z5359 u120 120)⟩,⟨Z1108,Z2236,Z3199,Z5769⟩⟩,⟨⟨⟨(R u8 Z308 8),(R (R Z6792 u16 16) u80 80),(R u8 Z308 8),(R u8 Z308 8)⟩,(R u91 Z1389 91),Z2554,Z3616⟩,⟨⟨Z647,Z7113,Z647,Z647⟩,(R Z1653 u80 80),(R u101 Z2740 101),Z4951⟩,⟨⟨Z930,(R (R Z7433 u16 16) u80 80),Z930,Z930⟩,(R u104 (R u101 Z1988 101) 104),(R u57 Z2949 57),Z5388⟩,⟨(R u85 Z1130 85),(R u101 Z2307 101),Z3257,Z5826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5857 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1135,(R u101 Z2317 101),Z3263⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z6895,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,Z1394,(R u98 Z2581 98),Z3647⟩,⟨⟨(R Z666 u69 69),(R Z7138 u108 108),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u37 (R u1 Z1677 1) 37),Z2755,(R Z5017 u120 120)⟩,⟨⟨Z935,(R (R Z7440 u16 16) u80 80),Z935,Z935⟩,(R u101 Z1999 101),(R u121 Z2977 121),Z5403⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6168,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1183,Z2368,Z3302⟩,⟨⟨Z480,(R (R Z6944 u16 16) u80 80),Z480,Z480⟩,(R Z1469 u21 21),Z2646,Z3749⟩,⟨⟨Z703,Z7168,Z703,Z703⟩,Z1791,Z2811,(R Z5051 u120 120)⟩,⟨⟨Z1025,(R (R (R Z7473 u16 16) u80 80) u108 108),Z1025,Z1025⟩,(R u98 Z2148 98),Z3100,Z5462⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6330 u16 16) u80 80),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1252 u72 72) u120 120),Z2414,Z3380⟩,⟨⟨Z510,Z7036,Z510,Z510⟩,Z1532,Z2662,Z3824⟩,⟨⟨Z761,(R (R Z7296 u16 16) u80 80),Z761,Z761⟩,(R u104 Z1850 104),Z2861,(R Z5187 u120 120)⟩,⟨⟨(R u85 Z1073 85),Z7501,(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z2224,Z3166,(R Z5743 u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z6764 u16 16) u80 80),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1358,Z2464,Z3446⟩,⟨⟨(R Z588 u16 16),(R (R Z7076 u16 16) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u91 Z1591 91),Z2693,(R Z4917 u120 120)⟩,⟨⟨Z904,(R (R Z7408 u16 16) u80 80),Z904,Z904⟩,(R u37 Z1914 37),(R u121 Z2936 121),Z5374⟩,⟨Z1113,Z2242,Z3208,(R Z5779 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5869 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1139,Z2329,Z3268⟩,⟨⟨(R u8 Z359 8),Z6913,(R u8 Z359 8),(R u8 Z359 8)⟩,(R u91 Z1421 91),(R u98 Z2587 98),Z3663⟩,⟨⟨Z671,Z7142,Z671,Z671⟩,(R u98 Z1754 98),Z2777,(R Z5025 u120 120)⟩,⟨⟨(R u91 Z971 91),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u91 Z971 91),(R u91 Z971 91)⟩,(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120),(R u121 Z2981 121),(R Z5408 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6294 u16 16) u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1188 85),(R Z2379 u102 102),Z3326⟩,⟨⟨Z485,Z6956,Z485,Z485⟩,(R u85 Z1482 85),Z2650,Z3756⟩,⟨⟨Z707,(R (R Z7190 u16 16) u80 80),Z707,Z707⟩,(R Z1813 u97 97),Z2829,Z5082⟩,⟨⟨Z1031,(R (R Z7477 u16 16) u80 80),Z1031,Z1031⟩,(R u98 Z2161 98),(R u57 Z3112 57),Z5510⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6338 u16 16) u80 80),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 (R u91 Z1293 91) 121),Z2429,Z3394⟩,⟨⟨(R u91 Z546 91),Z7048,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1546,Z2666,Z3861⟩,⟨⟨Z770,(R (R Z7302 u16 16) u80 80),Z770,Z770⟩,(R u104 (R u98 Z1857 98) 104),Z2868,Z5290⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z7674,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,Z2229,Z3175,Z5750⟩⟩,⟨⟨⟨Z272,(R (R Z6784 u16 16) u80 80),Z272,Z272⟩,(R u91 Z1381 91),(R u121 Z2516 121),Z3493⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z7080 u16 16) u80 80),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u91 Z1598 91),Z2700,Z4927⟩,⟨⟨Z909,(R (R Z7425 u16 16) u80 80),Z909,Z909⟩,(R u37 Z1971 37),(R u121 Z2940 121),Z5379⟩,⟨(R u85 Z1123 85),Z2246,Z3219,(R Z5785 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z5970 u16 16) u80 80),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z1148,Z2353,Z3275⟩,⟨⟨(R u1 Z411 1),(R (R Z6934 u16 16) u80 80),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u91 Z1425 91),Z2621,Z3670⟩,⟨⟨Z679,(R Z7157 u108 108),Z679,Z679⟩,(R (R u98 (R Z1761 u97 97) 98) u102 102),Z2797,(R Z5032 u120 120)⟩,⟨⟨Z989,(R (R Z7458 u16 16) u80 80),Z989,Z989⟩,(R u121 Z2096 121),(R u121 (R u91 Z3038 91) 121),(R Z5414 u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z6303 u16 16) u80 80),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,Z1199,Z2389,Z3353⟩,⟨⟨Z497,Z7003,Z497,Z497⟩,Z1496,Z2654,Z3810⟩,⟨⟨Z717,(R (R Z7196 u16 16) u80 80),Z717,Z717⟩,Z1818,Z2847,Z5097⟩,⟨⟨Z1035,(R (R Z7481 u16 16) u80 80),Z1035,Z1035⟩,Z2175,(R u121 Z3138 121),(R Z5577 u120 120)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z6346 u16 16) u80 80),(R u8 Z158 8),(R u8 Z158 8)⟩,Z1324,Z2433,Z3415⟩,⟨⟨(R u91 Z555 91),Z7052,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1553,Z2671,Z3875⟩,⟨⟨(R Z774 u80 80),(R (R Z7306 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u37 Z1876 37),Z2877,(R Z5348 u120 120)⟩,⟨⟨Z1095,Z7837,Z1095,Z1095⟩,Z2233,Z3193,Z5763⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z6789 u16 16) u80 80),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,(R u91 Z1385 91),(R u121 Z2529 121),Z3603⟩,⟨⟨Z640,Z7090,Z640,Z640⟩,Z1641,(R u101 Z2734 101),Z4946⟩,⟨⟨Z925,(R (R Z7430 u16 16) u80 80),Z925,Z925⟩,(R u104 (R u101 Z1985 101) 104),(R u121 Z2944 121),Z5385⟩,⟨(R u85 Z1127 85),(R u37 Z2285 37),Z3246,Z5799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z6110 u16 16) u80 80),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1177 85),Z2358,Z3289⟩,⟨⟨(R u65 Z443 65),(R (R Z6940 u16 16) u80 80),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1429 91),Z2641,Z3743⟩,⟨⟨Z689,Z7163,Z689,Z689⟩,Z1773,(R Z2804 u102 102),(R Z5043 u120 120)⟩,⟨⟨Z1008,(R (R (R Z7469 u16 16) u80 80) u108 108),Z1008,Z1008⟩,(R u121 Z2109 121),Z3069,Z5438⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u8 Z1221 8),Z2407,Z3373⟩,⟨⟨Z504,Z7023,Z504,Z504⟩,Z1509,Z2658,Z3816⟩,⟨⟨(R Z721 u80 80),(R (R Z7200 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,Z1838,(R Z2856 u120 120),(R Z5179 u120 120)⟩,⟨⟨Z1040,(R (R Z7485 u16 16) u80 80),Z1040,Z1040⟩,(R Z2217 u108 108),(R u121 Z3149 121),Z5630⟩⟩,⟨⟨⟨(R Z190 u72 72),Z6722,(R Z190 u72 72),(R Z190 u72 72)⟩,Z1350,Z2441,Z3437⟩,⟨⟨Z565,(R (R Z7070 u16 16) u80 80),Z565,Z565⟩,(R u91 Z1584 91),Z2676,Z4912⟩,⟨⟨(R u65 Z866 65),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u101 Z1896 101),(R u121 Z2932 121),Z5361⟩,⟨Z1109,Z2238,Z3204,Z5771⟩⟩,⟨⟨⟨Z326,Z6850,Z326,Z326⟩,(R u91 Z1390 91),(R u98 Z2570 98),Z3620⟩,⟨⟨Z654,Z7116,Z654,Z654⟩,(R Z1656 u80 80),(R u101 (R u85 Z2742 85) 101),Z4981⟩,⟨⟨Z931,(R (R Z7435 u16 16) u80 80),Z931,Z931⟩,(R u101 Z1995 101),(R u121 Z2973 121),Z5390⟩,⟨(R u85 Z1131 85),(R u101 Z2310 101),Z3258,(R Z5828 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19410 ok19410)
