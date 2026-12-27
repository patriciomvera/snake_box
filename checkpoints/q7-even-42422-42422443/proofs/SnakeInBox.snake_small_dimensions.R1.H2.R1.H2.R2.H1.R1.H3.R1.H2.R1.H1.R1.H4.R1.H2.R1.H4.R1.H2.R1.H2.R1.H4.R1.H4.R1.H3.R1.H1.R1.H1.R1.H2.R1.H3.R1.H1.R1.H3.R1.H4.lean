import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s15260 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11006148628) (lf 57349) (lf 57349)) (lf 1548349) (lf 974951) (lf 15435874376)) (node (node (lf 10182836931263069331460) (lf 8781587012478017601562) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 5436465223) (lf 116061638501487749844697152) (lf 16577036300)) (node (node (lf 1297071879068287000) (lf 140753327095916) (lf 1297071879068287000) (lf 1297071879068287000)) (lf 9371954918371161194654) (lf 3211601) (lf 114361222430790)) (node (lf 131404458745999) (lf 16175177901) (lf 16912572540) (lf 936825693676290060))) (node (node (node (lf 1409392645) (lf 15838576660) (lf 1409392645) (lf 1409392645)) (lf 9298023808194401697964) (lf 17114816747) (lf 1008892084880998428)) (node (node (lf 120407194837147) (lf 8781442902787499622436) (lf 120407194837147) (lf 120407194837147)) (lf 12396716473473078771784) (lf 3260685) (lf 98415820898318)) (node (node (lf 12148088997) (lf 1071960072789917756) (lf 12148088997) (lf 12148088997)) (lf 17248821457) (lf 3342687) (lf 140749501890652)) (node (lf 132503030849705) (lf 7584211053) (lf 1080969473014235200) (lf 693632409685622798))) (node (node (node (lf 1376408) (lf 999913472794427412) (lf 1376408) (lf 1376408)) (lf 17114325151) (lf 1153060609606910140) (lf 9150666016837537234984)) (node (node (lf 6241361933) (lf 11811733552) (lf 6241361933) (lf 6241361933)) (lf 1761433) (lf 3178785) (lf 98416626024474)) (node (node (lf 33538393350181) (lf 8707863116264642429008) (lf 33538393350181) (lf 33538393350181)) (lf 135255904018598) (lf 3482023) (lf 846753699786293260)) (node (lf 93091568025198314593337380) (lf 8657969233) (lf 1144050654123114616) (lf 8707601871202370748430))) (node (node (node (lf 9961593097067773902854) (lf 103364428267546) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 98530627489893313900199942) (lf 9445881518900173848766) (lf 1144037459110920264)) (node (node (lf 6375596047) (lf 15838576710) (lf 6375596047) (lf 6375596047)) (lf 68725987057755) (lf 3391797) (lf 13959299123)) (node (lf 130304812884133) (lf 13355992209000642732130) (lf 3473791) (lf 8191093036038052151308)) (node (lf 2023591) (lf 1153054011597390000) (lf 11677532206) (lf 1062927584633339918)))) (node (node (node (node (lf 90119) (lf 936838887815544852) (lf 90119) (lf 90119)) (lf 68723570860061) (lf 2023655) (lf 139653010145376)) (node (node (lf 10671562903) (lf 9445732849527552720922) (lf 10671562903) (lf 10671562903)) (lf 7449731143) (lf 141304358904001) (lf 999897532962947084)) (node (node (lf 2617548835) (lf 1062946276331012144) (lf 2617548835) (lf 2617548835)) (lf 1843297) (lf 3342673) (lf 122057803939910)) (node (lf 1071961176731410574) (lf 69826438324271) (lf 1008889888743620632) (lf 1071933684510670860))) (node (node (node (lf 1543626759) (lf 936845484885409812) (lf 1543626759) (lf 1543626759)) (lf 4228341807) (lf 68727732019293) (lf 9297969747952281223198)) (node (node (lf 8043618172539877081226) (lf 999889283538534436) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1513271053890756680) (lf 3211535) (lf 1112518859862933518)) (node (node (lf 11745435815) (lf 122052099670086) (lf 11745435815) (lf 11745435815)) (lf 1925347) (lf 3391851) (lf 1153057309192093790)) (node (lf 1080969475564880044) (lf 8657969263) (lf 123154631229512) (lf 78070023356430))) (node (node (node (lf 1155211) (lf 122052099670036) (lf 1155211) (lf 1155211)) (lf 4362575921) (lf 70927023726687) (lf 1035922479140896812)) (node (node (lf 51131384569869) (lf 129754184122416) (lf 51131384569869) (lf 51131384569869)) (lf 2039961) (lf 3195173) (lf 98416626204698)) (node (node (lf 59927477755949) (lf 1071978764487606364) (lf 59927477755949) (lf 59927477755949)) (lf 8121016393) (lf 3252619) (lf 1062926485121302540)) (node (lf 103366241173668) (lf 141303419363565) (lf 98966515908636) (lf 114358739402766))) (node (node (node (lf 927828394254614662) (lf 122056126218266) (lf 927828394254614662) (lf 927828394254614662)) (lf 745551) (lf 70927023808625) (lf 1117024657037197384)) (node (node (lf 122606218076303) (lf 122059750096976) (lf 122606218076303) (lf 122606218076303)) (lf 12839492374438441861148) (lf 3359035) (lf 1466460)) (node (lf 1062952877965025444) (lf 16040943843) (lf 10201686040) (lf 114358605185036)) (node (lf 12416622745) (lf 2056439) (lf 105565196386356) (lf 1062927584633520142)))) (node (node (node (node (lf 286739) (lf 1071946878649925652) (lf 286739) (lf 286739)) (lf 106115557187757) (lf 140754200477880) (lf 136355548954736)) (node (node (lf 1253527) (lf 11006607396) (lf 1253527) (lf 1253527)) (lf 7449731087) (lf 9482770506747171569856) (lf 1071955127001006092)) (node (node (lf 10773132750418941878306) (lf 8707800048277673082928) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 6510338129) (lf 3277149) (lf 140749501890630)) (node (lf 62126769446959) (lf 140203907735783) (lf 1143997877564981272) (lf 999876089399181324))) (node (node (node (lf 1171591) (lf 103360267517972) (lf 1171591) (lf 1171591)) (lf 8523341855) (lf 68727329366109) (lf 7084360464600666636328)) (node (node (lf 6241361947) (lf 999889283538714660) (lf 6241361947) (lf 6241361947)) (lf 131956429430990) (lf 3326223) (lf 114361222430740)) (node (node (lf 1384489) (lf 1062971565098647622) (lf 1384489) (lf 1384489)) (lf 15839543460) (lf 3244397) (lf 78074720927756)) (node (lf 417811) (lf 70926084202545) (lf 1117015862219309152) (lf 1152999578522517518))) (node (node (node (lf 1206980094170578948) (lf 1062971565098647572) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 9445602264933595545776) (lf 141304358985967) (lf 9372080995515052818484)) (node (node (lf 103364630364300) (lf 12617220156) (lf 103364630364300) (lf 103364630364300)) (lf 6241869907) (lf 3408175) (lf 1112485875990003748)) (node (node (lf 59926403915789) (lf 9445795937305731367006) (lf 59926403915789) (lf 59926403915789)) (lf 8121098281) (lf 3187075) (lf 7674539165976971395084)) (node (lf 1564857) (lf 141303419363505) (lf 123155906297886) (lf 130851414065166))) (node (node (node (lf 1204243) (lf 7674638252865355120666) (lf 1204243) (lf 1204243)) (lf 1794255) (lf 70927023611969) (lf 806222408020246540)) (node (node (lf 999886538786652302) (lf 14898937948) (lf 999886538786652302) (lf 999886538786652302)) (lf 69825364451415) (lf 3350935) (lf 16577822828)) (node (lf 61026184060943) (lf 68726792478765) (lf 11275427880) (lf 130851279847436)) (node (lf 16711622825) (lf 2056371) (lf 105565599039546) (lf 9445795893325266255886)))) (node (node (node (node (lf 1204359) (lf 573460) (lf 1204359) (lf 1204359)) (lf 139101174472861) (lf 8523833403) (lf 139654889193596)) (node (node (lf 85232590831888008332066826) (lf 792723699068698660) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 16040845519) (lf 3383707) (lf 806229005224329230)) (node (node (lf 10773132750418941878276) (lf 8707863098672456384560) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 8657838173) (lf 3211615) (lf 122057803939932)) (node (lf 11216124835161333678120) (lf 9372026984762365821102) (lf 1134993976845107230) (lf 8707863078881247084556))) (node (node (node (lf 11275534470) (lf 129749620408340) (lf 11275534470) (lf 11275534470)) (lf 17114341567) (lf 141304224768237) (lf 1080956277062434856)) (node (node (lf 1946329101) (lf 9445732855025110859812) (lf 1946329101) (lf 1946329101)) (lf 12618104422856248672278) (lf 3195163) (lf 129754385448980)) (node (node (lf 11879653541) (lf 1153051255569743942) (lf 11879653541) (lf 11879653541)) (lf 6912794663) (lf 3162479) (lf 9445372553860781031436)) (node (lf 1466515) (lf 7584194609) (lf 1117019160754192486) (lf 90169483231246))) (node (node (node (lf 94568470126730) (lf 90170288537626) (lf 94568470126730) (lf 94568470126730)) (lf 581699) (lf 140204578693311) (lf 9298194946625347829824)) (node (node (lf 4228112411) (lf 140750105870396) (lf 4228112411) (lf 4228112411)) (lf 16846151899) (lf 3211569) (lf 12617932860)) (node (lf 103915728511117) (lf 1621361844067827752) (lf 3359103) (lf 90169349013516)) (node (lf 1466535) (lf 132507057660081) (lf 126455112319016) (lf 8191147080333092323342))) (node (node (node (lf 10182728842672787832836) (lf 1062934181703106586) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1794187) (lf 70926621089857) (lf 806229005090111500)) (node (node (lf 4362330137) (lf 129757271130206) (lf 4362330137) (lf 4362330137)) (lf 140202833862815) (lf 3162443) (lf 96761721282608)) (node (lf 105015240155279) (lf 13429788193594314407980) (lf 1138760) (lf 792710506405560332)) (node (lf 94905178124558541550665754) (lf 8121131061) (lf 136352327729216) (lf 936833390257324052))))) (node (node (node (node (node (lf 155653) (lf 792723697592205332) (lf 155653) (lf 155653)) (lf 35738222026805) (lf 974935) (lf 16107044936)) (node (node (lf 2080579607) (lf 9445669799132769419290) (lf 2080579607) (lf 2080579607)) (lf 6376005711) (lf 141304359002353) (lf 98415686500364)) (node (node (lf 1297089471254331416) (lf 936845484885590064) (lf 1297089471254331416) (lf 1297089471254331416)) (lf 9371954918371161129118) (lf 3244369) (lf 135803645329478)) (node (lf 855780697969049742) (lf 139104396091565) (lf 17046790270) (lf 76971988533260))) (node (node (node (lf 2483134469) (lf 15972810772) (lf 2483134469) (lf 2483134469)) (lf 9298023808194401697948) (lf 17114816731) (lf 1035913683047874588)) (node (node (lf 120409073885339) (lf 846766894597242916) (lf 120409073885339) (lf 120409073885339)) (lf 1513262256791076936) (lf 3293453) (lf 135799216242702)) (node (node (lf 810742502202319010) (lf 114355383959622) (lf 810742502202319010) (lf 810742502202319010)) (lf 140752589668560) (lf 3195235) (lf 1062971569863491678)) (node (lf 132503030833321) (lf 70926084202605) (lf 1116998270033264704) (lf 738668406630416398))) (node (node (node (lf 106507) (lf 1062963868517138452) (lf 106507) (lf 106507)) (lf 1581121) (lf 139105000063164) (lf 783720897994670124)) (node (node (lf 6241624093) (lf 114361021104176) (lf 6241624093) (lf 6241624093)) (lf 16711868569) (lf 3211553) (lf 135800021368858)) (node (node (lf 26941055082509) (lf 8781713142954398154832) (lf 26941055082509) (lf 26941055082509)) (lf 8121098343) (lf 3359091) (lf 76970511728652)) (node (lf 93091568025198314593337364) (lf 8657969201) (lf 86871887822876) (lf 96766553096206))) (node (node (node (lf 9961593105863866925062) (lf 10335338522) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 98531217785703672605851654) (lf 2105473) (lf 1080990361923141704)) (node (node (lf 52228882915343) (lf 15972810822) (lf 52228882915343) (lf 52228882915343)) (lf 68725987057693) (lf 3408183) (lf 13960110160)) (node (lf 130303739076749) (lf 16040960235) (lf 3539327) (lf 96766418878476)) (node (lf 9076653869361316282518) (lf 1007699) (lf 126455514972206) (lf 1071934784022298638)))) (node (node (node (node (lf 155655) (lf 90166127788052) (lf 155655) (lf 155655)) (lf 68723839311925) (lf 2023639) (lf 131956831289446)) (node (node (lf 10671546515) (lf 103365099356196) (lf 10671546515) (lf 10671546515)) (lf 5302181903) (lf 141304358772929) (lf 1112511163147206668)) (node (node (lf 6644080675) (lf 1071953475719970864) (lf 6644080675) (lf 6644080675)) (lf 53332690051153) (lf 3424599) (lf 129754385449030)) (node (lf 8781505959783715618958) (lf 110621361578709332567834702) (lf 1035911486507892760) (lf 1152998479011299340))) (node (node (node (lf 2617368583) (lf 96763197653012) (lf 2617368583) (lf 2617368583)) (lf 8523341883) (lf 70926889492573) (lf 8855446048566051340318)) (node (node (lf 1286173) (lf 1153011673150832676) (lf 1286173) (lf 1286173)) (lf 131956429430990) (lf 3244303) (lf 1071955127135223822)) (node (node (lf 11342766215) (lf 129749620588614) (lf 11342766215) (lf 11342766215)) (lf 1941731) (lf 3539307) (lf 1071986465699643500)) (node (lf 434227) (lf 7584211025) (lf 136348770959432) (lf 78071499751438))) (node (node (node (lf 1171595) (lf 129749620588564) (lf 1171595) (lf 1171595)) (lf 8657575997) (lf 115457138711704186634747998) (lf 8855473077860397006892)) (node (node (lf 103914386186381) (lf 140749300564016) (lf 103914386186381) (lf 103914386186381)) (lf 136354475983000) (lf 3227941) (lf 999897533902471194)) (node (node (lf 59926672416781) (lf 1153043558988234844) (lf 59926672416781) (lf 59926672416781)) (lf 8121016361) (lf 3408249) (lf 1071933684510261260)) (node (lf 516153) (lf 132507192107217) (lf 126454307012636) (lf 9530212366))) (node (node (node (lf 927837190347636870) (lf 129752707727386) (lf 927837190347636870) (lf 927837190347636870)) (lf 876623) (lf 70927023808609) (lf 8855473106447699329120)) (node (node (lf 122606218043535) (lf 129756331606096) (lf 122606218043535) (lf 122606218043535)) (lf 1567320846287716380) (lf 3391803) (lf 14899634270)) (node (lf 1062952877965025420) (lf 16846282987) (lf 10470121500) (lf 9395994636)) (node (lf 12953526441) (lf 2023651) (lf 12080185396) (lf 1071934784022478862)))) (node (node (node (node (lf 548883) (lf 1153011673150554132) (lf 548883) (lf 548883)) (lf 103916399665309) (lf 2056315) (lf 138554572243056)) (node (node (lf 1515673) (lf 122056797306916) (lf 1515673) (lf 1515673)) (lf 14966989007) (lf 9482770506746634698944) (lf 1112519959240359948)) (node (node (lf 10773096719422698307588) (lf 999895880608481328) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 8657838175) (lf 3293533) (lf 114361222529104)) (node (lf 11215908654132681343016) (lf 9372026984762366017742) (lf 1008892087766876188) (lf 1062926485121892364))) (node (node (node (lf 1237127) (lf 114354578571284) (lf 1237127) (lf 1237127)) (lf 12953575611) (lf 68726792364093) (lf 9297969753449839362088)) (node (node (lf 15944730714125) (lf 1062939679261425700) (lf 15944730714125) (lf 15944730714125)) (lf 16107962577) (lf 3195157) (lf 135803645329428)) (node (node (lf 3288670245) (lf 1071978764487606342) (lf 3288670245) (lf 3288670245)) (lf 1892455) (lf 3260781) (lf 639588117598289932)) (node (lf 1482931) (lf 62129856716849) (lf 1135030260728823904) (lf 84671925010446))) (node (node (node (lf 1206988890263601156) (lf 1071978764487606292) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 1153027620231151792) (lf 141304358887647) (lf 1080966172667084858)) (node (node (lf 12617752716) (lf 122058407919676) (lf 12617752716) (lf 12617752716)) (lf 8255152219) (lf 3440943) (lf 98417297113124)) (node (lf 59927477723149) (lf 7583899689) (lf 3219847) (lf 693631314603229196)) (node (lf 1515687) (lf 132507191877809) (lf 126454441230366) (lf 792711604440793102))) (node (node (node (lf 1812111379) (lf 792718202986954778) (lf 1812111379) (lf 1812111379)) (lf 1925327) (lf 70926889590849) (lf 1112467182681440268)) (node (node (lf 999903581552459918) (lf 15838576732) (lf 999903581552459918) (lf 999903581552459918)) (lf 105785658228184424664121374) (lf 3547567) (lf 15973376110)) (node (lf 11142112670088899641358) (lf 68727060930605) (lf 11543863340) (lf 140746884644876)) (node (lf 16711622809) (lf 1859763) (lf 131953878499386) (lf 738675003700232212)))) (node (node (node (node (lf 1335431) (lf 13959299092) (lf 1335431) (lf 1335431)) (lf 103915996946589) (lf 17114833147) (lf 6641602571436743295004)) (node (node (lf 85232590957989897477251082) (lf 792723700545093668) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 14966972559) (lf 3178765) (lf 12013649934)) (node (node (lf 95119098552483) (lf 8781713125362212110384) (lf 95119098552483) (lf 95119098552483)) (lf 8657838161) (lf 3277151) (lf 135804584968284)) (node (lf 11216124835161333661736) (lf 9372026984762097385646) (lf 105562444988480) (lf 8781650055176219508748))) (node (node (node (lf 1245318) (lf 130849266253844) (lf 1245318) (lf 1245318)) (lf 12819325087) (lf 139105067180221) (lf 1116985074618269736)) (node (node (lf 4093878293) (lf 8781713118765142343716) (lf 4093878293) (lf 4093878293)) (lf 14967038103) (lf 3277083) (lf 806234503587856410)) (node (node (lf 12416589993) (lf 999913472794525776) (lf 12416589993) (lf 12416589993)) (lf 135255904018658) (lf 3211631) (lf 693631310173995020)) (node (lf 31339638464533) (lf 70926084186193) (lf 1144040758518464614) (lf 738668408912248846))) (node (node (node (lf 10470137994) (lf 738675005982015514) (lf 10470137994) (lf 10470137994)) (lf 680003) (lf 9445881521099734106334) (lf 9298239982621621616704)) (node (node (lf 6375596059) (lf 13959299142) (lf 6375596059) (lf 6375596059)) (lf 14967070875) (lf 3309873) (lf 16577429564)) (node (lf 130304812916909) (lf 1925227) (lf 3383707) (lf 738667309400621068)) (node (lf 1466519) (lf 141303419117745) (lf 136350717116456) (lf 846754799969337358))) (node (node (node (lf 10182836931263069331474) (lf 936833391063072794) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1925259) (lf 70926620958785) (lf 1112473779751305228)) (node (node (lf 6509813785) (lf 130856782774366) (lf 6509813785) (lf 6509813785)) (lf 140202699579551) (lf 3195211) (lf 96765009772592)) (node (lf 131404458762415) (lf 1639378441399517228) (lf 15033524320) (lf 8191147079233580695564)) (node (lf 11585104750433446281242) (lf 8389566517) (lf 138551351017536) (lf 84668569567252))))) (node (node (node (node (node (lf 286725) (lf 846766893925957652) (lf 286725) (lf 286725)) (lf 68723839311931) (lf 2040055) (lf 16643981384)) (node (node (lf 5838725143) (lf 999883785980575770) (lf 5838725143) (lf 5838725143)) (lf 7449747535) (lf 141304359002337) (lf 936847138179645452)) (node (node (lf 1297089473536049180) (lf 96763197833264) (lf 1297089473536049180) (lf 1297089473536049180)) (lf 9371954918370892693662) (lf 3260753) (lf 12013240390)) (node (lf 1071961176731410598) (lf 1135039063399415980) (lf 864774700667502616) (lf 999876089399001100))) (node (node (node (lf 2483200005) (lf 17180917780) (lf 2483200005) (lf 2483200005)) (lf 9298023808194401632412) (lf 9372081034554964132026) (lf 1080949679992668188)) (node (node (lf 6862900449933387776138) (lf 936838887815823396) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1513271052884099144) (lf 3326221) (lf 999897533097164814)) (node (node (lf 6912598055) (lf 999913472794427462) (lf 6912598055) (lf 6912598055)) (lf 13060772241828601151522) (lf 3228009) (lf 1112518865231642718)) (node (lf 132504104607917) (lf 62129856946257) (lf 1135012668542779456) (lf 9529622542))) (node (node (node (lf 122891) (lf 1071971067906097172) (lf 122891) (lf 122891)) (lf 4362592305) (lf 140754468831420) (lf 8486285994806401679404)) (node (node (lf 33537050976269) (lf 11811913776) (lf 33537050976269) (lf 33537050976269)) (lf 2040033) (lf 3277089) (lf 936847139119169562)) (node (node (lf 59926672416805) (lf 9445795929609149972560) (lf 59926672416805) (lf 59926672416805)) (lf 7584145481) (lf 3391859) (lf 936825693675880460)) (node (lf 103366442524850) (lf 7583965233) (lf 94568469331996) (lf 103363622961166))) (node (node (node (lf 9961593105864873598986) (lf 114359544709146) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 98531217821735768159698950) (lf 70927023841401) (lf 1117019159478976584)) (node (node (lf 87421577519247) (lf 17180917830) (lf 87421577519247) (lf 87421577519247)) (lf 1567320846489067610) (lf 3424567) (lf 13959618640)) (node (lf 130304812884109) (lf 15906726115) (lf 3277185) (lf 103363488743436)) (node (lf 8120639541) (lf 679987) (lf 131953073193006) (lf 8781587005880947834894)))) (node (node (node (node (lf 286727) (lf 999889283538255892) (lf 286727) (lf 286727)) (lf 68723570810925) (lf 8658034745) (lf 136354877866086)) (node (node (lf 1253401) (lf 11006427172) (lf 1253401) (lf 1253401)) (lf 7449862223) (lf 141303956119745) (lf 1062947927746248716)) (node (node (lf 1351717) (lf 936845485690978352) (lf 1351717) (lf 1351717)) (lf 70925010329693) (lf 3178845) (lf 135805524607046)) (node (lf 1071961176664227982) (lf 110620845065368920025317422) (lf 1080947482781679640) (lf 936825694481678348))) (node (node (node (lf 4764852231) (lf 999895880608120852) (lf 4764852231) (lf 4764852231)) (lf 4228243487) (lf 70926889492541) (lf 9371954882630858309662)) (node (node (lf 1946378261) (lf 8191291207615796346916) (lf 1946378261) (lf 1946378261)) (lf 15034097870) (lf 3260687) (lf 1153019920428040206)) (node (node (lf 15503532199) (lf 130849266434118) (lf 15503532199) (lf 15503532199)) (lf 1859749) (lf 3178861) (lf 1112519965682810988)) (node (lf 483379) (lf 7584210993) (lf 1035951068926492768) (lf 1062927584632930318))) (node (node (node (lf 1269899) (lf 130849266434068) (lf 1269899) (lf 1269899)) (lf 8657575985) (lf 115457138711704186634747966) (lf 8486367063997741006900)) (node (node (lf 10537353356) (lf 12617039932) (lf 10537353356) (lf 10537353356)) (lf 1794139) (lf 3260709) (lf 1062947928685772826)) (node (node (lf 33538124849165) (lf 1153051255569743964) (lf 33538124849165) (lf 33538124849165)) (lf 6912811049) (lf 3424633) (lf 6493947545257412608012)) (node (lf 93696104730989123072213014) (lf 132507192107185) (lf 95668115193886) (lf 122055320911886))) (node (node (node (lf 927837191354310794) (lf 130852219371546) (lf 927837191354310794) (lf 927837191354310794)) (lf 876635) (lf 70927023808577) (lf 9150666050922397696102)) (node (node (lf 122608365592719) (lf 130855843250256) (lf 122608365592719) (lf 122608365592719)) (lf 1567320846489067548) (lf 3522875) (lf 16577708126)) (node (lf 1433647) (lf 1941613) (lf 10604339230) (lf 122055186694156)) (node (lf 16711688377) (lf 2023603) (lf 131953475846196) (lf 8707863079980758712334)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11811553300) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 103916399599773) (lf 8523849851) (lf 138555109113976)) (node (node (lf 1269787) (lf 129753378816036) (lf 1269787) (lf 1269787)) (lf 16040730831) (lf 3162371) (lf 1153019920293822476)) (node (node (lf 10773132748219717271556) (lf 1062946276331192368) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 70925010313297) (lf 3342685) (lf 135803645427792)) (node (lf 11216124826914795126824) (lf 9372026984762366017710) (lf 1116978478823964700) (lf 1071933684510851084))) (node (node (node (lf 1368199) (lf 6174588948) (lf 1368199) (lf 1368199)) (lf 12953575599) (lf 114852675792889672658419772) (lf 9297996775047603634216)) (node (node (lf 51129237069845) (lf 1071946878650384420) (lf 51129237069845) (lf 51129237069845)) (lf 6107619411) (lf 3227925) (lf 12013240340)) (node (node (lf 3825541157) (lf 1153043558988234822) (lf 3825541157) (lf 3825541157)) (lf 6913024071) (lf 3309933) (lf 8190993956846249820172)) (node (lf 1532083) (lf 8657969261) (lf 1144037459983581280) (lf 6493947546356924235790))) (node (node (node (lf 1206988891270258698) (lf 1153043558988234772) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 1153027620231119024) (lf 141304358887615) (lf 1080969471201968192)) (node (node (lf 1302559) (lf 129754989428796) (lf 1302559) (lf 1302559)) (lf 6241869851) (lf 3457327) (lf 98417297293348)) (node (lf 103915728511141) (lf 8120770601) (lf 3375485) (lf 8191048000041778364428)) (node (lf 1515671) (lf 141303419347153) (lf 105564391079976) (lf 7674638246268285353998))) (node (node (node (lf 10403111059) (lf 8191147086930162090010) (lf 10403111059) (lf 10403111059)) (lf 1695883) (lf 70926889394241) (lf 98415686090764)) (node (node (lf 999903581552427150) (lf 15972810844) (lf 999903581552427150) (lf 999903581552427150)) (lf 140202833862875) (lf 3162439) (lf 16577839214)) (node (lf 11142328850567662002214) (lf 1639378441600868458) (lf 12483387450) (lf 792710504929165324)) (node (lf 1531963) (lf 137455464104114) (lf 138550948364346) (lf 10334978068)))) (node (node (node (node (lf 1335435) (lf 753684) (lf 1335435) (lf 1335435)) (lf 139100905906333) (lf 16980599019) (lf 810733699665920028)) (node (node (lf 85232590957988797898440714) (lf 8191147092427720228900) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 16040714383) (lf 3195149) (lf 98415820718094)) (node (node (lf 99517413499043) (lf 103360267599932) (lf 99517413499043) (lf 99517413499043)) (lf 15101321425) (lf 3293535) (lf 129754385449052)) (node (lf 97318524526761) (lf 9372022478413690945710) (lf 1008911878976176192) (lf 9445732841830971326476))) (node (node (node (lf 1376390) (lf 140746078863380) (lf 1376390) (lf 1376390)) (lf 12819226783) (lf 141304224653501) (lf 8855473075661373751336)) (node (node (lf 6241361941) (lf 9445795905419894161444) (lf 6241361941) (lf 6241361941)) (lf 1843415) (lf 3293467) (lf 12013748250)) (node (node (lf 828759099802173604) (lf 1062963868517236816) (lf 828759099802173604) (lf 828759099802173604)) (lf 1108016365720846502) (lf 3285391) (lf 9395404812)) (node (lf 33538661720085) (lf 70926084186161) (lf 1117024658312331376) (lf 738668410388643854))) (node (node (node (lf 11543879818) (lf 7674584209669826576410) (lf 11543879818) (lf 11543879818)) (lf 811075) (lf 9445881521099734106302) (lf 9298276011418640646208)) (node (node (lf 2080563215) (lf 753734) (lf 2080563215) (lf 2080563215)) (lf 16846119067) (lf 3326257) (lf 1466438)) (node (lf 130304007577741) (lf 7449976939) (lf 3408255) (lf 7674584201973245181964)) (node (lf 1564839) (lf 1153054011731837136) (lf 11543314476) (lf 846754801445732366))) (node (node (node (lf 10182836929063844724740) (lf 8191291202118238208026) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 128657491869834) (lf 70926084087873) (lf 9395658764)) (node (node (lf 6510092319) (lf 140752387571806) (lf 6510092319) (lf 6510092319)) (lf 9371954918371161194702) (lf 3342667) (lf 135801497763888)) (node (lf 131403519221903) (lf 1639378441600868396) (lf 16107266160) (lf 846753700457709580)) (node (lf 138001394393243) (lf 991351) (lf 139650862661696) (lf 999883785980035092))))) (node (node (node (node (node (lf 548869) (lf 90164651393044) (lf 548869) (lf 548869)) (lf 68723570860085) (lf 2089207) (lf 138553498501216)) (node (node (lf 10268893331) (lf 1153006175592874010) (lf 10268893331) (lf 10268893331)) (lf 5436465167) (lf 141304358904033) (lf 98415686680588)) (node (node (lf 1297089473536032792) (lf 999895880608301104) (lf 1297089473536032792) (lf 1297089473536032792)) (lf 9371950412022486253726) (lf 3293521) (lf 16576643142)) (node (lf 1071953480082833550) (lf 1957999) (lf 83572212432920) (lf 1062926485121712140))) (node (node (node (lf 1105927) (lf 96761721258004) (lf 1105927) (lf 1105927)) (lf 9298010295745849426076) (lf 2072701) (lf 8486511165991677591580)) (node (node (lf 8043618171440365453450) (lf 90166128066596) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1513271053890756686) (lf 3162383) (lf 1062947927880466446)) (node (node (lf 11342766243) (lf 1062963868517138502) (lf 11342766243) (lf 11342766243)) (lf 1892579) (lf 3309929) (lf 1153043562411065438)) (node (lf 132504104607913) (lf 62129856946225) (lf 1144019867797536832) (lf 792711602964168718))) (node (node (node (lf 221195) (lf 1153035862406725652) (lf 221195) (lf 221195)) (lf 4362575929) (lf 2089087) (lf 9150368781461153497132)) (node (node (lf 51129237020685) (lf 122057602613296) (lf 51129237020685) (lf 51129237020685)) (lf 1843353) (lf 3326241) (lf 1112503467505221658)) (node (node (lf 33538393350157) (lf 1062971565098647644) (lf 33538393350157) (lf 33538393350157)) (lf 7584145449) (lf 3539315) (lf 76971988123660)) (node (lf 101167217918116) (lf 70926083956785) (lf 95667980976156) (lf 9530032142))) (node (node (node (lf 783713206178758790) (lf 10335518746) (lf 783713206178758790) (lf 783713206178758790)) (lf 5436416071) (lf 70927023841345) (lf 1135033558256894024)) (node (node (lf 105014032031887) (lf 13959397456) (lf 105014032031887) (lf 105014032031887)) (lf 1567305453124927516) (lf 3522871) (lf 16577593424)) (node (lf 846773498580074636) (lf 16846266603) (lf 3309953) (lf 9395814412)) (node (lf 12416622761) (lf 111830139851395718072385586) (lf 102266661453876) (lf 999877188910809102)))) (node (node (node (node (lf 548871) (lf 1062939679260966932) (lf 548871) (lf 548871)) (lf 95509714830349899516968988) (lf 13872528070710259515448) (lf 139653412798566)) (node (node (lf 3825410069) (lf 114360215797796) (lf 3825410069) (lf 3825410069)) (lf 6375989263) (lf 141303419248833) (lf 1112518859728715788)) (node (node (lf 29140078370853) (lf 8191291214212866113584) (lf 29140078370853) (lf 29140078370853)) (lf 6510338141) (lf 3195229) (lf 130853897093190)) (node (lf 1450033) (lf 140203907735787) (lf 1134990678310223896) (lf 8191291194421656813580))) (node (node (node (lf 4765048839) (lf 103358791122964) (lf 4765048839) (lf 4765048839)) (lf 8523341871) (lf 70926889361469) (lf 6862999535715749363752)) (node (node (lf 1946378253) (lf 9445669804630327558180) (lf 1946378253) (lf 1946378253)) (lf 16107839694) (lf 3293455) (lf 1466388)) (node (node (lf 15503581351) (lf 140746079043654) (lf 15503581351) (lf 15503581351)) (lf 1941669) (lf 3195245) (lf 639588114242846732)) (node (lf 417827) (lf 70926084202577) (lf 1080987065200279648) (lf 1071934784021889038))) (node (node (node (lf 1155085) (lf 140746079043604) (lf 1155085) (lf 1155085)) (lf 869299194305118384) (lf 115457138711704186634616894) (lf 1080962874132201524)) (node (node (lf 12617752730) (lf 114361826410556) (lf 12617752730) (lf 12617752730)) (lf 6376104027) (lf 3309861) (lf 12013830180)) (node (node (lf 59927477723173) (lf 1153052355081388124) (lf 59927477723173) (lf 59927477723173)) (lf 8121098313) (lf 3449251) (lf 693631313126834188)) (node (lf 1515699) (lf 141303419363537) (lf 105563719991326) (lf 129751902421006))) (node (node (node (lf 7600842271574514024582) (lf 792718201510559770) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 12175328519692063621130) (lf 70927023743041) (lf 9298276032309361573990)) (node (node (lf 855771350710796430) (lf 140751448047696) (lf 855771350710796430) (lf 855771350710796430)) (lf 1826911) (lf 3326269) (lf 15839158380)) (node (lf 34637904994319) (lf 68727060930667) (lf 10603749406) (lf 129751768203276)) (node (lf 12416524441) (lf 2056419) (lf 138550545711156) (lf 9445732842930482954254)))) (node (node (node (node (lf 1138823) (lf 12616957972) (lf 1138823) (lf 1138823)) (lf 106115557073053) (lf 8389615675) (lf 139654620758136)) (node (node (lf 32437673631771) (lf 130852890460196) (lf 32437673631771) (lf 32437673631771)) (lf 14027448463) (lf 3318163) (lf 98415820308494)) (node (node (lf 10773132750418740527108) (lf 1071953475720151088) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 6510321745) (lf 3162463) (lf 999913478498795600)) (node (lf 11216124835161333678124) (lf 8855513644349823500462) (lf 1144000076588236828) (lf 1152998479011479564))) (node (node (node (lf 11208351879) (lf 122052099489812) (lf 11208351879) (lf 11208351879)) (lf 12953575583) (lf 114852675792889672658288700) (lf 1035920280117641256)) (node (node (lf 51129237069837) (lf 8707863092075386617892) (lf 51129237069837) (lf 51129237069837)) (lf 1761367) (lf 3162395) (lf 122057803939860)) (node (node (lf 11879653543) (lf 1071986461069115462) (lf 11879653543) (lf 11879653543)) (lf 7449927751) (lf 3342701) (lf 8781289767206029213708)) (node (lf 1466531) (lf 7584194641) (lf 1080990363735162982) (lf 693632412638461966))) (node (node (node (lf 9887652997285959254020) (lf 1071986461069115412) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 1153027620096901296) (lf 140204578824415) (lf 1135012667535720512)) (node (node (lf 2080595983) (lf 130854501072956) (lf 2080595983) (lf 2080595983)) (lf 6376087579) (lf 3178801) (lf 12013928496)) (node (lf 97318390243469) (lf 1621357445350228008) (lf 3416479) (lf 8781343810401557757964)) (node (lf 1564851) (lf 141303419347121) (lf 11274879016) (lf 792711605917188110))) (node (node (node (lf 97866870866067) (lf 936833390257684506) (lf 97866870866067) (lf 97866870866067)) (lf 1925339) (lf 70926621089889) (lf 135799081435148)) (node (node (lf 4362330141) (lf 17180917852) (lf 4362330141) (lf 4362330141)) (lf 140202833862863) (lf 3227975) (lf 17181335680)) (node (lf 97318524477583) (lf 1639371844329750572) (lf 12886040640) (lf 7674638245168773726220)) (node (lf 11585104751533025091634) (lf 8389599349) (lf 131954281152576) (lf 84667093172244)))) (node (node (node (node (lf 89070240874630) (lf 14898937876) (lf 89070240874630) (lf 89070240874630)) (lf 7084401006900703232156) (lf 16980599003) (lf 864776895194464284)) (node (node (lf 87421711769747) (lf 8707655926492527198244) (lf 87421711769747) (lf 87421711769747)) (lf 1712209) (lf 3244301) (lf 936847138313863182)) (node (node (lf 11611218085) (lf 1071960072789737532) (lf 11611218085) (lf 11611218085)) (lf 17248821471) (lf 3318163) (lf 135805524607068)) (node (lf 106114751783081) (lf 1974385) (lf 1035933476740448320) (lf 9445795892225754628108))) (node (node (node (lf 11275534470) (lf 114355383959572) (lf 11275534470) (lf 11275534470)) (lf 17114325167) (lf 140754468946156) (lf 9150620980841263448104)) (node (node (lf 4093878285) (lf 103365904662576) (lf 4093878285) (lf 4093878285)) (lf 2040023) (lf 3326235) (lf 846775146571595802)) (node (node (lf 1417261) (lf 1071971067906195536) (lf 1417261) (lf 1417261)) (lf 135255434215590) (lf 3309935) (lf 792710503452540940)) (node (lf 64324987297813) (lf 62129722499121) (lf 1144046256076603504) (lf 8191093037137563779086))) (node (node (node (lf 1171471) (lf 96767358402586) (lf 1171471) (lf 1171471)) (lf 98531217821735768226848834) (lf 9445881521099733975230) (lf 1035951066443415624)) (node (node (lf 4228112399) (lf 14898937926) (lf 4228112399) (lf 4228112399)) (lf 137453853434010) (lf 3375413) (lf 2023494)) (node (lf 103915460010125) (lf 8255283307) (lf 3441023) (lf 738667310877016076)) (node (lf 1564823) (lf 1085498367919390896) (lf 105564793733166) (lf 78071500161038))) (node (node (node (lf 10182836931262867980292) (lf 8707800036183045177370) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1695823) (lf 116061638510497148122693696) (lf 12013633548)) (node (node (lf 6510092313) (lf 130857722298476) (lf 6510092313) (lf 6510092313)) (lf 8265145767599913156766) (lf 3178833) (lf 135801497944112)) (node (lf 131403384938639) (lf 16980517101) (lf 16644137080) (lf 846753701934104588)) (node (lf 855787295844221082) (lf 1040503) (lf 15033172040) (lf 1071941381091704852))))))
set_option maxRecDepth 524288 in
private def p15260 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xcfa238c031007911ae27884c688d309f422fc36b06d30da41fa406d809601b222dc2490209105615f849088230354082440b88a60e62202c635040618ca1fbc30d05d10fa627884a4872300c403543738a7a13121a0c5530a1d0cfe18f830285870124161433d81860ba2182c04b05850c061268196858700c403442bd8816101c18342bb83b20fcc19e427b815e084403982fa84f314f425d4275826625ea11cc1f90a2508ce0dc81b7003d03fe04680ff007e04c40cd42318a3e136a108c043004202e402841ff8042015c4ae837683f3147c29a41e9860a09c418041c5880e117a0c1c1b303d20712079c4fd04dd03461518097894a13c4284401781a2005c04b854d0b01005e2bb804d009603cc0788279002e09d40c182fd03f20b042b441f981fe15ea0c4c5530a5d060e026804b01e603c404b8581063e060c46540f3809a01240c4401781e6025c00b857d0b0212141a088ca81e7025c026804b03f2120c24385a50b6603f411980f30b3107e646580970306160200bc0170aed025e04b842704f609e40268275009615ec0fc80d103fe08442b480fb0ada262c11b8391049e03bc10b82bb0ae60bf4244857d070a0dcc464421183fe07e404b82c104f209d44c3823905f907fe026804b01e21042068c0d10ad507e604b804b0af6109c13c804d04ea15dc23a8017067e03fc465849101e215a416182fc812f116c2bb81f9080a025c235827904ea07fc12a823904130af418341ff812e232c0f581ec83f311ac2b6409788b6025c2bb40d1809a0124234874d018221ca04bc48d091e122c231846b009a01242b685830afa15fc1f483ff046210541fb844f0ab215742ad85570aaa13ac10880d103fe15ac2ba8209035a025c0fc4211840210dc21a83730ae6085c108856b0aea02c40d681f888d7013402580f1063e116c2bb8391809a012c1c8445b88d6232c233845b0a86160a22dc45b0ad911ae22d804d009615b418f80f088d302bc058877888b7090c026804901aa06260668188882315b4202c04d00960fa443a80d70fb10fa6026804b01b603843da43dd85ae038c04c4391846e09540ea80ee85f70264043c4b70935007627b85490955005e026801d002e09d4025833f01e20bec12080ef010e15ec07f8568867f15b407e857a84a3156c27442338b6603fc2c741898ad616142b6418384a207b40c1832308b610142bf858308da15dc2a682330ad5060e128827503da060c13d831d031104b6096833e83130dfc21f83e107ba0fa420d81a10ae20e720c1c57d04a207b413d827500960d041628391080e08e40c1858703110e46234857e86830d040f684050b460d3c2cd434183da11e41a08407082211ac096846b080e0e42235c5ab068a16e21a0c46f08f207b420285c084a307b4128846b080a0d020c1c129033e060a235c25103da07ac2be858909c215fa128c1ed08e2069c128821903d6101412a8239046611aa238c56103da10142bf446b88fa1652128c1ed04a21016202841183e2104222ec23f072d0d061a085af0b7a11ec2d043418b6211c423b859c84a30d0422e857f03da09ec13a846b08e211dc203841b04a2167222ec1ed04f609d42d785bd08f611ac2d08407083609460f5823908ba09440cf858688e311e423d85ae86830d040f684710afe15862bd847b0aed11c60f58239034e09421a0c1ed0682069c129434186821582235c47108ee11ac2df4589880a10422c3c3970ae304b41c844e188ee15ea1a0c34109c108ce2b88232838706ac0e1445b880e106c22d8965087d161607b85768ae3013402480b9015a02f43a9454d809a01244c4446988d2160a2a5c409072107b60f6857106aa15e22a1c04d00960be4078438387061112270c5a708f616d224cc54f0a9911f62c9846b0b2d11c62d784690b6907260d981c8868311ac236859c83ff01340da81fe83bf13842a540f38112090407740f181e2077c0794233809a01241a0804d009208ca1a0c983130908ce4c187fa83ff08cc0ff41ed8afe10140f6841083e712642a183e683db07cc0f681d303a210142b882c508fa16141a683410722167a1a0c1d30b0e0d041c885ad08e216ea2c3c3530b6e0e46193833e8683074c1a080ff0b590d061c883408b0b166c07f85a888fb16144c085890b0e11f4238858d0b22106c22e8391069a162a270c55709c1262e0ea81d1009a012c0774989843203424c3c27904ea0134025801d002e0bfc04380ee8b63168c23e85b0930b030439d4983815e02c43a341c78366071a4c0c5890b1e11d42c2497f882e07de0d681f68313106c22e4187830e07740c445278886095e1f7833084a7095c0e88252892f125c293405d8092058c02e45618b8216c423885a28a83055c02e44d58ac2150426a497d825a0d02043c089010e0bfc13c801e80d7012c035497b8046050c0298195093a154c26c4979809201724bbc4a10a2314f4288497586c609f2158c3d90561133e28f84ce92e705c40314971852e0aba4b7c2db04f9256e011895b00a7010c0294063808a018a4b6c1ef027913d62a884f492d70e9c1bb4969827200f24b3c02d00c525961e58963852a0aba4b0c49b094f154425344b78aa212da4afc4b90aa612a24aec5350a3e128a4adc11312b3127c265c5490995255e14b806a92ab0a641cd4953853a01ba08dc11b003d) (q (ReplayFast.packedGroup 6 0x9444bf41e782a2223a0e3c3f907f9045e4ac8116810f0b544d1808700a904860f38121038d15461458550936f0f5c21e838492a708f44a944b1896214824dac21704a5135e03284d7032d26ce06080548b7716ec22749b18282122a2acc0230ab126be0a08994935b135c0ca49ab862e0a9a0afc15f12f126a60af80588b5f00b428d448389060ba206ec5af054100a601480dd00c1269e121810486770c9c19d49a5837a17ba1f6c03107d9268e05b809893431d34325499f8616267614182a693370a141d282a693330f141544261851609822a8c02d094e13d42a88062932f059402c49958492066a31dc31d0c75164e16a80b10131131e061830f059e131a17fc3910b26254a130c4f5094e00b41308061056e0bfa4c9c14b00a5264619082b292cf259c02b498f810e01424c6c0c11317259c02a43fd83ca0ff24c4c02100a2025c4c1461b837a050430d49878a0a0a8a068c0d100a118ee14982ac8c6f0a2c1304461829a015a17cc2f9068f09042304343868e18ec1a18636930b05240a2888a87bb12dc253828f07b9199624e8501054918fe09981bd023118161e485c686a70d2c3024351850e0a921a7c2510aa90d1e1a883470cc90d161a2834f06a618fa4c1c281054926062048407072525f60cb84d709f925ee1e2844e92ef0a541e782aa92e70d7414284e292df0efc153496b86de138a17fc0d505fd25a6063864b12cf25dc1734957805a07024aac0af02960152094c03b007a04a44b64953807600f40948090928b0a5c156487588920bca130c02d04c102d616a80b48e9b025c153464b8042031c0284089807600f404484da883f0a741c8441d883a107c13e4635845e09922d1c0230b4518ce14382a50b62018a2e3c3630709106e20d81c487ef0b3c1fb45c1853209f22dfc02302a2014a2dec28507560a922ddc5b109f916e622989548b6f03042d485aa8b6b030402842fd85320bf22d9c0b705aa0b9a2d8c4b10a1116be27184fe8b5b035c03045ab862e0a8a27bc4f70a0516a604b80508b4f120c17645a585360bfa2d1c37712ba014a2d0c09700a5167e16a826e8b3b008402944d7894e135a2cdc28f01c201922ccc4a70b29139e16d80f481d7139c07580688b2f0b642a34595805a0a2c0304593858608f41c8459182e201922c7c29112e512ae0b884fd095613dc28d458d88560c64176458b89f214322c3c0730ae1161614d80e90585160e16e85468b0306241b2457f8a92158c25885148afb13842574575859a0b9a1b2c35d12d5024e19583650aea0fd2048c0930122078a29cc2d50ae20c3c25b8538851b0a34271457b82f2019a273c06900d608f42734577806225a22a4c30f0a9115d616e827c8ae713b41f3457181b60b5c04c40e581ce03922b5c36504f909e616a80d704f202622b4c45f0a85159e1b984ac8ac70a3c2b1456580e601e22b1c0e100c11586016828b01ae02bc2afc06112c201422adc3630a8701342a145598286014a2abc3370c9505f614e817c8aa70a2419b825e8aa307040b68333072d00760e0801d09f9153e14e82c28a9b258427e445188a20fd20aec15d12f1146e144851a86cf05b40ca436586ce0d941fa409d85aa02722a4c2cf05cd151e19583f485fb114c17e40b580e602d404c427984f212b40304545803200ea2a1c29912dd150601281188a7f10ac1de83788a7b023403c45398a1a0b9a29ac1870b8d14be16a809a8a5713b42b1452986f2149613682e8865b0cb41fa451f896e0b5428f8098839b07342af4523896e0b5404e851f8026138a28dc337038105f60be806a8a2f0b5c059406d853a01b2279c17109f90f7607183dd09e3002c030416b82d6171226dc1370276078a13dc04704f507fe02181fe81670084059444f8502136a1eec04707b9103e02485408573100c15c43fd87fa103a226c3ff089d112e1ff844a84cb0ffc226426384b209920fdc1ad03f50276023809c8137011c04d425f84b2097a0e0c25904c50266023809880cb011403241ab83560702030c04500c1098612c826080a3010c02840558086015202bc04300ad13b627984ec839b153c0e644ef89e213ba25fc4f1097d12c627884b0864b154c192426f8aa609ba264c5530991121e2ab848689cb155c27245138a3e159a287c53d0ac9142e2a4852489ef152427b44e38aa2138a00ac551002913ee2a8853889f3154428b43e78a8e0f9a1b0c52b06c113962948360864b148c192426f89f609ba271c4f904dd073627281cc892b138c0e64015892a005227ec28b008a259a096c409025913ae204897c814b013405240a7809a029a054c04d0151019e025806689d3012c4a9406f809601ba02cc04900b11186203846080ef06e403b433b88120cea034c04b00d10fb6025895680b7012402d42bb87da0aea182c297060907b623181ec85f714f428d40b3808602cc03982fb00ad139e0bb81e289c3147c29f4033806600d40f144dd839a13942a784d302e9136e13382a4898f10cc17440e581ca078a262c23906f512ee0e684f309cd12e61dc8944896b154c25c449d8aa61272259c31d0555129621181c4892310cc1bc448f885a17ea246c31905d1122e1248196891313c426e44878a8a0f9a242c2e709070d04280447d8a5e154c280447b8aa612ca23cc549096911de2a7850a88eb04a40c2433f88a6) (ReplayFast.packedGroup 6 0x10b40be41e7862e0eac4d041cd86360ebc15341a1885627c20cec159019601620bec20f09de0df2075c43305d902262bb808881cb091c0e64089811203940be86f481cb022436f80e50112102419b82670c010396072808907d60a5c4dc833081cb1b9c044c031009608cc044817d11c608ac0ce808902fa03ac072874a81d7067404481a1006205f407280eb0f3506860ce808902fa068407287570f2a074e0398344834300c401e803b027604dc2bd419d811200c40be819d034203ac42941a1806205f40d08211093a1404075828104ce16ac4a440eb81d6074c0e8850a833b02240be882301120684108849d0a0206720d0c17d11d90676133852a811300c40258233011105de011846081130224072c97902b2016c0188471019e04ec09b819d01ca019a044c22b03ce1d9c0f381a10ed20cdc1338177006201ac14d827304e2019c1d5817d050600f404484eb0476090419583f50cc60dfc21242838f320c4401e803b09d60b1c32f41ff897e14820f3c1e703fe229414283ab100e084424e85011356229a0ffc1e703fe08de13383ab089e140427f849d09ea146c00089f683cf079c09f814d050600c40bb8067011200f4073823b046e0484066821f11990a0e018817d066e07fc133817700ce022401e80e709d603344e4862283cf079c3b38283075600c40be8267066e00f427584ca83cf0a0c1428031054205dc035829b0756079c40380210a2d0a8614182850062008c150817700d60a6c1d5851780a612742808619135624a2265c66303461922150c1e7050700c40be82830e8a1e0419b817700d6019c14d878f011200ec3c6833b01ce0b1c05e830f019a189a141c03102ee01ac033829b01aa07fc41989250112039c28b887683ff0cdc0bb803100ce05f404486690676039c06685ca83cf0eac29841a180620d7411581a103fe079c14283a505061d6c12c8267066e132c15085010a0e13fc27084f5071a0e2c2a9851b02da002403589db05360bc43b044cb862e1d7a141c3a506da27cc400826713f9079e0f3875c83ff00c40be815103fe0a0c035829b0ece099c19b803d007613ac163874d0cbd0a0e1d0815102da1d9c13384ca83ff08ac3b441a1834207fc3ac83a1006205dc035829b0a62201c4548283042114c613382850b4200040bcc98309ee146a0bbc03102ee05e4285c0910075132e19b89e683ff0e841ae875d101202e40ff41a186ba00c40be8471026204ec09b84eb01d60e8450483770a5a14c429b84b709ea132c28583e90342019c07285570daa1d3c3c285870e851b5613389e08aaf008c02b81130daa003421a41a1833a06842ab876704222062504c3a106ba1da401183770a6e0fa440d80b900ad19ee1338988822f03140de811700ad11f623e845486af0d5c281c50b0a05078e33d867903c51a06340867f03c5146625a851905e5155e1d585568e5b0b1c020472b8e561cb40f149f793ee0142503c0d30b8a02e406080bf106127ce4f988e08c7f0c5c31f4a05863224ea36ac0b9015e1fda334c0b90c73030441f459381821b521a5c3430cd2198c1a5863889e3035c2788592940710bc1764a0181ae164a43ac29105ae038c43a49ff81c216522bdc09101ca15ea4fec0b9131127ee0d981b7024527e61ed899093ef030405c880a85fb0c7c17e420f885a092c1074379885a0de24f3c9e709c2141c4ac49f588560de24f9c151111927c61ae83a306e927be1ae83a106e927b613882ae86f30e8c1bc445586ba0e941bb417b82f611541ca49eb81821236215848c87ff0ffc200838a930f0c3c4c3498f815e263c057857092d725ac17449e7850a279a4f4c3ab1235279e1ae838c93cb08e41be49e3829210cc1be49e1866e0d5a4efc35d051927761ae828909c5276e1ae828904dd12061de8319049a10ac24049d7808e275a1bcc35d06f127660a484330a53030c29449d785aa25ca1e3c0030b250c061e383008917052424549d58676198a0efc1df038d12460a4849093a30b544e844ef89de14da4e9c01100fd274605882e6939f0934189810480eb01d405449cd819605a217fc03105fd272e126819a939302e405780c10ff5271e13b83848b43168415249c581821522150c28507560a824cec2d5059e21f2075c29b006203aa04dc2d701b6026a4abc317063623da3a6c317062223c2053c1b9036a029a31fc3110636252a30cc31113390a0e18882830e99185e3a68050883710f420d45a3804a18fa13cc0b104f1148e02385228a3f011c28f4087816e021a29cc1510b450d16058853886870d141a1432584ba0c9211fc28b12ad03b614d80ed047e01ba2fec273070911ce30b85fd08e61862158c29305610e261c482f2835b0c3443a409d836206b404e445d88ba0e4a4e1c31705cd27061dc8376937f05944bc49bd861e26ee167896893730f6415744ab805a12aa04bc9ab012e26ca0fbc1f705e5268e141830b054514ae141852a930f0b3c1744587815a161a2b2c0ad0ac9258e1a0818905ce09b41bb4959850a0e94152495385ce0a0c28889868a570c441514437850e16aa146c2cf051910d6133851a88330d741d08376882f0edc227439b87a6258a0bec03102f909960a18056845700c4182895307d907de115841903ee14ac1324395873609cc1ca43fd882e10da1a7c3fb082e10d41a781f684a3))) (q (ReplayFast.packedGroup 6 0x99c068421985b603a410c401d805a114c14c8399072605b4199801c8aaf0a3c02284a709c6003c2b1453f84b22772281c3b30266113c28186d487fb14041fe84fe822705140894525849a236213ac3ad02e209d21e1c3c3139514661ea83210555145e1488590871b052c460428987420cdc1ae82890719006e00d803c8a0b050c0a588b289df26b403144cb81c602d44af8594868f0c4c22485d1068e1822248c9c5018215fc28a800108cb0fa42da419181c20c2c16782e70a1a145428884a708d6141403281050322267a194c3290661104614c839d072e114c1f043fd896a129c278437b894e163a049c04d01250d3e1ae83a709210cfe18b83bf135614041a0818913b10c060b2843d0c090bde0a589b3094612840fc85110a7e09b44f542f587660a1415342a9819626a2127c0d70b2908f6292837a8453053445f408b88ca17ea03bc08b013e01da113c3bb11b101ae2d882a880d301ac11e8068843f0bdc17a827c84330a6419f41cd876e008c0a8853904d616820d4c6d702861b3a0b0c30b1375001e00380958096132a003c1a903b2075c0e781db0d02058404a80070d4e052c0e68501093a01544aa80ab014a1a620e6c09502c2001c35383bf04321a72003c287000e126c25381cd005a1b72003c09502c21bbc0a5805312aa000400385190d79063637981710d3505861fe8161093a1404227818d0dd226ac142870e831b0db40c68201043e0ff41138463087a0f240da81b30be617b42f2861304520d3a113c4ef07fa058424e8501044e0a0414384a106e6087c04a87110e0a1a7418d824d018210440364227854e26ac18d872082c313bc0c6824f02c2025210fc1a903b2075c0e781db0d020254127816d044e0c0426c849d031a05860c780550ab202ac2c98161043d089e0c68227087a109c1fe824f03521a543908317018226cc250849d0a22140417482691355089e11384ef83b2075c0d48516844f06341278095036a06cc27780550ab202ac11381610b2513be1fe818d012a05b412781b50366128c24e82310a02065c0ca82430442058422781330da50ff61e28094849f06a40ec81d7039e076c340809502860cbc36741cd836a06e42b18061039a0ff210fc1d7039e06d40d9821f044e10f412a41a9835200c4013824f014a13ba127c1a90062093c01380cb09df1abc37486bd0dba1a6c039828104f1110e09f8978849f1b6404a8249031a063c0eb81cf049e0fc422181b50366139e2f485f1040e17ea1fec06101ae1af20c6c32f012a063c0eb81cf049e076436786d9049204f409985d4812b1b5c277818d012908ce280841684330a044d586a0812b025434d41a9809208ca04ac1a90ade0252077c1510ddd02560d48219015e015414380d70936129c030802703ae076c04a80ef0ada08ca10cc577043200b40d4828709ce126c25383fd00c1139e2738055015602921fec1a9043215dc016825901aa03841fe851909ce127428086c904ce10da28cc287008a06d40dc80a50156015424d84a1093a129c288850100c2158c06a80a90a32155a2bbc1a90adf1bbc09f81510a421b3a28cc2cd062e25ac4d542198352086424d84e7014a02ac0288055004604fc29086d289cf1b342df86bb0a42055409f86bf017e015210cc4a7050e06d40dc84e700c2158c06a821887fb06d40dc86cd07fa1c8a273c0270d8211be026823286df009c11942198d820ff438441cd81aa02a416d86ea835306a420783f3066106de4bc805b02b2033a0d4c1a904321a341438687039a129c1b741a9850e06dc346868703520a1c1b7c4ff076e26aa0dbc1d703b6025407781b7015a035c04a85c305ae033a0dbc46f0092035c14381b7037215bc00f802700c212a425384ff0d6a0d041438045062e02c416a89ab04de0dbc174446f8e3a1ae4143807304f200b4385441b89fe266a0c6c4ef0dae07640eb81cf03b615dc0c686810d3602bc06b841b027e015424d84a70b31106e29086cf0046158436e41a9894e12dc278418d8aee1b5c27786af031a086435e8211093a14042508511017203540da81b9014a02a406982db02b6106c35086a5130e06a44cf441b859a02e414380e10e320c5c11d81a905d1086606a81b5037219c433c80e101520b6c344418d831a14620e6c5950d0506a6213839f138d0636357818d0d7a02960eb81db036a06e405284e7014d0636108849d0a0212842888373017207640eb81b503720334069815b0b4a02a416682db083606340e6828703520e7c1eb863f054d06a60ad89c7043206a220dc15b053e075c1e685c7084e10f420d863f06460414174862b0c5a11bc39045a582b6013405c821109420dcc24e85010936129c0eb81db01ea02842d285c186c617022d2c1cd0b33165436e41cd836a06cc35086ab062e0a140e681050d5a090c21e82208af7166424d457782ba1b5a2abc1b503721b241fe87188a6310cc4d24521827227ea28cc1d903ae145e0e781db0d01143e219860689df022436b40d180420342265c0310465118606a83fd85b602a21fdc3fb07f910260398278875f0024007897286f314b41bb40eb818603aa1a2c9d709fd0c0e217824b08fd0b5e0ac89788543092c216837908fe143c299420984120c0a141c0e900dd091e16d80e90b4908ee18b89a0841f036c2c382d70a3105f605d81bd029e) (q (ReplayFast.packedGroup 6 0xe4605e873c847b053c21980c30479095604484da83ef10cc18b89ab0a020d040c48528820f00c41c882c302da03540ca82550205026e12c8281062e25bc28082cf0a1211ac27f84f9096a0cfc05889d701b6026c4e781f680f71404284834108f611ac176807b0416041a27bc463085a094c222865a898b10cc26280ea89bb063c26dc05b139a25e219ec4330679097e200840304bd07c606181f089730924292441f806204a420f44b3808e167a252c3cd094909c60fe827087af0f5c4ea42cb85320b2a252c15b0876171a237c29b0ad511b62ee84678702180a119c49d04650dde1db837688c306f40e485ea868b0d144ac445b86b60dda221c35b082111061b183c900391086283897a8363153c08c80a100b506be0de81c90c3900560d781b10029102e23c89d284f70b5413d4405934209a44b4434788ce11b430a408185de03841a3407b8102000c03d43fb805a0a2c13c80030ac10716252842103890d5e1ab841687e30a041f8844e81bf0a2c014859509fa037c26e43f7876e069423285bb010a08b426e41a7829e069a1f9c0c103d50fc627b81c0879f032c4cb4383843a0e0a1ccc8c302e21f221c9c15f019d045e0128116829b056c4db401d8516007208bc14d022d0dbe1d586d486d709644ed431d8282168a17fc11f02790b6606a855e83d703842af419f83d6067a165c457025d0aee18b820e85630ff44d54273878a12e212ac1310073023401c411d85b20daa00fc11d003d029605284da82ef03140bb42218ace116a09dc3c1119504ae2a5812a826f088405f80c301761d1a097c12f0a960e4a019c273027604dc019850a846b1664108422187f608843bf419f846a067c12a427f8cca0152097c393025e0e62110c0bd01861d02107c28707fa0a9a0f8c319140507be0a185a083ab0f342e340f583aa074407a41e383de07c416541db8b2e17020ebc26d06e906e614380610b6210da06ec30b059e03720dac31d056106ce21589e507ed060e194854282470c2c1678952803704e400d80410306048a0c6c35d031906a60a583650a5a14dc25383e90b1e00044c9417984ce05e20d3c145117d06962ca85b1082d068e14d82fe831b0e8429c418b85320f242054153824e00fa079c35d052203ca057c0cd0b85029e36b80a5814e022405281b50372001c34f86b10e2602bc01085b50936129c0a987170e0215842ca84610d89054e25383dd0ac61b14013846e814b0224053804f007a0e6c15789ed056609fc14983091322054c05280ad031a062c34b86b509221ada0c5c1d7014a076c07a81a30d561a940c586988347068c38c86cb05aa25a20d1c0e10b850636393872109221ab2057c0ab018202bc05286c882ab0a4c25940ef81ae170a053c00701de1a1401e81d903ae073c0ed839b055e27b4159869104fe0a4c184868902aa029c0f183210d2a19d40c5c449041d055600380ef0d0a00f41578293052e27b40a9c1d703b606d40dc80f501520332077c03d03ae076c0da81b90dc625e402d81590c76033c15789ed052e03d40544053839e14642c4403d81de00f40298153065e06a20a9c0ef0dae014c01e814b0ddd014e0ec81d7039e076c029868081df014c33f803d0b960f6407785cb07b21bbc2e583db07b20fc421f8053007a04fc0da81b30d9e27ec0d382210cfe054c36c4053888600f602983f30b960f6401e8521066100f62e5805307b21bbc02985cb07b20fcc198818b06ba014c0d181a50b960f3c15d81cf07b616241ec839f07e20554220803d004e0ddc29684f50dee1b64216818d0cae19741a48658831b101421686dd066e146c1aa866e83170f3c379405383ae172c1e7805303b206141f640538dae07640eb83cf0316172c0e781db0ba20634029836f0e560f542c485be86df0f3c2e8818d03b2075c0c5837b0db9014e1cf83cf0ba214ec0c681d903ae062c379829100a601242f1836f069a17821bdc3370bc5014e1cf805306ba0dda029c52d0a6e13ec1bd83e90512000402986828a7717440ec81d7079e062c34e818d079e1aac19b864507021a9c14485810a7517461e782ba8b7f16fc2e883810c8517461a483810c8d16fe1c0864489df05c414884ee880b06d40d98405036a06cc102820b0c5d0f3e1e785ca86df0dbc27743cf879e0a541e585bf05590f3e2e583d30dae0f2c1e786ef03b2075c0e781db0d021bdc17b86e88b97001c37145bf92f20fcc198811f0e59080e2f782030be9169e01a803c8b4b02e440e434b8ed623140a18890815b27241a58753015a1d1a282c14b11890d2e05e80b10e750d0e2828793028a1d7a113c8d5044e233a095c12b06960d0c1a483550c7904ae1a583430cda0d343204067876e19ea01bc03700cd049e095812688cb099c22784f70c6d0dae1b5827c886b119428a43f788560fda1a8c02d04ce10d41d583508b3325842b1459381c2145a0bcc3ab02f1049e093801e8233012c14e897482230c5c2d385aa800b0464002811087df0fbc16f423d8682062411e412d864e04b22b5c5970ad5164614383fd086d106e4b9841a89d300b42bb435189ee0d4223ec47d1335109613082770aa109ce020803d006a02420c0c18109d109c61388273084915de29585b10ac50fee06080b91061081e10383fa8453050c114422b812a08aa210c42104f915be19089768adb) (ReplayFast.packedGroup 6 0xc5c060861680d70d8c0c5406388421dea01cc563062201aa004c07b065e099c01c800911e500e603d840f001223140d1807b055200e420b8507046200241b685810f96234412484fa8073105c27f84f5094e00241b68581034601ec14f89ff005a069431984650b5e08fc06a816d056e0ccc1548039122e22fc48982db08220a641838453071e232c12584f68073105c27f84f5047e0ccc004836d0b0200b4319816d0b5e129c4ff85010312068c14f81c311ea23c40a4845b0821002603d840f0012099c1408317054614242358501068201ec04d80dd00c60cbc14f803907be180c1e28540807302f418b80070092041c018897900b6153c06a809f0206046c01c4107817a1aa42b485490fd9018e02e826705020c5c15184ff09ea16bc47f826705020c5c15184ff09ea08fc19984a7005a018c0b685af13fe001c14f804911f21664378810681bb0174410400980f6103c03d84170a020d040c481df09fe13d4133809b05520edc1408259117e070c0f2835d0a3600243e280dd0b0a234a0f2c4170a020d040c481df05520edc18b81e50a72235a0f2c4170a020d040c481df05521f120e1c07b0552105c27f84f5094e099c003836d00920a0414f89ff005a018c11f85af11a605b419988d70db6142a083c11d06d101ee133807a80fb0b3c1858483133d01ee03d807d020e045604487ca820f068c03e811500b6032c0e181071055070e4bc813f0346016c065811500fa079208ac89100fb01ec0d1807d022a070c0ce815d0112235423087ac8387045403e807b0346070c1e78979027e11b445f84611029070e12a87ce822b01f403d811502ba02243e041158502068c03d807d0b5614041a0811512f2070c23383c5075622820e1c29f113e0f7c1e2860283630bb4106807e822b04544bc805b0362273208ac7a30f8202f42ad85490f7d01f603d81a3082e0edc280834103120c5c0eb807d011e04540ce80890f8904561b682550f85023e18b84170a020edc0e18145017a258a03ec07b06da068c12a87b880f701f403d88f302ba01f403d811511e6023c0168179122e0f144bd81330a0e26fc11889af124104560d1807d00f613a4479855b11e1023e03d807d034622cc08a88b10ab622d4255808e822b01f4459802d07f2023e0ae889a80f701f401681a3050216ac2bb817909fe13d411f833308020ce408a808f031e0674103821500f6057446a421582ba215a103c19d031e04540168179040e01ec469855b11a9081e0ae818310a1023e2838115046200b40bc82071046085448d807b011d08560168179078a04cc4d788ff079e235a103c50709fe129c27e811502da08c414f82070a760852047c3cf117d01ee27f8045005a09640128015017a129c18b807b011e037a10ac91906521042103c3c5026626bc26e855b079e234a08ac02d02f2225c44a855b112501f601683b707e20ce423284170a02132423d84ff02f215dc1b681a3022a081c03e8215116901f60c7807d103908560c188b0840f068c0ce818f005a0edc1f88339082e1404264847b03120d0423284ff02f2077c445807d102d04560168179022a23d401683b707e20ce420b8501099211ec0c4846509fe05e42bb81a31122081c0a2807d1055081e1bb835b0a8623c208ac4170a0206241a0802d02f215dc1db81a303be0c5c02d80ab019622fc08a8897028a258a08ac8d30a8626141ad837680fb100c253802d008a0964012801501be023c0dd8135022a004403e41c385020efc1528507092e08c428084c9028a070a0d1c09b000e06dc103882b0dfe21cc25d8915082e140427f84b5094e161c127891303461f5a103c09b10ce0e4c2c4841709fe129c12785910a0212d42c3836d078a06dc04d829f06ae016c4bc80cf043a085c10d82150402107c1ef85f70be6184c2f6824d048a081c128855486af105c28382310a0206241b683c5053e1f9c3de81450a0604cc1ab8377032a1fac199835b02da10422c8c589082e141c24b82310a02132404d839312f2202c09f81c28b13026c25d88f288db0f14236409b836e026c2c4450b823a0da4208409b81361644285859e87270e4c02d459f92f614040c4834110d6077c0af88608b3323fc20888f88b23017404dc09b0b13167c42f4541876e27a2221c34113a1041e23088be8137026c2c8850b10b225ec18b80bd08860f1443587b30a060514083886c888725ec27f84f50a0206241e2829f005a12ac2dd823f0aee21ac436816d066621a40a2844306ed142e2cc897a868b05040de8540813720542d185890fea25ec12c8317065e0f14410834501361e94285853910a5168e2c48815050216ac18b83c50b3e1fcc3d085390a061ffa2cfc2810b5616662808341062e27422c8c3c508ce25e22c4c5910fe912ee4df80cf00b50d8625d83608843110446543f98ac60c4425384ff133107961e2813303ca265446841e5846210820efc317076e075a0e1c3c502662654002835903360fe40f281c3049a077a2c0c3b7078a24522b0c2cd04f914ee2ad88c68a73016c4bc80ab027e041a08ec29902390a0e14d82828a530f442dc452581a604dc129824b0c3d14860b6806c820f1424235850704620a74083451991e2007447b41d78866075c19e450b80b616141c9424b8972232c12588be89f711c44bc8131027e066a26dc26d0919)))) (q (q (ReplayFast.packedGroup 6 0xc14025815f019e027c08d847080cf0024475406380c626fc08c829d0586016c05080ce80c7007414e836307962604115401d80121da200bc04903b500560ee854b08b9002600e8015001202e400b401d803a0054004808901721e9200ac01500c500e62a68210802b005400483b70cf6005e00a84170a0e144c2808189068200b413383b707e20ccc2dd816d08ca0adc0d280d701aa13fc01c8351003a208c40f87f5011e0b6c14c82610a52111c1848825002e2072031c01d0112005400483b70cf61e9200ec01d001200be06085a4803b007400a8009005e019c415402f803a005411980090c96205200ec0150502002413383bf029609fa00ac015011200bc00e800900c60d443d680c70fd1018e004826702f216f400085a8803b0024017801d005e23fc1338015005e0224031802d00120a042bb88210042084406889890b6e126c184839f01ba251a031c00905021fa43d683170ad9005601788c9005e00241338015003b02e4060884a802b00bc4108009078a2622004c015003a00b400481790ee10056004876b04ce007401680090aee1db4133801d050216ac27f84f5047e0ccc31b82b7094e13f40b6802d03720354047840708ae0054003832c803b002439880090ed60224004876304ce0a042d5850709c2018c14d80890062002414f83c5003a00bc1ef808500da02f431280cd01d201bc0b682890ee101b6004873c803b0f1414082670b5613fc27a85070a2614040c48341062e02240318015021a002414f801d13b219f439e80bd01921dcc240848d05a6103403640c9863e0864066862080db0db412f818904da0b4416a80c900da0cd40e0800d06490326218837480db0e1c17781f307ce121c26f84ed0aba06ac0fd806d08c60c7c229844b0cc101b61f085250c4a194c109864e803b0f1418b8007053e01b405e801c80db0cbc3a4401d81120cbc03680cd0c420074312406d8d1e022401880e9043201b40c0879f07c205fc12686550122067c01f40638012018c3b6407f8a42065a031c2670a560024280876b00121cf41a082cf017a270a017c32f0029007618f83e0802f10ac23f80f709b60dd200ac017002a00243ac4017803a005c017807f0192018c1e68363000e005413380090656037c1e0843709fe129c27a855109fa08fc14c816d06661a2c3ce84510729037e1e682670c05018e064801700fe00bc06f801504ce00241e283c100c5037e00b8363005a099c14f8465089e16ec1f882b709fe05b419984a70b2a035406f86030bfe15e41e48323043e023a06fc31700390326017802d04ce15da03fc02f005a05e400a80090ee100be00e8017002a099c0048281005e01fc0038317054614041a080df023203242ba40df8ce61cd42bc81da80ff048c03f80c9800e0a7405680bd0cee024a03fc0bd0e5d00be064801d002e001c00a826700120cec06f8337075616f403f850701120f5c24b8739062a00ba06fc7370d261e6c025846e80ff005c00e801504ce002419b83ab02f216f4331800100161404283838106fe11ec24b86490cce0dbc017810f05c604cc03f873e8193007413389a30a0e125c185801500120cec091802f017a1d2a017c267066e05e41b7865f004e04c4163803e802f005c017408f85320c1c13b839c810b00243b7402f801200543b74017803a037c06483b7005a099c319808f082e140400b84ff09ea08fc19c81a5045a05d42698477093211940428403008a129c283849709920d041408259062e27fc15c83e505a20fdc13782e5026a10ac1b88359038e001200bc41709fe13d428384e10a0206241db826705020cdc2d7835d02f2005c4f781a105120e2c0178429045e113426a817281bf0074047801500121d8a047c267011d032600a800901121cc200ec01500121daa00bc41709fe13d428384e1076e099c140833706ba05e42a9838b05e20eba00ac0df002e005408382670502032409f801d0292075421380c10221007606f8107002a005c00e844f0a02127432588008193005c04480df002a041c1338281012e0f0400e814906c604943d18813029a1104402880d0192048a0a4c811024b00842db401d87820edc1cf808904ce0ca445d87c1117a00b400e8577116d037e00a8890802f005c06f8125027e00540a4839f076e0f141e08007113e1b444658363070a10e42a34149889e140424e864b002a2002092c0df002e0054133828102920d8c003812510061b442a3802102c2168444e839f0595052600a82670502049444f83b70b420084401412585020f1404b40df802e005408388a112f6140424e864b1021005e00b80090695005e00a82670502226c1e285a10042202a00ac28104ce037c01181cd020e005c0168577002a16dc1cf83c111ea04944a3894d0652007200bc01704ce07340038023020e002414085b7029202243f486a30f5602e42a384a501a606bc3ee414981121faa092c3630a31005e140826701be07340118107000e005c2db86ff122a245c0ed882b122602e418880d081bf008c1e281ee802b099c016857700460734021828104b2113c2dd846507e213fc0928403066a129c00a80df0052072c0ba84d309a211dc15c83e3056a13942714107846e099c2de8501093a05e400085b504220d442ac882b01121eaa06ec2990849026e002895b03760424085836080f7) (q (ReplayFast.packedGroup 6 0x11e0128089006e1d9a012c12901ee011c049812b001220641428009075626ac27f84a70a0e08c4280847b0682009418b8079065e02f444c88a302e2163c1248001001606c40cb4079850a00241d589ab0a0e08c401288c1119a05c44d84025862e0a140128009075601e411d87a880f31f4c39982f5079e140422187b6804b0a1400483ab135613fc253802500ee08ec03d80010b1e209a012c00907560aec1e7899701561fdc012832f10b500960128009050a0a7c05d89ab02e2140428384ff026611ec11884a70332145c2c780f9001601e2049c0470012024c05bc1531031024e0ae807680b3151c049843b04e1011e00488e30012038c18b804712121f841d982f502e2140428384ff08f608c425385170b1e009c000800b107202f403c808d01f200fc0988198808f0a1400480e3062e266c1ae83a50a02141c27f8341031212d427083ff02b2075c02c87d30fb602643dd89a9055202ac02387b680b30e9418b899b0a0206241a081d7050a00241fe8059119a0aa44314059862e266c2808189050a0ff40048455027e016405b80cb10c5056607183a5050a002403b838d012d038e07180090fc624dc14381730f1225e409f815902c2247a0b9c3b7050e002418b89a11075038e1d580e3001225e409f88e1062e11f2071c285062e002403b80d99342206204ec9b3093a140418b82a704d22632023c28506ba011c04e817301b2147a04cc14506ed01ce03980e3013207fc43a407d853e00d61cf80348053030c03e802882f7127425a83c70b6905e606b827a82ef224c19788f880fb10ac1dd807c82eb0a7c00288e082e70d7416a82851336106c28084ff04ba096c1a0852305d225fc21884290ae5053e0a781f682df0b3c2ab4161876e07da0a9c28503cd05361d3834f02e214dc244848a8293030c18780e10442164a09ec0091342209a072c0e50fbd01ae010806a81cb0394495413b80121e244968405107504de004892f107a22ac2988938820b05c447a40e5835224b2032c57b00a900ae4888009121100a6147830f059e131c014850d06ba155a014c0e1059e131c061850d0a2a129c27c855708d6158c014806505e60d7c082802b0c6a08bc0724035806a04d64618009118104b60a5859c825700243e3412980122372093c4a900c9049619e823913c50466004892a806b046401a81238012238208cc0350232041a08dc0bd105d04661df800911ba206405e8082822700243c1410f8266044a03bc0090ecd00d647583b9006900de4bc805b009200c4238803b023e25b4094812700ee00da01ac10f009225e4062860b02320b2415f82c50a8a01040f1803505fd046630183490c21043e083810f11ce1da408bc2cf01820c3c4c540c58a9604b42d3406b818a01aa087c14b0ed1041e08388e88217052c099895a82130b5443441078012237a07bc00911c503ce472800911dd039e18c830281bf0f440bd40dd800a104201ac03502a5036e02280f281a3001c38040bb920602ec3e94005865e0012064c0c906360c4c50240c98c7e23ba045c473068e022c2fc40a181ce060204fc4e70406081410585e6800b0014044841e80db1c1c15d86c2800b001446d80d1000a02843e3888d00da0c041e7809f12ae032205dc287120a0ac4437406d850e01b44608767078a025c46e40a1800a223400287c7000a034405b80bb02ce281c05040bb8092001c46086df119a237440c81db01760c7414384cd099e1444283854913560f1448340a182ce0282068c0d1031e029c00286df094a151a068c005111a00140ae8767119a008c05f806b1031032646e820f10c501b60368766816f22344668141118102ce05e819081431dd43be8743039204dc069861a813f0f1409d409b84620d9a041c30b059e12144cf406d82862302035c1bd02ee045c205849e80c7049c09e403d85aa02dc4b3401d804600844044017849a0c6408240058142001400b803d00da0cbc1e680a7005a0a2c00480831392007401180510936129c27e816d06c600241fd80630d8e0a6403583971106076c09681ec8107005c01e832f005a0a2c004855b010608d42ad800911d1020e40486391082008c0f5403d801200f40ae8768803b00744044063805a00242b1824f10f9005e00b8009000a20a400280090faa0464166836d00c625a418c88cb0792027a036c009118500f600480051185005e00480890f91001600488e7000a0cbc01e8009111e04cc04188cf002e12a4036881a802f00b400480170ab6158c4744083879e005e00486e70dc6005c059401d88122172002c03d003a0cbc1c3802d051601141b6800904b2023c37086e70dca1b8c447813300461564195881b0946126c24f895b07ea031c26784a708f20044209855f09fa01e40b78083000a06ec0df895b0216042404d849509c60b4424340b38012206c43284cb11d1028600488e6807b00f400487c9013f0d8c14e8119012a260409784230b2e160c16f403d86da018c004832f0f920024047829d06c6012c13e82cd079200f404f8715107e024c0ed887b1276036c059409f813e04cc2ac84a304620f0c477409f915e202418c8968811f050c4474085827a04aa037c3ef04f901b6264834480c7018c3e7806312ca00243e44067809a160c13e406380c601b403383d312e101b603180670ede107c02d89790062) (ReplayFast.packedGroup 6 0x3401781db001a014c2b78065013e00540378319002e20b404287fc802f04244b44015813e0194006805303b601342b78295002a005c42889510e4a1c8c18c845f0ac225a200bc0170c9601540a5882c802f01342b78295094612840fc85110b1a1c9c4658729002e052c22f830904fa0aac16e839f065a270445c826b00c1027e032800d00be076c02780530ade244c4a5824d013e03c406680ef1109027e026856f1296212438c89130e360a5400a894708be141409683bd04fa128c16e8231065a066c09988b080cb003424881db001a014c2b780650146213c3fd809f1055028e01082350422002c250898f06e621cc097888680cb014c00681db00ca0134027856f052a00544258915129a1c7c38e845f004204bc13e84c305ba1274196834300ad0196070856f0a0a015403284a106e605cc482406f911205e442a401785ce1634166872908d100360ed8017001a01bc056400d802e076c037801700be03c400680ae80df012414a805b0386033c0af832900de0cc204fc12f07ba130200bc0170156027c02d8390813f005c055805b0ed5014e1cd81da802f076c026856f052a0e6c00a80170eda0abc156805b12f207741638041136a0e0c08f88d302420ca413e80a3013d005e07081db0ade0e6c029804d052a017c00b82ad00b625e40ee82c7136a092c2a280410b9e047c07a8062802b013400a4017861e0b3c070857f05ce00b428a846b0eea005c3c5405383b615bc14a839b00a6075c4a58791128e244c157805b12f2077425c89b50706123c46941d783b6014c1cd856f052a075c156897903ba0b1c020811f02d1075e1cd81d683bb032c02d41d781c21e5c3bc878303ae273a0edc0d902c202f4083857f03b300b406441d78ace16520bdc48d04da05ea0e7c02d046a23c20b9c929025e24ba07bc1730b0e03da0e0c02d051603642048118825f03844e74015800a0a540e08363025e00540e2417b88560ed41ba408581ae05ec0eb4067926612444964053800a0a540e0832f1372019c0e781d900a60212033c363000a0a540e0898100cd075e261801683ab04cc04e419f84721632058c0b10182067a0e6c0550397257420c41ab817206aa062c0c5006e175c1a9801a806f00dc02085d905920d242ed41c7896612a42d6408188c602020e1c965000907061e5800481030e1c04041bf883a10fa0ddc14b032d06e611c81a0836726e41ec85fc803b05c4279857d0511003607080d70ea9000609983ad028a003400084ee801b04cc0b883ad028a0032003c007003906c6003899c811f001c04741af800e0e620d5c0070c7106a60038942834f001c36341a5800e1c520d1c007119d067e00387508333001c4934197800e23aa0c8c0071281062e00388428313001c4864181800e1e320bac007127905ce003893a82c3001c40d4159800e21020abc0071089054e003883e829f001c3a2413d800e211a09dc0070d6504de00388288257001c49f4129800e243a091c0070dcd046e00387f88233001c4324113800e21fa088c0071101043e003885c81f3001c43e40f7800e21ea075c0071105038e003887681bf001c43840d9800e239a064c00711b502ee00387c8816f001c47640b3800e20ca04ec0071149026600387808127001c4914083800e240a03ec0070e0501ee00388ac80f3001c4474077800e2022036c0070eed011e00387e4806f04c41aa834d00820b24306401b86761802006c4ef032a003400d84d88053001c3b440258eda11243b9401b8992043a004c1570035001e004802502ea001c0368029008e001c00483b7071a0272014c04700122412003c04700ee00dc0958029053e0094002804700121c344848287000e24ac41c80bd0322117c4988543078a0aec43c402980520a1c036807880c3156424d84a7094608c40a5810b026600340cd80fd00c101e6004829f008e00940028905076e01e2036c0b7025100a602f802900ee04a403d806d00120a1c46f80b3103101b61df80490012001c012811d00fa0aa4036832c80fb0a1c18b896f0a0206241df82bb0012009404c888c80f70024023829f004a001441380bd00f601f4041890680f7011c37e829f000e00942b483b7017500a60048287012604a403d8129019201240048047000e009437d88bf0df21bf4014832d023a241a064c009050e011c094831701920efc19f896f114614040d3811b12c5032618b8009050e011c00380250df622fc37c86fd113208f4075802908be12a428689070a8612dc278886e81270a1c023829f004a001404981128133218c2a1835b013101ee19f88cc808f009414f80050246022409583b7008e0a1c004807b0251011e02382d700ed011e023840f00ed011e14f85cb004a001406c81c9036e0ca41988527008e150c1f5832711aa00cc06f811906460324303842f026d011e0db81c912f204fc02d80ab053e172c012800506520cc4293854307d60c9c01980df06460324071850f008d038e0048607123a10b409b40d9853e0094002876f01121d9408980d90e6210cc0618287022103661db82670e661d6c143814e808f236411381b311a5009600488dd001200940448037004a0224023890b078a0c5c09d40b7877e052c04e4097811200da049c7750efa0cfc3c34047801202dc023407b862e036203cc097062e268409e814b1071))) (q (ReplayFast.packedGroup 6 0x644bc8169001e25e408f8041059200340624019801e004c00081dd003212a425a858710cd006600080388027000440e40098012003c009838112f1004e0068009001e002c000805f02ba26444df81870496094c2ef81051189003e00080190ed5002e00080d8801323cc000c0090016103c00780130002057440740018026003c00480010016103c00e8291017a05740db863b13f2067445b88bd11160c3c070842f009a162c1764013800218ec00e835d001e0024005840f00260c3c0db8979033a04fc262888a80270024005840f1126003e000800900160074009863b00b627e4055800f004e23f2007c0010c76004c00788f88027038418780010012002c00e8291036e25e44fc819d027e004c1ae801b098a2362009c013001e002c000800913f206dc0ce8445081e07240c780a701c2007446a81bd12021bc4224842f0066194412086288027004c00788208027002c00089f901c20074148801b1049003e004815d0017002c000802f0026009400e802d09e612bc11884a90682002c0b8800f00120eb41978037079e234c0f889b1117100de00584bb001100b60058001005a00be1ea8990805b004c00e802502e2003c006800900be24d44bc805b049a26d40c385de8017004c005800f11f1002e009801d004a002c0a6800f0012234c0ee8868804f06e42c64025801e004c463400f804a00740708517095a0dcc0b8830f05de0034004800100be25e402d813f0156040c046803b0082009c09884ef073e26440078187019603c42e64025902a000400488c104b225e409f801d008a00944658991073e0f54464835d051a0de2012c00900b602ac070830f059e00741488449009a01cc28e885f0a26077445f83a901cd0076000800900b602ac31d800d11c623ec016857e8013002400c8766801300640068771001200b4022801d059e0dac2548562803b000400c863b0ed9006e00d84f90099002600c80090edd006e29681a08013003400c80090eda004e31d8000801f05c4148814901c2092c03088d880130c3c00480190ec6016416782ef0522000400c859302920384256837305f60bcc22380250eca1cf41ea8321087a02f44d3849280130064004800d0ee1002600c8767005a0a4400081b50eda03844fc801b0ee5000601b8009036e0002004c009005d002e005800f0522004c005c2d506ba0a440e380db001612fc500400180ba00040d18135003a14b42538053029a00ba00ec02f069e01ba000c001137e065a000c135003a0004017401d805e04d40b8800d00be007403280bd0232032c29a406580ee0aa408d401d805e0d7409a8171052201940078013802609e2004c06f003a068c0a6843306da00dc09a8161001201e40e481bd0a4e17ba00ec0c9006e0674037801d026901be0cb805d806e26fc02e8079005e00dc06481a300be057409a81af028209241d6897c80bb017401b406581ae12cc093405980321dc201bc0290033006402c401b8ac612c40264019801a019431d806f067627e400c801b01c2124441a884f066e020422485d305f2183a00dc33b106e215419b83a90036182c01b83d9027221440c6880c80df0064426849110a501ae0a3813480cf06ec09a4065803220540328019103205c4006805f0676061c1bd40558b6a0154003814b065e062a032c00d0032208a030c3b109ad016600c8160809b0b3c0d640398b26231200cc061009a008400c80390b6a126c46f84f9094e0a4402c4039803224a405c8021042208d424f8027001611e429e803a80330084016804d0522006401c80b9009e073c1f9806706da0cbc03580d311a605dc0de806480d7056c0c780a70dda06cc21d854680cf00840e785b50936013425181f9005a0a441f98019070e00e4022833b11f214fc0d088fd066e27bc1d083db06420b8433540658392172201cc0190c760194016804d05220084033802d007208d448940678b6a0fcc24d84a70b1e231a032c065001a013403080b90042017c482892901ca164c19784a9114e1274132406580c2124446f40618c760062026c00d0032013431d8066809b01340068021051600b41f980190c7623ea026c00d11e900e60b8803880330134197801880b30c3c16780e102de0e242cd401983b201e401780b90522013401081230b960364325817907e609d42af849f0232041c06a8479003201ac0d140198b06151c09a81fd00b202a403a8459003201c4052853d007d0136026819680a700340d4817109fa0662026c02f01b2031c10884a3093612840fc84e10a220d740b7810701920a441ae83a1094e13d401683370b2a0e2c13180d5088e0adc0f4831f02f603ca017c00d016d005e01181510396015a00ac12511b10036006863b002a00bc026806101250056006863b000a005c00a800d005e013406880e3010602640cc807d01ae012408e83f5065a02cc1dc845f064e02740ea80b501ba051404d84bc809b00bc0e08160805f003409185cb0ad1005e006863b01b100560068015009a00bc00b805300c3038c06b827b0165014e00a800d009a00bc00b83fb0231013600a804d001a005c06480c105b6005c14c828b005a014c09d82bd00420b62029c18f014e15a2026c00d002e063c05381a50ad100be00b80d8802b003400a801787a6055200ac015036e00a200ac005001a00a42078182801b) (q (ReplayFast.packedGroup 5 0x11d2008c2c70582091a003c029003200240078089002604d404780828007002400980290162006400381b10006004417340038a1a145425b83e9000500461878106800f003c14d80b1003200240258095000e014424d849f094211e42888011034e0444087856b002e044a008c00f012a0a6c021800900960b544e880110276055c059853f0ad6062a010c435138900660148009065e004c00c800f0112019c05b81cd032d007e0cf89f48013003c0048097005100260078005011206ac004813700560624010864b093e128423c8511138a163409488cb043200f406f401184f603ec2b240098012003c002804f0356012c018806b0346054c0c5805505ee052c251849b094204f408b8231096e0dcc28881590432033408d85b305aa0bac21383b901fe00d42978087020207d40388011048608940858223003e01da01ac00f01aa03f403f4009800a06ac0108009093e128423c851100ae00d40ba803d022500d606c83b9006900f62b285b301f609ea01ac2f7029600140d58009094608c424d84b7093e11e4250851100ae00d40fc802106fa109c036800f0062023407f803f131a00f409882cd01d6066c17e831f08a6090c20a40358042003c018808901ee06c44e2896901f206442b2814b006a03fa02bc00503560024251823100ae00140d580090942144406c89c5020d015e00780310142001404a8089053a0b6c07482830432019c15e816d02fe024401f8131032a064c12682728013015c325800880db159408c406b80da01e40358201010201f4069800f01120804197816a80d7003c044813f12f201ac0144083822e041a02bc057136600840a9406d80da020604b800e80db003c044806d00fa043410080d302ce171203ec0bf01860602036c20104520504036403586da00d2000c0010fc101ee00087b080eb00043d6407380021e9a037c0010fc501a600087b480cb00043e2406180021ea202fc0010f71017600087a280b30004398405380021eba026c0010fa1011e00087ea808b0004023403980021f0a01bc0010f8d00ce00087a4805b00043ec402780021f32012c0010fdd007600087f0803700043e74019835602f40a74013801a04aa007c0010175000e2da80030046043c2b8807a801b0034007800103121f5c37f822a801f000408a400d80021f2c06c8031031e0e1c14b83ed00d206140f0822a801700043e54009827e05d40a5897903010006004800111e218ec0054009801600644fc8013001e006400d840f0012003400088b5129e0b5c49083b502f9006e4bc82d7027e000447b8009062611241d182a10002234200cc00d000223d4007800906da) (ReplayFast.packedGroup 4 0x3000200c44a282c700750006000863b001d0006013800b001a0024037801100b200140038000802326f40304009801a003c1cd8061137a0022006c00b001e0034008839b00710046007856f0022004c4de807a80270b3c18682f712d201d408b832f02860172008c18f0013003c14a80590ade004400281bf059e0abc02d8979055a0e7c00489b5058e0b140208545023e0ca412b806304fa0b7c0e881dd038a022c009801c80130c2400482ac801b003400a8058801b005c0068259059e0c3c00c896900a500664e2850d061e0b3c02189df12d201d200bc32f001a005c4de805c802f008c010400d801a011a00ac04d000a001c00d4013802a232a004c003052e0024187802680130a6c149800e800b004c0048965000a0112009c04d0013057400440118092012c02c400992f2058c02f800f02c605940e4802f00720e1c0b282530496019401b803302660cdc0de863109d61932003c00f00b602ac4bc813f06ba18ec006801f000e002400884c506120c3c159802d07b60092008c8bf13f22362004c1dd05ae01a403981d30059001e02d80ab12f204fc1b285330a2215240134003801e025c004800f0062000c00380e905b60a0c0088089053600c401f820901da)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15260 : (runProg 6 (evenMask 217) (s15260,get4 s15260 0) p15260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h68 h72 h85 h98 h99 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u80 := (R u16 Z777 16)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u108 (R u98 (R u68 Z1859 68) 98) 108)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u106 := (R (R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100) u102 102)
  have u114 := (R (R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100) u102 102)
  have u42 := (R u106 Z2117 106)
  have u105 := (R u108 (R u106 (R u98 Z2145 98) 106) 108)
  have u110 := (R u108 (R u106 (R u98 Z2154 98) 106) 108)
  have u122 := (R u108 (R u106 (R u98 Z2157 98) 106) 108)
  have u74 := (R u108 (R u106 (R u98 Z2158 98) 106) 108)
  have u50 := (R u114 Z2541 114)
  have good : Claims4 f s15260 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z7202 u21 21) u74 74) u85 85),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1500,(R u57 (R u27 Z3014 27) 57),(R (R (R Z4863 u8 8) u72 72) u100 100)⟩,⟨⟨(R Z485 u42 42),Z7375,(R Z485 u42 42),(R Z485 u42 42)⟩,(R u37 Z1959 37),Z3290,(R (R Z6052 u21 21) u85 85)⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z7631 u21 21) u85 85),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,Z2431,Z3690,(R Z6570 u99 99)⟩,⟨Z1194,(R u114 Z2792 114),(R (R Z4042 u8 8) u72 72),(R Z7001 u99 99)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z7224 u21 21) u74 74) u85 85),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1548,(R u121 Z3142 121),(R Z5150 u100 100)⟩,⟨⟨Z648,Z7510,Z648,Z648⟩,(R Z2032 u38 38),Z3376,(R Z6146 u110 110)⟩,⟨⟨(R u114 Z924 114),(R Z7721 u110 110),(R u114 Z924 114),(R u114 Z924 114)⟩,(R u108 Z2478 108),Z3757,(R Z6670 u110 110)⟩,⟨Z1234,(R u52 Z2860 52),Z4538,(R Z7037 u74 74)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u72 72) u100 100),(R Z7267 u74 74),(R (R (R u68 (R Z193 u66 66) 68) u72 72) u100 100),(R (R (R u68 (R Z193 u66 66) 68) u72 72) u100 100)⟩,(R u91 Z1598 91),(R Z3206 u122 122),Z5412⟩,⟨⟨(R u16 Z686 16),(R (R (R Z7569 u21 21) u85 85) u99 99),(R u16 Z686 16),(R u16 Z686 16)⟩,(R u108 (R u106 Z2253 106) 108),Z3469,(R Z6258 u99 99)⟩,⟨⟨Z1106,Z7809,Z1106,Z1106⟩,(R (R Z2645 u99 99) u116 116),Z3830,(R Z6906 u74 74)⟩,⟨Z1329,(R u52 Z2876 52),Z4726,Z7092⟩⟩,⟨⟨⟨(R Z322 u8 8),(R (R Z7321 u21 21) u85 85),(R Z322 u8 8),(R Z322 u8 8)⟩,Z1787,Z3262,(R Z5773 u100 100)⟩,⟨⟨(R u16 Z733 16),(R (R (R Z7602 u21 21) u85 85) u99 99),(R u16 Z733 16),(R u16 Z733 16)⟩,Z2332,Z3564,(R (R Z6417 u21 21) u85 85)⟩,⟨Z1139,(R Z2722 u21 21),Z3884,Z6954⟩,⟨(R u91 Z1391 91),(R Z2911 u116 116),(R (R (R Z4816 u8 8) u72 72) u100 100),(R Z7142 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z7207 u74 74),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1510,(R u121 (R u91 Z3040 91) 121),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨(R u91 Z544 91),Z7391,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u37 Z1970 37),Z3299,Z6082⟩,⟨⟨(R u1 Z833 1),(R Z7657 u99 99),(R u1 Z833 1),(R u1 Z833 1)⟩,Z2435,Z3696,(R Z6582 u99 99)⟩,⟨(R Z1198 u85 85),Z2821,Z4094,(R Z7007 u99 99)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z7230 u74 74),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u27 Z1564 27),Z3166,Z5245⟩,⟨⟨Z670,(R Z7534 u99 99),Z670,Z670⟩,(R (R Z2037 u8 8) u38 38),Z3384,Z6160⟩,⟨⟨(R u91 Z967 91),(R (R Z7782 u99 99) u110 110),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u121 (R u114 Z2519 114) 121),Z3803,Z6688⟩,⟨(R Z1251 u72 72),(R u52 Z2864 52),(R Z4562 u100 100),(R (R Z7044 u74 74) u99 99)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z7278 u74 74) u110 110),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R u16 Z1620 16),Z3219,(R Z5468 u100 100)⟩,⟨⟨Z691,(R (R Z7575 u21 21) u85 85),Z691,Z691⟩,(R u108 (R u106 Z2265 106) 108),Z3489,(R Z6270 u110 110)⟩,⟨⟨Z1110,(R Z7835 u110 110),Z1110,Z1110⟩,(R u52 Z2655 52),Z3854,(R Z6914 u74 74)⟩,⟨(R (R Z1358 u74 74) u122 122),Z2887,(R (R Z4755 u8 8) u72 72),(R (R Z7099 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z348 u72 72),(R (R Z7327 u21 21) u85 85),(R Z348 u72 72),(R Z348 u72 72)⟩,(R u37 Z1879 37),Z3269,(R Z5783 u100 100)⟩,⟨⟨Z765,(R (R Z7607 u21 21) u85 85),Z765,Z765⟩,(R Z2353 u38 38),Z3589,(R (R (R Z6426 u21 21) u85 85) u110 110)⟩,⟨(R Z1143 u85 85),(R u101 Z2738 101),(R (R Z3974 u8 8) u72 72),(R (R Z6963 u21 21) u85 85)⟩,⟨(R u91 Z1423 91),(R u121 Z2935 121),(R (R Z4827 u8 8) u72 72),(R Z7160 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z7213 u74 74),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1528,(R (R Z3100 u116 116) u122 122),(R (R Z4898 u8 8) u72 72)⟩,⟨⟨(R u108 (R u68 Z600 68) 108),(R (R (R Z7495 u21 21) u85 85) u110 110),(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,(R u37 Z1974 37),Z3313,Z6094⟩,⟨⟨(R Z905 u50 50),Z7664,(R Z905 u50 50),(R Z905 u50 50)⟩,(R u16 Z2444 16),Z3746,(R Z6598 u99 99)⟩,⟨Z1210,Z2837,Z4118,(R Z7022 u110 110)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z7242 u74 74) u110 110),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u27 Z1572 27),Z3175,Z5341⟩,⟨⟨(R u16 Z675 16),(R Z7552 u110 110),(R u16 Z675 16),(R u16 Z675 16)⟩,(R (R Z2061 u72 72) u102 102),Z3390,(R Z6202 u74 74)⟩,⟨⟨Z989,(R Z7788 u99 99),Z989,Z989⟩,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3813,(R (R Z6888 u21 21) u85 85)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z2868,Z4662,(R Z7052 u74 74)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z7284 u74 74),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,Z1654,Z3239,Z5652⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R (R (R Z7582 u21 21) u85 85) u110 110),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,(R u37 Z2281 37),Z3538,Z6356⟩,⟨⟨Z1114,Z7847,Z1114,Z1114⟩,(R u52 Z2665 52),Z3866,Z6924⟩,⟨(R u91 Z1379 91),Z2894,(R (R Z4777 u8 8) u72 72),(R (R Z7105 u21 21) u85 85)⟩⟩,⟨⟨⟨Z406,Z7335,Z406,Z406⟩,(R u101 Z1895 101),Z3274,Z6030⟩,⟨⟨(R Z772 u80 80),(R (R (R Z7618 u21 21) u85 85) u110 110),(R Z772 u80 80),(R Z772 u80 80)⟩,Z2394,Z3613,(R (R Z6440 u21 21) u85 85)⟩,⟨Z1158,Z2762,(R (R Z3986 u8 8) u72 72),(R (R Z6969 u21 21) u85 85)⟩,⟨(R u91 Z1429 91),(R u121 Z2941 121),(R (R Z4838 u8 8) u72 72),Z7171⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z7218 u21 21) u74 74) u85 85) u99 99),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1542,(R u57 Z3118 57),(R (R Z4903 u8 8) u72 72)⟩,⟨⟨Z640,(R Z7503 u99 99),Z640,Z640⟩,(R u101 Z1998 101),Z3341,Z6106⟩,⟨⟨(R Z909 u50 50),Z7679,(R Z909 u50 50),(R Z909 u50 50)⟩,(R u16 Z2451 16),Z3752,(R Z6654 u110 110)⟩,⟨(R Z1226 u8 8),Z2856,Z4246,Z7028⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R Z7262 u74 74) u99 99),(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,(R u91 Z1586 91),Z3186,(R Z5378 u100 100)⟩,⟨⟨(R u16 Z682 16),Z7560,(R u16 Z682 16),(R u16 Z682 16)⟩,(R Z2193 u44 44),Z3443,(R Z6222 u74 74)⟩,⟨⟨(R u68 Z1027 68),(R Z7795 u99 99),(R u68 Z1027 68),(R u68 Z1027 68)⟩,(R u52 Z2604 52),Z3818,Z6900⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u52 Z2872 52),Z4698,(R (R Z7082 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),(R (R Z7307 u21 21) u85 85),(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,(R u37 (R u1 Z1672 1) 37),Z3253,Z5745⟩,⟨⟨(R u16 Z727 16),(R (R Z7587 u21 21) u85 85),(R u16 Z727 16),(R u16 Z727 16)⟩,(R u101 Z2316 101),Z3546,(R (R Z6406 u21 21) u85 85)⟩,⟨Z1135,(R u52 (R Z2673 u50 50) 52),Z3880,(R (R Z6946 u21 21) u85 85)⟩,⟨(R u91 Z1384 91),Z2901,(R (R Z4794 u8 8) u72 72),Z7113⟩⟩,⟨⟨⟨(R Z481 u42 42),(R Z7367 u99 99),(R Z481 u42 42),(R Z481 u42 42)⟩,(R u101 Z1902 101),Z3282,Z6038⟩,⟨⟨(R u16 Z783 16),(R (R Z7624 u21 21) u85 85),(R u16 Z783 16),(R u16 Z783 16)⟩,Z2418,Z3661,(R Z6457 u99 99)⟩,⟨Z1182,(R Z2777 u38 38),(R (R (R Z4010 u8 8) u72 72) u100 100),(R Z6976 u110 110)⟩,⟨Z1470,(R u57 Z2950 57),(R (R Z4856 u8 8) u72 72),(R Z7180 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7203 u74 74),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1501,(R u57 (R u27 Z3015 27) 57),(R (R (R Z4864 u8 8) u72 72) u100 100)⟩,⟨⟨(R u27 Z518 27),Z7376,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u37 Z1960 37),Z3292,(R Z6066 u99 99)⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z7652 u99 99),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,Z2432,Z3691,(R Z6572 u99 99)⟩,⟨(R Z1195 u85 85),Z2794,(R (R Z4046 u8 8) u72 72),(R (R Z7003 u99 99) u110 110)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z7225 u21 21) u74 74) u85 85),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1549,(R u121 Z3143 121),(R Z5152 u100 100)⟩,⟨⟨Z654,(R Z7513 u99 99),Z654,Z654⟩,(R (R Z2033 u8 8) u38 38),Z3378,(R Z6148 u110 110)⟩,⟨⟨(R Z930 u66 66),(R (R Z7770 u99 99) u110 110),(R Z930 u66 66),(R Z930 u66 66)⟩,(R (R Z2485 u80 80) u110 110),Z3767,Z6678⟩,⟨Z1240,Z2861,Z4542,(R Z7039 u74 74)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z7269 u74 74),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1606,(R (R Z3209 u110 110) u122 122),(R Z5421 u100 100)⟩,⟨⟨(R u16 Z687 16),(R (R Z7570 u21 21) u85 85),(R u16 Z687 16),(R u16 Z687 16)⟩,(R u108 Z2259 108),Z3470,(R Z6260 u99 99)⟩,⟨⟨Z1107,Z7815,Z1107,Z1107⟩,(R u52 Z2652 52),Z3833,(R (R Z6908 u74 74) u99 99)⟩,⟨Z1330,(R u52 Z2877 52),(R (R Z4751 u8 8) u72 72),(R (R Z7095 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R (R Z7323 u21 21) u85 85) u99 99),(R Z323 u8 8),(R Z323 u8 8)⟩,Z1788,Z3264,(R Z5779 u100 100)⟩,⟨⟨Z739,(R (R (R Z7603 u21 21) u85 85) u99 99),Z739,Z739⟩,Z2345,Z3574,(R (R Z6418 u21 21) u85 85)⟩,⟨Z1140,(R u101 Z2729 101),Z3886,(R (R Z6959 u21 21) u85 85)⟩,⟨(R u91 Z1393 91),(R u57 Z2924 57),(R (R Z4821 u8 8) u72 72),(R Z7143 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7209 u74 74) u110 110),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1513,(R u121 (R u91 Z3041 91) 121),(R (R Z4894 u8 8) u72 72)⟩,⟨⟨(R u91 Z550 91),(R (R Z7490 u21 21) u85 85),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u37 Z1971 37),Z3300,Z6084⟩,⟨⟨(R u1 Z840 1),(R Z7658 u99 99),(R u1 Z840 1),(R u1 Z840 1)⟩,Z2437,Z3719,(R Z6590 u99 99)⟩,⟨Z1199,Z2827,Z4102,(R Z7008 u99 99)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z7232 u74 74) u110 110),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u27 Z1566 27),Z3172,Z5294⟩,⟨⟨Z671,(R Z7538 u99 99),Z671,Z671⟩,(R (R Z2058 u100 100) u102 102),Z3385,Z6162⟩,⟨⟨(R u91 Z970 91),(R (R Z7784 u99 99) u110 110),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u114 (R u98 Z2573 98) 114),Z3809,Z6702⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u52 Z2865 52),(R Z4578 u100 100),(R (R Z7047 u74 74) u110 110)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z7280 u74 74) u110 110),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R u16 Z1622 16),Z3232,Z5499⟩,⟨⟨Z705,(R (R Z7577 u21 21) u85 85),Z705,Z705⟩,(R u108 (R Z2274 u100 100) 108),Z3491,Z6274⟩,⟨⟨Z1111,(R Z7836 u110 110),Z1111,Z1111⟩,(R u52 Z2656 52),Z3859,(R Z6915 u74 74)⟩,⟨(R u27 Z1363 27),Z2888,(R (R Z4763 u8 8) u72 72),(R (R (R Z7101 u21 21) u85 85) u110 110)⟩⟩,⟨⟨⟨(R Z349 u72 72),(R (R Z7329 u21 21) u85 85),(R Z349 u72 72),(R Z349 u72 72)⟩,(R u37 Z1880 37),Z3270,Z5843⟩,⟨⟨Z768,(R (R Z7609 u21 21) u85 85),Z768,Z768⟩,(R (R Z2354 u38 38) u42 42),Z3591,(R (R Z6430 u21 21) u85 85)⟩,⟨(R Z1145 u85 85),(R u101 Z2740 101),(R (R Z3978 u8 8) u72 72),(R (R (R Z6965 u21 21) u85 85) u110 110)⟩,⟨(R u91 Z1425 91),(R u121 Z2936 121),(R (R (R Z4828 u8 8) u72 72) u100 100),(R Z7161 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z7214 u74 74),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1532,Z3105,(R (R Z4899 u8 8) u72 72)⟩,⟨⟨(R u108 (R u68 Z611 68) 108),(R (R Z7496 u21 21) u85 85),(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,(R u101 Z1986 101),Z3314,Z6096⟩,⟨⟨(R Z906 u50 50),(R Z7673 u110 110),(R Z906 u50 50),(R Z906 u50 50)⟩,(R u16 Z2445 16),Z3747,(R Z6606 u110 110)⟩,⟨(R Z1222 u8 8),Z2853,Z4162,(R Z7024 u110 110)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z7257 u74 74) u99 99),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u91 Z1580 91),Z3178,Z5350⟩,⟨⟨Z676,(R Z7554 u110 110),Z676,Z676⟩,(R (R (R Z2063 u72 72) u100 100) u102 102),Z3413,(R Z6204 u74 74)⟩,⟨⟨(R u52 Z1002 52),(R Z7789 u99 99),(R u52 Z1002 52),(R u52 Z1002 52)⟩,Z2594,Z3814,(R Z6892 u99 99)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2869,Z4666,(R (R Z7055 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z7285 u74 74),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R Z1656 u80 80),Z3245,(R Z5668 u100 100)⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),(R (R Z7583 u21 21) u85 85),(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,(R u37 Z2284 37),Z3539,(R Z6366 u99 99)⟩,⟨Z1115,(R u52 Z2666 52),Z3868,(R Z6926 u110 110)⟩,⟨(R u91 Z1380 91),Z2895,(R (R Z4779 u8 8) u72 72),(R Z7109 u99 99)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z7337 u110 110),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u101 Z1896 101),Z3277,Z6032⟩,⟨⟨(R Z774 u80 80),(R (R (R Z7620 u21 21) u85 85) u110 110),(R Z774 u80 80),(R Z774 u80 80)⟩,Z2406,Z3620,(R (R Z6442 u21 21) u85 85)⟩,⟨(R Z1169 u21 21),Z2768,(R (R Z3990 u8 8) u72 72),(R (R Z6970 u21 21) u85 85)⟩,⟨(R u91 Z1430 91),(R u121 Z2943 121),(R (R Z4845 u8 8) u72 72),(R Z7174 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z7219 u21 21) u74 74) u85 85),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1543,(R u121 Z3132 121),Z5089⟩,⟨⟨Z642,(R Z7506 u110 110),Z642,Z642⟩,(R u101 Z1999 101),Z3372,(R (R Z6118 u21 21) u85 85)⟩,⟨⟨Z910,Z7685,Z910,Z910⟩,(R u16 Z2455 16),Z3754,(R Z6656 u110 110)⟩,⟨(R Z1227 u8 8),Z2857,(R Z4514 u100 100),Z7029⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u66 66) 68) u72 72) u100 100),(R (R Z7263 u74 74) u99 99),(R (R (R u68 (R Z189 u66 66) 68) u72 72) u100 100),(R (R (R u68 (R Z189 u66 66) 68) u72 72) u100 100)⟩,(R u91 Z1591 91),Z3193,(R Z5379 u100 100)⟩,⟨⟨(R u16 Z683 16),Z7564,(R u16 Z683 16),(R u16 Z683 16)⟩,(R u108 Z2203 108),Z3446,Z6238⟩,⟨⟨(R u68 Z1032 68),(R Z7803 u110 110),(R u68 Z1032 68),(R u68 Z1032 68)⟩,(R (R Z2641 u99 99) u116 116),Z3820,(R Z6901 u74 74)⟩,⟨Z1321,Z2873,Z4706,(R Z7086 u99 99)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),(R Z7311 u99 99),(R (R (R Z295 u66 66) u72 72) u102 102),(R (R (R Z295 u66 66) u72 72) u102 102)⟩,(R u37 (R u1 Z1677 1) 37),Z3258,Z5748⟩,⟨⟨(R u16 Z728 16),(R (R (R Z7597 u21 21) u85 85) u99 99),(R u16 Z728 16),(R u16 Z728 16)⟩,(R u101 Z2317 101),Z3550,(R (R Z6408 u21 21) u85 85)⟩,⟨Z1136,Z2700,Z3881,(R Z6950 u99 99)⟩,⟨(R u91 Z1385 91),Z2905,(R (R Z4796 u8 8) u72 72),(R Z7119 u99 99)⟩⟩,⟨⟨⟨(R Z482 u42 42),(R Z7371 u110 110),(R Z482 u42 42),(R Z482 u42 42)⟩,(R u101 Z1903 101),Z3283,Z6040⟩,⟨⟨(R u16 Z784 16),(R (R Z7625 u21 21) u85 85),(R u16 Z784 16),(R u16 Z784 16)⟩,Z2427,Z3663,(R Z6459 u99 99)⟩,⟨Z1183,(R (R Z2778 u38 38) u50 50),(R (R Z4022 u8 8) u72 72),Z6977⟩,⟨(R Z1472 u21 21),(R u57 Z2953 57),(R (R Z4857 u8 8) u72 72),(R (R Z7182 u74 74) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7204 u74 74),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1504,(R u121 (R u91 Z3029 91) 121),(R (R (R Z4865 u8 8) u72 72) u100 100)⟩,⟨⟨(R u27 Z531 27),(R Z7383 u110 110),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u37 Z1961 37),Z3293,Z6070⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R (R Z7654 u99 99) u110 110),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,Z2433,Z3692,(R (R Z6578 u99 99) u110 110)⟩,⟨(R Z1196 u85 85),(R Z2803 u102 102),Z4078,(R Z7004 u99 99)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z7226 u21 21) u74 74) u85 85),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1550,Z3155,(R Z5153 u100 100)⟩,⟨⟨Z665,(R Z7531 u99 99),Z665,Z665⟩,(R (R Z2034 u8 8) u38 38),Z3380,Z6150⟩,⟨⟨(R u27 Z954 27),(R Z7771 u99 99),(R u27 Z954 27),(R u27 Z954 27)⟩,(R Z2511 u50 50),Z3795,Z6680⟩,⟨Z1242,Z2862,Z4546,(R (R (R Z7040 u21 21) u74 74) u85 85)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z7270 u74 74),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u16 Z1614 16),(R (R Z3210 u110 110) u122 122),Z5426⟩,⟨⟨Z688,(R (R (R Z7572 u21 21) u85 85) u110 110),Z688,Z688⟩,(R u108 (R u106 Z2261 106) 108),Z3472,Z6262⟩,⟨⟨Z1108,Z7816,Z1108,Z1108⟩,(R u52 Z2653 52),Z3835,(R Z6909 u74 74)⟩,⟨(R (R Z1356 u74 74) u122 122),(R u52 Z2878 52),(R (R Z4753 u8 8) u72 72),(R (R Z7096 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z324 u8 8),(R (R Z7324 u21 21) u85 85),(R Z324 u8 8),(R Z324 u8 8)⟩,Z1791,Z3265,(R Z5780 u100 100)⟩,⟨⟨Z761,(R (R (R Z7604 u21 21) u85 85) u99 99),Z761,Z761⟩,(R (R Z2350 u38 38) u42 42),Z3575,(R (R Z6419 u21 21) u85 85)⟩,⟨Z1141,(R u101 Z2732 101),Z3890,(R (R Z6960 u21 21) u85 85)⟩,⟨(R u27 Z1398 27),(R u57 Z2928 57),(R (R Z4822 u8 8) u72 72),Z7150⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z7210 u74 74),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1518,(R u52 Z3070 52),(R (R Z4895 u8 8) u72 72)⟩,⟨⟨Z565,(R (R (R Z7492 u21 21) u85 85) u99 99),Z565,Z565⟩,(R u37 Z1972 37),Z3309,Z6090⟩,⟨⟨Z883,(R Z7661 u110 110),Z883,Z883⟩,Z2438,Z3742,(R Z6592 u99 99)⟩,⟨(R Z1200 u85 85),Z2829,Z4106,(R Z7010 u110 110)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z7233 u74 74),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u27 Z1570 27),Z3173,Z5297⟩,⟨⟨(R u16 Z672 16),Z7541,(R u16 Z672 16),(R u16 Z672 16)⟩,(R (R (R Z2059 u72 72) u100 100) u102 102),Z3386,Z6166⟩,⟨⟨(R u91 Z971 91),(R (R Z7785 u99 99) u110 110),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u114 (R u98 Z2577 98) 114),Z3810,Z6704⟩,⟨(R u57 (R u27 Z1267 27) 57),(R u52 Z2866 52),Z4654,(R Z7050 u74 74)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z7281 u74 74) u110 110),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R u16 Z1626 16),Z3233,Z5603⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z7579 u21 21) u85 85) u99 99),(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,Z2276,Z3493,Z6282⟩,⟨⟨Z1112,(R Z7841 u110 110),Z1112,Z1112⟩,(R u52 Z2657 52),Z3860,Z6920⟩,⟨(R u27 Z1377 27),Z2889,(R (R Z4770 u8 8) u72 72),(R (R Z7102 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z350 u72 72),(R (R Z7330 u21 21) u85 85),(R Z350 u72 72),(R Z350 u72 72)⟩,(R u37 Z1885 37),Z3271,Z5863⟩,⟨⟨Z770,(R (R Z7610 u21 21) u85 85),Z770,Z770⟩,(R (R Z2355 u38 38) u42 42),Z3596,(R (R Z6432 u21 21) u85 85)⟩,⟨Z1148,Z2753,(R (R Z3982 u8 8) u72 72),(R (R Z6966 u21 21) u85 85)⟩,⟨(R u91 Z1427 91),(R u121 Z2938 121),(R (R Z4834 u8 8) u72 72),Z7164⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z7215 u21 21) u74 74) u85 85),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1534,(R u57 Z3106 57),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨Z618,(R (R Z7498 u21 21) u85 85),Z618,Z618⟩,(R u101 Z1987 101),Z3317,Z6098⟩,⟨⟨(R Z907 u50 50),(R Z7675 u110 110),(R Z907 u50 50),(R Z907 u50 50)⟩,Z2449,Z3749,(R Z6608 u110 110)⟩,⟨(R Z1224 u8 8),Z2854,Z4178,(R Z7025 u110 110)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z7259 u74 74) u99 99) u110 110),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u91 Z1584 91),Z3180,Z5361⟩,⟨⟨Z678,(R Z7555 u110 110),Z678,Z678⟩,(R u57 Z2076 57),Z3415,(R (R Z6210 u74 74) u110 110)⟩,⟨⟨(R u52 Z1004 52),(R Z7790 u99 99),(R u52 Z1004 52),(R u52 Z1004 52)⟩,(R u52 Z2597 52),Z3816,Z6896⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u52 Z2870 52),Z4670,Z7056⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z7286 u74 74),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R Z1657 u80 80),Z3246,(R Z5713 u100 100)⟩,⟨⟨Z724,(R (R Z7585 u21 21) u85 85),Z724,Z724⟩,(R u37 Z2285 37),Z3540,(R Z6378 u110 110)⟩,⟨Z1132,(R u52 Z2667 52),Z3873,Z6927⟩,⟨(R u91 Z1381 91),Z2899,(R (R Z4788 u8 8) u72 72),Z7110⟩⟩,⟨⟨⟨(R u65 Z443 65),Z7338,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u101 Z1897 101),Z3280,(R Z6034 u74 74)⟩,⟨⟨(R Z775 u80 80),(R (R (R Z7621 u21 21) u85 85) u110 110),(R Z775 u80 80),(R Z775 u80 80)⟩,Z2411,Z3642,(R (R Z6444 u21 21) u85 85)⟩,⟨(R Z1170 u21 21),(R (R Z2774 u38 38) u50 50),(R (R Z4002 u8 8) u72 72),(R Z6973 u99 99)⟩,⟨Z1447,(R (R u121 (R Z2945 u105 105) 121) u122 122),(R (R Z4847 u8 8) u72 72),(R (R (R Z7175 u21 21) u74 74) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z7221 u21 21) u74 74) u85 85) u110 110),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1546,(R u121 Z3136 121),(R Z5117 u100 100)⟩,⟨⟨Z643,Z7507,Z643,Z643⟩,(R u101 Z2000 101),Z3373,(R Z6134 u99 99)⟩,⟨⟨Z914,(R (R Z7699 u99 99) u110 110),Z914,Z914⟩,(R u108 Z2466 108),Z3755,(R Z6662 u110 110)⟩,⟨Z1228,Z2858,Z4526,Z7030⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u66 66) 68) u72 72) u100 100),(R (R Z7264 u74 74) u99 99),(R (R (R u68 (R Z190 u66 66) 68) u72 72) u100 100),(R (R (R u68 (R Z190 u66 66) 68) u72 72) u100 100)⟩,(R u91 Z1596 91),Z3199,Z5408⟩,⟨⟨(R u16 Z684 16),Z7565,(R u16 Z684 16),(R u16 Z684 16)⟩,(R u108 (R u106 Z2250 106) 108),Z3447,(R (R Z6242 u21 21) u85 85)⟩,⟨⟨(R Z1037 u116 116),(R Z7805 u110 110),(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R Z2642 u116 116),Z3823,(R (R (R Z6904 u21 21) u74 74) u85 85)⟩,⟨Z1324,Z2874,Z4710,(R Z7089 u110 110)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u102 102),Z7312,(R (R (R Z296 u66 66) u72 72) u102 102),(R (R (R Z296 u66 66) u72 72) u102 102)⟩,(R u37 (R u1 Z1678 1) 37),Z3259,Z5750⟩,⟨⟨(R u16 Z729 16),(R (R (R (R Z7599 u21 21) u85 85) u99 99) u110 110),(R u16 Z729 16),(R u16 Z729 16)⟩,(R u101 Z2322 101),Z3551,(R (R (R Z6414 u21 21) u85 85) u99 99)⟩,⟨Z1137,(R u37 Z2703 37),Z3882,Z6951⟩,⟨(R u91 Z1387 91),(R Z2906 u116 116),(R (R (R Z4803 u8 8) u72 72) u100 100),(R Z7122 u110 110)⟩⟩,⟨⟨⟨(R Z483 u42 42),Z7372,(R Z483 u42 42),(R Z483 u42 42)⟩,(R (R u101 (R Z1904 u97 97) 101) u102 102),Z3284,(R (R Z6049 u21 21) u85 85)⟩,⟨⟨(R u16 Z787 16),(R (R Z7626 u21 21) u85 85),(R u16 Z787 16),(R u16 Z787 16)⟩,Z2429,Z3670,(R Z6460 u99 99)⟩,⟨Z1184,(R (R Z2779 u38 38) u50 50),(R (R Z4034 u8 8) u72 72),(R Z6983 u99 99)⟩,⟨Z1483,(R u57 (R u27 Z3003 27) 57),(R (R Z4858 u8 8) u72 72),(R Z7183 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z7206 u74 74) u99 99),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1507,(R u121 (R u91 Z3038 91) 121),(R (R Z4887 u8 8) u72 72)⟩,⟨⟨(R u91 Z541 91),(R Z7387 u110 110),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u37 Z1962 37),Z3298,(R Z6078 u110 110)⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z7655 u99 99),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,Z2434,Z3694,(R (R Z6580 u99 99) u110 110)⟩,⟨(R Z1197 u85 85),Z2806,(R Z4082 u100 100),(R Z7006 u99 99)⟩⟩,⟨⟨⟨Z88,(R (R Z7229 u74 74) u99 99),Z88,Z88⟩,Z1551,Z3158,Z5173⟩,⟨⟨Z669,(R (R Z7533 u99 99) u110 110),Z669,Z669⟩,(R (R Z2035 u8 8) u38 38),Z3382,Z6158⟩,⟨⟨(R u91 Z964 91),(R Z7773 u99 99),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u121 (R u114 Z2516 114) 121),Z3799,Z6686⟩,⟨Z1245,Z2863,Z4550,(R Z7041 u74 74)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z7271 u74 74),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u16 Z1618 16),Z3211,Z5428⟩,⟨⟨Z689,(R (R Z7573 u21 21) u85 85),Z689,Z689⟩,(R u108 (R u106 Z2262 106) 108),Z3475,Z6264⟩,⟨⟨Z1109,(R Z7834 u110 110),Z1109,Z1109⟩,(R u52 Z2654 52),Z3841,(R (R Z6911 u74 74) u110 110)⟩,⟨(R (R Z1357 u74 74) u122 122),Z2879,(R (R Z4754 u8 8) u72 72),(R (R (R Z7098 u21 21) u85 85) u99 99)⟩⟩,⟨⟨⟨(R Z347 u72 72),(R (R (R Z7326 u21 21) u85 85) u110 110),(R Z347 u72 72),(R Z347 u72 72)⟩,(R u52 Z1824 52),Z3268,(R Z5781 u100 100)⟩,⟨⟨Z764,(R (R (R Z7606 u21 21) u85 85) u110 110),Z764,Z764⟩,(R (R Z2351 u38 38) u42 42),Z3579,(R (R Z6420 u21 21) u85 85)⟩,⟨(R Z1142 u85 85),(R u101 Z2734 101),Z3891,(R (R (R Z6962 u21 21) u85 85) u99 99)⟩,⟨(R u91 Z1422 91),(R u57 Z2929 57),(R (R Z4826 u8 8) u72 72),(R Z7158 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z7212 u74 74),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1526,(R Z3075 u44 44),(R (R Z4897 u8 8) u72 72)⟩,⟨⟨(R u16 Z577 16),(R (R Z7493 u21 21) u85 85),(R u16 Z577 16),(R u16 Z577 16)⟩,(R u37 Z1973 37),Z3310,Z6092⟩,⟨⟨Z894,Z7662,Z894,Z894⟩,(R u16 Z2439 16),Z3743,(R Z6594 u99 99)⟩,⟨Z1201,Z2834,Z4114,Z7011⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7239 u74 74) u99 99),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u27 Z1571 27),Z3174,Z5340⟩,⟨⟨(R u16 Z673 16),Z7545,(R u16 Z673 16),(R u16 Z673 16)⟩,(R (R (R Z2060 u72 72) u100 100) u102 102),Z3388,(R (R (R Z6182 u21 21) u74 74) u85 85)⟩,⟨⟨(R u91 Z980 91),(R (R Z7786 u99 99) u110 110),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u114 (R u98 Z2586 98) 114),Z3811,(R Z6884 u74 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z2867,Z4658,(R Z7051 u74 74)⟩⟩,⟨⟨⟨Z247,(R (R Z7282 u74 74) u110 110),Z247,Z247⟩,(R Z1653 u80 80),Z3234,(R Z5613 u100 100)⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),(R (R Z7580 u21 21) u85 85),(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,(R u37 Z2278 37),Z3495,(R (R Z6350 u21 21) u85 85)⟩,⟨⟨Z1113,(R Z7842 u110 110),Z1113,Z1113⟩,(R u52 Z2664 52),Z3861,(R Z6923 u99 99)⟩,⟨(R u91 Z1378 91),Z2893,(R (R Z4773 u8 8) u72 72),(R (R Z7104 u21 21) u85 85)⟩⟩,⟨⟨⟨Z352,(R Z7334 u99 99),Z352,Z352⟩,(R (R u37 Z1888 37) u38 38),Z3273,Z5866⟩,⟨⟨(R Z771 u80 80),(R (R Z7611 u21 21) u85 85),(R Z771 u80 80),(R Z771 u80 80)⟩,Z2382,Z3604,(R (R Z6438 u21 21) u85 85)⟩,⟨Z1156,Z2755,(R (R Z3983 u8 8) u72 72),(R (R Z6968 u21 21) u85 85)⟩,⟨(R u91 Z1428 91),(R u121 Z2939 121),(R (R Z4836 u8 8) u72 72),Z7166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z7216 u21 21) u74 74) u85 85),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1540,(R u57 Z3112 57),(R (R Z4902 u8 8) u72 72)⟩,⟨⟨Z621,(R (R Z7499 u21 21) u85 85),Z621,Z621⟩,(R u101 Z1988 101),Z3326,(R Z6102 u74 74)⟩,⟨⟨(R Z908 u50 50),(R Z7676 u110 110),(R Z908 u50 50),(R Z908 u50 50)⟩,(R u16 Z2450 16),Z3750,Z6610⟩,⟨(R Z1225 u8 8),Z2855,Z4186,(R Z7026 u110 110)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7260 u74 74) u99 99),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z1585 91),Z3181,(R Z5377 u100 100)⟩,⟨⟨Z680,Z7558,Z680,Z680⟩,Z2170,Z3441,(R Z6214 u74 74)⟩,⟨⟨(R u68 Z1021 68),(R Z7794 u99 99),(R u68 Z1021 68),(R u68 Z1021 68)⟩,(R u52 Z2600 52),Z3817,Z6899⟩,⟨(R u121 (R u91 Z1295 91) 121),(R u52 Z2871 52),Z4694,(R Z7059 u99 99)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z7290 u74 74),(R Z272 u38 38),(R Z272 u38 38)⟩,(R Z1658 u80 80),Z3251,(R Z5715 u100 100)⟩,⟨⟨(R u16 Z726 16),(R (R Z7586 u21 21) u85 85),(R u16 Z726 16),(R u16 Z726 16)⟩,(R u37 Z2291 37),Z3545,(R (R Z6402 u21 21) u85 85)⟩,⟨Z1133,(R u52 (R Z2670 u50 50) 52),Z3875,Z6930⟩,⟨(R u91 Z1383 91),Z2900,(R (R (R Z4789 u8 8) u72 72) u100 100),(R Z7112 u110 110)⟩⟩,⟨⟨⟨(R (R Z455 u74 74) u105 105),(R Z7362 u99 99),(R (R Z455 u74 74) u105 105),(R (R Z455 u74 74) u105 105)⟩,(R u101 Z1901 101),Z3281,(R Z6036 u74 74)⟩,⟨⟨(R u16 Z780 16),(R (R (R Z7622 u21 21) u85 85) u110 110),(R u16 Z780 16),(R u16 Z780 16)⟩,Z2416,Z3645,(R (R Z6446 u21 21) u85 85)⟩,⟨Z1180,(R (R Z2776 u38 38) u50 50),(R (R Z4006 u8 8) u72 72),Z6974⟩,⟨(R Z1469 u21 21),(R u57 Z2947 57),(R (R Z4855 u8 8) u72 72),(R (R Z7179 u74 74) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R Z7222 u21 21) u74 74) u85 85),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1547,(R u121 Z3137 121),(R Z5138 u100 100)⟩,⟨⟨Z645,Z7509,Z645,Z645⟩,Z2011,Z3375,Z6138⟩,⟨⟨(R u114 Z922 114),(R Z7703 u99 99),(R u114 Z922 114),(R u114 Z922 114)⟩,(R u108 Z2467 108),Z3756,(R Z6664 u110 110)⟩,⟨Z1232,Z2859,Z4534,Z7035⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u100 100),(R (R Z7266 u74 74) u110 110),(R (R u68 (R Z191 u66 66) 68) u100 100),(R (R u68 (R Z191 u66 66) 68) u100 100)⟩,(R u91 Z1597 91),(R (R Z3205 u110 110) u122 122),Z5409⟩,⟨⟨(R u16 Z685 16),(R (R Z7567 u21 21) u85 85),(R u16 Z685 16),(R u16 Z685 16)⟩,(R u108 (R u106 Z2252 106) 108),Z3449,Z6250⟩,⟨⟨Z1095,(R Z7806 u110 110),Z1095,Z1095⟩,(R (R Z2644 u99 99) u116 116),Z3824,(R Z6905 u74 74)⟩,⟨Z1327,Z2875,Z4718,Z7090⟩⟩,⟨⟨⟨Z300,(R (R Z7320 u21 21) u85 85),Z300,Z300⟩,Z1786,Z3260,(R Z5769 u100 100)⟩,⟨⟨(R u16 Z732 16),(R (R (R Z7600 u21 21) u85 85) u99 99),(R u16 Z732 16),(R u16 Z732 16)⟩,(R (R Z2325 u105 105) u110 110),Z3563,(R (R (R Z6416 u21 21) u85 85) u99 99)⟩,⟨Z1138,(R u37 Z2708 37),Z3883,(R Z6953 u110 110)⟩,⟨(R u91 Z1388 91),(R Z2908 u116 116),(R (R Z4815 u8 8) u72 72),(R (R Z7139 u99 99) u110 110)⟩⟩,⟨⟨⟨(R Z484 u42 42),Z7374,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1958,Z3288,(R (R Z6050 u21 21) u85 85)⟩,⟨⟨(R u16 Z796 16),(R (R Z7630 u21 21) u85 85),(R u16 Z796 16),(R u16 Z796 16)⟩,Z2430,Z3689,(R Z6472 u110 110)⟩,⟨Z1193,(R u114 Z2790 114),(R (R Z4038 u8 8) u72 72),(R Z6986 u110 110)⟩,⟨(R Z1494 u85 85),(R u57 (R u27 Z3012 27) 57),(R (R (R Z4861 u8 8) u72 72) u100 100),(R Z7186 u74 74)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15260 ok15260)
