import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s39699 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023841345) (lf 57349) (lf 57349)) (node (lf 55528357404707) (lf 1116999921649516590) (lf 55528357404707) (lf 55528357404707)) (node (lf 106115557138605) (lf 7822203205952626606120) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510338141) (lf 1152998479011381260) (lf 6510338141) (lf 6510338141))) (node (node (lf 9961593097067773902854) (lf 3522857) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 15637815465) (lf 1144052856904466556) (lf 15637815465) (lf 15637815465)) (node (lf 9445602264933595480224) (lf 1117002671636545600) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407277777063) (lf 7305793443383040573466) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1269787) (lf 3514795) (lf 1269787) (lf 1269787)) (node (lf 4362477609) (lf 1144031962760986710) (lf 4362477609) (lf 4362477609)) (node (lf 7449747535) (lf 135800021450778) (lf 7449747535) (lf 7449747535)) (node (lf 9372022478413690945710) (lf 6936768495413189017636) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 88521357582479) (lf 878297595049787416) (lf 88521357582479) (lf 88521357582479)) (node (lf 8120639541) (lf 8264925057125391384604) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 14898937907) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943288) (lf 1071964470836330564) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1597603) (lf 8657838145) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 1008913531397734458) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362592303) (lf 9150539916047970631720) (lf 4362592303) (lf 4362592303)) (node (lf 70925010214945) (lf 84671925010446) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 97317584773263) (lf 3522871) (lf 97317584773263) (lf 97317584773263)) (node (lf 128655344124066) (lf 1134992877669023772) (lf 128655344124066) (lf 128655344124066)) (node (lf 125908377215173) (lf 1117018065336205412) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500754985) (lf 8560280126788628873242) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1286173) (lf 3482023) (lf 1286173) (lf 1286173)) (node (lf 864788446912512144) (lf 7822194189957278826520) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 184724396580942) (lf 16577232932) (lf 184724396580942) (lf 184724396580942)) (node (lf 958563) (lf 9445624768634053771300) (lf 958563) (lf 958563))) (node (node (lf 8191210140627843072142) (lf 878307490923020316) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16711622809) (lf 9150422815860589019164) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057749) (lf 9445372553860781031436) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980598971) (lf 1071965570347958342) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13355901063) (lf 3162371) (lf 13355901063) (lf 13355901063)) (node (lf 11342766215) (lf 123158725681248) (lf 11342766215) (lf 11342766215)) (node (lf 12819226783) (lf 9297996777246626889772) (lf 12819226783) (lf 12819226783)) (node (lf 15369789603) (lf 107761669537806) (lf 15369789603) (lf 15369789603))) (node (node (lf 14295441555) (lf 3195205) (lf 14295441555) (lf 14295441555)) (node (lf 846773498580074636) (lf 864785696119324716) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7896134315035445444742) (lf 9298276029010826690656) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117020816129425576) (lf 8191147090228696973344) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 12684861595) (lf 3416479) (lf 12684861595) (lf 12684861595)) (node (lf 11363716797751741530148) (lf 7895918118056491204636) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14832804051) (lf 1044942877702815812) (lf 14832804051) (lf 14832804051)) (node (lf 9224480056518695862450) (lf 107763951239216) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 106113677910173) (lf 1135014319085289502) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738222026797) (lf 8412670146501176623132) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218701) (lf 8191075021639542636556) (lf 139103322218701) (lf 139103322218701)) (node (lf 139105067049149) (lf 14898937936) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 106507) (lf 3391763) (lf 106507) (lf 106507)) (node (lf 10920940896786378440740) (lf 1117010368419266646) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 141300197744829) (lf 8265105211006091182126) (lf 141300197744829) (lf 141300197744829)) (node (lf 134705543946405) (lf 720660608143589402) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10268893319) (lf 3293521) (lf 10268893319) (lf 10268893319)) (node (lf 12819226767) (lf 1008908580776837178) (lf 12819226767) (lf 12819226767)) (node (lf 1794253) (lf 9395658764) (lf 1794253) (lf 1794253)) (node (lf 8523735147) (lf 108862389141536) (lf 8523735147) (lf 8523735147))) (node (node (lf 1302559) (lf 107214464483380) (lf 1302559) (lf 1302559)) (node (lf 1515671) (lf 9371702679952213475356) (lf 1515671) (lf 1515671)) (node (lf 1108003719927611542) (lf 122052099571763) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549861) (lf 8781532987974186729532) (lf 16980549861) (lf 16980549861))) (node (node (lf 7084274890716363292816) (lf 878300894926897196) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723570810925) (lf 9298275991627431346204) (lf 68723570810925) (lf 68723570810925)) (node (lf 105784551419033653416149022) (lf 882782498147827724) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358985951) (lf 8781695136252470034526) (lf 141304358985951) (lf 141304358985951))))) (node (node (node (node (lf 90119) (lf 8658083937) (lf 90119) (lf 90119)) (node (lf 55528894308389) (lf 878307492533633076) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472877) (lf 9297969753449839362088) (lf 139101174472877) (lf 139101174472877)) (node (lf 8657838175) (lf 8560289126291302236172) (lf 8657838175) (lf 8657838175))) (node (node (lf 87420906365063) (lf 3457327) (lf 87420906365063) (lf 87420906365063)) (node (lf 12550791341) (lf 774704907478728732) (lf 12550791341) (lf 12550791341)) (node (lf 581699) (lf 9371954901322555981888) (lf 581699) (lf 581699)) (node (lf 131407143297191) (lf 8781532969282489057306) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 85232590831888008332066826) (lf 3457381) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97318524526737) (lf 1135030261064368224) (lf 97318524526737) (lf 97318524526737)) (node (lf 5302181903) (lf 12013748250) (lf 5302181903) (lf 5302181903)) (node (lf 8657952849) (lf 96768029491236) (lf 8657952849) (lf 8657952849))) (node (node (lf 122608365609119) (lf 109964250251288) (lf 122608365609119) (lf 122608365609119)) (node (lf 8120639529) (lf 9297942725255005323292) (lf 8120639529) (lf 8120639529)) (node (lf 6376087579) (lf 1153057309192093790) (lf 6376087579) (lf 6376087579)) (node (lf 9445854497302812360888) (lf 8560289157077627813956) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4630814725) (lf 141304358969569) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 1144021520219095098) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228341791) (lf 8412724196293774934056) (lf 4228341791) (lf 4228341791)) (node (lf 141302345474209) (lf 6493992582353198022670) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 11879587985) (lf 3440955) (lf 11879587985) (lf 11879587985)) (node (lf 33538393350157) (lf 954849992085504030) (lf 33538393350157) (lf 33538393350157)) (node (lf 1026937276696404162) (lf 8412724220483030745172) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8121032745) (lf 122056126218266) (lf 8121032745) (lf 8121032745))) (node (node (lf 33537051025421) (lf 3539315) (lf 33537051025421) (lf 33537051025421)) (node (lf 417827) (lf 1008916277895102488) (lf 417827) (lf 417827)) (node (lf 14295916691) (lf 1112510066051481648) (lf 14295916691) (lf 14295916691)) (node (lf 2056437) (lf 1153011673150914596) (lf 2056437) (lf 2056437))) (node (node (lf 35736342749213) (lf 1008913529384468508) (lf 35736342749213) (lf 35736342749213)) (node (lf 11585104751532957909018) (lf 7896071240443822080028) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12839492374438441861204) (lf 7231817308207136849932) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846250171) (lf 8560289158177139441734) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11342651527) (lf 3178765) (lf 11342651527) (lf 11342651527)) (node (lf 11745419399) (lf 138551888470140) (lf 11745419399) (lf 11745419399)) (node (lf 1581121) (lf 9371810775139363586092) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 9445624756539425865742) (lf 1876069) (lf 1876069))) (node (node (lf 12147990681) (lf 3342661) (lf 12147990681) (lf 12147990681)) (node (lf 11142328850567662002214) (lf 1008900884195442732) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 128106595147973) (lf 9372081032898448162936) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020815994978472) (lf 8560136014899087638560) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 121508719730843) (lf 3359103) (lf 121508719730843) (lf 121508719730843)) (node (lf 16443187381) (lf 9371657643955939688476) (lf 16443187381) (lf 16443187381)) (node (lf 16443482325) (lf 1071964475467087940) (lf 16443482325) (lf 16443482325)) (node (lf 8121131093) (lf 1071953475720052784) (lf 8121131093) (lf 8121131093))) (node (node (lf 106113677910161) (lf 878304193193394216) (lf 106113677910161) (lf 106113677910161)) (node (lf 33539064504349) (lf 8265105201110486532124) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976811344076) (lf 9445453618654073847820) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 139104664395965) (lf 1153049056546455632) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1206980094170578948) (lf 3490079) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11342766245) (lf 1117015865977405536) (lf 11342766245) (lf 11342766245)) (node (lf 106115557171377) (lf 9297996781644673400884) (lf 106115557171377) (lf 106115557171377)) (node (lf 9003056068993060733092) (lf 6936714446720102334490) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10671546503) (lf 3227993) (lf 10671546503) (lf 10671546503)) (node (lf 131404458745999) (lf 1135012668878323776) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925327) (lf 1153019920293822476) (lf 1925327) (lf 1925327)) (node (lf 8523735087) (lf 1044923081460154400) (lf 8523735087) (lf 8523735087))) (node (node (lf 52229017165851) (lf 116561319952468) (lf 52229017165851) (lf 52229017165851)) (node (lf 1466519) (lf 7084324429206577840156) (lf 1466519) (lf 1466519)) (node (lf 8120885333) (lf 135805256138832) (lf 8120885333) (lf 8120885333)) (node (lf 16443547829) (lf 120958896275516) (lf 16443547829) (lf 16443547829))) (node (node (lf 8265006124671624741008) (lf 1026927928967725100) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 95509714830349899919622172) (lf 9150341752166807830558) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140202833862871) (lf 8781532961585907662860) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358756543) (lf 130857453863016) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 286739) (lf 70926889590881) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 1026927929504596020) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100905971869) (lf 8265006128515753967656) (lf 139100905971869) (lf 139100905971869)) (node (lf 8657838173) (lf 127552744914956) (lf 8657838173) (lf 8657838173))) (node (node (lf 927837190414786694) (lf 3375413) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 15772115117) (lf 864776900026302492) (lf 15772115117) (lf 15772115117)) (node (lf 1728707) (lf 1008922878186094676) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 108861986488346) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 102815008792731) (lf 3424615) (lf 102815008792731) (lf 102815008792731)) (node (lf 106114751766697) (lf 1135033559599251558) (lf 106114751766697) (lf 106114751766697)) (node (lf 14966972615) (lf 1112510064977739808) (lf 14966972615) (lf 14966972615)) (node (lf 8657903665) (lf 8191237164420267802660) (lf 8657903665) (lf 8657903665))) (node (node (lf 122606218076303) (lf 1026927927625547800) (lf 122606218076303) (lf 122606218076303)) (node (lf 12416622761) (lf 8264952078723155656732) (lf 12416622761) (lf 12416622761)) (node (lf 16846135515) (lf 15972810803) (lf 16846135515) (lf 16846135515)) (node (lf 2056315) (lf 127556503011396) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4765048839) (lf 141304224751809) (lf 4765048839) (lf 4765048839)) (node (lf 1026919682631049378) (lf 1008913531800387648) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8523341855) (lf 9298194933431208296488) (lf 8523341855) (lf 8523341855)) (node (lf 140752589652128) (lf 8191093037137563779086) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 1237139) (lf 3309885) (lf 1237139) (lf 1237139)) (node (lf 11879686285) (lf 1134993977180651550) (lf 11879686285) (lf 11879686285)) (node (lf 12027664488512300269574) (lf 9298194957620464107604) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835915977) (lf 7231862355198526914592) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 51129505521677) (lf 3424633) (lf 51129505521677) (lf 51129505521677)) (node (lf 1466531) (lf 9150539907251877609496) (lf 1466531) (lf 1466531)) (node (lf 8043744303020015894674) (lf 1112519961656279088) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056439) (lf 8781650068370359042084) (lf 2056439) (lf 2056439))) (node (node (lf 35736342732825) (lf 878294296917508126) (lf 35736342732825) (lf 35736342732825)) (node (lf 16845873339) (lf 954873082634993692) (lf 16845873339) (lf 16845873339)) (node (lf 12839492374438441811996) (lf 8559982881516640485388) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889361469) (lf 130855172161606) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 13490135185) (lf 3293453) (lf 13490135185) (lf 13490135185)) (node (lf 1384489) (lf 1026937276360065108) (lf 1384489) (lf 1384489)) (node (lf 35737953509409) (lf 8486457131592242069548) (lf 35737953509409) (lf 35737953509409)) (node (lf 13134604255219359170628) (lf 8560289127390813863950) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 98966516727954) (lf 3260743) (lf 98966516727954) (lf 98966516727954)) (node (lf 16040468655) (lf 1144008873016803372) (lf 16040468655) (lf 16040468655)) (node (lf 127556839325892) (lf 1112477078286237708) (lf 127556839325892) (lf 127556839325892)) (node (lf 1630370142700265570) (lf 8117450185926272122912) (lf 1630370142700265570) (lf 1630370142700265570))) (node (node (lf 103914654638221) (lf 3473791) (lf 103914654638221) (lf 103914654638221)) (node (lf 9002857885867424759972) (lf 7084306414808068325404) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839151175) (lf 108863664291910) (lf 5839151175) (lf 5839151175)) (node (lf 8389566517) (lf 122057602613296) (lf 8389566517) (lf 8389566517))) (node (node (lf 123705863938201) (lf 963877533915988008) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723570860061) (lf 9150593952646429409308) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298154428528259072156) (lf 792710505600253964) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1153060609606779068) (lf 8560289170271767347292) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 95118293082253) (lf 3326241) (lf 95118293082253) (lf 95118293082253)) (node (lf 15637749927) (lf 1117018065000661092) (lf 15637749927) (lf 15637749927)) (node (lf 141300197728417) (lf 1135017069743407162) (lf 141300197728417) (lf 141300197728417)) (node (lf 57731273482311) (lf 8781388854094412939290) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1253401) (lf 3277149) (lf 1253401) (lf 1253401)) (node (lf 35737416622125) (lf 138551888052348) (lf 35737416622125) (lf 35737416622125)) (node (lf 1053962173398220994) (lf 98415820800014) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 140203773485231) (lf 8191345248612301635616) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 52228882915351) (lf 126456924602470) (lf 52228882915351) (lf 52228882915351)) (node (lf 1368215) (lf 9150359765465805717532) (lf 1368215) (lf 1368215)) (node (lf 8120885273) (lf 2023504) (lf 8120885273) (lf 8120885273)) (node (lf 974951) (lf 140750105870396) (lf 974951) (lf 974951))) (node (node (lf 11208532131) (lf 1144021519279570988) (lf 11208532131) (lf 11208532131)) (node (lf 106115557187741) (lf 9298113863140357341214) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202699579551) (lf 108861046964236) (lf 140202699579551) (lf 140202699579551)) (lf 9445881521099734106334)))) (node (node (node (node (lf 1335431) (lf 70926889394241) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 1144021519816441908) (lf 99517145063587) (lf 99517145063587)) (node (lf 9298023808194401632412) (lf 1035937876733116456) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010313249) (lf 6051225688587089690638) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 88520417992845) (lf 3522869) (lf 88520417992845) (lf 88520417992845)) (node (lf 102266259734690) (lf 1008892088102420508) (lf 102266259734690) (lf 102266259734690)) (node (lf 1459212463387459588) (lf 1026943873765376096) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66527500755045) (lf 1044919782925271066) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 981871590655615122) (lf 3285391) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 7084346957107568115856) (lf 6346382606463792283672) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14966972559) (lf 16577200160) (lf 14966972559) (lf 14966972559)) (node (lf 1657395038999347248) (lf 9445615761434799013924) (lf 1657395038999347248) (lf 1657395038999347248))) (node (node (lf 7010483411371519295630) (lf 1144021517937393688) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953526425) (lf 7822257242551085383708) (lf 12953526425) (lf 12953526425)) (node (lf 14967070875) (lf 17181892736) (lf 14967070875) (lf 14967070875)) (node (lf 8523833403) (lf 140750642741316) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1630343) (lf 1157564759124410560) (lf 1630343) (lf 1630343)) (node (lf 6912548903) (lf 1135014321366990912) (lf 6912548903) (lf 6912548903)) (node (lf 17114341567) (lf 7084360466799689891884) (lf 17114341567) (lf 17114341567)) (node (lf 7181492323) (lf 96766553096206) (lf 7181492323) (lf 7181492323))) (node (node (lf 14161207443) (lf 3440961) (lf 14161207443) (lf 14161207443)) (node (lf 103915728511141) (lf 1035920282936459304) (lf 103915728511141) (lf 103915728511141)) (node (lf 127008023060679) (lf 8486511197877514797142) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899561) (lf 7231916398394055458848) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 88521223397517) (lf 3187075) (lf 88521223397517) (lf 88521223397517)) (node (lf 64325524299813) (lf 6420178592157042720796) (lf 64325524299813) (lf 64325524299813)) (node (lf 6241820741) (lf 12617441340) (lf 6241820741) (lf 6241820741)) (node (lf 2056403) (lf 7231970450385677025328) (lf 2056403) (lf 2056403))) (node (node (lf 10625756967207516225564) (lf 109964250300446) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 16845856923) (lf 1117002669220626460) (lf 16845856923) (lf 16845856923)) (node (lf 139103053766813) (lf 6936696424625011425292) (lf 139103053766813) (lf 139103053766813)) (node (lf 14020102025499227422780) (lf 1044956066809086032) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 109961364504710) (lf 3244303) (lf 109961364504710) (lf 109961364504710)) (node (lf 57727649128485) (lf 1144030866671910996) (lf 57727649128485) (lf 57727649128485)) (node (lf 96718788228421268019740704) (lf 9297996778346138517550) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 125909316706469) (lf 130851414065166) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 116560313417880) (lf 3178833) (lf 116560313417880) (lf 116560313417880)) (node (lf 131404458762415) (lf 864790094165835828) (lf 131404458762415) (lf 131404458762415)) (node (lf 876635) (lf 990890333708189708) (lf 876635) (lf 876635)) (node (lf 1925347) (lf 8781532972581023940640) (lf 1925347) (lf 1925347))) (node (node (lf 14832345229) (lf 107212988088350) (lf 14832345229) (lf 14832345229)) (node (lf 93696104730989123072213014) (lf 8412471988117571960860) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 122609976631447) (lf 16577511494) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980582645) (lf 140749300564016) (lf 16980582645) (lf 16980582645))) (node (node (lf 106113677861009) (lf 1116999921246863400) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738221912093) (lf 9298185919634883772444) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332690001951) (lf 8117414146134136815628) (lf 53332690001951) (lf 53332690001951)) (node (lf 115457138711704186634747966) (lf 8781695135152958406748) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 112161729937549) (lf 3375401) (lf 112161729937549) (lf 112161729937549)) (node (lf 128105521160357) (lf 1135033563021803622) (lf 128105521160357) (lf 128105521160357)) (node (lf 141300197630113) (lf 9298276008120105762874) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407277777123) (lf 8117414153830718210074) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1319065) (lf 3244383) (lf 1319065) (lf 1319065)) (node (lf 4362477615) (lf 1135023663994601556) (lf 4362477615) (lf 4362477615)) (node (lf 120960037978252) (lf 9530433550) (lf 120960037978252) (lf 120960037978252)) (node (lf 1144045712696983726) (lf 122056528871456) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 88521357615255) (lf 878287699444989976) (lf 88521357615255) (lf 88521357615255)) (node (lf 1515577) (lf 7084333436405832597532) (lf 1515577) (lf 1515577)) (node (lf 8120967193) (lf 14764703795) (lf 8120967193) (lf 8120967193)) (node (lf 2023655) (lf 8781541999571487998020) (lf 2023655) (lf 2023655))) (node (node (lf 15235080355) (lf 954870335063883822) (lf 15235080355) (lf 15235080355)) (node (lf 139100906021045) (lf 9298194927933650157598) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161129118) (lf 999876089399083020) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9408965512754617893054))))) (node (node (node (node (node (lf 155653) (lf 8658083961) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 1135014320159031342) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557138589) (lf 8264925063722461151272) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332690051153) (lf 8560280119092047478796) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 9961593105863866925062) (lf 3359023) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 15637881001) (lf 1116976280136253464) (lf 15637881001) (lf 15637881001)) (node (lf 9445602264933327044768) (lf 8265105220901695832128) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108608413863) (lf 8191237158922709663770) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 32437673631771) (lf 3309923) (lf 32437673631771) (lf 32437673631771)) (node (lf 11215908654132681343016) (lf 1026943870007279712) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5436465167) (lf 999897533902471194) (lf 5436465167) (lf 5436465167)) (node (lf 8657952873) (lf 7231916400593078714404) (lf 8657952873) (lf 8657952873))) (node (node (lf 122606352326807) (lf 878300893584719896) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362543145) (lf 8412499009715336232988) (lf 4362543145) (lf 4362543145)) (node (lf 6376104027) (lf 14899634270) (lf 6376104027) (lf 6376104027)) (node (lf 141303956283625) (lf 1153029265336959044) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 106663500726406) (lf 141304359002361) (lf 106663500726406) (lf 106663500726406)) (node (lf 99517413531813) (lf 1035935129162006586) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592287) (lf 9298113868637915480104) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490653) (lf 6493974567954688507918) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 10805715085) (lf 3309881) (lf 10805715085) (lf 10805715085)) (node (lf 1417261) (lf 1144000076923781148) (lf 1417261) (lf 1417261)) (node (lf 125908377247941) (lf 1117019164847833190) (lf 125908377247941) (lf 125908377247941)) (node (lf 8121032805) (lf 120956614574106) (lf 8121032805) (lf 8121032805))) (node (node (lf 18143888236557) (lf 3391859) (lf 18143888236557) (lf 18143888236557)) (node (lf 864788446778294416) (lf 9150359763266782461976) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5839167571) (lf 1112492473865175088) (lf 5839167571) (lf 5839167571)) (node (lf 1007715) (lf 990882084149657636) (lf 1007715) (lf 1007715))) (node (node (lf 8191210140077751713934) (lf 109964250284060) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1531963) (lf 9297996768450533867548) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 5903651734897633214476) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816747) (lf 1153030364848586822) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13356032135) (lf 3195139) (lf 13356032135) (lf 13356032135)) (node (lf 15503532199) (lf 125357748936804) (lf 15503532199) (lf 15503532199)) (node (lf 17114325167) (lf 8265006130714777223212) (lf 17114325167) (lf 17114325167)) (node (lf 15772475619) (lf 9445615749340171108366) (lf 15772475619) (lf 15772475619))) (node (node (lf 12147990675) (lf 3227973) (lf 12147990675) (lf 12147990675)) (node (lf 1433647) (lf 109962706681900) (lf 1433647) (lf 1433647)) (node (lf 8486430125394151096454) (lf 9372063005305799114848) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1049465172316979368) (lf 96767761055776) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14832345243) (lf 3441021) (lf 14832345243) (lf 14832345243)) (node (lf 103916265447589) (lf 8264852999531353325596) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916741) (lf 1112516664463523908) (lf 14295916741) (lf 14295916741)) (node (lf 2007157) (lf 8781532981377116962864) (lf 2007157) (lf 2007157))) (node (node (lf 88521357598865) (lf 1144021518340046878) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738222026781) (lf 9150539909450900865052) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218653) (lf 8560009903114404757516) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719069) (lf 1071978764487606352) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 122891) (lf 3162395) (lf 122891) (lf 122891)) (node (lf 10920940896786848227366) (lf 1135024766928781398) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 106115691323553) (lf 8486466139891008454702) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099005867797004484) (lf 8117288053041151606810) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 14429659287) (lf 3342673) (lf 14429659287) (lf 14429659287)) (node (lf 16040583343) (lf 1116994971833925690) (lf 16040583343) (lf 16040583343)) (node (lf 1925325) (lf 12013633548) (lf 1925325) (lf 1925325)) (node (lf 7449960495) (lf 8781541979780278698016) (lf 7449960495) (lf 7449960495))) (node (node (lf 18144022454295) (lf 107214867136570) (lf 18144022454295) (lf 18144022454295)) (node (lf 2023609) (lf 6420241642551826022428) (lf 2023609) (lf 2023609)) (node (lf 1108007568553853078) (lf 122057803939920) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549845) (lf 108864268189756) (lf 16980549845) (lf 16980549845))) (node (node (lf 8264866511433774596240) (lf 878304193461829676) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723570810909) (lf 9372062967922403770396) (lf 68723570810909) (lf 68723570810909)) (node (lf 105785658228184424664121374) (lf 8117450174931155845132) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358985919) (lf 9445777922907221852254) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 155655) (lf 8658083905) (lf 155655) (lf 155655)) (node (lf 55528894341157) (lf 109964250480692) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472861) (lf 900822191330246696) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510338081) (lf 122055186694156) (lf 6510338081) (lf 6510338081))) (node (node (lf 96217938927759) (lf 3506479) (lf 96217938927759) (lf 96217938927759)) (node (lf 15772016813) (lf 783712106733486108) (lf 15772016813) (lf 15772016813)) (node (lf 811075) (lf 9298276011418640646208) (lf 811075) (lf 811075)) (node (lf 9076870068535266394310) (lf 9445615755937240875034) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 85232590957989897477251082) (lf 3539301) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106114751783081) (lf 1144037460319125600) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449862223) (lf 16577151002) (lf 7449862223) (lf 7449862223)) (node (lf 8657952817) (lf 7231970443788607258660) (lf 8657952817) (lf 8657952817))) (node (node (lf 87421577519247) (lf 954870333587488792) (lf 87421577519247) (lf 87421577519247)) (node (lf 8120639513) (lf 9371729701549977747484) (lf 8120639513) (lf 8120639513)) (node (lf 8255135771) (lf 15570722920) (lf 8255135771) (lf 8255135771)) (node (lf 1153058410315284664) (lf 122058944790596) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1105927) (lf 141304358969537) (lf 1105927) (lf 1105927)) (node (lf 810742502202319010) (lf 109964250579008) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8523341883) (lf 8486529186987256873000) (lf 8523341883) (lf 8523341883)) (node (lf 140752589668572) (lf 6936714440123032567822) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 792721505079378060) (lf 3522875) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 33538124849165) (lf 963857191340261406) (lf 33538124849165) (lf 33538124849165)) (node (lf 1026937276964839618) (lf 9150593983432754987092) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 136904835916005) (lf 127553684439066) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 51129237069837) (lf 3252619) (lf 51129237069837) (lf 51129237069837)) (node (lf 417811) (lf 1117002668952191000) (lf 417811) (lf 417811)) (node (lf 14698602707) (lf 1112516663121346608) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 120957285662756) (lf 2007267) (lf 2007267))) (node (node (lf 35736342749209) (lf 1116999920441557020) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819341499) (lf 8265006121918684200988) (lf 12819341499) (lf 12819341499)) (node (lf 12839366271999406669852) (lf 7305604284502109274124) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16846119099) (lf 122059079008326) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13490135175) (lf 3195149) (lf 13490135175) (lf 13490135175)) (node (lf 15503581351) (lf 139651400097918) (lf 15503581351) (lf 15503581351)) (node (lf 35738221944865) (lf 1008916279237279788) (lf 35738221944865) (lf 35738221944865)) (node (lf 55531981545509) (lf 9530114062) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 14295474329) (lf 3162439) (lf 14295474329) (lf 14295474329)) (node (lf 11879702695) (lf 1026915282704957484) (lf 11879702695) (lf 11879702695)) (node (lf 13490512069) (lf 806222408020246540) (lf 13490512069) (lf 13490512069)) (node (lf 1925227) (lf 103364830920736) (lf 1925227) (lf 1925227))) (node (node (lf 10805813389) (lf 3383707) (lf 10805813389) (lf 10805813389)) (node (lf 12685058213) (lf 6346436651858344083484) (lf 12685058213) (lf 12685058213)) (node (lf 16443416773) (lf 1112519962998456388) (lf 16443416773) (lf 16443416773)) (node (lf 8121131061) (lf 8191345257408394657840) (lf 8121131061) (lf 8121131061))) (node (node (lf 123705863954577) (lf 878307491728326696) (lf 123705863954577) (lf 123705863954577)) (node (lf 68723570860085) (lf 8486466129995403804700) (lf 68723570860085) (lf 68723570860085)) (node (lf 8265136760400524181660) (lf 738667310071709708) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1153060609606975708) (lf 15972810832) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1206988890263601156) (lf 3178785) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 128104447402149) (lf 1135030264486920288) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197728441) (lf 9298023803242437673012) (lf 141300197728441) (lf 141300197728441)) (node (lf 1099004218327990436) (lf 7231862351899992031258) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 14429708439) (lf 3178845) (lf 14429708439) (lf 14429708439)) (node (lf 8781505959783715618958) (lf 123158725263456) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1794243) (lf 1153057303689166860) (lf 1794243) (lf 1794243)) (node (lf 61030076833839) (lf 10738073632) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 18144022421519) (lf 117660831580246) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564839) (lf 900814493943431196) (lf 1564839) (lf 1564839)) (node (lf 5839167513) (lf 655411) (lf 5839167513) (lf 5839167513)) (node (lf 16443416757) (lf 122058407919676) (lf 16443416757) (lf 16443416757))) (node (node (lf 8265006124671490523280) (lf 1035935128222482476) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 95509714830349899516968988) (lf 9297942726354516951070) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123710025162911) (lf 9445615748240659480588) (lf 123710025162911) (lf 123710025162911)) (node (lf 140204578824415) (lf 140753058660456) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 548883) (lf 70926889590849) (lf 548883) (lf 548883)) (node (lf 88255274414894044026257412) (lf 1035935128759353396) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139100905906333) (lf 963880282695057448) (lf 139100905906333) (lf 139100905906333)) (node (lf 6510321697) (lf 9445777877827245113356) (lf 6510321697) (lf 6510321697))) (node (node (lf 927837191354318991) (lf 3391797) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12550791331) (lf 109961632940060) (lf 12550791331) (lf 12550791331)) (node (lf 1859779) (lf 1135023667752697940) (lf 1859779) (lf 1859779)) (node (lf 9076870067985174806694) (lf 8781541976481743814682) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 102815008776339) (lf 3539303) (lf 102815008776339) (lf 102815008776339)) (node (lf 97318390276241) (lf 1135043455203901560) (lf 97318390276241) (lf 97318390276241)) (node (lf 16040714439) (lf 1112511164489383968) (lf 16040714439) (lf 16040714439)) (node (lf 7047094321) (lf 8560172045895129923620) (lf 7047094321) (lf 7047094321))) (node (node (lf 122608365592731) (lf 1035935126880305176) (lf 122608365592731) (lf 122608365592731)) (node (lf 12416622745) (lf 9297969746852769595420) (lf 12416622745) (lf 12416622745)) (node (lf 14832853147) (lf 15973376110) (lf 14832853147) (lf 14832853147)) (node (lf 8523849851) (lf 8781695121958818873412) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1171591) (lf 141304224555201) (lf 1171591) (lf 1171591)) (node (lf 1026919682631073957) (lf 1026927930309902400) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12953575611) (lf 9372062974519473537064) (lf 12953575611) (lf 12953575611)) (node (lf 1859683) (lf 90169483231246) (lf 1859683) (lf 1859683))) (node (node (lf 1269907) (lf 3350935) (lf 1269907) (lf 1269907)) (node (lf 12684992677) (lf 1144001176435408926) (lf 12684992677) (lf 12684992677)) (node (lf 12027736546106338197510) (lf 9298276022413756923988) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835915945) (lf 738678305187987488) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 51131384602653) (lf 3449251) (lf 51131384602653) (lf 51131384602653)) (node (lf 1466515) (lf 8265105198911463276568) (lf 1466515) (lf 1466515)) (node (lf 1744981) (lf 1112510066856788028) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 127554355527716) (lf 2023651) (lf 2023651))) (node (node (lf 53330676293657) (lf 878296495940796446) (lf 53330676293657) (lf 53330676293657)) (node (lf 138001394393243) (lf 963880281889751068) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890978005) (lf 84671790792716) (lf 123709890978005) (lf 123709890978005)) (node (lf 14020102025499227619420) (lf 140750776959046) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 13490266257) (lf 3326221) (lf 13490266257) (lf 13490266257)) (node (lf 26940786663461) (lf 1035944475614822484) (lf 26940786663461) (lf 26940786663461)) (node (lf 70922862469153) (lf 9150539918246993887276) (lf 70922862469153) (lf 70922862469153)) (node (lf 13134604255219359170596) (lf 122055320911886) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 116558702772370) (lf 3342663) (lf 116558702772370) (lf 116558702772370)) (node (lf 97318524477583) (lf 109962840899630) (lf 97318524477583) (lf 97318524477583)) (node (lf 745551) (lf 1112492471449255948) (lf 745551) (lf 745551)) (node (lf 16040943843) (lf 8191237162221244547104) (lf 16040943843) (lf 16040943843))) (node (node (lf 121506840682637) (lf 3539327) (lf 121506840682637) (lf 121506840682637)) (node (lf 466983) (lf 900812294920142876) (lf 466983) (lf 466983)) (node (lf 6376054855) (lf 135802974240838) (lf 6376054855) (lf 6376054855)) (node (lf 7852564565) (lf 8781650074967428808752) (lf 7852564565) (lf 7852564565))) (node (node (lf 106113677893777) (lf 1008913530189774888) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738221977645) (lf 9298167905236374257692) (lf 35738221977645) (lf 35738221977645)) (node (lf 9298167940976408625308) (lf 8191147079233580695564) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1139548161054572732) (lf 122060555403356) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 112711552868493) (lf 3195173) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879653541) (lf 1135032463510175844) (lf 11879653541) (lf 11879653541)) (node (lf 106115288670369) (lf 9150539925943575281722) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616135) (lf 6936768489915630878746) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10805780631) (lf 3342685) (lf 10805780631) (lf 10805780631)) (node (lf 3288719405) (lf 139651399680126) (lf 3288719405) (lf 3288719405)) (node (lf 14832738501) (lf 1112516660839645198) (lf 14832738501) (lf 14832738501)) (node (lf 140203773452463) (lf 8560280130087163756576) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 52228882915343) (lf 136352529252472) (lf 52228882915343) (lf 52228882915343)) (node (lf 2023591) (lf 9297933718055750565916) (lf 2023591) (lf 2023591)) (node (lf 8120967253) (lf 130853897093200) (lf 8120967253) (lf 8120967253)) (node (lf 974935) (lf 891820483728162884) (lf 974935) (lf 974935))) (node (node (lf 1351843) (lf 878300895061114926) (lf 1351843) (lf 1351843)) (node (lf 139101174472891) (lf 9150593953745941037086) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918371161194702) (lf 8781541968785162420236) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445881521099734106302)))) (node (node (node (node (lf 1597575) (lf 8658034785) (lf 1597575) (lf 1597575)) (node (lf 125905424130211) (lf 878307492936286266) (lf 125905424130211) (lf 125905424130211)) (node (lf 9298023808193998979228) (lf 1117002670025932840) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8657838161) (lf 7231817309306648477710) (lf 8657838161) (lf 8657838161))) (node (node (lf 97316511015053) (lf 3359031) (lf 97316511015053) (lf 97316511015053)) (node (lf 128654538801314) (lf 1026906486611935260) (lf 128654538801314) (lf 128654538801314)) (node (lf 1459221259480481796) (lf 1117015866312949856) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 57731273498665) (lf 10335420442) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 981886983952629915) (lf 3375473) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 864788446912544936) (lf 7084252369413516525592) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16040714383) (lf 882803944261713956) (lf 16040714383) (lf 16040714383)) (node (lf 13577380159482652917808) (lf 8560181053094384680996) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 8191075032088930599054) (lf 878294296783290396) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16711688377) (lf 7896044218846057807900) (lf 16711688377) (lf 16711688377)) (node (lf 14698569883) (lf 5903597691702104670220) (lf 14698569883) (lf 14698569883)) (node (lf 17114833147) (lf 990900775847329862) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 10134610055) (lf 1157564759124213952) (lf 10134610055) (lf 10134610055)) (node (lf 6912598055) (lf 1144021520621748288) (lf 6912598055) (lf 6912598055)) (node (lf 12819325103) (lf 9297969755648862617644) (lf 12819325103) (lf 12819325103)) (node (lf 106993846205060452603936802) (lf 103363622961166) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 14161240211) (lf 3522881) (lf 14161240211) (lf 14161240211)) (node (lf 97318390243469) (lf 1116985076229275688) (lf 97318390243469) (lf 97318390243469)) (node (lf 127007083520135) (lf 9150593984532266614870) (lf 127007083520135) (lf 127007083520135)) (node (lf 128108474212521) (lf 7305703374689027883040) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 103914654638235) (lf 3219847) (lf 103914654638235) (lf 103914654638235)) (node (lf 11363464596172608782372) (lf 6862900449926877265948) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 7852499029) (lf 16577429564) (lf 7852499029) (lf 7852499029)) (node (lf 2056371) (lf 103365904662576) (lf 2056371) (lf 2056371))) (node (node (lf 10625756967207516225560) (lf 963877533244899358) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9224227824150620029082) (lf 1135017067730141212) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890928845) (lf 7231844329804901122060) (lf 123709890928845) (lf 123709890928845)) (node (lf 14020102025498824769596) (lf 14764703824) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 109962438246534) (lf 3260687) (lf 109962438246534) (lf 109962438246534)) (node (lf 57728185999397) (lf 1008923977362178134) (lf 57728185999397) (lf 57728185999397)) (node (lf 96718788228420168508112928) (lf 900825490267832366) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 134705812644037) (lf 140747018862606) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 5838725143) (lf 3211601) (lf 5838725143) (lf 5838725143)) (node (lf 131403519221903) (lf 1008905282241953844) (lf 131403519221903) (lf 131403519221903)) (node (lf 12175328519692063621130) (lf 1112510063635562508) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2056427) (lf 9445615759235775758368) (lf 2056427) (lf 2056427))) (node (node (lf 14832607389) (lf 107213659177000) (lf 14832607389) (lf 14832607389)) (node (lf 1515699) (lf 8486258964412544385052) (lf 1515699) (lf 1515699)) (node (lf 122609976533143) (lf 1153030368271532102) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114405) (lf 8117450201319434911804) (lf 16712114405) (lf 16712114405))) (node (node (lf 123705863905425) (lf 1135014319756378152) (lf 123705863905425) (lf 123705863905425)) (node (lf 68723839311917) (lf 9371972895929856196636) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825498701855) (lf 8560136003903971360780) (lf 69825498701855) (lf 69825498701855)) (node (lf 115457138711704186634616894) (lf 130856648556636) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 112161730035853) (lf 3408169) (lf 112161730035853) (lf 112161730035853)) (node (lf 15637749925) (lf 1144040762276560998) (lf 15637749925) (lf 15637749925)) (node (lf 7121298999747529801888) (lf 9372080998813587701818) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 128108608643271) (lf 8560136011600552755226) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 12416458905) (lf 3277151) (lf 12416458905) (lf 12416458905)) (node (lf 35737416605737) (lf 1144030863249358932) (lf 35737416605737) (lf 35737416605737)) (node (lf 1695823) (lf 16577052686) (lf 1695823) (lf 1695823)) (node (lf 1076488969238724782) (lf 127554087092256) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 88521357615247) (lf 878288798956634136) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362543157) (lf 900815593455075356) (lf 4362543157) (lf 4362543157)) (node (lf 1549304248956272724) (lf 14765416540) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2023639) (lf 9445624786226239815748) (lf 2023639) (lf 2023639))) (node (node (lf 1859747) (lf 963877534318641198) (lf 1859747) (lf 1859747)) (node (lf 103916399599773) (lf 9372080983420424912926) (lf 103916399599773) (lf 103916399599773)) (node (lf 9371954918370892693662) (lf 1044912086343876620) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 2105473))))) (node (node (node (node (node (lf 286725) (lf 70927023808609) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 1144021519413788718) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472885) (lf 9297942731852075089960) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332690051105) (lf 120955675049996) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 9961593105864873598986) (lf 3408175) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8560118009301034123428) (lf 711654512695427100) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9445602263833815416992) (lf 9150593972437638709312) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407143526599) (lf 8560172040397571784730) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 50031738740763) (lf 3391845) (lf 50031738740763) (lf 50031738740763)) (node (lf 97318524526761) (lf 1035951069262037088) (lf 97318524526761) (lf 97318524526761)) (node (lf 6375989319) (lf 1112511164086730778) (lf 6375989319) (lf 6375989319)) (node (lf 7449944145) (lf 7305703376888051138596) (lf 7449944145) (lf 7449944145))) (node (node (lf 105014166282383) (lf 878304192119652376) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362543129) (lf 8486285986010308657180) (lf 4362543129) (lf 4362543129)) (node (lf 6241869851) (lf 16577708126) (lf 6241869851) (lf 6241869851)) (node (lf 141303956185273) (lf 120959433146436) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 2483134469) (lf 141304359002337) (lf 2483134469) (lf 2483134469)) (node (lf 125905692598437) (lf 1116999922454822970) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523358271) (lf 9371900844932887904296) (lf 8523358271) (lf 8523358271)) (node (lf 123710025212065) (lf 6936696425724523053070) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 11879456909) (lf 3359035) (lf 11879456909) (lf 11879456909)) (node (lf 33538393350181) (lf 810734804009386014) (lf 33538393350181) (lf 33538393350181)) (node (lf 954875284611965122) (lf 8265105231896812109908) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 7047258153) (lf 8781641055673546145818) (lf 7047258153) (lf 7047258153))) (node (node (lf 33537319477275) (lf 3424627) (lf 33537319477275) (lf 33537319477275)) (node (lf 434227) (lf 8265006119719660945432) (lf 434227) (lf 434227)) (node (lf 14430150867) (lf 98418102501424) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395718072385586) (lf 999889283538616356) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1318945) (lf 954870333855924252) (lf 1318945) (lf 1318945)) (node (lf 11585104751533025091634) (lf 9371783744745506291740) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 68725987057693) (lf 6493947545257412608012) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816731) (lf 120959567364166) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 10268844167) (lf 3547567) (lf 10268844167) (lf 10268844167)) (node (lf 11745419427) (lf 126457260564582) (lf 11745419427) (lf 11745419427)) (node (lf 17114325151) (lf 9150449846254446313516) (lf 17114325151) (lf 17114325151)) (node (lf 15504007331) (lf 8560181040999756775438) (lf 15504007331) (lf 15504007331))) (node (node (lf 14295474323) (lf 3260741) (lf 14295474323) (lf 14295474323)) (node (lf 26941189316623) (lf 954857688666898476) (lf 26941189316623) (lf 26941189316623)) (node (lf 8486466154191170060422) (lf 9150621013826612281444) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150634525732254580904) (lf 7231970441589584003104) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 103914386186381) (lf 3473789) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685090997) (lf 8412426952121298173980) (lf 12685090997) (lf 12685090997)) (node (lf 134705007206597) (lf 13154803780) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389599349) (lf 108863462883376) (lf 8389599349) (lf 8389599349))) (node (node (lf 106113677910169) (lf 878296496611885096) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723839311931) (lf 9298113862040845713436) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053717661) (lf 87970325725196) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719037) (lf 1153043558988234832) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 221195) (lf 3195163) (lf 221195) (lf 221195)) (node (lf 10920940896786848227364) (lf 1144031966183538774) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 141300197744817) (lf 9298276001523035996206) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099005867797004452) (lf 8560009910810986151962) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 10671546515) (lf 3178841) (lf 10671546515) (lf 10671546515)) (node (lf 16040452239) (lf 1135009370343440442) (lf 16040452239) (lf 16040452239)) (node (lf 1695939) (lf 9396215820) (lf 1695939) (lf 1695939)) (node (lf 8523735143) (lf 9445624766435030515744) (lf 8523735143) (lf 8523735143))) (node (node (lf 18144022454287) (lf 107215269789760) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564851) (lf 6641602571436743295004) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 122053777408080) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 12617121852) (lf 16980549813) (lf 16980549813))) (node (node (lf 8265006124671624773784) (lf 878307491996762156) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 68723570745373) (lf 9372080982320913285148) (lf 68723570745373) (lf 68723570745373)) (node (lf 105785658223678075989245982) (lf 8560172032700990390284) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 141304358887647) (lf 130856782774366) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 286727) (lf 70927023611969) (lf 286727) (lf 286727)) (node (lf 88253503491431971867082756) (lf 963877534721294388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103915996946589) (lf 7822257249148155150376) (lf 103915996946589) (lf 103915996946589)) (node (lf 53332689952801) (lf 8781650055176219508748) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 783713206245908614) (lf 3522863) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12550774947) (lf 810733704497758236) (lf 12550774947) (lf 12550774947)) (node (lf 1614019) (lf 9372062987713613070400) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266394278) (lf 891797393983979546) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 85232590957988797898440714) (lf 3359079) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 97318524493969) (lf 1117018061578109028) (lf 97318524493969) (lf 97318524493969)) (node (lf 6375989263) (lf 1112492472791433248) (lf 6375989263) (lf 6375989263)) (node (lf 7449747505) (lf 103365099356196) (lf 7449747505) (lf 7449747505))) (node (node (lf 122606218076311) (lf 963877532842246168) (lf 122606218076311) (lf 122606218076311)) (node (lf 94300641436780481642561560) (lf 6862999529118679597084) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 14967087323) (lf 16577790056) (lf 14967087323) (lf 14967087323)) (node (lf 1121531563521933496) (lf 8781650085962545086532) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1543626759) (lf 141304358772929) (lf 1543626759) (lf 1543626759)) (node (lf 1026915284316102818) (lf 954870336271843392) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 4228243487) (lf 9150611973642008690728) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095008) (lf 7231862345302922264590) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 1204243) (lf 3178813) (lf 1204243) (lf 1204243)) (node (lf 11879686309) (lf 1008893187614048286) (lf 11879686309) (lf 11879686309)) (node (lf 1630279) (lf 9298185950421209350228) (lf 1630279) (lf 1630279)) (node (lf 128108608659657) (lf 130852219371546) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 51131384569883) (lf 3375481) (lf 51131384569883) (lf 51131384569883)) (node (lf 1482931) (lf 7896161310237346398232) (lf 1482931) (lf 1482931)) (node (lf 14430134419) (lf 12013928496) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 8560289139485441769508) (lf 2007251) (lf 2007251))) (node (node (lf 53328528793625) (lf 1135014318951071772) (lf 53328528793625) (lf 53328528793625)) (node (lf 105016045559963) (lf 9150449837458353291292) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839492374438441861148) (lf 693631313797922828) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9372081034554964132026) (lf 8781650087062056714310) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 13490266247) (lf 3244301) (lf 13490266247) (lf 13490266247)) (node (lf 15503515783) (lf 963886881576763476) (lf 15503515783) (lf 15503515783)) (node (lf 70922862567473) (lf 1026930677746794540) (lf 70922862567473) (lf 70922862567473)) (node (lf 57731139018789) (lf 8560280120191559106574) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14295670937) (lf 3211591) (lf 14295670937) (lf 14295670937)) (node (lf 12819243183) (lf 1116987275252531244) (lf 12819243183) (lf 12819243183)) (node (lf 15638012103) (lf 806229005090111500) (lf 15638012103) (lf 15638012103)) (node (lf 7449960547) (lf 7305793446681575456800) (lf 7449960547) (lf 7449960547))) (node (node (lf 12684894365) (lf 3408255) (lf 12684894365) (lf 12684894365)) (node (lf 16443220149) (lf 6420223628153316507676) (lf 16443220149) (lf 16443220149)) (node (lf 1098999269653364932) (lf 1153029268759904324) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389566565) (lf 120958090969136) (lf 8389566565) (lf 8389566565))) (node (node (lf 123708011454623) (lf 109964250382376) (lf 123708011454623) (lf 123708011454623)) (node (lf 33539064438813) (lf 9371909845535072895004) (lf 33539064438813) (lf 33539064438813)) (node (lf 9298167940976811344028) (lf 90169349013516) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1153060609606975676) (lf 17180917840) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1206988891270258698) (lf 3211553) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11879653543) (lf 1144037463741677664) (lf 11879653543) (lf 11879653543)) (node (lf 106115557105825) (lf 954873084648259642) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099005867796758692) (lf 738675006653104154) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 14429642887) (lf 3195229) (lf 14429642887) (lf 14429642887)) (node (lf 1450033) (lf 126457260146790) (lf 1450033) (lf 1450033)) (node (lf 1925315) (lf 846775145766289422) (lf 1925315) (lf 1925315)) (node (lf 69826438324271) (lf 1071944679627030560) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 34636831121423) (lf 123158389719136) (lf 34636831121423) (lf 34636831121423)) (node (lf 1564823) (lf 7822194192156302082076) (lf 1564823) (lf 1564823)) (node (lf 8120967255) (lf 1466448) (lf 8120967255) (lf 8120967255)) (node (lf 991351) (lf 127555966140476) (lf 991351) (lf 991351))) (node (node (lf 1335331) (lf 1116999921515298860) (lf 1335331) (lf 1335331)) (node (lf 106115557187765) (lf 8265006123018195828766) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202833862815) (lf 891789697402585100) (lf 140202833862815) (lf 140202833862815)) (node (lf 140204578693311) (lf 140753461313646) (lf 140204578693311) (lf 140204578693311))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658067553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414894044227608580) (lf 1116999922052169780) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7084401006900703232156) (lf 1008916278968844328) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010313297) (lf 130851279847436) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 927837191354310790) (lf 3424565) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 15772016803) (lf 954848892573876252) (lf 15772016803) (lf 15772016803)) (node (lf 1613893) (lf 1008923977697722454) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 990876586591518746) (lf 1908841) (lf 1908841))) (node (node (lf 120409073901723) (lf 3391851) (lf 120409073901723) (lf 120409073901723)) (node (lf 106114751766673) (lf 1144050654458658936) (lf 106114751766673) (lf 106114751766673)) (node (lf 13893165199) (lf 1112516662047604768) (lf 13893165199) (lf 13893165199)) (node (lf 8657707057) (lf 107763145932836) (lf 8657707057) (lf 8657707057))) (node (node (lf 122606218043535) (lf 1116999920173121560) (lf 122606218043535) (lf 122606218043535)) (node (lf 16711622837) (lf 7084387479601361141788) (lf 16711622837) (lf 16711622837)) (node (lf 14967070931) (lf 16577839214) (lf 14967070931) (lf 14967070931)) (node (lf 8389615723) (lf 9445777908613570691140) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1237127) (lf 141303956119745) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 1035935129564659776) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 8264925065921484406828) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 8781388847497343172622) (lf 6913040483) (lf 6913040483))) (node (node (lf 1728659) (lf 3375425) (lf 1728659) (lf 1728659)) (node (lf 11611185293) (lf 1008898685172187176) (lf 11611185293) (lf 11611185293)) (node (lf 98531217821735768159698950) (lf 9372062998708729348180) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608430249) (lf 90170691190816) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 51131384569869) (lf 3473785) (lf 51131384569869) (lf 51131384569869)) (node (lf 1482805) (lf 9150548914451132366872) (lf 1482805) (lf 1482805)) (node (lf 6241820755) (lf 12616958003) (lf 6241820755) (lf 6241820755)) (node (lf 2023635) (lf 130852890460196) (lf 2023635) (lf 2023635))) (node (node (lf 10625612834976808796184) (lf 878300893987373086) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819325083) (lf 1008916278163537948) (lf 12819325083) (lf 12819325083)) (node (lf 139103322218715) (lf 8781343810401557757964) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020102025499227619388) (lf 9445804931310846591046) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 13490266265) (lf 3162383) (lf 13490266265) (lf 13490266265)) (node (lf 57727112241189) (lf 1117009268907638868) (lf 57727112241189) (lf 57727112241189)) (node (lf 96718788228421268288241712) (lf 9298113870836938735660) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 128108474425541) (lf 8781650056275731136526) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 116560313385106) (lf 3162443) (lf 116560313385106) (lf 116560313385106)) (node (lf 131403519221927) (lf 1008901983707070510) (lf 131403519221927) (lf 131403519221927)) (node (lf 876623) (lf 882803942651101196) (lf 876623) (lf 876623)) (node (lf 16846282987) (lf 8560172043696106668064) (lf 16846282987) (lf 16846282987))) (node (node (lf 121508719763613) (lf 107212585435160) (lf 121508719763613) (lf 121508719763613)) (node (lf 417831) (lf 7822176177757792567324) (lf 417831) (lf 417831)) (node (lf 5839052823) (lf 1112516664597741638) (lf 5839052823) (lf 5839052823)) (node (lf 7852564533) (lf 127555160834096) (lf 7852564533) (lf 7852564533))) (node (node (lf 123705863938193) (lf 1026927928699289640) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738221977629) (lf 9371954881531346681884) (lf 35738221977629) (lf 35738221977629)) (node (lf 1826911) (lf 96766418878476) (lf 1826911) (lf 1826911)) (node (lf 1153060609204125884) (lf 9445732885811436437596) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 94568470151309) (lf 3227941) (lf 94568470151309) (lf 94568470151309)) (node (lf 128104984289445) (lf 1144039662764933220) (lf 128104984289445) (lf 128104984289445)) (node (lf 141300197695665) (lf 9298113878533520130106) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731273252903) (lf 96767358402586) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1253527) (lf 3162463) (lf 1253527) (lf 1253527)) (node (lf 35737416622121) (lf 1008922874427998292) (lf 35737416622121) (lf 35737416622121)) (node (lf 13758931085) (lf 9529876494) (lf 13758931085) (lf 13758931085)) (node (lf 140203773255855) (lf 120957017227296) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 52231030431771) (lf 138551552508028) (lf 52231030431771) (lf 52231030431771)) (node (lf 2023575) (lf 9371720694350722990108) (lf 2023575) (lf 2023575)) (node (lf 6510256153) (lf 135805658841168) (lf 6510256153) (lf 6510256153)) (node (lf 2040055) (lf 8191246189211708604484) (lf 2040055) (lf 2040055))) (node (node (lf 15235063971) (lf 878307492130979886) (lf 15235063971) (lf 15235063971)) (node (lf 103916399665325) (lf 9298167906335885885470) (lf 103916399665325) (lf 103916399665325)) (node (lf 8265145767599913156766) (lf 9445624755439914237964) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445881521099733975230)))) (node (node (node (node (lf 1335443) (lf 8658034753) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 109964250529850) (lf 99517413499043) (lf 99517413499043)) (node (lf 1564735) (lf 1135017068535447592) (lf 1564735) (lf 1564735)) (node (lf 6510223393) (lf 7305604285601620901902) (lf 6510223393) (lf 6510223393))) (node (node (lf 10805715087) (lf 3408183) (lf 10805715087) (lf 10805715087)) (node (lf 128655344124076) (lf 1035913685866692636) (lf 128655344124076) (lf 128655344124076)) (node (lf 11953940565910645915652) (lf 1135030264822464608) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121032807) (lf 1071941381092147226) (lf 8121032807) (lf 8121032807))) (node (node (lf 981886983818403986) (lf 3441009) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 797232803100295312) (lf 9150287705672744402968) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1071978770998018190) (lf 1112510065246175268) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1657395038596497456) (lf 108862657576996) (lf 1657395038596497456) (lf 1657395038596497456))) (node (node (lf 8191210140627843104918) (lf 878297595318222876) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12416524441) (lf 8264979100320919928860) (lf 12416524441) (lf 12416524441)) (node (lf 16846119067) (lf 8559928838321111941132) (lf 16846119067) (lf 16846119067)) (node (lf 16980599019) (lf 999907975236288582) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11208351879) (lf 1157564758855778496) (lf 11208351879) (lf 11208351879)) (node (lf 11342766243) (lf 116561655914580) (lf 11342766243) (lf 11342766243)) (node (lf 12819325087) (lf 7084387488397454164012) (lf 12819325087) (lf 12819325087)) (node (lf 15504023779) (lf 8191237152325639897102) (lf 15504023779) (lf 15504023779))) (node (node (lf 10537345171) (lf 3547567) (lf 10537345171) (lf 10537345171)) (node (lf 103915728511117) (lf 783720902826508332) (lf 103915728511117) (lf 103915728511117)) (node (lf 127008023044231) (lf 9372081014206750490710) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835670185) (lf 792721500716531744) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 121506840682651) (lf 3375485) (lf 121506840682651) (lf 121506840682651)) (node (lf 93091568025198314593337380) (lf 900806797361922076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7852433477) (lf 891820490371940420) (lf 7852433477) (lf 7852433477)) (node (lf 1859795) (lf 7305793455477668479024) (lf 1859795) (lf 1859795))) (node (node (lf 10625756967207516209176) (lf 1008913529518686238) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1548349) (lf 1144024266984898588) (lf 1548349) (lf 1548349)) (node (lf 139103322218709) (lf 720652911562194956) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224768221) (lf 1153042459476590672) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 109962438312070) (lf 3293455) (lf 109962438312070) (lf 109962438312070)) (node (lf 89464347826477860678582308) (lf 1026938375871692886) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115691421873) (lf 8265006131814288850990) (lf 106115691421873) (lf 106115691421873)) (node (lf 134705812644005) (lf 6936696432321592819738) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10268893331) (lf 3244369) (lf 10268893331) (lf 10268893331)) (node (lf 11745419407) (lf 1135006071808557108) (lf 11745419407) (lf 11745419407)) (node (lf 1695949) (lf 999897532962947084) (lf 1695949) (lf 1695949)) (node (lf 1957999) (lf 891800692518862880) (lf 1957999) (lf 1957999))) (node (node (lf 121508719730829) (lf 107213927612460) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564857) (lf 9150341751067296202780) (lf 1564857) (lf 1564857)) (node (lf 1108007568553951430) (lf 1153057307581481030) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114389) (lf 8560172059089269456956) (lf 16712114389) (lf 16712114389))) (node (node (lf 123708011454617) (lf 1144021519011135528) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723839311901) (lf 9150620974244193681436) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825364418591) (lf 103363488743436) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457138711701987074490430) (lf 140752253354076) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1171471) (lf 3424553) (lf 1171471) (lf 1171471)) (node (lf 12416589993) (lf 1135043458626453624) (lf 12416589993) (lf 12416589993)) (node (lf 9445602264933595545776) (lf 963880284305670208) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108608643239) (lf 103364428267546) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1515673) (lf 3318163) (lf 1515673) (lf 1515673)) (node (lf 3288703017) (lf 1008923973939626070) (lf 3288703017) (lf 3288703017)) (node (lf 5436465223) (lf 891811142845382682) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712696787118) (lf 130852622024736) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 105014166282395) (lf 878294296514854936) (lf 105014166282395) (lf 105014166282395)) (node (lf 3825639465) (lf 7822203199355556839452) (lf 3825639465) (lf 3825639465)) (node (lf 1549291054145634328) (lf 16577691740) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2039929) (lf 999906875724660804) (lf 2039929) (lf 2039929))) (node (node (lf 1351717) (lf 1026927929101942830) (lf 1351717) (lf 1351717)) (node (lf 139100906021037) (lf 7822194198753371848744) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371950412022486253726) (lf 9395896332) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023841401))))) (node (node (node (node (node (lf 548869) (lf 70927023808577) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 878304193998700596) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557073053) (lf 900818892795314216) (lf 106115557073053) (lf 106115557073053)) (node (lf 6510338129) (lf 9445723834631716569100) (lf 6510338129) (lf 6510338129))) (node (node (lf 81605370723245044522893318) (lf 3440943) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11745468579) (lf 756690508969213980) (lf 11745468579) (lf 11745468579)) (node (lf 565315) (lf 9298167925027583557696) (lf 565315) (lf 565315)) (node (lf 131407143526567) (lf 107762474844186) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 85231410240267290920763402) (lf 3424613) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106114751783085) (lf 1117015862554853472) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731143) (lf 1112516661644951578) (lf 7449731143) (lf 7449731143)) (node (lf 7449944113) (lf 792723699739787300) (lf 7449944113) (lf 7449944113))) (node (node (lf 122606352326799) (lf 878307490654584856) (lf 122606352326799) (lf 122606352326799)) (node (lf 8120705081) (lf 9150368772665060474908) (lf 8120705081) (lf 8120705081)) (node (lf 8255168603) (lf 1112519964743286878) (lf 8255168603) (lf 8255168603)) (node (lf 1153058410315284712) (lf 9445723865418042146884) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 4630618117) (lf 141304359002305) (lf 4630618117) (lf 4630618117)) (node (lf 125906229469349) (lf 1135014320964337722) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228341807) (lf 8265105207707556298792) (lf 4228341807) (lf 4228341807)) (node (lf 141302345490593) (lf 87970459942926) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 97317584773261) (lf 3391803) (lf 97317584773261) (lf 97317584773261)) (node (lf 26941055082509) (lf 837756401773658142) (lf 26941055082509) (lf 26941055082509)) (node (lf 1026932878649893058) (lf 9150548947436481200212) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 66527500738601) (lf 8560289133987883630618) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 51129505521691) (lf 3473779) (lf 51129505521691) (lf 51129505521691)) (node (lf 483379) (lf 963880281621315608) (lf 483379) (lf 483379)) (node (lf 14698586323) (lf 135801497845808) (lf 14698586323) (lf 14698586323)) (node (lf 2023669) (lf 11006509092) (lf 2023669) (lf 2023669))) (node (node (lf 18144022470681) (lf 963877533110681628) (lf 18144022470681) (lf 18144022470681)) (node (lf 94905178124558541550665754) (lf 900825489059872796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 6936669403027247153164) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816699) (lf 9445723866517553774662) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13490069639) (lf 3383707) (lf 13490069639) (lf 13490069639)) (node (lf 15503515811) (lf 136352865214584) (lf 15503515811) (lf 15503515811)) (node (lf 9371810785588751483038) (lf 9298023798844391161900) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 8634112179769926238370) (lf 108861181181966) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14295670931) (lf 3293509) (lf 14295670931) (lf 14295670931)) (node (lf 61026184060943) (lf 963864887921655852) (lf 61026184060943) (lf 61026184060943)) (node (lf 8486466157489704943750) (lf 9298276032309361573990) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020816129196200) (lf 8117414157129253093408) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 121506572230797) (lf 3539325) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416622757) (lf 9150296715071022415900) (lf 12416622757) (lf 12416622757)) (node (lf 14832804037) (lf 16577495108) (lf 14832804037) (lf 14832804037)) (node (lf 8121131109) (lf 11811815472) (lf 8121131109) (lf 8121131109))) (node (node (lf 123705863954585) (lf 878300894658461736) (lf 123705863954585) (lf 123705863954585)) (node (lf 33539064504365) (lf 9371900838335818137628) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053652125) (lf 8781370831999322030092) (lf 139103053652125) (lf 139103053652125)) (node (lf 141304224522429) (lf 15570108496) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1155085) (lf 3277083) (lf 1155085) (lf 1155085)) (node (lf 97318121824421) (lf 1026943873429831776) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197744801) (lf 7084387492795500675124) (lf 141300197744801) (lf 141300197744801)) (node (lf 1044961022799544484) (lf 87971265249306) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 14429642899) (lf 3211609) (lf 14429642899) (lf 14429642899)) (node (lf 131403384938639) (lf 1008911879311720512) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794255) (lf 16577036300) (lf 1794255) (lf 1794255)) (node (lf 7449927727) (lf 999887084515360800) (lf 7449927727) (lf 7449927727))) (node (node (lf 34636831121435) (lf 13423370384) (lf 34636831121435) (lf 34636831121435)) (node (lf 1466535) (lf 6862963500321660567580) (lf 1466535) (lf 1466535)) (node (lf 6510272597) (lf 135804584968272) (lf 6510272597) (lf 6510272597)) (node (lf 16443547861) (lf 8560280145480326545468) (lf 16443547861) (lf 16443547861))) (node (node (lf 8265006124671624773776) (lf 109964250415148) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 95507501207548606221221916) (lf 900812295054360606) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 123710025195679) (lf 107761535320076) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304358887615) (lf 140752387571806) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 548871) (lf 8658067577) (lf 548871) (lf 548871)) (node (lf 88255274414894044227608610) (lf 1008913530995081268) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139100905971885) (lf 9297996775047603634216) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510321745) (lf 9445732841830971326476) (lf 6510321745) (lf 6510321745))) (node (node (lf 927828394321764486) (lf 3309873) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 15772000419) (lf 837755302262030364) (lf 15772000419) (lf 15772000419)) (node (lf 1630403) (lf 9372081002112122585152) (lf 1630403) (lf 1630403)) (node (lf 9076843046387410583718) (lf 8560181047596826542106) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 85232590957989897410068490) (lf 3408231) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106114751783057) (lf 1117019161089736806) (lf 106114751783057) (lf 106114751783057)) (node (lf 7449731087) (lf 98417028759584) (lf 7449731087) (lf 7449731087)) (node (lf 8657903697) (lf 7305793448880598712356) (lf 8657903697) (lf 8657903697))) (node (node (lf 105014032031887) (lf 1008913529116033048) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953526453) (lf 7084360458003596869660) (lf 12953526453) (lf 12953526453)) (node (lf 14832853203) (lf 1112519965414375528) (lf 14832853203) (lf 14832853203)) (node (lf 1153058410315186360) (lf 9445732872617296904260) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 4764852231) (lf 141304224751841) (lf 4764852231) (lf 4764852231)) (node (lf 1026919682362613922) (lf 963877535526600768) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8523341871) (lf 9150620980841263448104) (lf 8523341871) (lf 8523341871)) (node (lf 140752589668512) (lf 8117306060842591354894) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 10109185075051814371347) (lf 3195197) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 12685025453) (lf 1116979578671136798) (lf 12685025453) (lf 12685025453)) (node (lf 12027736550504854511682) (lf 9150621005030519259220) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 128108608659625) (lf 140747824168986) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 33537319477261) (lf 3408249) (lf 33537319477261) (lf 33537319477261)) (node (lf 1532083) (lf 8265096191712208519192) (lf 1532083) (lf 1532083)) (node (lf 14698569875) (lf 16577331248) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 122056797306916) (lf 2007219) (lf 2007219))) (node (node (lf 53330676293663) (lf 1144021518205829148) (lf 53330676293663) (lf 53330676293663)) (node (lf 12685107355) (lf 9298023790048298139676) (lf 12685107355) (lf 12685107355)) (node (lf 12839492372788973043740) (lf 8117261023746805940236) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2072701) (lf 127556637229126) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11342651537) (lf 3260685) (lf 11342651537) (lf 11342651537)) (node (lf 8486285992611741450374) (lf 1008922877850550356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 70922862567457) (lf 1117002670294368300) (lf 70922862567457) (lf 70922862567457)) (node (lf 64328208785445) (lf 120955809267726) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 14295670941) (lf 3227975) (lf 14295670941) (lf 14295670941)) (node (lf 11879702671) (lf 1135001673762045996) (lf 11879702671) (lf 11879702671)) (node (lf 15638012101) (lf 1112473779751305228) (lf 15638012101) (lf 15638012101)) (node (lf 8255299691) (lf 882793493264105504) (lf 8255299691) (lf 8255299691))) (node (node (lf 14832378013) (lf 3441023) (lf 14832378013) (lf 14832378013)) (node (lf 16443154597) (lf 6862945485923151052828) (lf 16443154597) (lf 16443154597)) (node (lf 1761367) (lf 1153057307447263300) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 8781641067768174051376) (lf 8389566549) (lf 8389566549))) (node (node (lf 106113677893785) (lf 954870334661230632) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570860077) (lf 8412724189696705167388) (lf 68723570860077) (lf 68723570860077)) (node (lf 9298167940976811278492) (lf 9445471633052583362572) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445872513900345000124) (lf 1153052355081388112) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9887652997285959254020) (lf 3277089) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 128104984289447) (lf 1035953271707844708) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197728433) (lf 1008916280176803898) (lf 141300197728433) (lf 141300197728433)) (node (lf 1892455) (lf 90170288537626) (lf 1892455) (lf 1892455))) (node (node (lf 7895918115861830975622) (lf 3244381) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 26941189365801) (lf 136352864796792) (lf 26941189365801) (lf 26941189365801)) (node (lf 1925339) (lf 1112492471583473678) (lf 1925339) (lf 1925339)) (node (lf 69826438291503) (lf 1153009474127659040) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 52229017165839) (lf 125357412974692) (lf 52229017165839) (lf 52229017165839)) (node (lf 2023615) (lf 8264916049926136627228) (lf 2023615) (lf 2023615)) (node (lf 6510272537) (lf 974928) (lf 6510272537) (lf 6510272537)) (node (lf 1040503) (lf 130854501072956) (lf 1040503) (lf 1040503))) (node (node (lf 6644080675) (lf 1135014320024813612) (lf 6644080675) (lf 6644080675)) (node (lf 106115557187757) (lf 1008916278297755678) (lf 106115557187757) (lf 106115557187757)) (node (lf 122610245099679) (lf 8560181039900245147660) (lf 122610245099679) (lf 122610245099679)) (lf 140203773386943)))) (node (node (node (node (lf 1204359) (lf 8658067521) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 1135014320561684532) (lf 95119098552483) (lf 95119098552483)) (node (lf 9298023808194401697948) (lf 1026930677478359080) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332555735073) (lf 140746884644876) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 9731956877) (lf 3473717) (lf 9731956877) (lf 9731956877)) (node (lf 15772115119) (lf 963856091828633628) (lf 15772115119) (lf 15772115119)) (node (lf 1459221260487139394) (lf 1117010368754810966) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7047274597) (lf 999883785980477466) (lf 7047274597) (lf 7047274597))) (node (node (lf 837756402579759250) (lf 3441003) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106114751733905) (lf 6198808653873847435288) (lf 106114751733905) (lf 106114751733905)) (node (lf 16040845519) (lf 12013797408) (lf 16040845519) (lf 16040845519)) (node (lf 1657395038999347280) (lf 8781532974780047196196) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 122608365592719) (lf 1135014318682636312) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953526441) (lf 900822190524940316) (lf 12953526441) (lf 12953526441)) (node (lf 16846151899) (lf 17181335680) (lf 16846151899) (lf 16846151899)) (node (lf 8389615675) (lf 130855037943876) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1368199) (lf 1157564759124410592) (lf 1368199) (lf 1368199)) (node (lf 3154452519) (lf 1116999922857476160) (lf 3154452519) (lf 3154452519)) (node (lf 12953575583) (lf 6862999537914772619308) (lf 12953575583) (lf 12953575583)) (node (lf 7181475939) (lf 7305703364793423233038) (lf 7181475939) (lf 7181475939))) (node (node (lf 10403111059) (lf 3408193) (lf 10403111059) (lf 10403111059)) (node (lf 12684992653) (lf 1026913083681701928) (lf 12684992653) (lf 12684992653)) (node (lf 127007486189767) (lf 9372081013107238862932) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835899593) (lf 8781388857392947822624) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10805813403) (lf 3539321) (lf 10805813403) (lf 10805813403)) (node (lf 33538930286629) (lf 9150593950447406153752) (lf 33538930286629) (lf 33538930286629)) (node (lf 5704933445) (lf 12617932860) (lf 5704933445) (lf 5704933445)) (node (lf 2056419) (lf 140748495257636) (lf 2056419) (lf 2056419))) (node (node (lf 10625756950164884652056) (lf 878307491057238046) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 16845889723) (lf 1026930676673052700) (lf 16845889723) (lf 16845889723)) (node (lf 139103053766869) (lf 9445426597056309575692) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672658288700) (lf 999920069864292432) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 92369178460294) (lf 3211535) (lf 92369178460294) (lf 92369178460294)) (node (lf 31339370061861) (lf 1135023667417153620) (lf 31339370061861) (lf 31339370061861)) (node (lf 96718788228421268288241696) (lf 9371900847131911159852) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 128108474425509) (lf 127552879132686) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 116560313417874) (lf 3195211) (lf 116560313417874) (lf 116560313417874)) (node (lf 105015240155279) (lf 837768496401563700) (lf 105015240155279) (lf 105015240155279)) (node (lf 647179) (lf 135799081926668) (lf 647179) (lf 647179)) (node (lf 1958123) (lf 107762877497376) (lf 1958123) (lf 1958123))) (node (node (lf 12684861581) (lf 107212853870620) (lf 12684861581) (lf 12684861581)) (node (lf 516135) (lf 8264898035527627112476) (lf 516135) (lf 516135)) (node (lf 122609976631495) (lf 13289021510) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852433461) (lf 130853695766576) (lf 7852433461) (lf 7852433461))) (node (node (lf 123708011454621) (lf 1035935127954047016) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311925) (lf 9150611967044938924060) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825498701911) (lf 7231970430594467725324) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089087) (lf 127558113624156) (lf 2089087) (lf 2089087)))) (node (node (node (lf 112160656195725) (lf 3309861) (lf 112160656195725) (lf 112160656195725)) (node (lf 12416524453) (lf 1117019164512288870) (lf 12416524453) (lf 12416524453)) (node (lf 141300197695649) (lf 9298194943326812946490) (lf 141300197695649) (lf 141300197695649)) (node (lf 108203214782563847118798886) (lf 7231970438291049119770) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10805780631) (lf 3211615) (lf 10805780631) (lf 10805780631)) (node (lf 3288719401) (lf 1035944472192270420) (lf 3288719401) (lf 3288719401)) (node (lf 14832738445) (lf 12013649934) (lf 14832738445) (lf 14832738445)) (node (lf 1144045712696983758) (lf 8560289137286418513952) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 86441664369572614550798358) (lf 139651064135806) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9076653869361316282518) (lf 6862972507520915324956) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8120868889) (lf 1112516666074136668) (lf 8120868889) (lf 8120868889)) (node (lf 2089207) (lf 108864805060676) (lf 2089207) (lf 2089207))) (node (node (lf 1368227) (lf 109964250431534) (lf 1368227) (lf 1368227)) (node (lf 103916399665309) (lf 9371954882630858309662) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371954918371161194654) (lf 990868890010124300) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445881518900173848766)))) (node (node (node (node (lf 1597587) (lf 70926620958785) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 963877535123947578) (lf 125905692565667) (lf 125905692565667)) (node (lf 4362592315) (lf 8486457129393218813992) (lf 4362592315) (lf 4362592315)) (node (lf 8657838113) (lf 8559982882616152113166) (lf 8657838113) (lf 8657838113))) (node (node (lf 11879456911) (lf 3424567) (lf 11879456911) (lf 11879456911)) (node (lf 128655344107682) (lf 1116978479159509020) (lf 128655344107682) (lf 128655344107682)) (node (lf 117111747322053) (lf 1035953272043389028) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274537) (lf 1153006175592775706) (lf 7047274537) (lf 7047274537))) (node (node (lf 981886983952621714) (lf 3457393) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 864788446912544912) (lf 7084306412609045069848) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223439) (lf 12013830180) (lf 6510223439) (lf 6510223439)) (node (lf 1007733) (lf 8781541981979301953572) (lf 1007733) (lf 1007733))) (node (node (lf 8191210140627843104910) (lf 878300893853155356) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16711622825) (lf 8412553052910864777244) (lf 16711622825) (lf 16711622825)) (node (lf 1810525) (lf 78074720927756) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 13288210502) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13355835527) (lf 1157563659344150720) (lf 13355835527) (lf 13355835527)) (node (lf 11745435815) (lf 117661167542358) (lf 11745435815) (lf 11745435815)) (node (lf 17114325179) (lf 7822257251347178405932) (lf 17114325179) (lf 17114325179)) (node (lf 15772459235) (lf 8560172033800502018062) (lf 15772459235) (lf 15772459235))) (node (node (lf 12147957907) (lf 3178821) (lf 12147957907) (lf 12147957907)) (node (lf 103915460010125) (lf 837764098355052588) (lf 103915460010125) (lf 103915460010125)) (node (lf 8486466157489772093634) (lf 9298185957018279116896) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117020816129425608) (lf 8117360113933724549152) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10537361549) (lf 3391869) (lf 10537361549) (lf 10537361549)) (node (lf 11363716799950966136882) (lf 7822131141761518780444) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 121510330785989) (lf 999906881429028932) (lf 121510330785989) (lf 121510330785989)) (node (lf 1728691) (lf 8560172052492199690288) (lf 1728691) (lf 1728691))) (node (node (lf 88521357631641) (lf 1116999920575774750) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738222026805) (lf 8265096193911231774748) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890928797) (lf 8117288045344570212364) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224768189) (lf 1044957166320730192) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 109962438312080) (lf 3326223) (lf 109962438312080) (lf 109962438312080)) (node (lf 10920940892388331929636) (lf 1035945575126450262) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 106115691421857) (lf 9150539919346505515054) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108474179749) (lf 7231844337501482516506) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10671562903) (lf 3260753) (lf 10671562903) (lf 10671562903)) (node (lf 16040452263) (lf 954865385248292922) (lf 16040452263) (lf 16040452263)) (node (lf 1679555) (lf 1112516660705427468) (lf 1679555) (lf 1679555)) (node (lf 7449960551) (lf 8560181050895361425440) (lf 7449960551) (lf 7449960551))) (node (node (lf 8117414157133615939724) (lf 107214061830190) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515687) (lf 9297915703657241051164) (lf 1515687) (lf 1515687)) (node (lf 1108007568553951382) (lf 135804450734160) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114357) (lf 107764756545596) (lf 16712114357) (lf 16712114357))) (node (node (lf 123708011454609) (lf 878297596391964716) (lf 123708011454609) (lf 123708011454609)) (node (lf 33538661785629) (lf 9298194926834138529820) (lf 33538661785629) (lf 33538661785629)) (node (lf 105785658228184424664186958) (lf 7305793435686459179020) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358985967) (lf 127558247841886) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 9961448981879698046982) (lf 3457321) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 128105521225897) (lf 1144050657881211000) (lf 128105521225897) (lf 128105521225897)) (node (lf 9445602264933595545760) (lf 1008916280579457088) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407277777095) (lf 8781496940485470027802) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12416458905) (lf 3342687) (lf 12416458905) (lf 12416458905)) (node (lf 4362477613) (lf 1117010364996714582) (lf 4362477613) (lf 4362477613)) (node (lf 6376005711) (lf 98416626106394) (lf 6376005711) (lf 6376005711)) (node (lf 1144045712428351662) (lf 140748226822176) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 122606352326811) (lf 878296495538143256) (lf 122606352326811) (lf 122606352326811)) (node (lf 3825639449) (lf 7895990175650529263644) (lf 3825639449) (lf 3825639449)) (node (lf 12691900407449786155032) (lf 1112516666208354398) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 8658034793) (lf 13153992772) (lf 8658034793) (lf 8658034793))) (node (node (lf 55528088969251) (lf 1035935128356700206) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100906021021) (lf 7084333443002902364200) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843297) (lf 1071933684510752780) (lf 1843297) (lf 1843297)) (lf 8658083965))))))
set_option maxRecDepth 524288 in
private def p39699 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x151429f917aa32f151c8cac48d0955464e427886f0379429e3bd90a690c7218c49c88bea32307cc117518f89261b64278518b8db6462a8c6c1fb0045462e36c8740a313218c49c886aa30f188c27b858d22f1461601980970121460e1729132a303025c82a517f8066025c02d4871916621c28bed17b09e142963bd90a4a2f71b543698740a2f305642e75177889606e28bac2a1003202528b9d0e706ee1e1441f5171871e11ea8b7c34706ed45b68b58fa10a163e728b5c50109fe3eb28b4c1592279459e2cb86d509e1459600f84f0a2c7166408d516183f60a82878c62721e1457e3f785f8a2bb1f9437e515b8eb21f4a8acc62520cb13cc832515789261d028aac6d722a70ad4591515183e60a628a7c1f30455451e09c914700ed22be49d88aea29b0e6423d514b8a8e034a8a4c0fd06ed451e2708118a28b03e402c51438c1606e2895c1f3225545061548df0a27f22cc429513d856a01ea89dc7df0df921be48c886ea27300cc04b90dea26f1b5c89ac2a121ea0a72476c93b11d944ce36b86fca2631b5c150802109e144be1728092a25b1b5c278512b856a08aa894c033012944962c687e52249449e2c691258c4617e2891ce471ec60a8c1528f1d1f624486172911f8dae2c8a88ec033012e023a88dc48d09ea197c253511981661f5288bc033013a023a88ac3a322271b5c15051118166443e2cc8118a21b13dc04c815382a601da885c77b0eee17f2884c4e109ba441e3bd87770be544160f98022a20719fc37d510184ee017287fc15503d543f605090fb85b6024287cc3af023543de069840301a9219e48c8866a1eb07cc16050f383e60a82878c7e50bf143be3df87c50e8143b601c84cb098543ae15990e983e608b2873c46708ee0dda872c3330662008a871d0d520093bc6307861d1de1438633f84c90985437e1728090a1bb23f44474fd591c623cc29084d30b55182630490dd0c0e183c7ea50dd8c123ef43008fc48c13182430d86111f6d436e247900906ee130c262823d0a22008c296855ea1b30a0c07e805ca1af13cc2a384a4a1ab06040c28376a1a708e47f745fb89ea01ea2fbc5fb09ce17da868c4e909de17d2867c0e70abd226e3bb843f11351fd63bb87f4a19b1e4c3b787ff0dd21f62865c36106ba068a864c487004e148424c90c79182236a862c027218701ac860c521217f214c45988e2a17b0e540685091887211f2825c77520951e3e3ba878e929342444a450278eea409a45bc8b7067d42ee1d09026874f0c9c08183a6a1730c9c1d350b786c20d740cc50b592962522859c58902e60422858c36d090542be850806aa15b215c460c93b118142ae8068848a153121c851c027214601a2825c6bd2095429e07590a58a4a1582851c4992143214c45988c8a13f233c4958858917722ec45e8946912b24cc44a48a59296229284ec2430d1d426e0cf833e8f131dd435c8788a1331c543858fcaa12f10dc241509588861bea44cc0cd0b9521164228898867f0c9419f50938eee1e6c3f85091929624b2847d08904c521fe490887ea11b22e4498c9331261422e3cd87cca11321fc4908934833f224c497419b83360db40cf5087836e212c49d886ca10b1d943e75083908a22ea840c439090541fe7508e0302463bca83ec63d0cc541ee3ba875f072a1e2283cc63d0d1d22de45b88939282224a44dc7a70fe9211e423889b06b141de45c887d926621f2486c94b1219247e490891ea0eb1cec1bb50738f361d02838c32f0eee1e9c3a04351865a0d42837c797074b0c9c1d24b2383e60a6a590cb230ae62c82836c1f1049d1f562c981188fa31f5439487d0a0d71dec07185250abd41a63ba875b1661419e3ba9066a02f1d8c3e94b3388b20d6480b88b48cdb1dd459946678ef2091c322868c890b199c395866c890312141ae8480a0cf0e7c3ae878ca0cb053c2a385caa0c705fc830c0b30231417e3b38662a0bb20b421c87f4a0b7052c03b5059819601da82bc47508ca0dda461c92b1185415627b815900ed414e1cd878ea0a3230449d88e68987123c261504f8eea412a826c4f500f1412e1cf878ea0931ca439c854c966f0aec03c48899242222259ac2430d212cc61cf878c965f2cbc5988b350ace2cda823c3a10f1d2cce1d0878c965f2cb45998569165d2cb62b6857316594116125863d0d19410e3ad8786a083023c048805b00b203ac220839d201140fe2438849117e1264299806f0242174281ec2d10df540ee1c7847ea073213c81bc91911e140d62938740a06703e406850318052121c24d8213118f231c43bc8fd10ed40be1d6817d022d40b6017902b858e020a814c59909e121d6012887500d7018403550278eb21e2a041c0630105409601482590c9a0842811c2cf0121408600c901f8502016a80ec05b00b2406e1ce8284a0330e6424148cb9272232a80bc94b11354056139805aa02700bc041501184f6016a807c84910ab24e442a500d9272218a805c8651276215a43ac211109a24ac43a40bd817a008a804c77904860dda803c43f0f4e0eea802c51b0129400e27a84a6a003108c0d784589fff1ddc3798ffd84961a4a617c6970d4a30ba7fdc2430d193fe612186b509721a3a7fbc6970c6a194a7fac37b064a082c1e9833c9fe7038c2af426f84fe09bc1bb4ff186f60efc22a4fef8c6a19da10bc2170045) (ReplayFast.packedGroup 6 0x136a00ac93b002921ce49d88729207248448448fd9282248a44ec941113902be4a080ae91eb250449f48e992822412453c941114d220e4a588828c7723f431d438d91fa0e32458c8fd1161235e49588e8919f24ac467486192722182420c9391081235649c88f48e4b24a439248a3924a1c9244fc9270e491b4648b86d0913b2454368463b920618ea26dc8d709b5218646a84da871b228c1c64359913e0d62421c89d06b102be43080ae802b210c00a484190820052809c50900c6404a85dc7752175433621790cca13b1de484e50798a5a433a3c4c39f0f1141763bc9078a0a71ddc82e50478eea411a821c775208541163ba905296631dd45984ffd8ef2411259ac7791669131e24784c6897f123c25f47f18eee1fc23fcc7770ff11fce3bb87f28a631244298478d8eea1e323c3c7750f0d129624684a48fef1ddc3fb478b8eea1e2a347c7790d1d3fd63bc8ffc8d271de4349468b8ef21a2a3aac7551fe93fee3bc8ffa8d1b1de434646918ef21a42262c48f0989130624784c08c8f124c32344a9891a12a27fcc77b1ff13fce3bd8ff28abb1dec2ae45658ef615922afc77b0abd158e3bd8562895712342554e5d8a363972834c6b920d1400e2469002a3ef0284167817b012613a45914919807e145481148fb923223ea8fac01d051a04728f9c2ad164547c61bb80fb23df0d1c06851ed855a08b28f5c67b0e8147a613a822c895713cc2a286610955147e2c8851ea3cf09f4136817d02f20dda8dfc0a101f2474c13e826d21aa46fc0f051e58aa6136c25888d7127623328f1c4dd09ce172a8f0c2d306ed477e32a865b0e81474615682cf03e60a6459184e90db60eec04950fb8a3643ea8dfd0d50142118c1858377007602328d8c14f01f207aa8bcc0f922f146be2399186a35b1e8414f5187806a461a8d4c46305b20c820a9c0a302a5461e01b8376a2f3034c00b805682a713dc0a950d7891a435a8b6c13d0fa94586140805ea25f1b5c168829a89af135c7b284fd1ec5397601e82e7012137663b087d29b730e640684c4987220342574c18b06ed147e2c7874089af135c28f8ae90a0a3f02574c51f1f3d24063059176915b45b428285071f85147e27e84ff1f55135e27d851f030e22b48f084fd09ae024c28382e5189122b627d84d70a3e061c049890105ca36e228fc4d70a3e478427e8eeb115a04bc0998dfd20aa3eea456c51f23c213f42838c4909ae376445684fb230522b627e850718923bac22582ed090222b43e88ae8915b1fac8d78eeb08960bb424084fb0b1a44bc0b08191077622b427b91d09bb3147c8f084d71bb213ec27e8507230631226ecc4fd1cba3eec2c68507189246bc775844b05da120427d87eb225e06442f683bb22f247426dccdd91b71456e1418376a2474614763c2dd06ee0a0c8df4d7585860c0a450c359117a228226bc09d09ad147e27d89010a3e35d46ec4baf9076456c41e451f89f6147a480c4fb09fa147e6ba8db889af135c17684fb0a3e478427e85071dd6312422591af1f76397409984810fa2311c4808071175d39763d88fcc92031204480819102be2da48de90072305147e27d851f1aeb1f948c14865927621926b9c2b52241147e72e851e911f1b648b048538d921b1c31e86928a3f147c7cf484b85ca1bf228fc09709ae3e94770813308961c4c7d7851f00fa36e436e912309f637c401991ad10a2214c42588fd116624ec4478fd510da06f40dc853901e205847bb9129099e017416182510605135e04e84d6988b1e0c41f44d78b1a31148f084fd1dd6135c09081251ae6064474d4d73a0c23a6a26bc4d7188a478427e8507189213ec775844b05da120427b858d236122b68d784fb115a3a6a624d0991f9d311627d91df09ae36e427e85071aea35cc31184f70b1a13ec8c387c30f7a05648d444d7a3c613f477584d7025e37f226bc2ed23ca120476391e309fa46bc27d84d71dd637f47e6844b00da214442588fd127622c443691e71012205440d83e9074646f46238c49188a1fac3ac87cca3cf45dc0b08900a3cb3b1c27d91dea3c73b1c27d91e123bf1b5c8ef51e19f3e1c547d951df8fca44948eec08b0df93b1e6dc8e5d89fa37662838fca9b733e7c2808fb09b4f39746dc8da7024e376272ece5d024604c473c4e5d9d8e04ac72e51db9276212a253c48d094d401e197900691e323c448c88c4a3b31e943fa51d78c9208ba8eac2e106ed474e0198056a34f173c2e587a10ec6469a8e6c437239a06828e8d1bd15810eee197843d077536be219914c9b47368c0978125026636ba731c2e52009368e7318135025a368a731cdbf0252398a898c32f077522b689888aca39f0b9436b829aa39b0d8423d45618ef615828e5c86f0369472615a91c783e60a7a488c9331221471636b829ca3870d1c11551c18a4a1d028dfc0fd00ad46f616082e523771b5c879492392461c92456c4d709a622b28dcc7e5226546de09f80b301ad46d600c822ca3670064115517585ca1b5c8ba490185ca44a2434c90110d12ea62b88ba8a3631b5c0ac89a109e146be15182a522423c9a456c3e9021640344565131874644c28bcc4f70f5e45e28d6c4d700d946ae24684cf21ad46a62e591a78a8246968c78740a2630b9489851a38c2616aa8d0c5ab233f23b446d5111832244428cec5392151466e1b6847aa333)) (q (ReplayFast.packedGroup 6 0x4dc64789286a6df0e043b6536d8b9e172c3b1879d0e8110fe3d3843f0fe54dae21e811ca6d323542f053678a32064488e536591ea1ed29b1c54f0fca17f29b0d28726024d7e42f88f2a6bb1b6c278535b8ace12c29acc2b100f54d5e27a9355814a4d4e1588078a34714e48d153518996435a9a1c033013e47848209342a497151c8cb80d301ae1da4925534f8aa617829a6c19722514d2e02880d2a69302349a3c18b031e41049a2c377268703f48e9534181d6158a811c0332045414624c90510af9456e138915aa67f16149928605248b4034922533d8a16218299dc1230b1205a42f088f711f221944678109001612c28f0c08f23c202428eac2e705d20dda16ec2dd23a94ce62b581b6a66f06540cb8376a3c311048f053358066027c80a452d8a5a1582943c605250d408e04f9022a667050c998c0b3023915662ac8530a65f02d42ab8530a65b03c40db532b8442008a994c0ad02114c9e4558724a64b05a42c48108a64700ec01e8376a64313842ce859b263f48548ca52038a0e480a574c18f15d146262c28165021246240db531d8a864852433c58502ca219c084531b89124b8a98cc0fd230d4c5e0fb8376a62b00641175313908e21e413153118bfa17d4987c7e50c61222644482c8a61b05bc0db530ba60206dc984c86f10b5457e0a1915ea60f016402e827301554c1607a8376a607010c1bb53018a1a05bc04052ff805e14240b2812325fb02048078068a3db07cc8f652fba59201a297cc5170dae1bea97bc6d720514bd614d829f047e10ec17550a98a2642a2979c09920b54bc60518076a5df0a9c03552ed83f6191a959c75f25654bae9639012a2c302a48b052e9854643a2973c55325994b961cb8284a5c714e449c52e18a1a05cc04252df8166034410c8022a5bb03443b580d2a5b71e841dd52d9830e146488b52d7813a146c72e90d5222d4b5604e92d38066437e28d90dea5a30e441a852cf83ee008a87ec51b21f94b362838673095d4b2e01382a725894b26850849aa58f215c8ed806aa58b42bc93f52c381a2034c3b58350a58303e490052bf86760b0c33786fa91df233c47752bd81664ad295dc2e101294ae617282a0a56f136c47b527d8a0e49f295ac59d07720472950c50d25414ace1ca878aa56302d429852af86764ab684f9012a55716442c99130a55314cc92852a78b361d02952c90f11d2194a951c17b24594a860b98080a53f146c88e529d8a2e1bea0dfc09d006606fc0c281812537410402b529981524a5e07c926ca52b21240375293907e20f43fcc79b0ff14a4621f87a70ff1227e3298903113d4a3e047803b06ed4a36292855ea51702b408652898b0a0432943c5830b554a162ad80eea4a3160c9285283a27e01a2940d281093149f6326927ca503232c45f527f8c9a126a93ec49b0ce622fc465833aa4f710ec89852798bc249de47d88d0a4eb033c1185273a3b601a2938c2bb00e949be13d8056a4db132c01c8058a4d71f942f952698f560eea933c37724cb03940748022a4c72154040486790ce216c0405261814e48ea92fc01700b14976051905aa4b719fc25f50298a2e40a292cd131111d495e1618082a4ab1294929c7670cc9494630085aaa49f41ac260524da3922c8c16183a30106402c086524b87260d42924c8cb0961491e26e8076a48b23ac2d55243814e48da920d18700ad48fe0599146a47b0ad403a523b856201d291cc4f500ed48de158904ca46b0b4419051a783ea469a919c0170032461c918c347045e128406a41e988f202a40f4522f91fa243a916c13720c148ae0548281064148a638085f70cde153c2595227804e14e424c522583e2008a911c585021548862a18740a43f11e4190521d9156254a90dc0f9243314cc0695217826e457a90ac6590cc21d02909c599124948463ad86ab0c7a1992907c4cf095148363f2883aa4171f9c904c0f72081481e33784b2a40b00e4265805aa40719cc19d520184e6015a8ffc66f03ee093a8d7c463235d47f607c8056a32f13cc8cb51fb804e12628fcc4c921ad440e289910281f703cc07d8376a3ef144c26051a78cae19e4323519d81420b6c28d8092a30713a414d516b8a2a00fc04a515f8166034a89dc58f0b2219643a051258d02093a878c02f21c3154c25850d3858e404a867c173124242ce0058080a15319fc26150a3807e2412820c26d04fa0dda7f8c02f09613fbe28a803f011d2cb642488550105252e01c8941891e441249fc32f234d24ee019904092730184851493380c24672495c061215124a615691f6924f1b5489d49258a2e43c2491c51722bd248603290b2922f1dc486947dd8af22cb23c0c7711fdd19de3b886768933121c24c449d890e127224bc487092d126e243849a87530c9c1d4476d8eda1e023edc76f0fb51f663b787dc896b1dbc3ec44b3891212d2087c065021d041e0328106821b0194086410b80ca042a257c489095d0cee24484b282130194084408580c60212192c32506750cf6192833c86830c941a0407f80c601fa043c063010d02060318080896312242584915883e3fc2034c06100d101b6030806c80df018403748ad920e22b2484c51b2305241e27e916a920b144c87048bd8a2e4492455c8bd1155223645e888c910322f444048a39266228a1acc93306b122ce499890690bf22cc42f44db9276) (q (ReplayFast.packedGroup 6 0x306c34e8c18987b31343518c4e8ba713fc2e94c3796ce30dc1ea8c3ca1eb50ec87a4e45a8763752622c7c318893206238883e98ff39140b98e8e98fb31fc640856d18f95156803870081bb038406e8022a8a7401c37e5451a30e008aa27c14f0a8e035aa26c02700d5512e2818082956f1aa455b40e981f203a2a24c2df05c60ddaa23c155288b1f1c2e654438caa19e49765441829e1732074c14f01d1433e80688550a1a433aa1fc64925f7009c97d517581ce008a074c0e922ea03a4238809d03d5432e2a98c9498df13bc27385b78ef21ddc38040e98b2616dc07490cb18de49a2865c0e90b1a164c2db90cb09de0a7c00e81f318de4b0aa1dd3df1e760aac78453df85520a9c78650f59bba32961528dcc81d316342c985b7194a03a43e190f50b993296275843d051a49940d1428781ca008a074c5930b1a13ac9ef81a306ea03a40728ca5050e008a87ad0f50eba20fa87ac5930b1a138427581c908e2119c23c8077034603a407290f5004531be2c9858d09d611c43e3841b08321734196876b087a068c1ba80e901ca31ba595c441087a444a594c79327c21edc47a894c964f2c9c64b8b290ada2caa64bc5710ade326a593cc95164e15e464b53df86de1104652536f8a0602128c6c02f0a12021a597c68f27bd16de2db85cd0a922cba857c74b26dd402e498891c9ac7229449e4d518d521a7c6514cff804e42bc24c4cfd89de139c678c7790eee1bda5f7c04109852cbe0f28b2f17de16dc2c9859108e24f94233847709de139c41b86fb0eee0b7c678943b053e33f4323851f06660cb40684cfd83ca2fbc23b8467106e1ddc67e822919fe0ddc681c0b101a133fe19980d099fb0794238847902a60b02678cbef106e1ddc2c7858d09d641e42af836901da31be8c6851e97df13bc273882b0ded2cbe2db81e50b26164423893e508ee163c2c68779194a2cbc5f7855d0cfe1e325f7c1e508ee16dc2c9859108e24f943bc8ca5165e50dc161866f0b1a402c28f878d0cfe33f45f78d5119e2358c8098509005e154c42c88cf09652fbe5f786071b052fbe5da8bef020631ba67ecd0319fe33f42a98607192950de358878ca0171de46528b2f0cf21e3265dc855202532ae9708ca7a0162482652d113111e0cc428f4b2f8de620da2dbc1e509de139c2db87c31062209c37b94370fbb2cbc3ee8ca50ade15ac6554ca5994e15d465d47dd8aee1f742b88ca4a87b33dc8098d56a87713ac00e801901de0912a1cd18700b9305e60b86a50d52328260bcc1b0d46305aa1bc7790b1e16342af83690a3e1a142ae519d909201aa8bac5910b26138427584e705ca46748ba9269221a44da8bac1e527ca45d2931d263109150d60b085f4a86742cc0845039a07216aaa18c58309fe136aa17c127234550b60408001281150ae42691db1186236c24c85210a6617fc2e65429805e0cea2e9c6070a4117362e684e10ba5509e3078520a823476c42a941100d1509607480df00b1508e01393bea843016402d823f20353c6e236831e9e273c4c78d941f899624eaa0ec5050aa64ceaa0dc49911e216aaa0cc0f908c611b423992c3230e02c494d541781fa50561a280d0a53702a494d541390a22174035941180020202a07c4e309c20ebc08e940d803a0a7aa05c5390b51502630785390a42431c24c5407825650160138068a807016402d80df2081491e9239184a0ef0e0c83b540181664ffe1d7811ca7fb146c8c253fb8e521e2a598c6bd16614fe63cd85e920a5091601190e5048a0dda83bc26320ee11629fbc79d0f3e13c20e1c1c3011606829fac42f09694fce266803921514fc624684f309e14fbe834906709514fb641e883b0eb22cc29f5c6d723e54fa63cd88250f954f9e3cc90b8a7cb10cc89853e3807e145404853e18f2612d222bc801084a115a9efd3df1836306434c8c16a7bf4f7c35386a1193d4f7e651869b19414f762c6851709e147a60f9865f23d14f6e0008068a3a34ed4809519d859e1b5c28d90fd233a13c400c817b24d2444a494c92923a14f6615d807aa75b04c49d693b2a7af21fc44b536ba6d641829e9c25d27a6194a9d5c58d27554f567fb93d391d221ea9e8c4ef0b954f3e3b6908d08a94f36311926aa797056403d53c9a76a14829e3c54b24414f162cc93c3827e41829e0c65f04ea465415d8233019e01ea9dfc13100d149ae28b926aa0c704dc83153bd8eea1b029ddc16111794ee623c8322a76f498c46c53b590be238a9d9c6170a414ec634b8210a75f233c46e53ada17e01a29d5c5190be94ac6958917aa753161426d53a7a5ba1d029d2c48f0c8218f401184c50986144483c510181fa44029d1c6230b9d45f6247917ca7431a0c1bb539f8a22130a9cec85527054e6e00b805ca57b4af43a053998b3206829cbc0a524e14e5611480d8a727230424c5391a15a126a9bec76926f94ae636b92b8a71f250c3da538d8f4244c2463c8c70421030e01180c304614e2e8d188f109314e1604d82b127094e268f09387832a023a9c2c2cf00f20244271801905354d762cb935ca70700bc2848080a7034dc4001933ea6ff217c980537d84520d429a5d0d70a8e05649a59054a6f7184c0db5379a23a11048c253778a32065c88e53758bc2153c260517d8a2645f29b9c2c701094dc69b884989277145401c84c312761302815c50f2055) (ReplayFast.packedGroup 6 0x2a42368322ab73431c24d55b7899a1a4c95986c0a8e71874a3955b581be0682ad9c5030c3643228b6c1c722d956c621a82eaab5f236cad6c61d28b956ae32490e8ab5309ec02f55a78b061782ad2c6e90bc540be059902f08da04dca0083af055e13bcaaa829f082a0a740bc8019068a0912ad1c7690cc5568623682d1063d567e059914501f204dc054805d01a20e4496f8284ab3b0b44a51559b8a065022accc0f9242d425684a86f6ab2f05f423181e6ab2b130424780b30b261f5408e802301d610f4898824721b20ddaac9c63d0d5e3feaa0ac0fb2829539e05994e6ab231634ac7c6250b95563632f84a8ab17050c88c55898996129a85dc82f2175561e2c981490ba140be09d902ea413561c02c920900b5561e01b803501f6410402f5585855e0eac1668298ab07193497d55078c16154c28285e0a05b00bc2849507205956061d0878aaaff133c80f557d8a06509aabdc027281155e6010829aaaef0ac40528074aaeb14e49285573817e008a2dac5b509e155c627f86030a41559627f9564a2df48948b7556f89e2455e2489156aadb13dc9e581590166164c8db80d30ba21d941c982b506a11e1e3ae8786aad7537c80943bb8db60eea81ec6d72079418e2cc9062aad3232c87054838b5613fc81b9482aacf14349ba52698996129208ac11524d1231e463849aaacb183429054bf82de14343028583297d558e059811eaac3140c9d9555f8a6647ea92bd25705355576292855ca67b160c99e555b8066027c87d5559854e01ba985c16f2615555e0e2947a8dff10ac3cc83a5243a12d237cc6ff09d21be20cfd541033e42baaaac0b3022d489624780432449438628290e08deb1bc437a84f0a7d70b449f544578f26550c22b47b78f2e1eda6d3c74d0f2e1ed26d1cda31b4d554e11d86e70f0155461ed87b4aa9f1d1c353954d87121db2a94c42b2a5141be452906ea79f0e0c354874b103a4f3aaa5c75d166155263a286a90ed9551e11b825caa8b1d4419f554391761ed2aa0c74b067954fe1c7953d8eca0d42a9dc8310736409aa9cd0b527c154de3c987da88b7205c22d5535a09e08ba94dc18303124a6aa99c12700fd54c647a892ea953056c31850ab8b0a52a4855806caa5f1f1c2e7552d8f321f6aa95d0bf00d954a63cc85db0fb554963af9524aa4f188c0cd5525872a1e32a91c3950ebe0d42a90c509257d547e20785d0aa3b131c268551b90fa0972a8cc48f092251e2a8bc96d004554564119026a1230e6c4159090aa2705ec09c914700ee005c26e808ea84b110402c805b284a03f411f8376aa23016ca12915aaa1f13bca00550d8eba19b2a85c24b05d554263f481890bf1541e84f9202aa0b0db42af54bfa97e178247fc85f11fd540e1ce8376aa03101c24054ff9fe223629a7c583269d53f6098806ca9f74f147c553fd85ca4ff2083c1650246021442b91db10ca01a4001810686870d0c13b822aa9f33d7c1548de6a9ef0574a6c4147828e01eaa7ac2a929e704d403652ef804a4bbaa78c2a322414ffe2c993fea9df056c2e747c98f921d0287cc593029243e2a76c34b046553ae1bb82dd07560a62a74c70d1f2d539e1d78116a8030504a0054e58b9e172c27887c90f8215048ab54e382463a1a13cc34304f208aaa70c13f00ed537e1619154a9bb057427b82b700f5536e15f8078a5170e8c94554d9857e01eaa6bc7bd0e8153568ed886500d2000c99254d38dae1c02a68c03900b5533e1da8298a99b00bc90154cb81e206f28cfd19f0b5953262768022a98f18342a98afca70b0ac49c2416b82864182016c02d02d602028c7c0b3245a166c3ea92dd0a9a034a898c0190cce130a447c68b0d221cdc447918f06d6166489854c58072130aa61c2091e29530631e868aa97f23fc42f8080a97b0a6400e811ca1ff11b487f407f82ca06e4436886b10ca2154042807f09a6002c08454bb816e05e408c524d856a4932a5cc2b702a3054403a54b7826645daa5ac34b045552ce1598b22a963050488854af829a11c420d54ad84d207c411554ab816203d406a54a982560422a53c27301520c8aa52c519011d528e1d7829ca2cb16741d991649fe314247f854a18d9e227a95fc02f10aa232c95f8082a70b026c03c84dd27094dfe878802f26fe234aa4fc585024e0422a4ec61b0a4150d626784a6a6eb160c46a88550c0a4c040b7802b26e93fc64658855005e3fc4040854f2869526e0f983af053d5266075855ea50716b494188f2817702ec2985039a07201baa4bc12b126552568558068a92704c4a48d03900d94c0e0209302a91f13d4252548d8252433a5c8cb9d17560efc5c8548b803a0352a44c1f30461521e8c882c0a90b081478a548391be1482a40c30f053543068608068a8ff048ca02547d807e1454260525b8a26496aa3dc39908fd51e60718560a8ef1304288862ea8eb1c2477e5473a80a51c628190c087d7081c10483eaa2cb459408e546f953e2a542b48a96a8db082479b546b953e15cc54c5469862a1202a33c4fd28cb1874290546389e64652a30c5091fe1517e3868feca8bb140c290545b856a01e2a2cc2ab00dd515e0ad80d8a73f38cc720864d1cad354627b815d00f5319e2b0939f0abd313e0608022989b157c3ee4c3787b20f7c1e68c66983730dc1e48b65077e2da21e4cc3707860f2461c4c199aa2)))) (q (q (ReplayFast.packedGroup 6 0x503a88ec32d066208ba7a5c2bf2c913b1e199832d01a9241e30b8f4a91cb000ca4f41138226025cb1080332c9e241c77084fd1d8e3be4303855311ca03c49378eb50052415477a85830a72126445f88cb11aa12bc2f085df02c21b9494f8efc91cb154c82a8ef50afb14e4828857d000255a44724ec79a2e025c019851926ee4e1c8914907ac42044cb2780971d8e241c7a28f5109fa183489c827b1e1200a4a04911ca273025c019805701e2154c82a8f4d0a7215f482888e50002492288ed0551e99241eb1081131d8e593c04b911d04f64ff4483870d1e6a00a4a0490551fb54476b10811327fa00cc04b805701e23b1c3868fe51f621834ab2855311ba235c82a857d0a723f6a763d64f012e00cc28c9377270e461488e8d2d1d8d4476b278519012e4e1c9bb9139223a456cb2bc70d1b254476b2a8519223a05849b380970066015c078870d1d5a187429088e320aa21c47ed8127036d595628084fd1f61594e0149408a273146489c545b89ee516ab28c0970a324ddc9c3963cac9f4ff4b11964d9eaa592e3828f56ac93055c03a56438432088c01184df00f1044e6e28dd50226230c46e870d2aca385438a96431c15044e6ea81132c8a587ab23c0f50162034ab22c0331cc5044e089960aa3af1f1c31185cc82271b740b081131b9a00a424d864b2c4237c46ea8dc50e2613f46708ce52c8a382cab288d9119623542c3d5070aa6161c8eb56459baa1c54b21d51f1c2d590607e834528ad582eb0f8dd4a85f153c917c0010961044e6ea961f05ca044a8ebc4af09620004018849b09321e043a98537245d340e1a58d028227146c6ea8dc52c4237c427e8033200a02440b0963f04f6582c08984d923ae382cab288d911aa541a8ebc27b02c2338c0ca819703220ddc6d9861d0a42236c47188ed118221c4b0a8ddd23ae50bc702411382c213f424396411c16559446c88d52bb636cca8385831c0a044c999564184f605846718487032a065c0c883771b66019430e852111b6238c46084db10e21614b0a8e0523ae3772b1fd61b1ba958f613b826906ed58ee02892dca3af03f41a3815b28ae505c299801d23ae125ab1cc5490e8158de0a0811c9807154ca0742f185f60bc46015635801a4382836c0df06ed044e197827b006641b407e906d022604448f7562d83e658b2b19c02301620b72b18c0f5016203bab17c09109ca13a428c802305420234affc0e52bfd58b615994b4ac5705a4b0a562785664482b10c033091e1454b108097230a439449d84cd2c4e3d5438282e51ead589e28a91850066123c872809712761334b1356298e263beab13c2e52c455896574958aac471c343898fe8ac4358746ea53a1899a43649d084c2ac3b5874b0fc70d1c2958769f9961b8e263842b0cc2dd22d5470e13b91c2a9130acca4456178696515ab0ac12522ed45be0a1958b0166035c0c5818f22dd57be28a95eea22b4454087556d8b0a5852a8fc7e5121146de8db813f09ee164c9e5951f2ad945a627b9168ac2b049c2d5506d95d21a04836561381be02dc3ea414789ee051ab08c2e9032e4012892c1f7224941b6574808b20d9583e15f94b4ac1b164c2e8560b8d0241b2a07c1690b1217820a2c2b7028a503c03d560988c243bc41c5607816604fc069560581660504068534d86ee0b749a655db80ca576aab1c5992ac5580e21b847aac0305848b555ff887a044c0ce55fd827e5552afdc12f03714cce2c993328c33186422781b8abf300cc87255f785ae024c21b831eabeb0cb41988230abe7558c0af538780764e1a2d6c585025616b2af8c03d23c157be3bc877b007e131aaf6c5250a99428603790a1093157ae05082d7030a0232239c47304fe0c8aaf4c0f923a50a1e143809f27c60b5c1698fef0a2a123c019920923a6439407e93432aa2579e3bc84c6850f09f4140809f27c60b5c1698fef0a2a123caad803321ca554426387790cce0a1aaf2c0332bc7134402d55e182624a1aaefd5b92ac9577627f95db8b122182aecc5850b063a5a9c4c5190066027c9c4410b8b1205a4085501f8066027c80f55d786660cbc08e55d581ca037c06855d38e2a3dc2951d157004505ee0bd911709ce4a8aae8c27700ad573e2c99400ab9b02cc0a0834b01ad4a9e2ce92a6ab9700ccae4c09d228949ee14f927b0535571e0c8958aab8b13fca04548986965222ae1c17d244a47c2ae0c021045556fe28c8094aaaf1da41a8528fa1aa4a3aaa8c77b01d60dda9dec77927790a1e01982872081482607a91d2918f02a490448018052231a22bc80108ad463e09b918ea74b1ccc9d24867824e219a8c4c12723114cee282933aa79f1d34aa8537f86024f3a855c12b215530de284937e879330dc1e4554989fa4eca93ec02924f94cfe093933e833f0e040cf55098c4e54229e0c80f2a9143c628490f081d318a40744929814224a2942c4f52781070e22081c28c7700a493f404180824a12245c48b0c7502be19580aeaaa710dcaab55418d2e554aa96c3812a81544e04c9512a8531424a14549b885654b2a23c2b3293550de3ae9436a8871b64a2153e78c52511a923c097248d47a615691e8a42710ac9f3491782fe484a34dc69b122d4f2e27b93caa9ef13dca7b553f880a54faadec4f523294bb636c92eca34f038c85246d38da6469a83cc77b20f11e263ad8788ab77) (q (ReplayFast.packedGroup 6 0x26438995131e660a9c67f85391fae45ccb2a8fdea77702649dd87131fbe13fc30394f121894eee04c826b0e26544c8b989171fae525c7554c4b80660274b3a92d684d70264013826b18960a9c9dd95f58e1a3cd29ddc2a71d6a1874a1d82a30a360b9436b912929460584737812300d2213c437916f85fe06e2625c09918965a6c625870d1dfa1c54a8f8efe98970264013806b23b6236c3868cff0a6609ac9dd80672aca14e430e90c50e2a13f4b008fb11fb63f947f68623189651141604c4b899a312a135d16f054609ac89094d38e1a3bf2135c09922de0a8c15493bb004e09ac46d870d2aca57d4464913f00d20484091912129a63f92afac0270936192489094891edd09ae15482a3004e476c46080692846126c091864903e65224afa8231045a34ec7b48e7d068e09acb12516f81321c348b78efd0e2a3bfca8f969b9df2595627f8607218945be04c8cff004e4eec035884d1186126c29c864923b6236c386853300ce1874ab290c50e2a13f4b0096551b2a364c7ed8fe51fda00fc8b786231d5a048c13d84cd00ba312c5da80c902b6521ab00d60127e63eaab00d3f309ae3e948eb8fb2a77702649dd9601054e5a7ab4cd5cf1cdd5806b4c8099004e01ac67f884f23b621bc46d969d0a721c4c77d8fd72aca3f7cb0095c71d5558067b68efb2c464a7c1729600a7775a6c9dd56a38f8e18ba9ddc0992d3257bc67f85332c464eec3898d8b1d5614e48b78fd6a777026467f802700d6476c46d969d109e21bc3898efb1eda14e4ab2929f1fae3f7c9dd9512ad4304a40918ecaad3b14cc3898efb0a7255947eb8fdf2a26475e0ad91d6a88b056ca22569981325a64153969d2d3f1c4c799569d81325a64b4dc2a32242588ab4cc7131df63ebc30e969789fa4312b4acae922d55a465749618a92b048ca4a9690ad27124c0fa8022ad23048c992568f8dc2177ab46c7610cd55a2e4a484b4ad13048c748568785464484a1d5685ab9e39d262dc2a71e392ffe28d92ef00d63cdc17982ff05fa50ec17286d708e21bec62d86b517fd528636694a0ad071b6c14d5681871e0dda400c64d100159f615194a32875544e38a92d38e263faa1a2cfdf0c1a4312089c34501b102669698113013259f4a898e9a8133044cb3e910d01324b4c7dd85392d023c9c0148499118a40dca5c8f65025a55d496c8fc0ad030264a2a566f9ae235b4b3748f191e255d2b3fc50b2bb559f69698dfcacf702d42a649238c4a163449156798de61b02a2ac14b24794b4e08992d328a9593e2b085fca5a74b4c04c92d902a6544cb278f511e9a39d4b3c88c5206e55d4a5c812d1e7559e67a685391a5a34bc24a8499005259b4784564faa264b6404c94b92cf259ec3868ead1ede14e4096964f11e24942b3dc70d1fc959e60a996778e1a3f6ab27cd951b26125424c80292cda3cd2b1ad3af21c1054615f8150aadf1dec3bb85f6a5a7026496954e7a2b603ec02f5455ac6a37528b9c1871179171e17281f328aa44822dcc2e522d50b9e38a8e1683030b9c174851b0302022c873917303d620f462285c70f7a16e4378956ea51f04eca734fef892a061607c8184882f106c1448416830b00cc04e96752c9e015c24785152bde3fbc13495f9030a4a3ab3ac0ff2ba159ce11f8284ace310d423e563582264b6470584ff2ce23734014963528123812b1ad6711b9a00a408992d91c16027401996731bba0a94b3a88db11b221cc46088cb0c7612647088533029e57a4ae480f901b209442668335041a58d46f85675a5b2174c705567380524b647058ce319ce02740aa85d311b6230431d84991c2214ccaf480f92c8e0a0c138915b21aa117c0f056718226338c673966f892a59b604e80332bd203e413482772c9e43547f7566b8162008ab34ce9b2ccf0584ac5566590ca4c92b31c1451d3559863b3854cacbf055c1a5960f2cbb0074068565b8aa628faa2ac2b328aa444ab28c1690b12178ab21c689098d53aea8f8fb2a67b02c4a75400980124cf2a87c1f50c8d534e8888eaca8b70584a5b53a38b1a4e8a874c2b521d1249e4938740a71708bc9c3c01d01ad4e0606b801d046100c625884af00624a92998c13f26614a9631a92a50ced4de62f5862ea6ef0194aee537191fa243c34d4113822635c40898d2f0afa1c346ca5369aa1e511a2bec51b0eee1de417294d28227044c2be8f46a56f160ca835115803a02b488a529f88960494b0a8575036946160329184a3df03f48f751858b124adca07493b80064034a4f457d822612546fe8eeb1ada025c2be893b099a3f1c94f8f27090a00a432691851f82182c82a862d16054a7e2be8d6d012e24ec2668fc70a2a4de47f78eeb253e4d9e3838fcaa53f025c6b680331cba4a7c02b82772ca258f45748fc101ca3a6cb2193808afb025c7758f9f0afa3c9c01493fd1f96141c8c28fc10c16154c82a8fbb0a72160c9b8849920a2069c9b488bea30b025c9b38e9b20aa3eec29c8585024e4e2a2becf9f012e3bac01984952c9e03c48c28fc10c16154ca2d857d1f75461604b8d6d0a324e1cb28918526ee0b7294fc0971ada146c94f8e5d26f2037c8a456599f9657563838fc6a7034154a5595d51f7614cc0909380ac9f016493784d0ac4310dc203847aa6ef0e4c895524987ae067a891c60d2246559289cc0b70045448e2a988d911aa) (ReplayFast.packedGroup 6 0x1de43ba86c6ad8b187486255e5813e0a1caf256c3865a0cc411556c1ab1605849c156bf859a117418c56bd85b20ddab5dc2d106395ae6ab096b7a17e508ab59c49b0932192429996b2ab070b3cac153ff82924ffab5ad0130dce50a2b59c2b90696056c9c056b184de0c72b57c2af2d455ab6813878b0eba1742b40c32d2d015aae3f2913385a244cab54c34b282a52d400e81f520be035ab53c3f101a15a964658848ad47500427794a2ad3b11bc959569b88de0c6ab3fc2a3063959f667f8575218959d6268805eacdf0cbc19882a0a1c704d40948e94925309d419140a18142438c4944bef8cfe496c5f786f7212a157c39c87f4acdb0b44157831aacbb09d40549128acb300e426256198cf64bb2b02c27323d9099e13382cb0631572613991b5258302a496055c3a35e48028d9c0f904e646cc900502fa80213ac81755958032007407c805704fa4b0aa8fc34b2a3d560e156831caa3f5974a5a535b855a0a7a91ac14f22f143fe0358503005e21248628cff11964d6a875c0f922c111ce013849b0c9243aa145c0f90502015c00b814f01a2034c01a801b22520a2c23695bb21fe0fd419081e10c4a16ccb1b844103450a2e0a780d101a64b0c1c78473064207ac91a828b0c4a16cc2dd851d09e152ee32491eca45b164ca5d814f0b2648b405995c2a1c711b487154ed80724052a68c7750eee20f2a53d0e501f5528602f944780721342a0ac2b929d94ce623c9338a77705fc09d83af22c54e4e9c981ea863f0b4418f539381be079a9a6d22506ed4ce631491b08e4b02a414092348c9f144c33f872517de193c13752e9804e566a964d2a7023d45ce42c88cf21e144a626694d0a143009c29c81352141438e15c8322a1ab0ab4a53431f855e0c7a854c53919fd3fbe46d853327251c96289867f21521b1c5f780430f0a0ddc327c2d90fce1be22dcc6c90d8e18f433542dd8a2619fc81e4187849209120c2c0270b92173c2998121214102661a59604806300c40c28d2d1a5e02643278187054650ec0a682dd05ca1b5c14d829d003a00640fb83ab282a438a16ec0311eae00c46978d2d030a193c7a387051eaa00ccae492d9013a0b720c3c64f0e4a00c47a38099004e01acb2a8cff23b63d4429c88db030e3d3445e8f59293a13f42dc8f448e4b00c47a38f570a02193c0c28099004e019cb2a8cff281243147a885330ae61c247a685ff0a32061c83181811eb2053c2c685f91cea208ca228f3b058204a45b8464f806206147848f4701323b0c327943b0e4a140427e8f571e8a0b9436b967d1cea4fcc09195831ea91c9630e8027281214847a688db23b601a40919684830b1c9415180311e8e026424a81851d863fbc28091211ead3fbe30e80270a42432446d853323b601a409781231e76573473a47259fde193e0188f4701323b0c30e9655218a3d4428084fd1eae3d149f98f550e1e547c7ac464b84f643aa2c3c1f322e506063129440806300c40c0858725aa59622c3c181006259bc96c8d711ada027401995c905bb57a4266828304e2435404682dd02c758c42ae872d0a4a591ca55814d06a100c60c08099004e00c40b18f2725924bba129c1612c31058e0188033030202647758d6b1ade35b46b88f27054e1934977864f0c963f1c4288849109a213c86e88b111962354461886f04a61b749f98f9f19fe489c29985371f76058c7b2815b2c82591c8ea900502c2161c7e0819706ee456c8924253830202640188f27054e33fc0c0809900623c9c77592ef10a23f2c427886f1092235446588b121ba19347e3864b0c9e35c46b680330a6614e429b8fbb02c63d940ad96412c8e0b7412b912904a63e7c26684c309824e84aca854f032e3a6c7e0860b0a16503a129c5332c8235c46b6815b2c8e0b7489480330a0e094c1389625269a3a6c7e083e78c16300a12bc4dd09ce14648f196a30ba1094e0b082531f82182c2a9950726761604a008e9a84a705846b88d6d05ba14640c8934d1d3607dc12781230cde12bc0b3c5672671058e1538d6f1ad604bc22592e902c2562c74d816902c6059c7e0851922520b0c18182570412094c1f588a107ce1e5c39252e9889606d42ba9176a2e70b74b1744d784f613344a580bf00b900c60c08099004e3bac01884d700d601a4a1182a902463eec7b295cf1d35135e01392c88063060401886492cb209ec974809919fe060404c8eeb00623f2cb2c827b0c92009c035885123220d1c19a884f10de22c442486951ae235b46b78d6b03fa0184243853d0a7214dc7dd94a129123d94097844b07ce0e8c9998e9b2cfe4a7c7e08161020a1464430912909ae0b74058894a9203048c0db45878a0a161a018c1810132009c77594f100d62134461849b03020264a788cff004e01ac29e884f10de212446586dd03fa1924480869527e63e7ca448f6509ae04bc22580310ace15ac0de49018c9200cc7e387111f9a0b94a448909200a3d943f28161025e24047e0511780aa2a4a5ffc4ef0a6245ea135c4e3288d06060c0809904d64eec3868f35054e595496c8fe48303026413591732776009c38a8bff109a230c8fd85330a720604153943b1e564f9c79b41818a72595496c8d851b063f4c7f386290a3600cc04e92d7222e024407f878503015806019809d20214eee13592d5092a1c346ca8d932cd945ceb1193bb04d6))) (q (ReplayFast.packedGroup 6 0x5b4e13996a8acd313f429055c380164382ad7c24504920ddaa5ec3af2979563e46c949caad304ac86754d7a35a49ea72ac58d029e563a2d9c14d08da07aa145c4ef0ba1069e2808e548303069c14585b303023f1a87fc0f92b8650620c0c5b3004e140cacd96552b5e431467f8fd71fbe3bec2ff85750ae614cc0c080a901f22a0ca9d91b08b77009c87f45b38b6633fc14080270a723eec03585032b5e21248628ef51196159c054946122523e922d9c5bb0b6633fa2ddc281004e01ac424884d109e2154461886f09361924ad78d6d1ae216ec7cf84cd0072017486c80f101ea586436486c30d060ddc81f9569036e06d42ff860b0c3e11247e08fcd0a221fa43c184c11076155ca6b556982c20594b78503f825e5bbc7b245bba5fe59a49c145b3850214cc91a80271a2e3bac68c806b0a0621244269655218a232c4618ef90bfe186c2b3849b1dfe51843248ee1099a00e428884c30d92017486c84c10cf61a0c3c180f52da50a2e0d38e571c965bb4145828119f633dc01380612d8a5bcc71382b901524b04b2e8e3b005646bc72390a11c9e48d48d886250b6616ec2de903ea46b02a491a428b851633fa81fd03f2ad2394a145ce4b2dda431472585390c3a393c1458e26addb140427e8e5927e6391aad7c5032d8951d60fb82a085bb04bcb768e3a834f069c15583bd092a0b74a288f328b631ec42d842dd834e0aac01382dd025e51d497d80690c92476cad796f4a8eb38cca1fd43f2c090b7614082ab05465bcc16e92fb0c925bd428194752c0a3ad2b7ad6051e4d0b7615182ab2de604a409a96f50502009c16e960528ea19247338ef5093602ccac588bf1296058442a93831dc15bd675a8f2b051702a414556f38502389c67b8cfb2de55bc6ac58e9aad9b1a4c360542b82463a8a9d3c131126533b6059813701a12c7e77a812b1ccd10660fd80df274d069e6768419034e2c7c7b652e382624b8a58fc0271f8e140cb5c8fd702b6573c755812300d2476ca1588db0f8e51743108fea834f069c7b296b9004e3da4b668121163d5b3601396cd1cfa048c58f56cd9a6e34ec28181a52b164ccc0b0843d0c3a4324290853311b2591c8af8855034203f49c191872d9a3d8ab5dc3f901ad069e0138487034e04840ad893900d2476c46d95ad162f14e47dd41a78502069c01384872c5a5bbc793893925f601a41038849150e2d4c46584cd00a23e7c58b856b28c147fe26684c0834f140c1518027034e301c03490c7a3b6236ca324c07824604c47518d7b1afa02cca0096a3075e4ad4a0b84ef0b360b34165829f06ee07ec07a93a6834f009c0d38b1f80d211a68ed95ae834f573c28182810546048c6848d0b034e44a4b5f8e910c3a4324290853311b2591cb2088cb06ee461ca1482cb23fd069eae781231a160a04b168e6f1a12140c0138c07034e1174234846f061e461ca1c8eaf099a188474885212192236429988cb2c8e034ca148377003a19bc12741a78a060a04151831b058656b446d88d91182215424d8085040e06a40d38b1e980f0a04b1695cf1cde0a8c30e852111b6230424d8649040e082c603441999da10648638f6cacdb02a4a2350c7a18e3f1a994c5850256121ca038939109214cc806932901a5511e07c805f288e015aac2c5992801431e15180271b1a362c77d814d015203e423695bb03d617fca2e88db11821264299964701a6410400e958488330a8c20c90c6a8eb009c05480f9063a015c161802b0106215c8ed88c100d21264090853322f1431e1408d3b1d9634dcb79441985020a8c20c90c6a54703d492050c79dd635b46b8814d015203e4236831900ae078400b8037006a1104a0b83768837431ca2e441985020a8c013841925f61924a0a95bb1d6a081cacd8ef502b6106c543441985020a8c01392a32d7656ec77e8e2502420a8c0138709083211bc77f52a38242106e01380a908363896acd8ef4883702a468c8d1705020a8c013841908ba11a4237830f230e3bfcad985332c8e0ddc89294748833573c7338d191a2e140c140966d06363bf416182cd1c4a517438485ff1dfe1f1c622883f288a106c20c8395018e0ec414991872545389668c8d1711b6236446088550932404c97080830a663b8477c802b2c8e5b32603c281008a01443648c07139a02fc959802308de1f1cb4d8293083133b66768e571c76392c14082a3004e33dc67d96ed25f601a432491db282a236c719820b040e38945a986c9180e0e5420180c906360b34a1c4e25899a519c7234ced9cae0a8c14096f11c4a33bc67696f3815203e402b91af06455bc615182812b76389ab77c12302623a6cae78fbaaddb048c0988e212b9e393a39ac7350a990b7628785090a063f2c16e8f9eadd733ec727902f02563882b74c16127395b9e3848e5aadcb05bc9c15451855a09ccb61960503e608ac8e187690cc61ccc24987370c7e49ec14d80b3059a5142b60c8552d815b8e02d931900bd4c5e247803900ae008c07a80fd262d5b8682b947aadbf027c1409582adbb159ca3056dba5661e2c3ad822eadb30ab4166831cadaf0ddc16a83212dab10e437e56d386ee415c2ab87e90e825b463de883aad7b027cac1562581664b3cb1252bf8a12145c95f42d585aa5af2b67c4332d015b3628893a0ad97056c12b5343a71214641b0835d26855b260a09060ad8f) (q (ReplayFast.packedGroup 6 0x181c2a985e111ee23e426d88cf0dbd318614385d50066027c167808d26820584abf955b2c5e199c00e902318c219cc8c1862d1971460e788924b02421c147b2944710923a64a328e6c9d330094a2c4c618baa141c8c1862d298e141c2448e990c16154c65c91850dd631828c1cf11249604848e9956511b623648ed88cb00d2407e00090e09efb00cc04f854702b63c44b2391e09e23151cb654ed59bc23b4e019848d01663ac60118e6b8066027c16781f7269132e63058cb89bc339ac16b810b1bc23df4382901f1bc90b5e04f803301660b5c048808d09ca4b3c9044e6b8066027c167808d2c5e07dc90490230a3213a4283810b1efa10f414e82a3055e3dfc3828e6b1e2200947694e6b82163dfc2838e6b004a3b52735ceb11cd6460c7855209813e4d1a76aced5203f0a049a24ed5a9423b527bec09f00660b5c0488519011a0a1ca01819d09a20a049044ed39efa52847694cb98aa632e216bc2870066027c16982d710c60a0482084d1203d1b7e36f84aea3a73d948e98e98a9473784a0f8deca8cb1624a3254a1a18e01aaa32c5532a0e49dc966544791964b9a9c4c9e1041227a299ac0e30ac5042e0859335050e125426896df0215474e305943ea3071874a1f410ba70a042a828c2bd2c91042eaad810b1c2a414404f95e9050e00cc8a28495230541460858dfd20a2042ca155051821637f40858dcd0a0200a404f828123a603f40789209050e042c0198ce319ce37146f8938923c2187470584e50aa6414429985391c0a5b2c6ee943f2c4a36caa1fc55302d2503c2c4812511ee23e443288cf2b860422a15c7051c21333e6678ccd06ed508e30b86031b814f8e6ed81251b854d16019809f05ae4f8c04652e38c16507212bc1312855042e085809f2bd20a1c24a918304ad4b166c98d9506ed460e14084d0a07f11e431481ea90c748249a244fb9a2e34641bb4345ad6e5522085c2570066027caad9023059e13a428c808d23e659bc1a282a323060a7400e81f7074659fc13e828100aa508c971802709f6042ca22864d0e0a577c7f2410ba07e3a6c9628fc110c6042a971c29d022249f6a5192c289f73f1c6c68fdf15d2559427d8eaa90034b8c77d44fb91b6048c432810a868b408c27482cf23e600cc04f851909f6556c93e8251050258bc0f68345100250fc40094458e0a3cd2a1fc2cf23e63c9a1a2cfc7068a3bea93ec09f23a6408c27d809f24fa00cc167808d09d259bc06f962f03ee03f41bb93e3886e0c8293ecd712d8a34628c1d023059e460a12bd5cb059e095a80fc0f500b1095e80f93350066027caad809124fa146427484fb27c6009ca11943f0c3a2bac29090c90c5a236c29991db00d2048409782571eda1c147b7543f892a12141518fcb1e4e3e7c7e3829b0c9a19cc3338c9ea4fb027c019809109f64f8c80f9335092a556ca1195e504a25b147e58f271f3e3f1c93e8f2710023f1aa11cefb1dd64b8e3828efca4fb003493e52c59e4e18ec7e347c98bd6157a3e0c7c10f9146ce157829aa0eb1cc483a4b1787ae2dca57fc541016a034a464c34b11910b760c082dd25c6009c03591db11b633fc57f91b3162e140ca328e24a3672bfc013806b109a230c31d869501f202a424a91b304e6528496051b3a3663caa57fc02700d62134461849b0c9218ec67f853315fe58149624aff8b3e48d40a7827315fd501ea038129026a3a8aa03ce7d02563da29c0d6a11cfa04bc73352e383021a5424a802705ba01ac42688c325c6126a916c14f24594ca69cc811ca58b009c96280271e4e3ad4234806aa5c71924b02939ea1671c3c7b842dd85ba060434a943f0546125409096d328a1419e16694ce980f0594859949e927324e4541c12f026a3bd249ccecb02623da2464c49b093219242999380883709ccb3642dd85ba060420d88c9127218ec32682ab11864bec76588dd2b5a40fa49cc0271d6a3c34097806923b6236cad68f269193060416e841b1272193497d88c92dde3baa464c63b11862374464913f0c9a4bec34a870528ba1c3c5418c07280e508cab88e672b0a3be2603c1210546301c77a4a838bfe18741518efd1dfe0b44a22846f0f8e0c6c833883e92730b7420d8027090e3ad454180691272476c29988db1e4e5ae4a2e8f2b0bfe1884a228f369507106c75a813102465a6479548f191e2489a20dc2dd0302106c05482a31506193415592fb1eca04843829595225e3dba541ca83004e46ceacd8f2695072a0c090814f25f619347954a8381f202a434a8027092a2bfc1558d3b1a6e2a0c7b44aff81f202a434a84951a42347c7958a83acda506454181ea88370b740c08027090e053423680a901f207840b0841b15fe4ca497d89390c9a14ccacc8e6e95ff009c20d812b2b362bfa586d02f1d212bfe6b8902f1d35106e05480f90b6605342ff80f90d2a1254a238a831e563eec20d863a950717fc34a8495090a1894314904f1506230c46e945d1e4e3f34326877f16192a0e24c863b0a663cdc069877f20f22a0c2b58afe85bb0b74727848723664b8c71351b385ba393c15196eb015257248d9864906964bec09a8e3aadd70b740c08695092a38cc9cf82ab25f65bac71d42dd8546060434a84952de2389c16e945102b65b4ab78ccfb19ee06040a780a901f243fc0f58e4b0c525bb63878e5a85bb12549cf82dd25f5) (ReplayFast.packedGroup 6 0x744936413b865e0cb45708adb07962c22082c287065a0ccc74e8d93020a3424819832d065e2b5c39d872f027604f469b8d7b0fa62b741e287b115b211e46cb4105820a4d5c67141059d3a0cb41978d9315ae3a4c6ef8d1f1aae00bc2448503050e0094082884900d60a8c20a8e88820b018c42a808301020b0c08288610d9659ba74ec0a9050d364e6ab8d93055e0a1c74e924319c53a766c982a31bb70a1c1968333289e03e476380d1026e35eca0385331a12161430794909b273a4c28182870e761cbc197832d066641346ed8ce31a3e10547448d37157e0f2c567944f0fa51056012802f065e0cb42368415024201a442488551b26020a55cc69d0d522ae2749ccb919ed3a3e27a905a9b270cc419782c31b260a6416382af1a593a261558d369cff0b1c6c9c331065e444c6c94e71a7e650f2735c0490045398601990049c1b14e4ab64e0389a6506a6ffc58d0ba10a1e1438d45154a0bb40188cf7154a359468b8331065e355cb2b9113058637fc8094dfb80f2138c8e44dc786ce0d94198832f05320a7c36b82ea850f2a9414386d72cad2cb638692c4850f345c198832f05420b0c14380331aca33dc6ff943c954b34b46e38d1719ee140c5528b2d02ca048c66cd5ad19ab236ca0888d8999711a40364b2d965a2a942348d0900da04846f94b2d999600bc552850306620cbc1518d091be6376c0908d1f053200941618b2d00d13336097806c999735946ab4aa5954a332c666813f154a3422666cdf31a11332e552832f199a332c999850319b2185c9e48cd90a0602040158001050e566c66a4aa58a0637ec5528cd919bb337446c9560954b0d941b4810103322a926ffc855154f2364ad64aa582ca029439d872f065e0cb45538aa520a234dc3e983cb156137ee6f08ce299bb21548068c06999705841978333199633340b7811f0b3233726f9c36506d20cbc19981172732575a6f7d39d109137a60b281b69bc30ac49e54ddf855a376e13996c29b8f027c6964db58c5a2baa6b2c48f007243926b0c09700ed32e6019828698c7164caeb4c618066008a622c0d30726035a582c55b0aae19ec3418b04966b21ac0db43b381660eccb1b4b05a0ae188c62287410fc25b42321c6430d1924663b487408917197c245410b855e042a47ec7051df523e601293ac90c704bc863806c90872cd4a6086670459162e05a80d68aab139c2e8448b89e6129a1f5c7d7106d096e306825a86730e8c08f42d78f5e0faa12ac1912ac506fe059963682c70e2412e410b8b260524a5e409f813e09ccb5e409faab6058c6ca81bf0e0a00cc04f810b2afe36340b141bf9ae2058a085c1630216351a0b1c10b0066556c0df8163050e35220b1c1bf013e556c16b816304aa507c9c28df282c7058c19c82d7037e027caad848b283e3c7c2aa93431f591556aad809f283e3b8c01280330ba6236c8ed806902463a4c1678e6b2c5d122e085809f2ab6122a19cc2d7037e042c04f955b0672122e48c8f788673507c7d042d7837e556c9a1855505ae556c04f81bf04aa4d0c0b185550b1612b4456848b06724e146e34339a246556c19c45e5827e48e22c5c4ad115a37fc7768fc320a248e43058f65027e50fc74e4555a68606fcaad8fe50aaa058c0df955b0916162c75b8e710c1a50722c5c48b0aaa556c12a84ad268622b40b181bf0b16556c77e458b8aa6181c012955b2676148446d91db00d601a415581311cfe3a9478890228aab058c9a181bf2ab63bb47e1848b25c63a72245ced304a90ce69c28db485af4e147064255837e042caad8f1702c60b5caad810b1db24d0c7c68f81004a042caad956511b6476c035806905460aac0918f6104aa3a2216bd3851bd106fe0df803321ca13948114287891a43920dfd385037d09f691c80590196523a12ac2cf2d4506fe0b1825526860a1c0858033013e06fc7ba957f1f521c147ce41bf82c60954143810b0066027c0df8ddf2afe37bc38294a2837f058c12a82870066027c0df827d2afe0b5c19c87051dbd0ce604f80332afe0a1c08583390e0a3a3a19cc60d04b600943828f1285af058c12a82871f3d09f60df8163050e042c7668f0f1d0200943058f7304b716240b4812300c2142ca4a80690026212446a95dd0dc2178a0dfc03301660b5c2468eb082c74d0c1438033013e57acaf491bf208209f40df816284ab378404f80332afe3b5428393430bca23e412a87051bf109569a185071daa027c0198de12afe179447c82550e0a3b9a12ad3430a0e3b5404f80331bc255fc2f288f90e0a4d0c2838ed5013e00cc6f0957f0bca23e4339955b1e4a3a5c09182cf2c5e199c12a862d1f6e184c5824255a68600cc04f82cf011a0584b1781ed03ee408c0128d611aca465c78886491eca0aac74c867310a2212443b900d1196084410992cd2406094412d8255067215442aa800b10c6042420e84d90b16210c24588fc91f3382477b8fbf1e5a3a9c30e8025024643022f2c5071bc23b542f288f90e0a36b46de816928c923e604f80332afe370c6fd8db10c1a154c0b4943f281e376c47b88f910ca233c870800b293e380c2a396411ef9179676a8de1013e00ccabf82872ab61754167962f011a199c0b0934118c232e4382867300c2141c2448e6125ce154c2c488cd11a2318c47d85e50dda136a65cc0610a0e12247748e650b12))))) (q (q (q (ReplayFast.packedGroup 6 0xa8ca2c94471ec5516680990d30586447c7b75447a822236c8ed941d1e764dcc6ee92ef1e1a50144a59231285b02cc9c0537395ae38eca0e8f3b2822236442a850324623b2c0b7930127064dcc04280011ec63dbc16195df27e639a48aa8f0ca83b504446c885515ae38ec16e8ddd014a48c476593010002507482a8f68a8235594a01cecb24632b5c71d92311bba5044a018f3aa46348c4a168f68a4632b5c0a994471bba0b747b180271e762b5c71d870d24623dbaa23cad71bba0b7479d94471eda4fcca27c70d1edd511e56b8ddd05ba1c4c79d542d804e507656b959b1c75504692e815309c2138c7b4942d11b2507442a8e7d282250f60b093c2a85b2b5c71d85030a421c4c38695710c2a3db47b78f6b1ee24fcc8918f62a83b028c0a580f915ae38ec46c8855282205840b981e31ed6189cae9541182a63da456b8e3b0a0650b2a01c07d05ba3774053c0a7029648ea9b8c0271bba00a478685030a42236c46c886510aa4dc479d80a5272e41540a5813f1ed23b2c9d0cc071cf94dc6017944b05861c348aa8f6ea46300bc79d85032462148446d88d91182215424c80810a661b5ca9085171ed64c040b98ecb2b3239f2957c5d91ed548c636b85030e2a3dc489186071ed5448e01787e50a2e3c7e37e86f7058619bc9574f018a064302739c607224539a63268f6c9c571434031885510c2003c9804d2380be497c961822301a133be01c93a0954b00949b8848d00ce33bc71593610166418c9ce8aa51cd2348c78080ab03e648c40114e69a7d63c32715c0250baa38ac73993eb1cd133be01285d51c564dc478f8e7d20c633ba9e4d52b2af94e66a7e90bfa17e55f2677c06726c20bb40558287091a02cc9cc806d23b6236c9ce8f0d050e12340f9802324623434ad68ceea73b064c1da9562a46300d48c3963d01fa48c4b7153998dae0bb4151943b03e62c8c69d802323860b8c8c34f1f8b3e24e483194069c573dac7158f6500063c7c71d82e5013e39840b0968721553c7e00180010a06219c7654e2ba6e2145c96c8f650b0a04ac080800300023c7c036884923b6215480688db021a0e8c71591bb0586512c71d4e2b9c5655f47b24f1f81f212341519399287644bc054801924da55fc78f53998dae4fac0f98b231b8e470c93d82e305be1cc483a91872cd54dc60138f5ea6c30b940c88edea16718a48595349899600e413d865f00ba493eac484a909ba493a8a9c13f00e9446e01c9010a1f7133c88d4f9d91b63e7446c409b813600c2327c4c90c9d0b6e1619152807743ec01d82db2bee5ac2049c51b01254d1e39e8664a68b1bdc84a91d8a687114c7b84093a1be1b5c1728019003613c4049811522254bc62879372a397472c42d52e789fa5022946c5eb25194b8e157959ca38f0acc8e352cf85523d62966c0f9029a0782962cf911f321c447a05279a566034293bc1351d3149ae84f9460a1430aa485052538b0a1804924c1731d39490e82f87670e7a1532919c3f1053d489e04f82dca41b005c02d52098032016a901c2a71e55474e40e91d29917200c40587ff1915474e40b8cc8a37f0c2c1cb9670a33338443268dcca30b151c8db5183909a230c91351638b26050c2e5515dabc204c49b088f3000244fc9df5159856e17ea1d9c59d0765227eac484cb00724e9444f5123ac6a1482882d0e124ee541a863c0b30286151c9258ed39da6561a860c6070a424ebc87841b982de180c2c185ab11d623cc42a8871010a0be40dc50a782724bc2811c4a7094a1d9c7b94fc38a9656f27d6c16127893ea6af991629f4316348ac4f9d90ca21546034f8d8a223e0601c84c32b26016a7bec5430a613de642b88cd2d693dd64248ce29ee71b643324f6182ae01da796d1db19c53c7e76c903c9e2f06442fc4f138a2e5aaa788c62724193c3e247848d1ddb13444b34ee7a33234b2771c48115cd227eac4925324d118de31b8795113d3b7e01995be9db3091c322868e9dab05949c14ed382b602ccb5d93329d9b151c91a4eb7918e03e4960827324653a4e0a58e929d6307ccb194ea5813e060274ec50d0aa649e4a304e93814648e2744c0e3097214b4347804b1cff091c0114e7187361d6c6efc8350f15376e0ee947b090210d46cbc0510639330e409924898370cf49eb8260972b1dc431a9370971f02cc8f787350e7e41248c38b8f019a03d41bb963d03e208bc011876722ad2e3e05987350e7e412496e915722091cd639387348e7f1cfc397854c8793306c1e48b95171a0f045c74b9587a60f1c5ca4c899912365c642880b1985365e40488211919322640e881b100632226c9c34b0461038606f80e1011d362e3048afd160e15a457a4d578b1a49ac85388bc9a5b123427993dc9a3f0244220808e9a134c5402e4cf78f320e92671c12b00d12cb63ae878a95bb10e421987ac95b7132ca76403f807e14542614ad9a0aa052c397873f065a0ccc2a680d6882b145c8ae413b827a318a082c287065a0ccc0828ce3029640ca082c1051a8a2b5c16e81051a8a009c56b8cf706ce0d941ad83691a5a04ec20a806b10921c4c42a8d8b1ce22cb256bc09f006104160828d2d050e0cb419980f901a2052c0a68ce31a6e0aa46ed44158546371a09dc2c31cfd0416143832d0666513c143832d066640cc6bd860f1d3a0414143873b0e5e053469b87d30276) (q (ReplayFast.packedGroup 6 0x6848ec80e5023908563a590af041f4d944974005842a001410752f38f5649ea971c505287d4416754816f1c41416682c948e9807182c2c481690a0a300c88288f7001659925fdc5eb26812fae5f586e917f54af639e872b0a9930b634f8c2c9d4f05bc0b28ea698571aa434e86a318554aae3cc84b4a51b1acc84e471b8dca1c6a925c6dd1fe912f683c8023097a03b42b152298dd21c6e25a871b22b3247c4a8512584123cca66ec50319b944360ab9158a18f009c6718c3b9256476c61d90c6a1b74e0c9da9668a18f236cb3450c183060624b1e50b98dae34b2859c1210bf539a609190cf109251fa6b1d17b1a5931ae7f88c4789de548261dce69109130e6174900487cb16742cd91de87bf30ec61c83e507be31aa61ccc3b188e0f8c61c4c3b87b20f741ea8c3a98d3205c1e284551176369a5c9c7970f6a358c85c47bb872254f23dcc7b90e3e1eea599c771070608e45994b8d865a0e441bb47f988861fe21e6c3cd078e0f841ef8ba2879b0f345c683e518d10f361e783cd1725426e3a5909b215d3dbe22a908d215d3db601c84cb24da016c83595932cb13da6ab293b52601358627a8d609ebf132c01c805c9e7713cc8634f0d855e5afa133c2ad04cd3b2e16f912483830704b104eb181664daa73ec42b19ed38ee2ca932e9bbb32e4a0f4d6d83e64d6a491c189124534ee01a96309a730274af44d378dae4b8a687c3892781070e06f81c28a5b03ac94640e781ce14b2630c2871a1d24fe0828d6c9277056ca7247d58a2e48a23d4d2ab127d1bae98190da8c8713bc9b645e78c2652420bdc1650c2614e42c291a3283624ec475416b81664dac5c741099eca05ac7af81090996435c084816b1ebe132c01c85e71d9634ec69b8f690c2e190c6ee9003291e4e943b386eb0faa3cec0bd88db11da1ea409081271cfa150c95e47d589ea00e405282bb2afe227a3d4c4cb2006523c3b3853300724e9427a8f69091a34ec69b92510b563dac2c085850a2213c473e84c10a4a1d043d493308dd705ac7af86431bba3da42f38ecb209a17ec05280971e7638ec0bd850311b623644328855180e3182321c10902d63d7c26580390bce34ec69b80670faa3ac4034806d004a0a8c7868f630dd601749838269007e34e459191210c851bae0b58f5f021200e42658d371a76179c3ea8eb100d20094786848d0dd6013c54981f301791bae0b58f5f021200e469b8d3b0bce1f54758806d054601a40128f0d091a1bac01180bf04551bae01286ea9ec7197c13d84a90466033402e4eb18bce3da476591db11b605ec79d809f2b5a38ea0bdc1091d6214040bd8f6e9d63179c9d98eca9a73027c69b8d3b02d63d7c2f387d50212132c01c848d00da50ec8808eb09a6b4dd4a5f884927b5318609f8e7c954b1f7c37b46eb83e63c322f3c10902d63d7c01c84cb228a02a479d944f02f74fcc0bd43bb815255fa0bdc7131ed904260b58f5f1ec604246ee84f502f63da41dd8ecb221a38ec8c285471cfa39547b584db82e616243038e9c87773d8c27e861d0a4205ec7b481091bba0eec8c08e3a8777236442a817b1ed23d8c0b58f5f0212377476a91851cf905ee7b181091bba13f4307852111b221540bd8e3b005e43040408f6b02c24f147b184fd0c1e148446c88cb02f638eca14802f10aa512c8608f6b00c6236c2448e7d0b0a136c36586eb257e3dba0bdc16b1ebe04246ee84f502f64bcc765417b9ec613f4307852111c621c446c88d511b604246ee816b1ebe23b427a8489091a025c0199239024205ec73e80650b0a16ac26d86cb18063daca52851902c213c40b385ef0bce2bf20bdc0970bc904267b190b302123b2c0b58f5f09fa123430e852111b623648ed8855119601a40368001004a43847868f6b02f602cc1dd809f1c7633540b0958b1ed22a947b794cd23d23db21ddc2a31e7651640f98c611c7505ee1518d3b1a6e39f476a8e3b006607cc8e18eb11dbe2c8c1dd8298821342cc0308f6309fa122469c8d3524963da4307852111b623640bd91db11da21944658e7d00d216142d680010006136c084810d0b561d3c3ca833b0c7210a41d28535264d492e0a7816b1ebe13cc8598d3b1a6e492c8ed806900da00941518f0d232e03e42a392310956196457f80d90a3e485411085d10f3a535a925cf6302d63d7c27984fd11b61484a4e85ff0c0e3dc47b592d90b1a492a859c16b1ebe34ec69b90b30fa9492e71d85cb1ef2355c7b747d582421234a1693811272492c3ea91970a8e4ccc8f780d7087a461c99550b382d63d7c0909371280e13cc86b80f90a8e133c57f80d91caa591c7b69525216631329b8cf6302f713f48318f6b218205ec71d52318b26151cac59065038e485a734c8cb2db905ae56b8e3b1cd23d8c01793731ed6140c9188ecb2b5a18749b888d92b3621547b480811daa16340b0816b1cf939a6a01941d1bba4e84786802915ae38ecad6941111b63da4460849b1cd241549f980a51ede1c3479d541da7422b5c71d850305ba48c4a1d96c51d95504656b8e3b24623b2cad688db11b2215443293731ed6140cacd8c07000239f47d68080a743252ca088ddd056a500c56b8e3b0a0656b446d88d910ca21549e580b327423da2a08cad71c7648c4765942d28e54dce56b8e3b2822236c46c91db10aa507479d93731bba009c977806b1e1a) (ReplayFast.packedGroup 6 0x3241a880cd013e34347ae9450a653596426085130ccd3d761c98ffb04e602fc19696c71eba1b243638657161e147c18e80452656139426f91572a32172c2e888330f3646262fe862e9ff71e2c7b3d53b106a17327aec2732d8e0cb418a82292dc61b24232878a9d933b249f18db09d933b2473d812f1cc93b2609481231d913d6e7428f5d02523792779c1090f623e12750cbe110062f926aacd07102a1ffc5ea4d0797c2206c5e94cf399e6341a5ffcbff0df92ec65d88bbb0b422ed268acd151d9239ec0938f669a2b3a84732812d1de5341e1c98d0728f610d404483511eb65b62683d47b086a02241c9835106224542679c39306a209cc2328393017e03241a88ab7011203c47fd877b0ef25b1c6bb8d15013e4e5cb2c8c2f19e6337c6aa86131a0e4bfc00191889ff70e4c1a8832d08ca02247fd96e2a61742240b15147861e4542750c133024a3a82899d27122652ade34a9525156d44ce6d1811d185e444627395f09ffb12343314aed8d2a033460b8c190c7a198c24684a5185a13742718ab90dfa1a3255bc08915da2adc7fdc30f1eb70c548a84ed19da21aa434e8b5a9da32d7434f8bdc9a1b10dc7684cc58ba218c255dc5310f5a1d0255cc77708725a0255bcab915da343418e8cc504522adc55d4d11817e5a4cab9848f0d1d2ae655d8d0d161e2ae255dcd0d1a222c3c55d8c2a961f10d43bc824b2d012aee6888d0d0d2a0e4c1968f5b15761a7c5874f5b8ef20b547fe4ed1985e06626f1c43708c655546d144bb8c7a30b425d868e9a23022457691511a1a3314576821d045229c460b804b2ae534361398aec998b2bb40448cc506160c4410c829899471a5c3518ca2822b19243518114998b52ec5764c3d9b6604946e24b4996a61a9c5dc4aed87260d4439587272a46555c34a808916925a0421c8c3d05462bb461593730d1932863fe8f7095db0e4c1a8872b2a46555c34a8317198a01545768c9f99421a7464f4aed8d2e2bb261ec3932a46555c686831100aa30f2662cffb198a1a3a686c43907260d4439595232aae1a54615868f0d1a3316289913296930e4c05f95232aae02245a49371185a30aa617d329022d30b61238d10969300842768b4906160a825a4cc2b0496223e276829780420a8208ac9d90d4a29c2044c39308660224aab83512a46032439387292d024f940fb8297022a1a545a482cb185a139400d84df09d613b4830829b2aa6071418a83111a1a093c0d08415111d30b60fb80bf2ae64dc41268c2b985630bc6168cc496930e4c4fcc0f908f50456219808907260d4439396810e5207dc14b93e5019202fc08a847b03b207148a3906109d613bcab9824905820a6a14bc393065a123c9819572822b10cc1c9808906a21c9cb40872903ee0b2c9f2872d019254fca9180cd065a51e498585d520c644442cc947b04da461cabb9573091a137c08a82970ba22d242d3946514aa20b44fc4b499692378c7ad812f1da151962d385a5149d4c2eb4081f701920cb4a0c80c907260cb48c3809f2ae6068427590609a230934ab94d0d83ee00f4b174b4985ba38124fdc5a70b4a2bd24fcc74513f615a44e78a59059e27e24fdca6513f62744167c3890fb10a5e52b8a630ad229f208ac9a7134a15a44d54089872610cc07c847b03e60ab4044907505965a0a044c393086603e423d81f301922d246888227022a0684167958323e602242769572822b10cc07c947b1a1a04541c980cd03e611ec06482ad1a22089c3119397179a0a5c8f9830f1a671dd43bd946e852f13b414b9573008a0c72686c393086607cc1a7832d22ae461cab94115819a10cc07c839308f603245a481151a661ddc3ba834f1a1a51ea699d1e3264e441c8f982cf03413446b02847a969334441c9843301f211ec0f982ad05965a0c5a493e49a230e4c21980f908f651ec0f980f12d0241d49f280c92b16418415684eb09c213bc2cc8b232ae64f64167802b179a34442ff8d8519f64c2c68c4d118eee1dd43938d0d8fa620da5e6cbcd19a2336c0998cd2979b2f34699812f1a212f3609881351a192d261b9834f065a418427587ab0b362d24ab98741045209349764b4989d613bcab9824916452d065a08b49179217745ea4b498bb617645e64b4196862d042eb8b48a8b31e843e9544f84521b02169c03d05a60232a23d43f1532168454a543f95422be42d18b0884834cacaab423d87260cb41bb8241047a55ca9b8c24126e1497e04b8ddca48b4ebca3050c78256431a490c5851242180c9224f8d8ade5182691c0f9231d312602f925f1892348a59ac165219e2cd27b6cf8d1ed950b60b786050b063a7213ec4cf006609f282cc4f520b1507e01290c2a83b00a4acd541182de160c281861710ae23dcad28084a807566c0008f68a7b7156c9ce8ceea60300c40554d358a1a34d2963c027258e4c0278fc02f0a123c7a9e8c09700f14f060b792f09cbb146c0198e5d00b2016c68f80e12a054e8628188bf1186215446588dd26eb4e0ca3085d90a414dce16891c48f77088c3dd5371847a008a9b6c7470d461db24a4d34120f21574295811e8fb31ba4401842f0eda25243ec4dfb856a37ea9b5c7a30fe1380e29c8e0328114d9611f82eaa6b707cc8f982ad2d06138c36c9215263e1d043b58230a65f11042fc532789c64f42376c6ed0dfd039644d84450336))) (q (ReplayFast.packedGroup 6 0x13a428894790e5a43cc1a847cf89ba13842fc4609824255543e78f6b0fa2182457083d116111f3e5558ff30e5a1ce43e78ab315c22bd45568b090206169c1e88e7895672aa42ed8b150ae62bea554caa90ae62aba555cafd156e2acc2eb8aaa999f0484066932707261734580d0f32a792ade2ec85db16011c9e32b8187011203341c9847b2d0207740ec81c5039e1c9c1a8955503e637ec1508d33264e333a32bc187011203341c9843508f607740ec81c5039e195c00c84352d021c9caaa83510eea2c3c6fd8d33199e173499391e329ae4df411186c119e230ac8cb8f5b00620baa32bc393030e10d423d96810e4e02240e281cf2aaa0d440ee81d9019a37ec6cb85cb199e377a169c1c5086e067211ec43504925a020c3ccf300960b4c2718089072635b46798051019248ec04480c9017e0e4c16984dd19e60144196872723c2376c0c387650ebe1cb432b84e1047a2adc02a8ea11fe637fc55c90571aaa3ff2750c5f50bf2158421c93168caf02fc32b804b19e5195e16984e301120e4c32b87271adb35b41a8465799e6132c32b4de39bfe5a0232bc2d309c233cc26f80230cae061c26e808901920e4c028832d23c2376c2fa84f3047a2adc26795251bfe2ae482b8b410fa235547f14ddb838a343232bc18705a6138426e8393065a4cd42b0872d06a207c455c90572aa617e20c3c2d309c2137c26e80c919e602240668393065a0774025809f2ae602fc68682410cae20b40c39463099618b488585fd20ae15840f8872d06a1061e32b846505a6137c1c98cf3009602fc120805500a213746ed831d030e2c3c3bd93bd2a39376e32b82d309be0e4c679804b017e55cc044832d043a0d443938dff20ad195e16984df072633cc02581dd017e0904064805500a2138c26e823d156e4acca3d863108724f8c8cb85c11bb6378c7ca8657153d38fe1e78b6e85a70e4c71f83510e4e02fc6798089065a0b4c82b804b1bff0b2c0fb94c90541341e02185132c850b4eaa983931c7e0d4439680cd2aae4654a9f952301921e7c11e8cf3156e014476482d300fa3a8432b8d0708c601547ca912928f23ff43178dff0c613e567ca8ea51c253ff65a085f71c1e06047c74ea18872341e07c947a8caf203c75042d39d9233cc0289553072638fc1a8872b0e5a1c9c0669557232a54fca9180c90f3e08f455b832d05a62ae4b408463013e015432b8ffd225256dc6aa862f28f2145cb6b84ef0bf90b4eaa9836b05a651ec0ee8ffd101e341a7fece4303023682764ccf300a238fca9180c9047a2a7a72fcb99174215cc5ce4e3f8726033411e80c9069e377c679804b1b2d377e4d29519134e15a42b389ab1bbe26a26cbc1f32ae534560ec8a9e8f3f01dc18a807a8caf027c6ce8ea51c7d08f611e8121011202fcaaa81c5013e343211ec6570f3e048455b823d00ea07649f18d14847b195c55b80f91d91061e1c99681047a061c18e4cd389c60a725e6c12f0252397a32bc281024233cc04483931b2e1da4aab82210d6e195c1b787310eee2f347fe87d3106e554ca3d955503b249c4667d40706e60dbc66d8ccf025a334a7fec3930502365caab82210cae2f3405f812119e603342e5804b2655172e26f84eb0b952f361b7812119e603340ee804b28f64e5cab98833179a137c27585d08caf0e4c1408d970ed2555c32b82210f3e048467980cd065a3ff428f9111063a10d4b4082492ae6137c8ab85cb0ba21ef46ed511187260a046cb91112aad30f69c08c3c9ffb0a041c98d972aae3ff4888c0890f3e451a7fec0bf0f3e04840448393065a0c7421a968101f244ca6cbc79f065a4ef46cb86c12a4608b495981f120ad365e3cf8cf3161e365a3cfc0f9024202243cf84e11ffa02fc08e4ffd9ffa0ac46d14ffd8f3e138c26f84dd156e13dc7648de386220c546798393065a012c8949573017e087412083512a464ef439586c103ee5b5c349479f862a0484066879f1bc601dc6d185d109d60c543cf8de3062204846798ab7019a0e4c19685cd0b1a012c03b9573017e3b2410e8241277a548c31791890d81378e09080cd2c1a04840448393065a02fc03b8de3179a3ff4b40479f824202243b280bf0f3e4ccc08e859d0fa51e7e0908315072654f4938821d222208a43b28311156e03341968ec91b464ef42e5932709d61e7c28f87cd0c8e46266169056a22333cc02588332ae6554ca3d84e509d6546421c91889ffb555408e81c522223432145c4e3051533ce55b8089019a33cc3a187650ebe1da40648ffd26664f8ca0c810928e60c5c1888a89151e0f3c5504b6d96da2e641e78bc4a8e7167c5a98bb9172e2eec687880f0f2e54c43d954198b9a077476482810d914f8e82a831527953ff667987691ffa032405f875f156e02249f181d9062e0c5418786c91e66506468a811d09de0a72a0ccb53176e081c5b553e399e63ff40648727065a506406480bf19e61da43af8727156e022419693e308ca4102a32c4dd09854f8ea3d946506221b2415893e2a8cb01d46f18a92a7c7027c68695551d922a4a820d0412dc53ff61a78cf387260d4467981d908f24acc9f18463017e2adca32830706163ff46c696809ffb07c4124822d2d263ff4995546587260d440448f5ca7c709d436486c704522c3c18e4afd96162bf42ee8aac9ebb0ab48a84cf3872633cc86b8089017e) (q (ReplayFast.packedGroup 6 0x1e743a48bc10d52089c5aa479d968e2f8c5c38bd70bb64df411388090dd21f6c5b88b5d12a20bcc11b8888843b0e4c10e87650f3a20c43c5479d830e0874545824101920a3c3938437083a0dbc32b8ab901120cb44238a970ff6439c54a8a9d0f3a45ac0554a9d819a0144022804f153a02ac76f8e6122d6025442991e31de23efa54ac0cd15290236019808c95471ba49fa4a9d973a2bb45ea4a97830e0874545884701920a3c066848103b22a5654c857315292a2e0ee88330901211e14780c9030e2f4442387fb1a2a1202423c28f0e4e10dc0648ab90112195c10e8ba1072654f48a883932a7a07f43dd8b068c671d1c3a98bc2843b087455c8633030e03e441b84808f3b175499a8b40843b1e74064828f0e4e0dbc55c8089019a548c10e8aa9008a012c549463387261e749be824101920a3c3938437083a195c55c8187011203340ee84810ff620d4585863316fa2ce45c58b8717061d4c4238b4d2a9a24b485a953727c217542ee86dd0dca2dfc5c28ff3266a1cf425c86c90d19211e0278a8a8c670e4c066841d26fa2c2c3198b9f168a2f6c5e08bd70b96211c5ac8055176d211e3cb8327108d18ce1c980cd083a4df45858a97174a1e4c3194a978e9a03343cb863317c62a5c5b082370712553417b908e952f013c55146338e9a1ba4866894d129e254447488f51222247c3d995410e320bdc54b863316aa013c54a4a97953e013c5ae46338b3e15a429c862d0ca23b7c31980ab152e2a1c54e8ff915252c2e5d18be517122f145ec8be10f321d4c37484b5129e24c4aa6888f96be01545dd479d8482032414786571572061c04481090f3a2c2c44781dd09021fec5898b2f16e52c4e5898b2fa2a23912589cb750dd24334584d1590e31223e0668b6d0b9a2c2444785a11e99223e2b9888f17c12c2e0448657051e0324084879d05e6022414780c90cae04243ce82f71696013c544488fa2a2548a3cecb7717120f3c5b145cb8e921d3c5f04241819209042e581d920a9172e1208187019a12047b383930482195c147879d09ee061c24087fb27964df482a85cb019a1c9c21b841d1572022458586231066014414585550ba2013c0228c170d921bf42c7924709d655cc5898ff32262223c63f855317652c4e4478ef71d4e3942585c5cd173a2f543dd8aed8f322c4a2e5c241019a0e4c2ff85cd0b9641549e5953d043a0114ab94241851e1c9c21b841d0cae2ae404480cd072609043b280c92a7a07f43e887d30ff620cc418879116162c4c72f8aed167e2df45e38bc316aa54a411b838905ee1aa4a8d894e96272f545c08bbf17a22d5c3a486e92d162be2585c0c90f76013c03a4af98d525532576c2410eca03241c9953d0fa220c441987270ff607f414784370cae2ae404480cd15f2397c0278aed0ae62c1e5a38be3170e2d74a94823705ee253c43e825e95db195c0288aec95f30e4c064807526fa1eec54f8749059f2a2c5518af9150e2a6c35182ce84830a3c0c380cd048212040ee81d9039e2a54959946a84830a3c393843701920904447cb3d00a22a12120c0c90cae0a3c1208a8b00a22dea120cab9051e1c9c0648b070112107421b87fb1616090403a9117064e03243fd8393056a0d44a91874315422a1c5518a9f0f2e211e11b876f0712553449688a5216a211c1d481712a6d090655c828f065a1c9c1b790e701922c1c0448657083a10dc05f87fb16160e4c0278051008a223c12090e901920e4c1a895230e5a1d0c5de8b130baa17742ed862d1fe62f22589d49b129e24c45a9954d17712c2e59d8ba3174a0e4c585937d173e0ad41a895230e5a2e845899537129e24c4aa78b15969e01545cb4b138baa17747f98b9a961701d40288b9696132e7471f8bd2960f1a541c980c9051e061ca928b072aae0a1457a805115362a7c3538a86960f1a54a92872706de03241c980cd051e2ae40448b0726fa088c10e8aa900962bd2583c0c90d2a549405f828f072601ec03a84df009e0144022824115e91e76064879c960318143018ebc95fb1a545974af995322a142ed8aa295eb2d245db4adf97a22f3c3538b568f3b022439384372aa90a3e393843701120484aaa828e89d3328c64f428f89d2061c0ee84811066048432b8089019a1e7456f84e300f60334274818703ba1204419812115be138c27680890cae1e7403b8045051e55ca56fc393019a02240c3865709d2077424088330f3a20d4090829d26fa27ec08484f700ee014402786c9182e3bec0928eaa8f3b04846d1828b2269155626e855489d3048439384370cae0224066839309d255543ce8da30b9a4c9c5804ab7987a04224fdc9fb021204cc0968e668b4b16942d185a71939169664885a519252ace55985a30b4a32b2559cca90b4e32fa4fdc1091dea0494751479d82421e74044818709d2120432b8ab913f6334c03d49fb856a27ea554c34f017e0cb4ab9969309d613b4a8c8aba93f7548c41b479d872654f48b483932a7a1d9404487d30f3a47223e7c12113f650fa304c109026a04b46d244e981122ae432b8727086e07642338ccf25660484aaa80cd0c1217dca8c87cf09d22aa45598ab7210a1ce49fb85110ac12ade57c857316252ace55983d115be15cc5714ab38b4a3dc473c881102062b8a274c5f725662b845838b0b09d217e42cb908516120f4465044e98726) (ReplayFast.packedGroup 6 0x100c2008429022e12ec03a8ce7065a02fc01e8a93024e36ca01ed555037e376c57484e709d600f225dc089017e045c0cc840108060fb41c98e0500f6138c26f80751afa0114543411b8ef22c3cb4082470531045e08d811708520664044840108060fb405f81d916d612ec12bc257163d046e08b8a9b085202241c9811b017e0d2c027840315ea163c3648f55054e3cca2c7c40107da0cb422e88891b1a27e208dc1d9023607640cc80890802100c1f680bf102212eeaaa81bf1bb613bc045829c822f10a404484030976045c0ee8a9b03320fb41c9832d017e0d2c2c78ddb2aaa2a4c408c131163d023621b84350119163e04f803300b618c4230888928420a1404884e526e1046e0cc808908060fb477a811b024610dcaaa8ea2897710a454d8aef0112066425d811b08c23f7225dc4290112101457887fd023610e4579411795360224200858f0112100c20285f7153610a40cc8089080610145758a9315e2045c21b811b8332022420083ed1afa2a5a08bc40108060fb425d811b022e13bca0644bb80ce100c1f68ea3024612ec1a58ef510222a2c23684711eb12a76b4e808895371d7c2148089072654943c58a9b08c220ac02780450c661b0a54dc75f0eea02241c9832d2a4a1e2c230968104e25b8a214c08908020fb41c984290eea1d7c3c58461152f1cacb404a9588561b9459449f984925a02395c0bf049119f60188f4088531cac21489f90cfa012c0cc808907da3d3422e80bf1afa378a4fcc19903ba18c233ec0510112100c20285f6859f2acc16742498cfa07dc12482988e5701440cc80890802100c202872b03ba0d2c03a89f889d32ae4274968093f3163c2fb8a8a8e5710a40288199011210042018405069601d439589f91517480c70249f98c6217da395c6310b1d10a6028808908020fb405f8055009610a4395867d15711cae20288368cfb07dc32bd4c9053d163e5648acd0ae62b12214c0890802100c1c9847100ea0d2c05f846103320fb4416858f0c6630ac32b84e709d610a46c6824488533ccc0488c2f0851195e04484010b1e0d2c3198c2b1e66100c03a819907da06fc214463381120d3405f83ed080a0cb43bc9681048e1074a6487ad22ae30b22c7c089069a02fc1f68405065a1b049de96810cfa091c20e94c915765464616441d89d6008a0ccc08908060fb42028393065a18cc066828b083a0664275858f0b2216347f99053017e0d347fd872b08c2222402a804b0d824ef401186450cad222636490090d7d1cae31981dd03321634317419981120fb40df8089080a18cc0ee80cd0806174426f8555051610041f683931112188c05f819922161cac0248a868e570e4c31981dd1112188c4fc8199886e1cac0cc49f981120e4c3198889017e188c9598405019a100c2e884df083a10042aa828b07da442c4fc86c500962a1e14e8435048927e6044840107da2c3c14e48898112101431981dd019a100c20e8555051618bc4168461106a1f3c3bc93bd00aa1afa3e7c089069a02fc1f6840507260cb43468cef266a2aea3cec889157a109c55f441d81121004066840508060a2c1f6940d08391cae04f8482883b0e4c0448405080618cc0ee80cd0e561deca8c83ed08020a2c3e7879d266a18bc01c846108391e760ee86230f39222655e8acf159a2b4437487450ffe2ca23e7c39301121cac3bd83ed065a1174b4091871bfd1cae0448405080618cc066855507da1cac3bb89f909c2222404f87cf1bb617f2444c393011218cc0ee80cd080235443ba837306de1de4a3184830c4622224fcc3930112101431980cd080610046a8872b0eea0dcc3bc94630ba216343e7888986960a146158d2b1e6635fc6b48d4319be211e15396548f9f0774237862e8e5702241f6863303ba1cac21c8393105a120c19691871bfe2ae2395c089069a1caa3cec72709051cae044840508060334145840107da0e4c19686570d1a1c9e21a829c8d1b124c1969681230e07e401146578a3e2aea319c0890806101406685cc89d355bc27444b78156011404a4429896e41fc2148db102623992214c42920fd13a63ba877b155634146c484e9097510a6093812b1b8500f601e84288bef1f3ca2344e989d217dc0818a9910222a822fbcae510222b82274caad10222ac225dca9f15c6040c55744b7950e2a6c1038a8888530dac1b9824501211076122829c874f17dc6c542cf97b22f042d08bce851f137c9b8424192be0bdc4ad421d8ae625ca10cc429074d061e1e887b681130e4c0c3808906d627e2044c21d0d2a549410e80c9017e0a3c0c380890d2a0e4c142804900aa0864110c9a30045022610e80c9051e195c066839301121da4110955681130a3c12080c9043a3b4434a8657030e02241c982cf06a21cac89b868c859f0a3c064821d182e3b44167821d0d2a02fc393836f0cae2ae404480cd00960d3c1968aa92d26008476c86671d1212dc5ff42cf843a03241478657030e03341c987652a7a2a2c110841d15be033432b828f019208743b283932a7a0884167841d8d2a086402480551a2213a2167c0cd0cae1c9c14780c9043a1d941c9953d030e2a2c1108c17083a10dc55c8051059e2a7a110c695157208841138ed120ba18f4346907d091e144c37e8d1109c612ec252441d872654f410e80c9051e1c9c21b841d0cae2ae406686330e3e)))) (q (q (ReplayFast.packedGroup 6 0xdce20083ed0cad0a2e22e8769065a0a2c1b980372082083c332863d0c82093a145c76908c25a02136c483086e10e421a819904da3dcc393426d86d60dbc136804b099e008c320866a84db1b1c31e84290cd6129426e84e3096e1bf48948852809300f43b4808908020fb41c98227009e0154024826d019a02fc14584a5090a1abc14084830cd610dc0448403080a046c06685cd157212ec39e8c67074d0a2e02484df09c6008c393864109060a04332411b807a1da4044840108060fb4202839303ba033408d828b044e015405f8427009e012466284e30e4e137c01184830c824084332426d86d609b42414427807a0a2c05f8055044e03343b484eb09c2129433586411cd506fe2cc81be8517046c0ee80cd007a1da40448403080a0d2c213804b0c6218bc14585550b1a4fc433584930c8255ca230c7332d8e1992213c08903ba046c01e876909760d2c31890d70b721212169c48d0cd5083e21a830f0905046e06684bb011210041f687fb08de20b408d842705a6169c2c7820f0ef211845fe8c5718a630fc6288d0f08561b94a9c892c88c3169c1f683bd0b9634ba107c58f0236109c16985a7105a0224230846f0ff6077406684bb08020fb41de9681046a083c2e585f70b4a30346398d0f07121aa484745a58d1a1d1465a85a5242632bc4538b0f129a433462f468d8f2e1ed45c98943085624c465a8d0f184917de0938ec28b970bf41798c25181a300458786ff0dca307a107cbfd18ae314c68787930e8a083a2c7c3930112118419690090236109c16985a7019a013c57b808908061004027803d017e015411384610236109c169882d0ff60774066876907da0ef42c7968103324dc22c7c0750b4e163c57d8c6d0b4b10ac3729213243a4f822c7c12702563342169c82d011211843fd80cd07da10141de8393065a0b4c63a8cb70b1e308c8048cb10dca1bfa2c7c089077a101406687fb084e0b4c1f68c75105a32dc3468879097632cc2008c5508c20bf41c486a904c608d411c96810ef232c2169c82d01121fec25d840107da10141698c4118f231ec2c785a5181d163e044840507da0b4c02a8c7085a720b40448461097610141698cc90b1e5a043bd85691979163e044840107da1caa169c427105a022423087fb077a0b4c49686ff0976022420286e90dca163c4088c65161e331a2c7c089080a0e4c2c78c31009e2c422c7c32d161e402460242d3914a42d416944278bee02241de840507da100c25d80cd0ff620b42c785cb17ca109c49687cf111d109e3cc842b114a42d421384b517121b945878bde8b971e5c3da85cb0e8a2f0a2fbc089077a10141f68403080212ec06687fb105a163c4a1893d128a24c4452891f0bee09443ce87cf0f2e343c2138b87161e3b443db47cf81121fec06684bb080610145f0881117891ede17e8d0f17ba2f8c37287188f3b2dc46878b728bef24f44528089077a10141f68403097603343fd882d0b1e1f3c044840300aa013c549458f97462e945cc8ba10f26172c3da89431262343c58a411b8ff612ec044840307da10141de879d0b1e046c5d18ba10bee2d3a08dc08908c210041f6811b0f6d1f3e73e8b608f6f163c3ce882d0ff6033425d8089080610141de87b716ba2d6c5aa8b6116be1d2454a47b78b1e20b43fd80cd097602242018405077a1edc2e58bc30f9e2f123dbc88315f224b449790b511ea1edc5ef8be50dca10ac955488397ba2f8454a8be2884f109c1d245f78bee343a2d2c2fd0d520e24408892d126a220c43f85a518b22c3c63b86338472098a2d2c2fd0dd208dc21782c885a7022420283bd08561e6410c9213293612d408085d505a62fac58786e517f1163e319858f05fa0224200846108de0fb405f85a51a5227e2408c74915f11a363cc88a5216a0864909949b0d1a2fc23e7c0890ff60ef43a287b7128624c457c46338f3a20b43fd80cd097602241f68405077a18cc6108c25181a308c215874516521b943748c1f161e30023cec58f01121184237803d0802100c1f68227017e1694027879c8c67163c044846108de100420183ed017e0d2c2d2863300a21e7603a82492d02347469482a719b518ce04483bd080a0fb425d85a5183a302c41687fb0e9e1e5c3db893d114a42d410c863318662fa4909949b0d1b04042ea82d28c6707742b48be7182617ac31645f7aa621ee22c7c58f0b4b02241a5882d08c2033401e87690c4616943998665235619aa2d2c089080a100c2aa828b069602fc01e876907260cb4346851f0f9e19922c7c089069602fc4168461019a12ec01e876908020fb420283bd0726163c028804f008a18cc3638c191aee1a34332458f8f3a25745668ac5047a15a43bd8ac68977022405f877508020fb42fb92b2885317ec33542cf88721fd211ec435047a09120ccc48d092619aa08bc4391056120a01ec0cd0112100c25d8429080a00f42d28bb0807b00f40ec808903321004201811700f6137427082cf07da10a405f804f22fe18b46ed910b13f10b3e2308630822f00f425d84290112045c0cc8403080a0e4c196804f0b1e0b3c40882cf08c220d460b88891c21163e21484a9022e163c6f3481183b218c22fbc46113f1163e044834b022e466401e804f03b210a49808a9d0d9100f60448401080601d425d8117080a00f46e281dd0bed00f61c9808907da) (q (ReplayFast.packedGroup 6 0xa9c2bc90c29787123c24684d0944f28e450b83bf144d2f0652085670aea2efe51f951913112ef66cc87c09773124c24684911a9a353c3e04bb78ade15b44ca4a55949e29545d9c491091e15e42b6898b28f229325d8c7610cc5087610e9516975f2ebc530856b13292ebe2b4857713192e9601382a924c601aa5d1c51922cd2e860529152973f03d40204b9b86c242c25ccc03923fd2e5e3188b769727145c8dc4b658e123d5a58bcb65162e2da25c5c4e320452e2631291b0970f007c08c83fb023d16c630a85b0970b1414017816f01022e0e98491769703182c9714b7f8b92033c2e74b7b81b259ec0684b77a9fe51725bac70f1eb12dc6587905d0ded2db69678f708eff1dfc30f8c9a96c30b8c36b82a105360eac1604b5f8992496a1aac6351222228c1aa878096bb1e6c3ac88230f991a9e103874d0d4e553c49a892f120623d43298723279d2d6e1c3936d211a2d025acc30104ba0d5c22c4b5783b245325aac2bf0bf50d0e0f982b306852c8659085750af2314a5a9c03522712d3e2cc85191e2d149e293854c96730e241c08c08867b1d44102833d27ae2ce25a5c8352b01195e19e86571fed22ee44983408f93205c18084548f7303ac3e4445b85fe116c45d87b88bef41bc4964111822210f42fb47bb881e1eea5a4c1cf22992d1e1cb831108f52d16351820b033d2d062108454967f0e3c200847a96770e1c22c908d26d92ce61779546965f4c8c04a437f86fe55124bdc9bb137e15c44bd4b2987362cb258fc1d920312c5600f80d096270e3c200847c81e703cc01e424b8ef2092c1bb4b11a16e580a587c6f704961bf2585c025055601aa47fd35d23491b8676c868f0926008a2f1c5830a06018c30b941128621b8c370808511fe178a583c421046e0e0c9894afbab9e042257bc2a902112bd627a80971ec12bce1e58b6495e30b448d94aefa32e4194255913a95db0d2c15994ae95cb18a4a97459189e649a429f85452b1200e426584e70b2212fc6b293a50e812b8e821878728c52b8627984cf286a129432a865b0a7e147c3e085ce95bf3c344634ad98566447a25fc77b0ef212fa568c6852a1d2b3e28f853f22f64fc2566c36106ba0682564c4f30a8e3b4a563c43505412b161fb829e954b13b4249849109ca19743568aa50e812afe3b1854c9577203c51b45ef8bde52620b1c23705ee058a377c23b0dde1e0255cc43703412ace2818081276a5582558c5032b36509c00093b6955f180c2c19482955713d444f4aa984e6482402f80c904552a7628b88bf188e172a54dc281015246a42d24a978286164cac58eb10341250601c84cd00b91cf61f293c28db302746ee44fb90561fca134c27905da0a8c6e2826902120a9475a8eeb09f63b5c0188e270a064f2c77a94271dd60bb40188e2711b2215439e80010db11cf6a25902b0586455477e46d9a796389227dc26902120a9475a81f304f2371415185fb09f6197c93a95bc89f73bec3898eea84d309a475a82a304f237148868ed7005213ec7138d511c4a3baa2e5c8bf11863fc446e85ff2cd113ee17680310b9509a613c8dc5054607cc134834309f5172e8868ed684d309a4b1644fb8db213ec26f85ca89f70eac27d81f301ba055c68146d983e60a7c27185cb82ae01ea13cc2a902120a9c75a9489054e3ad477585cb04f23b5a2e5c65f2c5109e61538eb504f21cf43968eeb0c92019c1768495004e00c498086631c4e09ec8948ee1005e126c17985ca84f33bac32482a902120a9c75a86db1a2e346417682a3242a3b5c0188e2704f21b5c36c8efd0e821c1432e8efa84f3009c59182c304f23b849c8901284f3471c1d58d171a3209e44a08a95ac5a02c4b1e427983e6345c68c93030e2609e477d46db8db60ec48e34541816a056c1a5854101ad18de3a68636950f055c89e48d1804e2342021c0430d12130a4fcc2b527a12346a90919c84fb025c13e48978c1e430a245c4cf0915223e3f782d90e01220e23788388077146c01d481184f658b23fad425011d1706219883307e611fa2dac5c10b691f3e1cd883516591ede21c91d88f3b0d2c9c547338882499a395c44120d91c9e3a883d706791b7e3ae95808d1b4dc402e40ed81da45d232bc903112d19062928c668bef0ffc9c645cba15a512a2d3c2812251136626c8601281513562a984d909aa181c2d388fb2d1d169e2a984d511a21b7a2d2c5a5006e00d4a7345a580b2016c13880fa8b1f16fc2a645558b7a1532274c5830c064a0a25dc7e5175d12de0b28a8488c3133c875445d9916474c64744298c0a569a213c881126e55321d3c0f901550cce196833320650dce1c0909a8517416402f426d820a3492124ce8f15b1046e2f8844501d61fd439c8564817f132492d84e30daa1294253852523bd0226044847108be071408d840108060fb420280bf2aaa0924274403d81f200f211ecec116023afa01ec0bf0236022401e84bb08020fb4202883704922ae201ec089069600f2024c7ad22ad00f61c9803d017e033402484bb0ed20224200840307da0cb4136845d051608f436396c72d0206648c38e7e847b02241f68393080a100c200803d0ed212ec08d8049019a02fc136809f1bb6012c028831d0cae1734010823d0ef655bc6c5428b81120fb42018393007a02fc200876909760124066826d0516012c1b986410cc9) (ReplayFast.packedGroup 6 0x9fc623831500ad1016202903a98a313b427284352da9311e044848d187e2b1c620c021225d30fe7bf87091f2d1e7e26f879e958f007c2408c3f2a0210041f78ac71b72120a563c4ed00422b1a61fc4ed004230fc2418435053530fe240838f073213b4010801f2d4e0a7a61ec9ef101e27b261dc4ed2af130ce044848d154f3e443878f7e822b04545534c31871e0342616c48d0036123caf14c2b87da0a7a1a9cabb011109960818e7684bf09941a9825e984b4e2410282071421308e51586b71575308635b8a48983f007c06a4c1d8ad2296a60cd071053d305e1cf90268aab1d8c2aa444d889a3ce42298ec4889b11342278eb887e70fcc204829e982715c44be4c0d981a276a607c4ed004259c423e84330541303640789d89817124c2478a35213a272a604c5e90ab9301653b86a314dd30063bb879b22ad1c9e1bd872697ff29f41ed8a3697fb1d6c3344bf9804241ec3c4822a97e328044078a0297bb291c35489cc95bb13b4275839b15ba11fa5decbbd14d2203c5354bbd902a206c53e4b97948220545244b778bfe430a5b6ca0f101a286255dc97f157628e24bfc81d102e29f22a4c81d14d106164b9880f12e903fe0b792fc8113123c7d98fcd01fe1524013818501120a1c27e940916ee3d644bf827916da519c30e88db2192476c299940502423f7427584df092612445de85d092ff279c4ae967d00a225fa5bbc549244e03fa2a4c48d01fe022427584e51db63e0c27e861d0a42236c46c91db10aa152404f8e43186e4e0c76a8f8f02c23a2c5bb958b0c611526044848d1db60614010801b003e123c7ac92ef1e322e5ca5a854904f6134452094a904412e5e7b88b6d19992e1e84e89708f53291c2b68a3e8ca726242bc8a46835b124424789730af215b44aa947912d503fe07f81ad17f236da0d6c0ff011237240d686531b42380430e80ff1c02599c86d4653835a03fc6758ce9011213b427584df09ca4cccae3958b028610f4317893b0f5106b607f848d1bd62f7407f80891b92381c30984eb09ca30dc7078b971c0106160c280ff170e381c0448dc90c26194c29c848f1bea06b424680210922006c00f863117e2545c5278a411b6e15340a0963a970f06b40ad80ff030a2e1c6db848f1bea2fe6329808917e33724700946711b2215476a8bdd95ae36825c3c1ad0926124407f818519d633a43e084eb09be173c2ff848f1bea02245c381610c5e38045ee90db1b4106160c28ad70ca52f760c88b86830b194c0d682a309d6137c2498491091e2fc46ad8d5d1c923e8c2818bdd1f4e1f0486285ff03092f762478bf11c923e8c5ee82a30ca651348ed88db2ac12fc672d8bdd0546194ca26884910aa009c0d692ff270605847578b8789d62e1a5dcd09f1da9152624680ff1bd6353c0448edb1a9a137c098812317e23e1c745915717721524ac34bf1891a03fc6f580891db613b426f84e50242048c8b28e8a97d7215446596b497d300bc9634be58d3a1a7c4ec4bc784861a4a4fac9710dca25da0d6cfcd035a03fc15189f517ca3d647b8848d178e37ac721812f19952f1e07f82dd1c2d27d607f8089091a123c6e48ee51db616ec71341ad8112123403e81ad1db6027c5e341ad9f9a2fa40448f710546123c097806d23b6236c04f8f590902112c4b2870d13ea022c4db81ad2cd20b947da41ad835a28ac028898693eb112c4fa896497d3027c07f8fcd011237247b8801f1eb212042258965145601444c3861d146218bc31895c71b6e04944d085bf145a03542bb92b3146d2f967b880ff01120bb42258481015625924faca2b00a6272c17b89f481ff03fc7e64be387fe0a7a5f0ca090796286a553c9d50d5229c207fcaa71eb2029407f4bdf87820efc4f040ff954e03fa5eec0891dfd2f6e51b89870ae228ba5ecc4df00f2101c03b4bd3a35a455a553c48d1f32123c5538fb297a325841df8962954f1c347f682ed011213b42728eff0062396ca908aa6979f1c4c7e64089979e385c051808885b70b6c8094bcf97a22f3c03e82dd0ca52f465e88bcf1eb2194c5e98bd7804e126467f88bf05e632ea5e9c653179e2f445e98bd5024203e400f921897ab30eca024bd397a2194c5e98121029e4c6c7de4bd381f23d64329801f01a603442998cff16da0a9c1a58f2897a3123c7d94bcf979e02a40444bcf8ca62f1e0188e5a8ca712347cc4089891a3e640448f5909be4d4c2478bcf178e384c0448f59091a006caf182731b9e194c31d4bcf8112489c7ac465381123d64329809f1b41194e5e78652978f02247ac801b178d2f3e2478df509d613949d085cb1c1d2f1e14091fc8ca7123c2468653178b1a5477646538ca638040448ea51eb1194e04480ff9eb2137c9a9408989be416c70b80891e1e03e44b3848d1f06006c02b895524de1af407f8f2881133c3c00d848f12ce2f1404480f900ae255493786bd1e4203fe4b982a70aee33fa044cbc51e1e259c01084fd0ca603fc02a895b011225cc95986b72db62584a36896e8113259c7878bc509fa194c02a895b0922123ca3c896b01ee1a545e78bc705520bec0cf8965011225825e7c2a7178f15a467f465392ce1a5400d805712aa1aec35e86b512de25cc4b886350e8e0e2c3b689351206194c153857921892f167878967091a006c2478f7b09fa03e402b895524de1af478c8973004a))) (q (ReplayFast.packedGroup 6 0x4f4a1ffc01f0dbe2cb485e8393891a12442df8c3083b721a444541cd83b618c2081c97f103103ce08180f3039a048400f80d70dbe0342132c817104229aa081d2b301e703cc0448abb07fe26843e681cd01e60224081840d0fa1040e19687651802007c09084eb023a13b401082651476286c4028a310b7a034c39d83931462048426f8351227a123408181c7179a36ec0928da8838f076c4b24103891a39dc6eb8103024626dc0e38ec484cb0cb43b28c01003e0484275811d09be1234403880d145216f41e180d30726103473b826506a211344e149a1839a04840798089003e123c06b80d1234e26842de881d145e15b451849a1839a048400f80d7103f1d8c3e5c48d09221532132c3c304c90ffe0e6812101e6022400f8a3713420ffc2de80d7011207340798a37134216f43e68121003e1f2c06947cd8eca1e841fc87cc8f970e4c3b289a1024213ac26f848d003e047451283c3081a0d4473b8103137e11360e3844d1d8a4f640918dd6881b13b4010873a87ff12342488abf0fa20734276802107fe1e84206873b881e0a7a206c121003e035a1ffc1cd0242007c3e5876501ad07361ff8089103a1cec1ff840d039a022440f85c313432084534481f8e76207a3c4c493091a568a39dc78907fe10340e680890e76170c5ae897f9042202c536473b8e760ffc4bf80888f130ffc04487890e7625fe40b8c208e7710340e6873b12fe056ca91497f8e760ffc20681cd011225fc40f85c30eca422c406497f89da0084562481f988e022239dc0f301121cec55d873b07fe10340e680890b86204e4108548901b2034536880714d1203640f880d14fd1cee409873b039a10342e183ff0112305c41089d28f131dd4206849309221f041ad90268e77204c3ac81cd081a170c3c4864907fe0224246897f0e76346c3e68413184925fe3ac87750926123424887c122ae2d743d08b6d04123c2c1df8a21101a28a2409c7891026285c524897f2096276a4bfc48d2985204e5f183fe8f130ffc20681cd01121e24249848d0b86204cb468a67103e29c2409c9a51042299a3c4c3ff01121e2440b8a728f1302241ff89a512fd0ffe0798089092612341ff87890cd612143b08c228f1303cc51983ff081a07340798089091a1e2455d8f151026272c1048207141230cc4f2481381e63164827478989da124c01084910b8628c4404881b147628dc3ac8b5d20e2204a1ffc1cd00420ffc3c489a10822104c11847898f12268607983ff01122aec4d092b318ad2686010907b2a691e2620681cd01e602242e18a311012206c51d8b5d146d0ffe20681cd01e602241ff87890b861d843e68a310f3620664048a3a8f1303cc0448493091a2aec3ad8c230cc50ffe0e683ff08260ae40798089091a308c96243ff839a03cc27683ff0f120fdc8e3478981120084115878915750ffe27683ff238d10360e6881909da03cc20689a114711036079848d17f210342428a331f221a5c3528c0a881b12340448bf91e2a3bcc0798c55134a28cc62c89cb0412081c2064c598d7a28aa206c9e5081a28225fcc0890f5e03cc55d8089091a3bcc3d784ed00422fe4562c40d15892fe6079848d0042315c96282b917f208c262bc0890042308c51586bd045d20665f1881898ab02243d78c4781e62aea604c491091e30225f1c817011120662768819039a26863e8899f882600845f14819903225fc0444819839a20644cf8c21134230ce2069522934330844d08a17134a29cc24694c313b530c63ae854c934b124c24689a49843124c2468c310eb630843314c3180424acc11789a1a09629224cfc819091a00844f7899f134208c4116907b04ea0bfc7a049a180421e24959822a933f0734249848d1342267c4d2c75b0cd526862768021158a548a4cfc81914e627bc2468a1704163c5240cc1cd09da00843e887590f961e84409c413053d09fe249848d0cc619ac35c95c0839b03cc04489a1039a09fc4d58813103220344d689af0eb21e6c3e548139026267c13f92b31355204e4d4801f066a034413f89ab01e6268404490bb102e26b213fc1cd01e626840448813103e201c4d689a9135e4fa43b189a50aee25e431889a903b6255a0e6c0f3134202240e6881d1355073607989a10112073441089a8839b03cc4d081cd217625e42de89a509d6137c248848f2d5a0d842b0856b134d073604484eb09be007c4d685d1102626ac36f927881e730cc13f80f303ae007c623843903ba0734618847c839b09fc07981d7003e13ac0e681191866311c80384ed00420a8413f80f303ae007c27581cd023230cc623900709da0084183829e988f09fc07981df03ba30cc044848d187e13b400d84e50dfa46fc02b40f381e631546238c33011212343e88ef314d6202454040f384fe053c0794c5584fe03cc0e981cf186602245de87d10b8a3154534898f0aee293a62ac81b12e5311e13f8c3316ba0e6c26f80f303a60224275848d165a1724779897481e730cc13f8089091a007c61f8c5118aa0e3c07992c327d611f2619c27f186613b40109233188e315613f801f2065314e24680211a8e3d046f39157054e3c5432e8230988f13b40108c2a986710042038409158f022400f80d101ae077436f8bbc87e713b401083f284ff02242468c3f09da2b1c0108af10112123461f8c51158e30cc00d847f28f6) (q (ReplayFast.packedGroup 6 0x20fca8b817f0df625c494886e712c63d247a983c50c0604242198f4e9423045c3fd848d091e20a44b98745070e116445c8931178a1db2507ce27060a3b0475e848f1e023aea4c7c777091a006c00f848f09a2263c8ad80550bda17a40774a0984861ad4347498f891a123c41f86bd09a1117e52a845f0aee15d4534445f931e117c4ca491d9412263448e898a9413282448e856f149d282652d85751499281e4ff89a1940e268452d857914c1281e4c789950ada26324ffc4eb09221394247855d13fb158407585f8936f124424780eb0ac926a63a88745142926862b8856f14d124762b58567131d1fd63fa80909177137c03b8bd91691226e11f95b090f7008400d801f10f52246010801b003e1a4a43dc9652a2e06cc4aa43a58f2e107c1e283a48bef25cc4b183870eda107c1e285f68d2706b4a8b426584ca045c51c440d822e103454043f5892612343ad8662860b0fd4140830488c71a5408b87fb0926123c35f86930dba1c62182c48f09260fd484e897104e6118c1824853986e3f7a231c69d0d2e25cc231896e860b027c1fa848f0926427426f848d10a60c1403c8f9103023842429c97109da13944af88198df61b9c7f443f585da256c4ba83f506af25cc68786a9125a42d430c81170ff6124c2478357046e08e440c895f12e225dc7fa86dd27c10fd61768c2d04bf1a544ad801b00b61adc358896f12e21d3412f8207041225744b083f503fa548a1fac40107ea25944b18383083e31a212fd3d504bd2066249848f046e08e44af8fff12e12036249848d0e861d343a2866b14e1202608b87fb148e287450583cb06e5201e06f8ab88f9b17645324619871218623cfc6e714f51d5e37289fe8caf247448d8931216a343c50090cd14fd190e3c187408bdf0f5c1e28a068a570e0c29588b909f617bc512861984c6422468744fb870613ea2f7c38306ae08e43e483c5144514ae498887d1a1e098c11c8a7689f7107c1e287c889af1a5408b87fb0926123c7fa86dd161212d223fc41f078a1152231c493091a2ff2217c42f24510cf6199833c809310e402441038bfe040a13fc75b04fd117e2b98bb2889b02c45cf443f8e2a2d92219c15515c90cfe3ab833e82c71aa40b1440380724ca21ffc80b23a50f9e28283e687e3009c24d43998a5617ba021c5130085045e3d7811686f31424891404b8096529a1a9c51317dd0cf605490fe8623138c3214307ad8e214a16ac4cf1ec505ee093817a839f188c6ab413b827648b20e3c03909ad0616099861882ff124c247928c822f022440781c70112103408b81cf087205fc0c28bf1060e120c1af839705aa124c247869517ca1a3c53b4307822e25cc0c281c7043313b40108296830b045c0e38185061e25ca0c2c117038e022420681cf087205fc241838f142a1d4424784931ffe29dc1cb8c0d04720e644ca8be506f212041de8b9b003e306c1028c3d2a020fbc4d58a250f2e0dfc44888a5043226fc0c2808b1a190b5608b81c7011210340e7843902fe120c1c78a15073226541cb8c0d06f212041de82f7046e098c43d889306fd0a5e18a829a839f203c53f4117838e0e6c3ba817f081a124c247811715ba11fc1b2836b087210cc62891572566286451486930e861d6c1e58a4b20960a5a08bc1c7073605fc20684ed00420ef40e78bc320961ac435b92b30f161d0c39482970872045c57884fa859f30944ea89c70416271214bc9dd14f629d450c837d03af082432b41cf881a292c0e3839b02fe045c0e781570f3d073e0bf81c7039e0ef41cd811703ae0e6c079801b00ba027c02d8b4b2566411c10783150eb608cc34a829713ce0b744e682071b990a5e4fe89d513d228441be833c83af0c5c4b341cf81122e5c0bf81c70736022420687cd022e24fc21c877509da13ac24884e5091e073c82294790f161ac439482cf0fe617d437d80df05a9073e0e3839b165a05fc044840d0f9a10e423f801f039e075c20180d283af205450741cf866a307a0e3c35304ca071c5048751011228ac5e1904b0d6e1a5435889cb146628d41be8209047218d49e9870b2549071e959835282ff09940bf8089038e205451841c782fe099422683ff081a28ec6048a2f038e28b42b5898682ff11340bf81d707fe007c0ee80d282ff113420684eb09221394247817f06da0d9421c84370866012422f8a6d1452270c2fc875f0aca286453283cb255d05fe0bf844d073611f42768021039e0a7c1f884ed004230ac56341cf82fe11341cd847d080e2c4c563417f811210343e68463089a0e6c0bf93fb09f505fe2768c41060e0a5c044840d0f9a11b427580210036007c803889b087e05fc8978119062a0c440e780568f9b2054536444d889a203c04447538476257a39dc73b03ae077c4ab473b8042006c00f89a903a6545a226c08904ca28dc39d8bbc881b0224206844c8e77077c4b9404989da13ac1b78433009116fe0ef8482889b200c3ff8a7c881b0224206844d07fe1cec9598753142e1d5c8228e710b7e29223a9c7ff011116fe82586b10b7d1cee3ff8a568b7f02243ff8a73142e276c53c837d04121b9434d88bb121d11363ff880914d5103613280890ffe28e2132c44901122aec5f1826514921adc5e1426597c60224539826507fe295c3a98a491786412c34a86b113b64acc53c8383060208e450b86350412) (ReplayFast.packedGroup 6 0x546440f896b0ace25a210ec3f300b208744b487630482008400d801f0f9616f4a8b8401082e0d7460744018042007c00d840100b1105e1f98059043a25a43b18241011211f41ad839b180225cc402897687e70fcc02c424189be17bc03b821d00b213b427584930042124400d84e5003e105c413883308f211bc49f89692a2e25dc4ab87630446190c3a0877919e2441c120464389d6007c3d087bd023a368a20bc059127e190c3b18c01082d155624684910aa91a2e3ba89728c8708744b445f78ec630022f7c059043a123424889690ec617142a642158926124410a81150ef2109c3b09072884f124c247820b0d15087602c84930042124400d801f043a022421387770f3617bca8b893f10361d043ac89728bdf016421393f912d61e6c3bb8493092224fc3a0875908b715a44b94427843a105e044805912ee200ca9d8972843b0164010801b003e20cc418821c848327d46c342238482088a200c83310621a4a1e8c6e90f3d0f2e7e38357ac463d52131c38904721a84213826284bf17542ed85d7138226dc53142418baa175c4db896a80b301641ab419f921a1b9434d4059833e5494120805904be25d21abc24106ad0df624684910ed61532182c2290331090602c895b12ea067c02c81d7060a006c12082fd086a257420082890212258c1e889571692015a0cfc975022e1fec0cf837d0d2a25cc4b08373082e01644ad82fd12ba09044b0897507960a244b141dd83ba406220bc19f06af01644ad835712e90df602c8c2c842b2f944eb86a914ed07062f78a26833f01640cf875b0036016c02b86b70cd9067e0cf8059004208bc1828f0900b20e920cfc059004208bc26f819f077a0c140eb839b2122103441a8215290e01dc0e0837d074b256c4b0820912dd0df627584e50bf2006c010801f1e5e25dca8b82238bb6256210ac059004208bc26f83050bed082e276801b09ca007c2478b0f0dc21bda0ebc95b060225920cfc059091a006c247805b09a21adc4ba86b112b625844b7897106fa1d440eb4107a13a17a2048c69d13d9023e2498491065a246202cc08f09be3d840478059020e0e440488417091e124c4ba8117073e20e47ff819f101a082c144897312e21a7410a420b8242123c249809112ea045c02c8107073e20e47ff8391060a2594246895d0d1e258417f820b1e824bec6ea4107811e0ef449f8975022e0164485819f0ff6024411f82c3060a13b426f8493091a0084248848f050a088c03c896512ba0bfc14f83b1075e3d147a08dd51e8e39d41d18741006213f43c18e3912e6041c863838708b5088e04783bd00b2067c4ba81170ff60244144896512c61e5c1d288ab128e369c3da896f07ea2032047c19f012208fc1828223011e0a12111c10900b2067c4ba8091060a137c1c885ef051201e435c89e507ae2782047c109127e01640cf897501220c1426f8643058201dc1448223011e548c2f7c5ef17c1023e272801b011e024411f830512ea045c02c890b1072110c1bb93650fca007c248801b091e15740778055019217bc5154215822e1fec10a4223860a02440cf86430d2a24fc4ba811700b2242c00d84412a221af4111464389be17de03c86b912b9088e40686b4842b17dc4b2405981220c140cf8975047e0e5c142843509be006c10a807717b222ec090847b00b21cec35e81ac842b1a5408b87fb04460b041de840107de25844b187510f2e1ed410a893d12e622944158e7d12ed088e49f8695022e13b42498021092213944ae829f0d720ec41f68c5312c200c411195b112e633c432146b9821250ec6528e448447045c3fd83e106e5067e4ba81170ff6124c24781fd04460fd4112822712e625744b083e1033e1a5434e8b868d1f25944b9896112e21a74661422392ea045c0488493091e24fc35c868f044605fc7ff883892171dd43bb88388e4f1c3433e422383fa045c3fd8493092225544b2896f12e20e143a68ff7121623a44818845125e2514393936d12c225cc3af82230eea1d044ae8791279d1a3e048823f060a123434795b100623d047cb870d1efd1a3e0488975047e124c247896704f61a3a4b3c11709da008400d84e5003e1bdc415882d0d251ae602a89668d6b259408b87fb051217da2f6ca71132215c452e45e9980a168634b869d14e1118eb4590ae8123139427680910dfa06a44ba897712be25c43ff90cd129e2444498954112de0fd44b9869d215e258411381998ed206621fac6b907e90246048843904ca1fa42d0882912ea118c4b245a18eee02441b28493092210e413287e30e821f9c4ba85a112bd02464ba8117012220b441588908353124c2478bc6812325d408b830509da008400d84e5003e25944af82f9012206a4231817f10521bec4b895170dce3d243068f5288c7257c17c8421022e1fec276849309ca123c4b98745070e17a437d82430d1e1a5435a86af0eda402c23145e9870e1d1408b87fb2522258c1e28c6908aa25bc45c9593126225c434e876c8353259449f81170eee124c248801b0fca1f843a085a1105217b42f4897312b225ac4c781a900b2255c065856912d1024649f8975022e02444c789668b43259417c8117060a13ac26f80210036007c41f951702fe1d744b885c912d21b9c2d08f4e8123257c4b282f90842045c272801b01220c1427684eb09be008400f8a0f1422)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c747aa89e70a0e43141588e108417292c213820b148a1b947f44215842a022408b88031492292c3b0893f180108564e687fb042a28ac419882d1492292c3a28d0f0f2624b449790b511ea433419289f6867f10c42ee9536864b10d402c830f14921ed402c801b077a2d5c02e42158ff627341c486a909261244180893f042a29243b088251496109410e89372106115419f87410f7a0ef43b0832514160c14a2c89e70782287219fc4ed09ca1de467896c71b1e1b945224325877a1d841df9459143908763b687490aaa28f210ac44907121df424984910f5e343c4858839125e24dc449908309f628743d39071011e1d9c5058a3d07ae0cfa0b1c48d09221d9c2c741078ad215dc5df41018d2a124c247872f0ec2041c10a40598202022410e805912ca058c40e8973046b1d64600835b2a29075e249848f1411058e0808089043a259440589768203040410e805909da124c24884e50ff620bc412841702c619bc37b835d070e0c94196876503ae0e944bb89f5084a0dec22a83bd07521d043c887a1096a258c4a783c1126225741f9823487530d8c6988d8f2a7a09d4a278928874b19bc249848d0d2a2f942f482270cd10dee45a90b5117224c420b842506ba0e1c0b187fb0eda1c7c37284b483af0c9420b8059043a075a192c10100b220944bb835d02c619bc20b810100b220943fd8425074a0dec192879912c227d434e8462874b0d740b187fb074a25841d4894f12621a7485743a9882e10941ae838702c619bc0808059104a1fec4fa89630d3a12d48578f6f0e4624b41e9890d12ba19dc1448752874b105c212835d02c619bc0808059105e1fec4b08387092612341df89151ede22e434a85e9112a1d8433481fd2a590d760808059105e25ca0b1c10100b220bc0b1897284470cb43b2874082c70d7411189710ef20ea420f84170202016441287fb092612444bb896112b61094857937f126a0f4c5e8887f12ba0cbc3d082890e82257c3b083a502c5107e1d48779082e040402c88250ff613b4249849109ca06a435786fd127e43bc20f896112de25741e98b44883f105c1448bd10211075e0eb87bb06f50ea60808059104a105c3bc87650926124419687410f42107c3c887fb091e0ea449690b512ee2a8c25a924b12bd10ae06780cd12f10ea602c87790eca124c248832d0e821ef420b83870ff612343b68749209225a2111c10100b22094111435d8202016441286950447109c4b84101843a2594010801b003e545c1ae810100b20ea42e289690926124404487c30f7a088c4b0842b077e258c19787410ef61dd422d896a8857016408087c702110ea6080805912ae0ea404487c7044625841ea81088447016408087bd0f86124c248832d0e821dec3ba89a109d6137c0648898835b27fc40f891c82030404010801f0036545c10e896509be01e403b805910420224a6881ad12c203243dd8056835b016426f807900ee104c0d68759043a259402c8493092224fc0848741077e1e844b14101843a016424984910202259444887750eb20ea4044893f0e8243bc3d08963048225841ca835104e60c8c1118235860a25ba111c49100b222443ac83a901121dd424982ed127e43bc4118977043a25943a08791084a1e844b1824112c20e541a881fd0042007c00d951704461f6c4a99083129e21f44ad832107061a94800845904ba256443d82350e5509fe249848f154612d44f986dd0dca3fd45094241877e0422080c21d02022592118d459053d040612080590462104c084824104620ea408081a504fe0c9402c841312c61e8408894591bb225643ac896f08462cec4b9432592c60a2417c895e84ff0efc23c8059048208c420987d30f360ea402c82410462104c16081fd077e04040d280210036007ca8b897704462584a4d80c90f760c144a7895312aa256c4b7887d21060e143528b58846308741d4808929a201642498491127e43bc118876528b20c92118c491043a0ea404494d100b2124c49f90ef021204040d2824100422f7c215875904fe516411886b913c510ae1bd8491043a0224a688059092624fc877810917be008441e8c010ec208c421586b913d211f42118b3a88fb278c08889b2885728541e989ec883f109420f8a288803204c518881b146d040608083a986ba25b2081c10312fe28c2080c21d00b2124c24880890202534449f90ee8203100423e805909261244080832f0f421a2c3a04101927e0404192841686f70bfc4ae4325821225741e089628203087404494d1048211f44b6815f0202016427684930042124460087410f220b040fe82a1043a124c24783251476286c21583a9114e253425a86dd0dca3fd451a432592c6107c1d488a9114e22544a6854912c20dec1df83248a93087402c80c90f7621ec4bb81d71d7e2c043ed440188fa087402c877d080202242a48c61180220f22b3c4ed133d10063be881b08011526120821d10f6032c4b6857312d111f602c87650eb21d8c00f80d514aa546423e8a690ace298223ec573183911e602c876512c1090602c824108f21d8c3ac845e88f311e410e824110f607ac630805909d61394600896d12ae25dc23e8223220e344a23ec493092243bc321874088f325b41ae8088882f08744b24401843a152451843f38e8e1a643b6435d843a20844b2424180b2008400d801f2a2e) (ReplayFast.packedGroup 6 0x1dd4068819f0f7a4aca1b1c23100360e1c1bd8a06835b006c02c805104620dec0d6431380a206b2118c01b003e0e1c2aa80d3073e08c402c81d500e20fd41b18313033d0fd602c839f046201c420781d50f761d941a8937d23da4c02118c01f0462006c1c3855501a508c61cf87650b861044276802104610e7e1cf85c300360e1c00f881f01a90fce02c848d091e13441e9c0530d810f0e3ba875922ad0efe20494688753124c246968c874b01642098071290d0e7e00d839d803e0e2e1c380d086f7006c246848f06f617dc1b4835b214a0e1ca8a873f0b7a26821c3c05100b10dee00d805900a2007c3bb879b033e03521b7c4eb09ca1f842f9435d89da008460c432593a627442ec89b08627016427680210f424c0414bc3090541090624287892b8108de1b28048846b0b1c01392ea8447100441e80888443088453687cd1385088611089bd0bae26ea110c5db0bba296a10cc9d906e6271a105c4eb09ca27fc2f941a98d9206a435f420780b216fc132419f892612441114111891a1244b3041019ffe0a6a064c35f07220c1a01ec7611801006e01e8a41033e28ac4108089020220ec41e875929a2124c01084910036007c49f90ef0e821e843de8a1d0482282c08483c3044203240d641018222067c01e8a41145620840448101107e2924249848d0922081c1fa875b0cc626944e690710d2a1aac0fe8383143a291423f82392a3622e2103c111020224fc0cf803d148228ac4108089107e2924a688493004212442478a430e9a08644e683830d4a082c1038a451ffe27dc2108c69143a41c43af87830649081e52189cd0d4a016427684e50cde18d411c86c327a6081c4f38309103227da10cc101022224fc0cf803d148228ac4108089107e534402c817f148a1a5c105830d13ee5504373890d12361c62105c4930922123c0188f471eaa3d1471c87830e823c043f08f508223040449f819f007a29045158821011220fca68849309220bb418082f9139a27dc221803126ca1f7c3a0875d178228f2080c93f033e28ac01e8a41104202244118a47070e534424980210922006c00f8c0121de1d843b281011486282c857892f126e224c841875513ce090450e828913ee0be45ad900107aa26e40888220833f00f4520819f041624fc10c420f841e0162114c30f052d08664138c0101121d6440d8a46833f01640cf820f861e08620cfc19f1492045c1058491091e083c3f2855c841f292408b820b041e27dc4158a47091e124c7ff8a450d3a08a411f86c7079508a601895b0841f292408b820b105600f452086531492045c105882b148e083c4e68bdd05ee087611b86188433086402c419f9492045c105882b007a067a107c04f00b1082e01e8a4b148227fc51f85d709d613942f980591f8215bc30e898903b23be20cfc7a9148100f60cf820b148e083c10e838707160e0451589891416033401e8a3d01c615a451f421d948e292c4018089046a016410e8a2b062e077c419839714921d143c9876d125a24bc85a88f5219a27dc21a847b077a1ed210eca471496200c044823500b213b42248839043a24b449b890d114a420c11483bd0626287419787a106de282c1c8953d06ba0c348f9436f862628743d083bd149613b4010801b09ca007c1ea83d30442279c2e182891bb21bf44fb8a4303521bbc522435d948e08d424984910eca0e443dd953d0e82279c113837506de0bfc4448d2a86270efc1e08a0b0f76279a114c4251006115417c82ff13ee279c1448cf71439083e0cf820b148e08d410787fb104a20b45248a2b0e8a0e1c3b6892f126e224c841831304520e441ce8a0b13120f5c1bf431380b20bb4189830d13ce27dc1ed8b40846b124c24786950d3a42745224229833e0164027820b148e067c107882d14560e1c4128a490e8a1fec11a8a3d06ba1a543b68935123e08a41058a47033e083c4128a490e8a20b451583870ff61a543b689372106124c248876720e2287423f82ff13ce0c14404435d94921d14249848d091e4274522869d0eda24b449a890d12060d7482f8a4286bb123c249909d148a55047fb89f703fa59ca11ac9890aee291a114c493091e1a5435f8fff035227dc36e82f90e31083e02c8089103a28ac18b81df072e4202105c20b149620a408b82351491082e0cf839f0416292441790268417067c0bf8a450dca17fc08b87ff0f260fd441a8a4314561d3434b842527c225344a888e911ea247c7fb87b50f661c5c01483dd1c05067e4e6819f148e082c52481170ff620d44148a2b14960c04212820f084e085652286e50d3e2c249f0420f833e291c1058a49022e20d45158829149610943c989cd06020e0c3fd820f0f9222d485a90cd096a27dc37284d71489083e4e6820b1492067c5238117106a28ac4148a4b0f2610941078a0b0d2a0c043fd85ff00b213b4010801b09ca007c24783bd07b60f74a9189e7044208a403886c309ae1bf44fb86e9085e3854b4b8fb0841f0e0c3a883d7116e1f22105c19f148e01642768021105e022411a8a4b101628ac0ef839b041e1704150419f939a0164010877d0d5208543648a43041629240cf8089103a200c5158a4b03be10e42028325941608bc892419f8ff62094aa78a4b084e24b40cf8a448417290c35485ff091e045c4078d0f126a3ebc48f820b105a28ac18086a70e32)) (q (ReplayFast.packedGroup 6 0x1f842ae8fd3145e274452f817102d205d411142078a72148c2998161022e0224024826503ba1e0c276810312161394103882900361ac41c386f7127e455c3c8856b0a7a25f44c989991322083e3728d911729081e2a7808909be13ac272848f0b9217d47d285531fa508161c3801a83bb045c08186c10cde006c044804904ca20fc41c8c09070e17fc0ee8205040e59a446d88c1175e1262103c01b01120124132883f107230241c38ad71c962ebc9409428840b045c0ee81030d8219bc044804904ca20fc2ff8001004e00a41028dfd21d23c9a102c4fd2cd24ebc19d41dd803602240248265107e20e460483870bfe01642478f9f15ae391c281945d11b623644608855041e2ebc24c90c9000237c404180a505f23d120d6ceeb1f823e7c61b8e4a8207124c0ee87670922040c83881170d2a0224024826500360e1c35d86b70d5a20fc6048205041e081c0d689d8841f01245ed4207860214aa102c089040d040e08b808900920994081883883bf0c0451641dd83ba0c1424980890092099408b801b0d6e20e424881dd0ed20d720eec01b070e307a0e0c049011207020c3c2051425051e01794be822f123424784d10035012604481470036012400f8187071613b40448049041e1d9c0a3818703ba045c0ef883708720164010821d2902008410e805903a613b49198059091e2d5c18b90a51341087602c81d3062a101c0388b47290d083e0448049028e077408b81df106e1ddc27584df091a1244247854d0b9e032c49f91570fc215744d041df828e0124044805909da13ac26f848d004212443ae839b046e15342e7815b03a608a423d41dd828e012404484ed09d600842728a6b03ba29f43ae839b00362cb4a1b954b10561e340c38a7913b627fc54085f30dee1adc50b822f04be1b9453982091e610776044814714d6124424781df14c651e40ee41df828e02242b68a6a83bb15e44cb41d98922123c2f8855c830f13ac26f80cf0b9e0df20a3c0490112124424787cf00360e1c0ec837d028e29f44cb857114c630242ae86230819051e02487cf003607641be859f01121dac11b848d091e016426880530d2a077c2488117105a188c2ae818714fe27645308147129a253c47a891103ba1c843a68a710d5a29dc37282390ced077608b882d14fe1e4c3fd87b2828f045c3fd814700b1061e024801b0922123c0ec837d022e188c2ae805900a60e1c0c381ad982627420c3c74500921f3c00d8491091e07641be81170c46157441687fb0b3e1dac19a832d0112123402c84d100a61a541c381df0712343c4968935125e243485a887f11ea06b432486ad03ba15c421589991326061c866833f0c6626144c0897b05da0fb404591cc83bb299452f86e5047218cc130867705fa07bc81841d9811201243e7801b00b2014c1c381d9022e26a43fd882d03ba28644c189c7142a1e4c57c8571125a283485a852d04fe10c44da41dd811201243e7801b091a123c02c84d100a6076408b882d0d2a083c1f081dd05da0c3c18a89df13da08744e2420f822e1fec4d48387041e29fc4ca879306fe21144a387b4841f045c3fd848d091e134434a837283bb022402487cf00361234247805909a2014c0ec81170ff626a434a838703be0ef41f183e1062e4294107838103b9083e02c89ab13da01c498041dd8eda24bc4498341041e15c44bc81dd12f9083e4e889a703bb08240b185ec83b31234247805909a2014c34a83870f9e077c2488a7d132e285c59c85710e96298c60485610aba1034540836106da17543fd87d914060c3c1b983bd08f5051e866833f140226fc187808b033602ac59f8146835b10343fd93bd22ae1e443d940498112012421c81ad041e076441681dd1812045c103ca6314fa15c44cb41d9835a117c1078049087201642768021003e07645ab8207062630ac06b431380b2076410784ed009210e45ab8207004248ca103c01f167e101c06b41ad8092022402c84ed004208a4415811714ae0e6c21c8059040e2c7c0d64241891a09020d6c9970aea29aa024c48d091e006c2688049003601640ef820f070e06b421a801f01aa0c4c8b841ad811210340248835003601640ef820f00a64c041b186950ff630ec038899b135e26b44ce81ad06f50e967808e0a86f7195c374871886c7006c1c3801f0242034a024c01b00b20144024845e862f0d848cd40498112007c06a877500b213b4275801f065a1d7c8ab87ad07da034c0e980488627007c87b404987360164010801f1d8e03543af9523052e012423d8317062a08b208ac493091e17a484e81148463124c2468bb084470c04599419f94620c044e941038d6e006a044c37b04620d8c0cf81030111067e00d837b04620d8c111805900a6067c3ac8297223a0f0c3de8312852f124c24686b70cc5067e118837b06c6088c200801b00b2014c1fa819f09da0084a91829f075201642768021052e0e92200c32f0f420f0a1fac567033d0d8e1b1839f80b2014c00d436380b2067c0e9840b073e0bb4240883106c50e7e0cf840b00b2074c118837b003613b4249802109ca123c107848110624c040188071073e0fd423d835f071e08ac1d48e291e0a045478f96cd1e650fd60fe83a92a7e0b3a1cfc05900a2088c275849109ca123c1b684370bf215944d041ad93360bdc4ce419f8036007c0d6838706c6) (q (ReplayFast.packedGroup 6 0xc143dd86c081ab1b944f8401f833e19bc024801b00b2123400f8d451a8e02447c881170d82014406a876702c604448ab817513410246246803d0d2a16845f28485044a02420cfc39d009105fe246848f09a2012208bc04900a60162081c01b01e6123424887630206153201ec66f007a023e1f98048807b00f41518117033e094401094b5021100f60cf82a3022e09440b882410092006c0798059091a05fc17e803d17fe351c7a08aa5061e3e5c3738a00807b0a8c0bf811704a2067cae081710cde006c276848d0042139401e86f714fe1b946a591ad011d05fe151811704a209040cf865d2b8207f40b8817f0472006c07987fb071206a443c8881121a24dc3b687210e921d1433b81ad007a06bc3728a58835f03342aa8a06835b0a8c2768493004212443728c19150106a617e825c833f045c249848d0cd606643a1819f00361234a428a14833f0bf400d80f30ff6098a0b8c493091a1cbcb61866a822f0a8c024801b092612340bf81170e5e350416986bb2d85045e024805900a605fc00d80f30ff6045c0b88199043105c608b8109003612346a382a302e2570208bc01b091a067c4ed8d470546090402480f3092612441f083cf138e27243b4819920e22a9408b89dc833f0a8c3378049003613b4246802109ca08c41d487610d765b0c01e86f713ba1b946a58bd282ff1a54151804900b2014c12041718db6023a07fc13101fd041e1e88757140901260248a3d020e012451e8bc1003603cc3fd8835105220bc5158a4b149210940b89069139a0c0410a86ab084d05c600d80f3105e29244148a4b0f2620d4515842509da12342728a43033e3e440b8817f139a0c0426b89f70dfa1ba47cb419f8d2a1a5c2138a44820f041c52341038f7a455a044c16f0bc501260448049003603cc246848f020624fc8ab8f7702ea28fc2a98f8b0c460dba0bac01b01e61244272848f0aba158407587e1224d02263b3875d011105c6525801b09da12342728a450dee045e3728f968207006c276848d09ca1de43bb8cf1148a292c3728d4a8113012400d80f3091a12442478f77148e290c3518f910352073c2ae965b1f15012600d80f30ff61234248881f022215341be875d1492291c5218a0b0d460dcc7c883e307ae0f840d489a31456279c628821c80370e7c10280490112099400d883b022e07743c1890b0922123c49f91570fc21574081891c82d3180c86d4103892602240248265022e07743c18491003620ec83884df09da242c275848d09ca15345bf893b0382042200dc169022e0224024826503ba1e0c3be84ed091a1244272848f0bfe20a408185330a9a188c314801b15ae1ac437b88ad02e2148446d88d911ba230442a88d7093215ec00080811c8e154c7294171891e06b2081c2050112012413281dd105205d408b84ed020613940b88989132e26644c8898b0d621e4c3a785370dee083c4c941718112012413281dd105217fc0ba8169022e1a5427687fb09ca123c0b88a5703be28b452c8793084a006c3588ad70dee294c372871b1cb2436c7d841718ad605c20bac169091e26c40ba8bfb13a2067c4e7801b070e15ac4be419f8112012413281dd02ea20a44ee89db020627543a689cb040a0e4c4be899b070a06c41ee845682eb02244ed810313aa1d340b489b10092272c08b826503ba1e0c26f87fb09d6124c2468491003620ec358907103b2275c4e489d10ee218d41938797078a04246d389431146148c4e794ef0a9905a608b8089009209940ee878309be13b448584eb0926123424884e5091e05840b48175107641c4103855d035e067c4ed89c9064a273c1e28d830a9a24ec08441af844605d40248a31040a15bc4c3419f8446081c0ba8169022e0224024826503ba1e0c26f84eb091a12440d782fb03be067c67f854d0bb2173c0ac8e0a835f0e0c11180db040e124c044804904ca045c0ee8783092205d441d907100361ac448587fb127e455c3c88229064e08dc1e281af08fe1d34aa141af8846040c044804904ca1fec53381af14dd08de2118089009209943fd8a7914d606be0d78b328453108c06d8089009209943fd8a21144606bc2ec8d811665088e08b8089009209940ee8491091e081c2ae84930f0605d441d9071020628bc53189d114ba287c1808423070631a2103c049011209940ba883b02c2045c0ee8783121613ac24884e5091e17d40d5c7e10ac20da48ab417582d2045c044804904ca07743c1869512161fec2468491091e20a400d86b1070e24fc8ab81ab0f2210c40ba855d0baa188c3ed854d129e273c0ef8a2d14a621f41c1863282eb0224024826503ba20a408b820700361ac41c381ab08621a543fd8a2f13a2297c0ba898c840f0224024826503ba20a427584e502c2153c2fe85ff022e13b4247801b15ae1ac41c386f7035617747d58fe51f82394c37491d12cd106ae08b86950112012413287fb1476277453d8999084605d61808239035641da0b4c20702d205c6044804904ca077441485ff0922123c29c81710aba188c56b8fa51f76393c922966882e314f429b853903ba045c34a81030112012413287fb14c62974532876f0f26006c3d986b11286297c372835482d3081c2998161022e0224024826503ba1e0c26f890b0ff613ac2498491003e123c00d883b0b921ac4838811f0a7235ec6bc8ea322ae) (ReplayFast.packedGroup 6 0xc1600d84bc8097006c02542fd80364caa17dc01b2bf10b4e00d86f4859f006cacf42bd8036313a15ac01b22590ac600d92f6852f006c872428b80364f72122c01b048909fe00d935c84d3006c814426580364b7a131c01b09e102f600d80bc842f006c10b40238036008a130c65f0c95097e32f827b0952097c02e425d8036133c13d805d0cbe0974254425f803609760f98c4e8483133c32f827b048256a425480cd262909363f2862c8483133c80842399db21bea11bc2c32965089e76b8207244e00c47618e2704d216ea103c1691b89081601492e683bf0a04267828a81870af403a82731bf60fdc895407983e64d5427182b11742077c00d923d056a37ec0f980792386138c591927b08761ca439b9187018602f4937866282d3081c82a816883b3329c9504169840e076491b816883b3081c10281d920a23b5c114822684630aec5d0422985622e82113cef51cce16144fd8539042908167708ec3038207641038ef5040a399c76b8503281200a409f923d1d69081e05282071d85088e2c49248840f3b8400d816929a6076427b86d727ba089a0b4cec3040e534c77081451dea076473387151dfe05a41058ef8840b140c76b82052c51081e761820729a6088c27a81d91dc2006c97b82279e023be2111cef503b23b842818ed7281200a475a957d0443236442a956a83b30764713421d90aa086646c957c840f081c76181d91dea399c71381092c5204b42c284cf291e14cc10ac60f234255f2107d0cf11b1081e0e08e6703b2081c75d8e231d7e04242c2812d02d23b041048f5904171b5c1bc42098f6218548cf945c840f07040ec8ef51dc2389c76b96291cce13f4102c2052ca63ad2102c6d7005e13f42c2827b22aa43a416186492026215c42a88c111b2126c24b96690006168c926416982e605a20efc73124f50776979829e83b34e149fe81c083af14e4307941a8383534c76141b1856e024a0d7c2bd1aa106b6ac2825683570074a6b41a997d623620cfc7e516e1066699b8b2e830f16349e6417fa796151c0ac9395232d05d624d8beb117d05c600d80b30045058e37987f8822f04dcaaa411586520cac4204111881e54f2083c2430d5e4172081d255094d04060b9850d02564bf2079c59d22f903563b391c0812305649e58593011f006c05981191d6206848fa9264811700bc284886700064bfa038c391044e555a02cc01b048e093401140498912160c8f24021802e008201ec037049d0086a0b9186803f132ca3e401b803603cc00f8021105201c42468f8b00b21d0c01e402180e2008402c8743003e012400d80f3091a1244247808b09a21adc7c586230a9a3e1429d8a570e9a2942045c071003612341058f8a80e30084045848d091e006c7bb85d500b212442ae855300e2298a045c04900b21d0c14b801e80e31d3452e4059803e012400d80f309da123424884e5091e01c441484d10d621bdc02c85d50aba3ddc7cb855314be1b945324059811e153c00d80f3003e01c4276882909ca0124246848f00b2134435886f70bfe13ac7bb8f8b1f2e3dfc28385fd020e0f44290808b11b232ec720408f803603cc00f807109da20a42728049091a123c26886b10dee17fc7bb8f8b1f2e3dfc28386230c4e02442908f851dae379c46d88d90262476c465922f00d101c600f801b01e612340bf8783007a3e2c00d848d091e01c42a98f7680e3006c079801f02fe1e0c3ba80490d6e023c01e807122ae1e44358869500421fec5318a5b14ba297c30086350f661944459894280e3045c00d848d091e0cb469e911d1a7e346c2a98070807b023c00f8775003603cc1b7803d22ad023e00f8775003603cc248848f0aba06ac4ff4071941a297410489d0807b006c2468d448043007c024801b01e60164276848d09ca208c41787590042082c4ff8b31007a1ac437b8071065a0d941b38d49223a34fc0838d1b04420b3c045830905d501c600f8049003603cc417882313fe1dd402c810300a2247201ec01b01e6007c417882313fe1d643ba803d0f1a24741ad8102807b0e1c0244021803e1d6414b8048803f012401e801f0d76075c047401f807a01c400f804901aa1ab40b889d700921ab44f582fd003603cc276848d0042123c6a38f771e8204045528f970a0e027c720802f2852234c42f92568203006c2468199030e3c5206ac03d00e2006c2768493091a139424786c11eee035461d8ff51e3e0b9472040d589da124c010848f020100f60388117048200f2038c1110546016406a812100e2012402c8051003e006c246848f1eee379c27e806d1092476c46588db095e2edc29040d58092016402880d516290446246801b1efd0356151801f0092006c02c848d091e3ddc7bf84fd00a202446f380d5095e0cec2a7800116ee268206ac48d0036123c7bb84fd1a8e0cb446688cf23b623740358521004a17fc3078f15069e26847c2817522ad0246246848f00363ddc079805909da028c05280971dae3d047208c370e1a3e2c1bc8f96807b006c24681151f21007e024801b00b21234337801f01223e4401e830507a500f601e80d513de27b43a280910036123400f866f00923dfc1f9801b091a3e446a3832d009203cc3fd81990d7607f455289c51f2e08e457c870d2615035600f832d0eca300401e866f003613b424684e501221bdc7c88f9701aa)))) (q (q (ReplayFast.packedGroup 6 0x8c40b48287091238546738e051b3e1c346ea808919ba382c6d980b3055a07cc9ce91c3230e008a118c169046213d416d90fb1fd2395c66e870d1d563d5409f93d885b708c47eb9285083d08c60b482db07123fa472b870d19ba3d541188eaa871305a421283891c81109613d842488572e847068e20884b552446d88c121d2192429c849687c70f8c72c42db82d23f6c727870d1e9a0294a338b3711b2138c42a82da871b02bc1c68425015e0e342104427a03e50221d4c15716a90e361c684f513f10e361c683a8884b3844211c03304b9108656b8de6883f3f6c202c70d1e990e3604f8726831713d47c240af82d2062c13c80af0809080e3eb86f883ff146c15a40af9c2202bc0efd1ab1bcd05b628d84f3081102be36e8dcd15ae367ca3388db118200a424c853703be2364465885511c2187427e848900c600bc86d8ed5202600b4a309429022a05b43b9856b0ad208ec3c0890f122602bc44688a1002a07fc10182c908a20e32202c40504f2062c0b484178c3a104686d840b82c20594ac58db2880b09e46cf83f387e6385213cc18b02d209e420884050816105cad688d910aa4e0c03e809123563a9a20bc07d186e56b446c88551daa0244741440b880a104427e81690816187429088d911aa06c48d58e5107ce105a205c4fd0c3a148446c88d508160f9c0d880911c3506c627b81b0882f024470f41b1812e06c49e8441182d21044202807d0122187486d8165220910460b484051bc200c404891811ca6559446c88d507ce3882206c09721bd102e8c08e3c8813163415a44078062395a202c4f705171b5c145439b873656b213cc279031510068d58f5484f309e40b484010e1a187486d816102ca4154ac580a51ce910060178f691fca163430e90db02c205949e18eac87374ed476a4175805205d213cc2792302395c8d58e4084f32b5c72c9055014a09a63868e3883bf00a4adc946683530d7c18b418f84f217f20c5c18b005e077c0b48e051c223734a0e8de7099e063c61b957d19ba2acc70588d91b66058428b85992a42138ca1a82690949063e7028e15035255f20c5c1df02d20a1c6cf8e0519ce384430b8ad71bce00cc26783f31c2a0e6c7319361031e062c705915b00ba4cd431690ca873705a470284cf0066185c1438db3024e398c1cd8e0b0c5a4d04865439b8066398c0b084cf0c2e339c27e8197032a456c02e80f1036e21bc1cd43a3824e185c15182e51cc647140b083a324464034435916e87ef03c402e43f3813e0fb63868dd487a70294828439b91be4eca184ce2d013e3c0a0efc30902d20f4c1f684f50736077c9aa8f5483bf05a461b816919ba0fcc10e938302c2077c09f83f58166443c7a842698caa0a1c13485170daa442c06a931087e7077c73a439b99ba13d4386839b1fd23aac158885287370a1c26784f5286a195432d839b0e1a13d4a1a821d2706404c0b082c307e50e6e30b948f0a660fd43868c3707350fd676a935f2ad90e6e27a839a87e70fcc9e18c6f07c90fce6ca873c87373ab4685839b1d51077e05281de87db05a418483d307ba50741c4c02f186e3374559816107110f8e017861721b63da466e81611fca4f1475643dd805e185c86d8f6919ba05841c543d386120f4c1ee8e57012e027c0198f5521be588a1eec4f504fa0f749aa8e3887bb05a413e84cf291e13d4a1a828719f614cc30b84fd0a86477c9d988db11c623b4438956d1c420f941d983dd02110f862a183b323bd0f76a1e94b687a70c241cf84fd07a6594c1ebce41013e3d021e9c3d1040a4ff472043d18e1a0eb21e1c0330fe90eb672c83a995ae3e5a1cfce3315ae3c52184c16907020c221cec08f0bf50e6e28b82b504fe40d21c9c3791fa50e060178f691fa6519c46c88551daa0e049c143099fae0a1c6be8e4f013e2b5c7a68f85099e0c24b3b438b9cde4f147974389a9f63a1a1c3d10d02110e16299956c8707145c67e910687033eb4751437f9fa60ac4751437dab7a3f0c910437baa9200a4adc4113ac8e0ddc07e811286df112c9a1436785ca0a6a184c0971cb9019603293a885ab0d9418491b505a90d96267943509521b0c26e85430a9619e4493425f875a55520b4c1691dc106b628b827e82d306b412f816927d620021b1c4ef21a24c3c2fe435baafa236442a88cb20265184161854f23e64d6c2778227816a3df20b4c25f013e06b4113816910020d6c6e2421989fa225a0d6c25f035a4fac12f81ad044e027c1ad821886bb181c861435b9c4e3ad478080251df2145c1a782a305564dcc08486d7075e34b4a908e671eea3bd21a7c51709fa01ac86188490bfe31aa10cc16904be027c6cd8227035a3c046e085170dae34b4a9082191b7d09e63f286311fe1081e26782810cbe12a4066822e835b089c12f809f040e3bf47138f011ef23be48ed91e91d6a00945858069021246ac0d6425f9d86097c0b4822704f20d3cb1443558ef21dd4362434f8156090213cc2792c510d06161866f25f10cfe0b082c30fa9097e76196290066089c267825f04f3089c267820704f2070411384fd1d6a009486187150c1e181c77f8ef51df213cc0e7c1cf09490cee08386fa8037006c5a9432d80362e8a195c01b11fd0ca600d85b4864f006c346432580361cca18bc01b2b5d03b600d80ec8627006c9b840dd80360372187c01b2ae5) (q (ReplayFast.packedGroup 6 0x3ccc8d584fd095a00cc96a81690c3a148446d91db08ae000413c8f2b1e5e53f41d193df296239ba22bd3bf1e55073e0ef8e4108a2077c27e84ad08ae116401292ef054e476c46d835d293a395c27984cf1cb6073c7294459a3563cca22bce33004a0a9c27e90c30c1e393a1aec4fd06b911460ef845088ab024c6ea4451895a02bc221d2d50126367a21dc2510602532c02e420f9e5a39d20efc20f03be3ccc21d802508863cfc1538f01069e3e22221c4f31e020a2c7ef443b83be083c0498de501263c0485c8e0883bf083c0ef91ab1e8212b422181692b5a236c8ed843a88870dec2c685170c4a3fc4424843ba5de3c521bdcf011f15077e107809303bd083e107843b1e9a024c5458f2b1e0200941a78fd2841f083c21d8f01095a3c247a8957d004a236c8ed8ce3277e0dec73a420f8876083c2218f32841f3c0421d820f08863c52107c4cf041e0876161821d2025083e03e86dd012612b4221820f2afa05a405588db02622b4c8ed82f300d9110e85f92ee841f13f42448f2f0c1e55f446d88d920c623b473785ad00ca1e5410740bb899e12a41f280bb23bd10ee0498e0506833c04abe88d901260d047054203919a23dc101433f805e21544658083067e4e0a16fc2df21cd080e25985df0cde080a21bc4e10b2a477ca1a4435854653ca218c0931b9910962128e4e884f027c7194405a20e3b9a1cdc67d1c710df60d684ba83bb145c15a86d703b90b16a6f8eac84173d441058f56841f2154465901328520b1431c867712221b42104c20f2ae1081604f8e4c83b300bc0ec409b9e023f4a049c09302b213dc9ac80930412562c0b09185040a41542568f41013638e486d8f010c3a3d441bdd06302d109e627e8e728413082414384ad02d20814049815920aa019c13c837b21ae151c8cb9181014a05fc9a580511a5e39d471c80af016a036476a84db0ed221647a888cf1ac653347ab437b814a3d0213cc4ad041205a4102809320aa026c0528e75073638e2104c153012505fe82a90d700a205fa102c09302b213dc89e84ad0126019c389815304f1024e04982050412029491b836385da0f5a049c37b041208141be84f506c638e404b8af50126592a1fac2a502110d8e389837a84130d8c104820503164d521b1c209085e082421342ef82960bba104c37b040a0fd40529051005e0dec382820509fa12b4084840509ea3a4c91c85e502d204849d98f691566337446c8ea902c23ab442a88cb0a2e404ca3082c30a9e0d8c28b841504c608247574405895a3e5c6a38405029604fc0b48cdd1d0d101605284fd095a01dc26e84e32a4223649d9945d02d217fc07c833d03d50fd6017870509fa12b41be8e9302d24ecc7b48ab319ba236442a88cb285219bc80982c302c201f41fa813f220a4be475643f58e260f761fa8e7486fb1c4c7a0437b86fa019c256803b0296028c03a8e9301f212b4a5c8436840b081456b8e4f040a12541be84ad06f602941ee840505764e5c2688aa8880b1c147ed8f2b0c764e8454e8fd287bb019c25680a700750dee102842f084e081624a837d07ba0814052905128a22b5c24a84ad273e029c0b4837b073d0f8e0ab8f4b0696013c06c4205840a0f7456b840487bb13f4256820507c6029405381692766236c46c88c110aa18ec80982c307ba0aec139831c87c708141be84fd095a10c40b493b311b6236446088550c760f7425681690e0a2b5cab583e288631254256814b24ba03e40518075086210d40a8843789a2312221ac7131e1110c627084dd0e2618ec9d085cb1ea108161be8067095a00ec0a580a3040a48f4799442f8e263d32213c37d1fad10163898e38833f145c0cf42098b0208221c9c7151f310df603384ad0d2a00ec92e84e309ba3a4c082837d0726351c0c58427080a3902213d52111b210ba1c9c067095a1a5401d925d09c61374051837d029613f42448ad70726393c2138e5320c638842c2860f0a42236c46c88ed118201944658ad719f233d434a84fd0a72502424b85a9000200a425885510c6d109eab888d9119613f4213439381f2548446c96690bfe33c40f5833d2afa3d3438a8f0107263f72217d45d2ae218547c583791f3110aea138e4e8843138426e87ef031217f2202d2d7050634e21bec067095a1a5401d84fd06fa3f6c7498f970296028c91e96531e690df603384ad0d2a00ec0a5926100ce12b434a803b0296028c202837d09fa0ea4386923d2ca63c221d4c70d1e810df603384ad0d2a3a4c01d42ef814648f2118c2ef18b900ee057823100760ea41be434190aa232c809834128510ea670893eb0482108c055437d82d20df4057823100760e14abe838511b213f47ce88552dca13e46d982b11c150e162108d9e870313e4158437d815e08c401d8e0484430b7ca24832501da34ea01dc16900760e0427e8221276500ee6b9803b21f6395a01dcd7302d20a1c01d8e570c2e3904aa488db11da09ec1c2810906fa38e415d842a870b055c1a583892c1e4e1c1c28e2086fb5524471887111b623b430b813322ee058429c91a32ada16049e18e208077393c01d8fd70da6197c1be83a902110df6ade8d7d09ea146c7e1854306fa45ec19682631fa616745c08ea280773e147eb8d7d084a026c15d803a884b00c47c2438d84e658b4a284389827e0b6e54395cd09c205aa118c0af071a) (ReplayFast.packedGroup 6 0x44c00485d304f21c1446c802b11aa0864256821d02d20f9c176809f05ba386479d8308843b43f47194219813e38d2105c25505263b7a0f7c113039e3c220edc6d71c5a34b471841cf8e260022089c4fd00121c4c0128113275a073c0f784ad09fa009408993ad02d2183c10c85210556236c8ed8ce3013e33ec084902f1c41073e382957d1e02236c46c91db10aa232c6719013270650a4a3080db085a19d416481db02ed044e00481ef0226027c72787051e023f6c7e986d705a210543878fdc822707bc1ac8025001212b4387820b022600bc0e7816925fe3da422882ab021256b446c88cb285219bc10e41cf804a02a40e782a30556568408441cf8152041427e806b21860d3c42485ff10aa232c80993832852518416181610bb219bc7f38d85039e1be2089c4fd004a12b41b1816908a2187415182ab0a42042446d811324e50d8e054809f2672396a105c0090e0a0094256809f1cb23c047f28fa102d24bfc79d8eac82270414090809f19f644bc9b981fb03ee0ec41d593c7022507be004871306ba1c3c7ac81ef1c723c0410541ef80121c4c1ae8f57004a1a54256851b06c605a422882a30dae07ba1b1c0090e260d7496a8f5686bb1c14004435980120d6491380090e261c1419b870f06b20f5c7cc8f011e263e2a1acc7131e820e6c382863b27420cdc54e8f50866f3d5c9138f968473489c78a421da07a34dc28b8ea8840b0b741eb41ef85ca08e41b341759e9e0d147a140bb888a30e2057c51718d500563848e16801300540498dcd002a00240498e10801302ec01484ad002a02bc004809309fa50240f78e05050200a40498175093222fc2128beb1c2907be04f8d9e82eb14cc91a40bb802a024c7088009095a005405780a9050224fc0498de7099e0eec8b0803719ce03ec8d782cd0641005600a8ea50011005600480151e6605d478a81a5050e13f430e852111b2215446584271e024e0c76a946128523cbc0b0854f0cde34847379563077202ec2a193c723be4bb20f4c09f1c5d06fe8318e6e82eb05d400484ad02d200542308f3282eb005478a4115829e0cf45c44015804a07a400a811509fa4eb47eb4115804a00242568169022a0aac0ba8fd71e0206fc23680a92afa4b34b7488d8837f3dacabe88db20c6476c6718e7a82eb05d400441158012009408a821900d6476c1ae8f791fa20d3c7ec41158432081200ac1e903de005408a81bf004a08020dfc02525fe11441558ea302123c041d781bf1fa5045600484ad02d2045422f82a305560a04054810908da087418c4115895a05a40048115055624fc14084cf015235f456f8108822b12b408a8168847706f40789438802b07a40f78f85004a0054100c469277d0056256801502d107be0f4800903de027c01282011c9d084e3d78838840313f4256860f099e148446d90eb23b64efc0b441ef86c600220f4c4ad03d205a40f782010426009497f8f3b1d55084e01292ff1d0a56b4b6088d8840300240ba81ef83d212b40b4802503de0aac10091ab25fe0424ae78e86840300248d5836283df07a4256845b02d107a600a80091f22027c72b8f011f423f7a0e7d21f241607a20bac09f1cad005600a80090502045415182ab2b76042208ac009005e009403082ed091201ac428884917d621dc42a88cb022a404c9c1942928c20b0c21687710476036c915846d02120b24443891106b21e0433b833703de084a056c93f05025b1c54d4015801224fc054828106c6133c1dd96c70b4a46bc166922a8013073c22a8009039e3c22004c009039e125404984ad073616ec35c80ad002a05a2056c4950736009ca0e92ff2d0a3d3200ac02709fa0054a048f4c802b00547ab86d7092a0e6c27e8f011ea2145c2c686251fe223641bc949d1eb1005624a839b17aa0484017802700c212240ba8f790402230400a91fb015a486a0e7c463039e10c2231c7150e1a002401481cf095a02bc00480931c2a100470b842509323c0470580f908b214e47024459830e22f40a78aff03061582212c09327422a7470544018062367a0e7c009092a073c2008425073e024c5eb8bd505e6404c42a88d92cd2168c54544258012073c20084950b760e7a200c027054e16ec24a820f89fa502421241cf8e1a00240e78495095a3cd41cf802f0b762f5c9ef85330dae1c5479b837927ce3cbc7b48168839f13f40048093095a0a9c86285bb0e2a33fc29980311cb6073c0efc61d02d1073e9f382c1029e03e406c95231641002604981df1baa077c0e78f5703be3c2420081df095a0094004816909fa1162004c1df0802009404984fd1e9a00243078f512186148435c88db2776083a22dc02508a313f4a50440188a2077c20044519e82077e38681df039e3e5a0efc70d03be11441538025039e13f4256845b08c63f641ae90c31fc217fc30e858d20ca05a2231c2a708bf009410c445ba3560a9c01284fd2186183c7ed4451839e57d20efc1cf0126587a004c4d509fa183c29088d90912002413c41cf88a2073c0ef8f4108023c2427e84ad004a4b540b484598c3a148446d8f4d08af476c9df43a3899e115a0efc1cf03be38e20e7c45109fa12b40e783a308b20094153835d218618740b492d91f15116622881cf07463c5222bc4f30a36129425385450caa2b3a1d1c3a3054e009427e84ad2186187496a81688747))) (q (ReplayFast.packedGroup 6 0x77c03e80a10012024c1a5821d0cbe133c13d93151a120e9c02d43259afa09d210ec009020a09d43898d8c83bf0414050803b001212b40ef8f571c7234bc6258169043a04c409781231e9a04245648e74843b12b400481051a5e312c0b4851b007613f419284ab0c3a148446d88d9232e476c465865900d250bc10e4325895a00240828d2f189605a401d84fd1e9a4ecc46d91db29e201b20efc1df064a39621a2c131025604d40b483451d590c9601980a100120974b1141df820a028401d800909fa12b4192848b06ce042415481df025204bc0b4923106c5077e082806d23b61c4c46d8d8d1cae077c2904367801212ac082803b095a0d9c09091970a8e150456486592c2e591c2b080f902d2048c7108d0b0a3608721b3c009091612ac256854721ae056c2a0961700a219b4a3c946e83bf312c0ef4325820a028401d800909fa0c9408482a9068201b41b391db04ba236c019842a8683042449c813506810d9e01d82a9020a002427e84ad00da476c46d87131fae363472b8c4b276605a21b1ce211a16312a1a0ce4f1afa312a192c1050012589c67d827482eb0a8c9e440a182ea02847cb83251c823d047808f8b02260e4a192cd470012041401d809309fa12b462581691e82589c08494f910c5083e6a3812306823a1a050c17501420414004803b064a2f542dd82a3041e3d5c6978363021204a40f986d7164639d48e1801b28910d8e00486d30076009c08284ad06ce0d8c0b443679a5e4bfc1a08e74841f00ec2dd800904f6083a192c03102ea028401d84fd095a0e6c1d687151cb60c9408482a9218a181cb628e5302d20d5e07c8458864b20440044255826a04c4095810902d20864743417582ea3e5c7c28f41001213f425682551c823c047c586d706f20e4a12acd471e820414625803302d24ecc30b88e310e209520bac03b095a00c40ba8f4d1c720d5cb5c816882eb00ec00480a104f605d42dd820f85520bcc084901310ae230423941758076009c10740a1864a041401d8009014205d46c685bb1eaa3fa41aec2a904ea04220bac175014200ec5ea8009012612b43898f5706ba05a41b18109025239d48318f011ea10d8e01d8bd50242002425680f90696585c06885331e02039cad98f51030e3d621aecd2f17aa04840178027020a12b40d292ff1ed24c0473a8f510b26562c758818d09a258f4b7143598e262dd20bac325095a05d40b480a100760d5c5eb87130a663f5c86395991d550d5e01d8bd500123d348638135069f39d41a2c109043303e404c4175807608640ba83450e263e4a1a2c3451fb508660508219064b3d043898f90843300bc01d8093004e0d147b492ff09f20dfa050c0a1080e3e42050c713073500ee10c803b0142024c20b42198126367c10c809307e50c260f9802285cf07cc0b84219861200ec00482e70956086405081a5050e024c6738e110cbe30dca318e0b0a7e358a184c03b05ce00242458093001202840d282191b3a081c01d816d05cf0b9c0508093064a00bc18442e7864a00ec08982e686831504ae683b32c710c96049838486133da470542e7807602840498e170c42104210cc00927d60862164d4b502b60d2c9c3421d8a8e147c95893f0807702840d28093095a00ec10e87051c2908760498e0500124fac050821d09fa4ecc46c88cb285219bc42a9013058600bc0498f6905924be46e942c9895a02840d28713007509e6a0a95cd07664c7210ec093043a367a13ac34b03e61b5c15991c7068652cca5683ab28920c948c38a9501ba03b4077421d895a02840d2803b01261c4c10e4255ac4e398ca2d8108843b027c6ea4207813e00cc0f996452c4e448401195ff2379076e9f580088143076c00493eb0141076e049821d03b6081c05084ad02d213f47808dd30a2e163431281131fe2563c7ac421d83b6081c05080931e02382c08982e683b7087404981da847318a4577421d840e0024049848b2c7d086634a8218839f1b5c0e74207840e024c7028341014108660498dd50126586a103c0a1095a110c0b441db8802379a0e7c51b0b8d036e1e285ae8143024c70a84ad02d2036c0e780a103b6024c6cf809319ce3c0408a8e0a83b7036c0e784ad02d202840ed41ef8776133c00c820722c1076e049800904ea38146cf81db1bce55f429c88db118252ec24b41dba3d20022050c00904ea02820e7c09307d905de267960081b7024ca1540658e0a0d5a004c0650012024c0bb80db013e367c3828e152afa3c0446c8e0b10aa232c9c1901328c250a40b082c30a9e19bc0e787e50e1e385a0e7c5170bfa13bc380418f9db2161488a802282ef0194004809301b6381404f8d9f0e0a1c3c70a8e17074a044e45e818702c2153c935938281b7019404981cf1ba90196004821d03b655f446c88cb285219d4338885520264e0c21688db11da183c38281ef05da13f424482c9110a222c43480db00ca16b43ca889c81b708740ed957d11b221548099383085a232ca3080db04aa08e410c859f022605dc0d2818f0b3239ba0c7c8cb28c2153c42a938302c2145c0c742558472044c79742399e020876089842703dd0456054811483b7044c795821903b607bc089823921723cba10cc113288a00220edcf0103b507a627e8857119a236c9ba41db83de044c0f481ef022608741ae8219013e0b740ed421d83de) (q (ReplayFast.packedGroup 6 0xa9cb62447da86a4fcc23cc44324d111ce0048fab0e1a4fcc7f2446989e6133c252853f286a196c2c895ef0a2a462c9f84411811a1042231d131060903a628980e90569024e07c809288bf4dac3f887a504c511768fa8170878f1c1479942f9951a2a3c1e38a88846308c462182f91869116e0a680f92a3d1166af79694886f139c9a243a78b0a0e9a1cac597086d077615881dc81930e54064442d82462cd2197c32f085902b626780ac88ab1c4cb2540d58ef60352061c0a50185114617d8c4a831713dc0c541c5838a201a185c30b11350bc62ca82f0889f0bd45834327806e0c9a221c4a11ed907563078e0283a307540e8805e85e302e42ac423185e208c4608444182d23b72218c39501f250e2216c7ab0a5e1d02215cbf717ea1ff45f944258a2600e41ff804301f601721f6c3ed0fde17f2210c54f1a6908f611e860d120d105e289803907fe01748fb821b01da58f2208c47b229a5742126c83f049a20e219cc04306710c0658d8ba917590bde18082f905ee2d42180cb4d06022de2200c401198220746434401902e20544078c8487ff1decaf343f381664a9c08e43f19fe647da12ac2551ec908be88e822f003a07c406891ef26090fb622284410df9095687182551bed04669538118879b0f345b98af316cd0fa63f2862710790f065ce8b6f07822eaa1edcbbb16d60f6c5d343cf991611741ff880f19190f16a4594ab2291035e059816b01ad0ce6aa8930323ed077e3d881de830b1ec40c2844f02c20ce41f443bb825a433a1d6c44906050ea6476956c86834fcc1a043a7824e05942868605072658aa1d2c58503b50d56427903710de212446a813102de14341aa95e0872721b4435886510aa50ca1c2c00b25f90dfe951837686f734dc0f44379804a0d9e15590c286c710ec181435b889657ea1aac167085101060c18040869f00a4ae24347855604221a2cf5f050a0d842af4341899649b4902804320350826095820880e303e48cb8547029e3b3403880d8867f14ec29a88a2866f1a7c25743258b0a04ac81c42c981f2566409b918f02fa2e3a101c553040509e607d916083b307648678003252909a6852842084ab04b46d64205805e0812113c0ed0ac508861548f64822f045c1d7821d816604dc961420fa3064bba102d173254107a667193bf1ccd077e30885ac836b3e340da41db8262179a0bac15f01ad04369f58f96815f0ae4b54409ba0be4e1a049c34b029a034202dc2fd01ad00ee277833e801300ec00484ad020a016c0498273013604340ba81df02d202a407c805f099e1c14057410d8136024c00491e900b61c1404d8093013e0024139803b09fa12b472b80af1d9a05a4ad68cd502c20594ac58eaa815f024c04f8e571b1a026c082800906b63f5a04dc03b0126027c16e800904e60bb408284ad040a351c04d81db03d205a408a837a8137026c01d8093013e0b746a382ed040a13f42568f011f1604540b480af19b1026e01d8093013e0b747c2803b0126027c16e8d4705da0814004827300b613f47bc91db00da0a8cabe88d919aa2154465816120265184a1482c30a9e19bc0f98f5d229e0c6c69d803d2d9d024e02d80090076024c086848b04f6026c7a0839b1ef216ec46082a32b560fc2067c1290211024e02d8105001200ec049810d099e09ec32f8355286a12a4270842304ba46d498a82a306960d1c06680cf28723ac4a03806d23b63de4134409380b60ea4004805b007612b4107809b01263d32107c03b17aa1c341cd410d80b604343868f54821b1c1402d409b8e1a016e01d8009095a016c176809f05ba043404d8175041e0cda0bac2731d9a151c0b48175025e0422107c12104e604146a381e902d202a496091a9002e00dc01a91f083d304bc08482b9041e07d4a5a409b8242027c16e8273020a12b40ed81df02d202a407c917900be1284a0a809b068239620efc1a5026224e412b8d7d04f1076e12a8f84821b016c04f800904e60bb401d84fd095a076c72c8337021a3f6c76681692b5a33540b081652b163ab2086c009020a016c0ed803b05da0cdc6ca809f1cb212b40ef816901524b0475b91af1e0255f43078fe511b6418c0c491db11da219475692cd00da01a42c285ad0212000c1e7810c83bf00ec0458ead0c2e00bc6ca8105001213f47b485211fca23642cc88551196404ca3082c30a9e089c9ad41db83b6016a0bac2b90591044e9c394b4815f05840b2958b1d0d028605480f92ce9016e01d8009095a028402d8f57015e0d1408940af8142016c7ab8009015e044e7ed848b2c4502be004805b014200ec0ef8f5703e6588c32f827b02ea08b2049c131025604d41a7816880b7016c0ef80a1007612b40578093021204a4097816924623e847808ea8815f016c0ef803b015e026e0849407127204d4831809a815f04140048325020a00ec00484ad026204ac0b480f90132342c13a405b83be016c6978105001202bc15181f30dae470c1108b22815f00ec036884923b6236c0f4945d1ea217fc057405b83be028401d800900b6122c0498109055201b48ed87130e2a07a47f581131fbd024e004854721ae585c02a962c80b700ec0ef81050142002402d8109055201b442491db10aa236c80987130586024c32f84cf04f61b4c12e84a906aa4c5401b8035278e0d1c83a83b72375024eabe8fd680b7) (ReplayFast.packedGroup 6 0x429c03a84e108b90bce1dd812d11d655d2167c0291f3e0ade29c928121e1083e239820f1bfa0864478420f9bfa083c79341db8dfe043a0dcc1c72255058e41f8439106d012601780630a0a43c402488ef09b100460088163037246ac0e841b982c624fc239801109fe076c27a82b702d200247d28d590e263ebc2679435291e14cc13e8e47037204cc093810907c23a4215bce9303b50a0e38996231b1a114472b41db88e600440b181db09fe00247d28df11e3a180c138cc5b283d076e0e884cf2b1a14cc0ed816900123e946f8915d0846391a0edc4cf2b1a14cc13d865f00123e946f886030b0603e402e8d09236a0d2c15181db021109760048fa483a300240bcc7131f5d058e239801103a205e4051816326a24fcc27a92690a66132c253925f127e13fc38694d31fb639646ca81b90266049c08483e11d5907469a881d0844313cc934853f0996129c3b385910a2612fc8be41d1802207449f9961f08e60044110825d03a24fcc9a484cb00721c34a698f351fb604c497782a70b065244427853310de49a4254843b09ba19248768b9910ea07b4182425d8c06183477a422183a24fcc00884732c3e1b649f99349099600e43868fed1e6a3f6c72c92ef0c061354424884f206e03e486c914504ba04ac756821d039711c40a6822103964a3a12ec5830b56433c29995991d59088641e9293088a07920e8c011099600e4b1191f720f2252c02c41b18e263f5a0b1caab09ea124493441479f02123a05bc0bf06a5013641f8163107900462398011016e3bac0e88221009a46ac7cf8fc7186e392c0d89366809b3e7c2a98eeb1f76013413e81471c9501363168fbb1f3e154c775860b1e4e3f1c1388259184e50b464a8707009a392c02990df1f9508860e88eeb0996497c725850d02de2aac9f984d51f964f0442d886f11f64d44775860b1f7618b4a5b84290212325c15b90b3036d0766b31810883a305fc0e88f9f1dd6154c30584f51f7618b4a168e4b012e00cc9e894db05063d9422584111905074627a958924be196433093511c963bac27a893f1ae23eec5438f65074e3a6c080c13f254e0e72074c0390a5214942018022816f3a4c008cfcd08e603a405b810103a246ac2398fcd01d202dc08081d1099e3e7c2828dfd1dd63c9c01282a7127e35c47dd85830262181408c93bf250614cc42487af094a12a446a84e10c92195432d801104a218b42a992b707ce051c2ef81611d36392c3eb80b32d9200cc41d92c91b5e01720e8cf9f1bfa3bac7938fc703a23eec305855326763cec74d41d184b2141401293bf1092232c00885530d2e12ba008c025054e141443a800d002207b407f94951c963a6c019817082034d446fe8eeb1e4e00941538fbb0b0604c43028119277e4a0c29988490f5e235401c84cb24d212f425484dd0982153c08093f31f96142c31683eb0bbd04063248025054e3f1c12c8875002207b4a4a802301663a6a05bc0e91f9a11cc05b8fbb235602dc0808fba822f18a40aa847103a24f9ca8681ea82034d447cf8fc703b2392c10292311d3502de6fe8f27004a24fc6b881171f3e088426780f92b96392c977802f0202212474d8855016e434c7e542219bfa045c7cf8f271f8e154c0ec8e4b25de5a94a3041d98e0e4b547e541179bfa3c9c01c84cb0db2392c977884910aa07649f98fcb058e4bc497081611d3603e486c811683b337f479386d925de212446a8e4b0a1a132c01c85831f8e18043838fcb23ee010c2a782cf0bc205cc74d40e99bfa11cc0748eeb03b24d447cf860b0aa64cec61b8e9b1c96151c01984f3127e35c4252915f01ea014407e858683b337f40748eeb08e63eec0ec8f9f05e6392c019825d04410bce3028131011645745c28e9b047314ccae6810884433f1c3838fcb01d2081a0eccdfd1f763bac09893490072132c7e387071f96144c8fb854f1a6a081c725417789ba49a2074cfcd127e35c411c84731f9a03a47cf85051bfa08640ec865f099e09ec0bb84a90d86392c299855324a219bc01788eb119612ca0eccdfd01d23e7c10c893f1ae23f1c3838fcb08a2392c0ec8275044103a69a48fc70e0e3f2c17980e91f750bce7e387071f9637f410c803909961b640218e4b059e3a6c867884900d201b400182f3195508e611c8fba83b307640368e9b109e566481b92a8843304d4095810904323a6a074c4f301d101662658039113e137426090ed20f2016419d852502fa12a219dcff306890a0eaae85632b7a087c0764271aaba15740be95bc83b704d4a4841d18c521f1c640417d8e5a4d1a0bcc4f524d256248269205088608941a041198b06076a077c4cf0cbe09ec364911d277a4644959843105c60d9205bd443099e02dc02e805f2736006401a8b610ac6461c3c286c9164e196c0e881cb023102de36b84cf04e20a0c05b944921ce456c3f3817c816f00d40bc801b016e03bcaae8949094a12a414984dd067505f60be83b5088d137e1d08c7c89af03acb2244d5899e12ec7af84bd20d62e64b2c84dd0d5650d225ed2690952137490890ec897700e426790690d665194a1a44b58fc620f2239c4731ea112ae8bd8ad0892f0594b0a449380a2014cb2f44919296031489e447388e63f043898fde88c7132c00f851508c600fa247d06b09511236266911a891709ec07c894088e73d442398fc088ff))))) (q (q (q (ReplayFast.packedGroup 6 0x3d1202cc473002200fc0808f4700b23b0c30684ff07363d0403e816f090e55947b488db11b2002c048886510aa235473a936f2ca21624992810f26ee0494376410180b23b0c7a6817309ea3d1c3068d2f127e06ac7a2925f0072132c93495891c7214cc3b393a5020239d409390cf03b723acab641ab80123d1a0b9cf470736500c7a0405982a63a4c0518f471e9a0e6c7a080591e8a14e40b98e75035604b40e5d4b9021106ae30185832836000c49041738146429c01c80f919da02cc164914523fa0e4414781da80b3028c301858309b63a7473a8161247d00fe239801100b200fc7a38dd51d8600247a2860d09fe24fc0b9839b1e8201f47348e750b26432429981a38286096201fc0111baa01647618f4d02623d1c0048f4508e6183427f893f1eb218b40d584cb0396007c2a7803f1cea503ca6a88f6807f00247a284cb007e00e469781710166068c123864507660504a0b93c72c8e5a420e5cec31e8e18340558aea834700247a281a3007205c4265803f048e4d2426a90d908b20b8423d804c83573d1c1cd96b91e8101660088f5908e601641108f471baa06ac9a88f408357181c31484ff2192595429982a3029e03e49f39441242e4c9c0d580d280b300447a38f5908e63d3410a82211baa1b6471c8059041239d202cc039099603e402e9145026e02cc67692dd04ca0e441a8805927e613540e542219e8e00247a242159e8e3d346ea84ff2af63d020f3c0a3029603e46248074828f49b401c84cb27e611f426e81470981072e07c81ca83b7133414241a388c6081c02c41a189ba139c219417389e649a41109589088602ac234846282931de4262405ba32e3cec2a381430166016a029c477258500460088053042904be0aa86290f8e11c40f39393107611140d14099869600cc0f982b30686008ca56933c80d747bc9a6405380d600c400880530012391c042c713080e4fcc1e84053927e01ac018805308e6021404c812f029253dc08486070e1a05cc01c93f329a60b9c0b782db1d5905ce303800902d205bc16d80911d210526042812f04f611cc029806b127e02640048031260244a40b48df11cd20684748412f88e6014c035893f010a0264018812f29ee042430387132c5205bc16d80911d5504be27f86070e2658a47088e692d8a432475582a90471026604c8153091609ec0048df12caa0aa4b1681088133588c0a981d10072144c1ff87131c220d74b2a4085810a11cc029806b013213fc018812f27e605cc303870d29a605bc2908f6911b62364005809110ca23540a48eac82e74fcc27f870d29a63cd423f8e14825f11cc029806b0132002427f803102d218340b7870d025e14847b488db11b2002c048886511aa0524748408580d611cc27f8053013200c4042870d0e2658a4306816f0a423da446d88d90016024443288d51d5605262c482db03b6594204cc15301321c340a493f31e6a211c70a414982a604be0048df118b6595204cc153010b1c4c79988471c2101ae0298473010a01aca6e803101323a6c7258eeb02de3d9430582da813300c4048806b8062392c7758dfd1cd23a6c0b98f27013201ac7b240998b26052404c958a80d7009c0b782a9089604bc035884f10de450a0b9cdfd02de143415392ef258e504c5f48849001a21dc7cf8855204a4f047e393f31f9502162398fcd00a6054c0188e4b090e37f4013826b1d360bcc7938085055204243e38aec810b05cc286806b10922154a4695db010a0424365823685e705cc2868487054e4bbca09884910ee2154aed9383010a4bc404086cb1f3e0b0c7e5800d22060bca135c5931bfa00c4725850d060a562c0b08345021209ac21943459ae22e94017813b1f3d0cee9f98fc6860b37f40188e4b0a1a3c9c15392ef10a2212443b88552b1605849c192f101023e7c7e5800d27e60bca04cceb12b6a02620d0c14303410b6e2868589024a0b6a177c27b12810b6e1c996148343318c2c9827b22322b3475881a1059f0dd49514259a0c23ac4b2381a080a7004402982159efe083e00481d99eee04e63898f9127e653a2029c0531f7600247d2870d1fb64fcc0d84053827211cc02984ff006200440ec820f1c4e502429c8003004e2abc99f8d9f024204cc71082db0211083e09c847300a6083c10a93f32806534a10ad4032c51083ea01816883b3014c23984ff00220764b29839e83b304e42398053069e500c75a41518012507478e413988e6014c01880110272076405181510212083c29c8aaf059204b4710420f8146160c29c8215024248f20ecc47300a600441a7839f069e2ac40b0817301f2463c737413988e6014c27f803103b204e410780390e26096413d84cd01f2017212cd2e91c2104e6004813883b300c4239805309fe0764107d57b1b3d07661a792e91b9904e6abd8df080a700c42398e4b0a1a04e4775860502de014c10782cf010a216442d88cf10de23eca5b84290212153c0ab94d909ba3d2c8788f9f0072124c260405388e604e400880311c963bac793820f02de18141778f9f0c5a14e402993f31f964f0442b885b11da21bcab694b703b1014e7938fc7090a193412c8c291606014c64c42f3a04a3f1a177c029056d083e77580311c9637f429c915c827311cc10782ef02710b3ea6f82c71f9504e679380311c96028ca5c8f65059e00e41798e9b0272) (q (ReplayFast.packedGroup 6 0xee36b944d11a2212428b88cb21e23f0201ac0351d2600fc06d803b25b2396a01dc0db006a00ec0518153025200e48a284cd25a63d62094c0091ef63e9cacd802928aa3c8206dc03f037e00d2020c7131cad00d601f803500823e847a6803b007e010401a8f590c4e09b407c8129029a11c40f294d1030606240048f450a22036c677964c8253010401a826d1eb200fc83180f9007618246ea8d2f1cea00242c28f450072144426590ed1ebe036c26095930c1e156cac484a909c214cca8494912c7a50ea020c03f006a3d64313826d01f200ec020814d08e253440f28183031200240948f4d1e8a1f1c0d08cef1e225932094c59f01f2189c0a6847103ca06240c1816129a209b496c8139001238dc5588f3c808300d41368f59007e418c07c803b25b204240208dd51e8238e47a68d2f1cea0024281858d029e04a47a294050a2221348ed95091186236c8fd85210a6615d42b9964701b22c746779524808300d401d803f25b237547a092e91c7100d601d803f006a010409580091f6600e438687131fda24147f5412b9f42053419980f90c4e11c4a6881e503060624004812b030e3e92095c0f90c4e053423881e50312060c0b094d10666418c96c8187001237c47488e470256140c307805305fe2eaa0c3c0390a22132c7af8cef098217c49f64053825642ac0018384808300ec0048053007600d401f81870c4e11c4a68804101f205340f281890666060c2888cef033e1f1c7889622833f189ca6880f903ca062419981830a2233bc0d84041801201020c3c03f006a00ec2cf80f90c4e053423881e50312060c0b094d106664b640c38511033e074a0c3c0091eee2ac47234139807214440cf8cef107e20f41f487c50be22dec263840f07f2199ca858298806b00d401d800900a73ecc3898feb27e6517a01ac03b007e00d47d0800900a624fc7d28d7d030e59da029c03b001200d401f893f0392042407c92d929ea476c46d80530072144426590ed1ebe13041ff855b030e564cac484e12a12456cb114053801255f47234035821204e401a803f007624fc00481c90e26002407c804100a600e428882ef23fa0ffcb118fd7218222f209cc1090076002409c81c9ac3a37c209cc009055242a40ec4035821200d401d8009007e24fc020961d00120104029813901f20bbc15480390a220ffc831944d10922154389962305063f5c75588bd029e04a40b081c921820bdc161936e80a70aa40048041027200e428883ff0c4e03e4029858d029e542467f853328820364b2395232a7e074e67783e92c45014e79592cb0e1a3f5c9f98fda80833e941ab870d1f6100d608480410b3e13e401d80f9007e014c17780352c45014e01d800922823ddc8548df0806b167c28b81f300a60ad401a80b10839014e31390630a2e0e0c0e981ab06fa0ccc16f404182120b042cf84f90076002401f862701f24b646e380410b0a04b402981dd007214441ff9623099a2e640f1894083bb3ddc6f8802703ad014e31381dd03a60df400e80528083189c83180f925b2010410a80390a2213345cc894107fe078ea6290d90ab6078c37542158012387474092e91b5501062cf84f920c603e410a80390a220ffcb1185110c4e1f940ee86d706fa2c3c00e804121cd08560048e90837f189c0518e8f01f2052c0f58471037d00ee01d8fcc83cf04b4550403b80763a4c01d80a3297200fc0df803a83c71fa423386b3107906fe31380a320b603e4831814b0492079c26e84e109c644240f581e32a1211dc0c183772482461c8ad823f0486134426385f128ea4b6c9f288370e522cc20cfc51101f207940c18cef2a4a03643ae8b7a807700ec7a3418781f2036a01dc03b1bf9036e9f987e50072189c2658f5f23ee010c9f6855b21cd00ee7e6803f0076036c7b284711f96061c7cf86270a223f2c6b8893f01f205340f281830312067a06dc0db0252418c74d40db9f96061c7cf851101b63eec2c695090552144496c8e4b1ae224fc9a88f7f289a212442a92f102c211340cfccef2ba9036e7e592d91c960aa4036884910aa40ac005884f206e403442890dd0a220b1c07c90631d36161494490a11efe132c8768f5f2b26094425483030a66036a0c3cd7125b2392c49f862721a640b442b8fc723b623040c38f65033e04840df8fbb15c24f9caaf8f7e837f086409592ef037d067ea028f7f00da0a9c1308f26830f4b6472590d310ae476c6b8893f055208d47bf839500da04d48328fba81df12ec9f7403b807e189c28b83830fca00ec49f8fbb117a061c491835727e63f1c0cf8f7f259603bc793419fa7e6132c87684f3067210943428277020503be0c1963d084a12e436b86f6807700fc48b87e50c4e00ec9f980ef08e20fa478893ed0f8a19b47af8e9b292e3dfa077c03f0076167c48b87e50c4e0e0c28b8f6504aa0aa449f806d10a243744998f7f27e61b5c0d58b0f05860b8c07d8f5f04a20eb49f6403b922e1f9431392d91c963e7c74d812b00764c6c15182a9054e3dfc7b28f270dae11c407781f3033e4fb4116403b8fca189c284810100da0584424803b1249082638383ca83a7074c1be41ab8dae514c89b41a7804a5562037c553004a01bc428884910ee232c87084af001a4ec20b9c503034d043e469885f231904066f7806c807f11cc0088f47007e040402c800926a2) (ReplayFast.packedGroup 6 0x4e06984cb00720a0402e82db01e24d2430b800f05c60a1c0a490d901ea18b426a812b0d061c24009804d1fce10b4757404d86ee196c32a905702c6013425a831b02224f1c8ef87d30826162a009c09f26921c24265803921b20524140805d01ea04ac341837705b613541f280b3076a047c22281c5000e20f47f3400f85be385416f82e31b8a034c16f82e32846027c0678287013e132c01c81491c16367c0df816f10d61c140448e11001e004c14094bf10ce01742a78db301e20b6c5cc81b709ba04cc93483e10211034e0698fdb01a60b8c77e82e301a607d404f8e5904260a3c15193988427027c0698e590a0607d447c8f3483eb0b7c70a40d385c6034c10981f51de9084e04f82e3056507d6069817505c608e42658039013e0a1c0a4839505023cac727805d004a187407881e300d2213c15b886f1bd23a8a0f1c9392802095a0bac2df1c09034e04f82e305660b8c0f180d30e121c1477d84cb0072144426085570ab643b414381490d063ad477f860f004a415c15b82571cce07d42c291df0d564a0c3f0821281a7078c28084cb0072144404f8705042a132c01c851121da14040f187050432564c02e863d0982155c2ad82df05c60a1c0a4865b23be034c8c580fd02a233bc1db82cd05360a84157937d003a05d210cc6170262144404f82e3050e00e426581f5042b072c1109131004a4efc4248855201a301c0b88eaa83eb132c25384e309c212a401c85110982155c2ad90ed02920a0434186c900ba1d741d0878b019a08541bb80cb0fc20edc166829d0f5a0abc41782190211078e16f82e31b8a0b8c16f81f50a02132c01c851121da027c14387050592564c02e8d9f1c2203c415b81e31b650b2638281f5099600e428884c10a9e0a1c25485331c220a04364805d01e20adc1648db30752239a171c4cb007200d4054914485c34c1c115c2ad04e600e40f9822a85bf132c05290030886523a16dc0390996493a164c4cb0efa12f4299857e856f132c01c814902a1078e0b28585024e078a159c2ad051d0a6e26580390a2213042ab855b21da0524ac9863d00ba034c93484e305360a740fb866723be0c6c1d883b72dc1034e25180d301a90a66251876706550a3e26580390a220a1c0ab8273260e08cc32f913104570c3c1154233899612a4066823285071fec01f427f832e0b848b541f58c1e18746df4157899600e428884c10aae43b40a484f52006523c31e876704fe1d0204dc2bf2c1e055c1a581f5013608ca13bc7b90621080602081b1040258a20ebc1d71c0909d6acd8fda84df0bb438a8010813b51fc0b2809c84db164c0a180b31d624894622915f2c260dda135c5c90f860caa134d6831eba4f9418c4261827e538403a84e1011d0956755864d1cdd075eacd8d9e825b04b40eb424982aa5642106c44f0419080e0d681d3040508d628190c30e1e08d211fc0091c8d08e63828fd6846f00246f841498ef6052211ac6071fcd005600a8e14845b5b9c72c41cb83963962110c3c71e69086654c8315172108569de91eb0d85082e279854722c5080e98f92150a9612ac9e341e78e1200fa0dfc855037d07968ed886511ca4efa0f1c393036d06fe0b781e3037d001e10080070111078e371936e83bb1cdc92c41d983f60a6a0e9c5431c75072e3828e5683931c147d740bf80123ec205bc0bf0a26132425f80b6817f145c2648b5f0cfe12fc2ad8557017e1bdc84a87eb04de477c36140b78992193c05b41bf8b0638aa0d0c785060d067e8178e86830f1c147c84183875e02cc0a09555282e2ba2089c34b02ae0f8c0894177857e055c1a58f4b1b2608cc00e804f01a105ae09f816a80b31fec02c417380660644105817082a314449ed8b98827304cc302813882970aa46fe413b8b323ea209cc16f17064f02095c4cb007243b4b2c864102ed034e288827e819f13fc0b940a380725314b2c864123c5017e02f920d22d9027680792f080774b7429380d2806b00d401d8f47013a028c9f9843e81471fec1ac8f54813b088401dc0350e2a00ec01a90990e220cea01dc0350e2a00d43888fc7013a46ac01d409d807600d43888fc70ff6036c7dd803b1f3e0274749803b127e00d43888fc7099e35c42d2836d0c223c9c7cf909925aa392c284802f1bfa0a9c01292ef16c221448ed81ed241221dc17182510422033c3248fc1095209a4253409d806a3eec3088f27014637f404e92ef1c9621248ed802f0a12215480990d305863f2c36b80cf257e3f0206dc4cf04f6197cac686c925661b7c68440cf8b06080a01dc0350076033c05180db1e820e6ca2a81531e9a028c78480290a72126421f870f118a3d5481b93f31e8a0adc7a881cb0a7216c409690631ce904a600481511f49033e01d803501b637547a08d2f0736009c00485031e8a04a430d959b0a42430c7a688db054604ec0a791db1182232473a80cf280904a60048f450a062b5c6ea80271a5e09b401a8f090c3656ccacd8521218614cc7a688db05461ae40a788c101f2515c069863b15fe0d3400e8f5523164fcc97a894081b700ec38a80348093512456c403b9e8e00ec7bf80a3006a52e484c87111f8e4fcc7cf80a302962b5c72581531f761fec7b287d10f6201247e0906303ce3a6a01dc035127e37f46b88f7f15ae392c84c87111f8e4fcc7cf803b05520a9c7b282751e4d))) (q (ReplayFast.packedGroup 6 0x422069c1310896464ca7a40cf8a2643b43428039099647dc9f984f52006523c06a80e9035a41aca82841680d3022403e806f003a00e42658149000e4fcc0078035050e09bc38980691c2102de003806f27e6003c01a9629011301bc01c84cb00fa007400780351d8602246ea80ab260e48149a88f4d02622a4c05e80cb043612a2044c00f006a001c761806f0a2643b4342807d003a00e4265814923ee4fcc14384f52006523c33080d50a6603a456781ad01e63d3411e8f511cea559c0ed406f801e00d40b4800900de37c403e80ab1e8a140c30e8179048209c478e406f801e00d4004800709ea35647a2828704de05e428b8395056901a627a8202803b001c28990ed0d0a4fcc265800f006a0d0408184f50155003e003809f127e003c033801d0b3e01a467d806f1c4e002472384cb00724fcc28991f71cae43b40448109016e09cc56d82b9260e08cc330866d0276396c0e6877e816f0074007800700d2027c0378e271c6600949df91db11b644fc04481090012391c28990ed0d0a4fcc72b84cb0c2e04c467d893f0ba61c3c7ea8e531cb614cc0e987e5097a43bc4414089800e4fac007801d000e01a404f806f1c4e04c47198e9923b6236c89f80250012391c9f98e570072132c8fb80430c2e33ec2cf893f0e1e174c72d93b31faa394c26985330ab64a0c25e9057025501be04f800700d233ec49f806f0222027c034823e804302a423692cd029a03e40c48021253501be0549297013e01a4723800727d6001c03480ad003a003c04f8e5709fa042409a8e331d321c3c72d884911960aac7898e530aa60cdc0374069816e007403480cf0112132c003851321da1a149f9810309c2003c09885032afa3e7466a93ad02c20094b648e6e80d3033c0038069001e007475a80252afa236c8ed837a819f022426580070a2643b434293f302061384034800f003a167c49c8109007247dc2a7851327e6140c30780cf1a6a034c7998fdf1d320aac4288849109e22c442a900d10de301c75580b3030a3c4c7f540d38a061c3c9d680251e5e3c4c79b40cf86f23ad2044c00727d6002478e800f0a06007403488f902d101a605492970152001c0078009003a24fc6ac806904e655f446d91db25823adc00b91af05b2024c18c8435021101a60078009003a183c28180891e39007605b809f000e0074727800901a6391a00ec01d001e001c06784cb27e6144c02690ed1dea3cac342802502061384ad688db23b6078c03440cf801200740b48fa5001e002478e80252b5a236c8ed8f3b2d1201a200ec09f000e02b4054801d1cae393c03881172dd900760549297001e00240548007015a24fc78e8faf1ab23e94012807102aa033c08b8235054644bc06e801d03ee03ec8a5413b8d0a11bcb4d86f3107a04ec126415782ca240209dd0ef0aae18b2095c7af0499047e1d08f5e8223132c46380dd855e0eac9b940b7a7d6001a007c93f000e4d5c00780b7046d003e003800f01ba027c7028e111b8a367cad680090e1e23646f88e170996144c78995671c150376054929726ae08da007c00727d6001c00780d3a7e60132067c4f30a2e163412486250809003e279800926aa37c2003c00f0012001c9a88fb0801f0024067800f0391033e8d58006809b13cc44f400fa6a2001e0048007001e3ec2003c009001e001c04f804c800f001c007825c800f003c0048fb10012003c0038169006a02a472380cf246e37c2067c0090c1e033c78e81ef0391033e2808089804a022405fc3670211022600494711ab2338c586406584e60ae422d4007801e00247d88009000e003c026c70d1e89001e003800f017d001e007804d26ae00247d58e47000e37c2026d3570e0a1c2428081a5050e185c00780091be2391c7d98faf1ab204c42678281072a47a478e8025277e21244278855201a21bc6038e912802004c026831b00ca058497e81b700560fda032cd59099e04ec14683b502e200dc0d09186809b0a042678287001e0b0c16582cd28964dbc183802b02c21e1402e813b06ee0a4c06e40138892119423a823a801f003c009804d04de3d5a026c013001e079a009c00f083e0b8c00781c1001e01347ab962305c6003c288828702ae132c01c84c10ab6004c098804d00ca09fc04440659eae185c2658287007205240558e5924da48147c0850301fa03bc25384a90dd6138406680cb1d622a3454f8ead213211541b9858502ca0e4ca5b404d802604c430b82e3001e0a1c0ab804d04fe019426580390a2213042ad828701130524677404d899600e428884c10ab60a1c0a480ab24da48147c080fd094e12a437584e101963ac454c870d0bd638e425b8e7480270b8c14381572c16003e171800f1dea004c00780d305c63f6c11c8fd3050e132c01c814926920a04795805d004a0b6c12d8ea302e2436407a81f70c5a13540958709009a3f72009c175001f034c171800f00263bf404f81310072132c72c8fe522ba14cc93484dd08421302009c01301a60b8c47e8287099600e40a493490502017416d87091dfe436407a862d09aa04ac341804c8027003c04f80d305c6004c0e5809f05be00e426582e10e0a08847ef802508ae5042009c00f0262185c04f80d305c600e426593490502017407880131ca6109c01293bf09d2213c11687af10de40dc0de9287089214cc25e862d107d) (q (ReplayFast.packedGroup 6 0x3e0258ad705ba00340258ad7020a001c0078d9f017e01e2007c00d002a002400e800f0d2a00b466e8043014a0aec2468ba11d21010e006800f008608da016ce05014a00b2007c01d001a09cc00a8007001e012466e809b1b660504057404981363812007c00f0019007600a8503001a069402581050b3e019400e8ce70c3a56b420588db11b2238c460885510e2020400084990a6609b402496b3156e4cb41774049809200360258ad7018638e42818015001a009cb6295ad2b3650ec46d8f4d2b9e476c069d47f1ce9030e0258ad705ba0036006801500962b5c71c80091e8a3c240148dd5034a187405195ad1e9a236c0ac88c124fe12647aa853327e613348db8f571cea0594a6e81090e1204947ac8b3d2a4e2ed2016cfa50b4e3f5a006c01500962b5c0068109005a028c05fc3d31b3d028e0258cdd2b362ac4014816102de028a016c3d300962b5c05f80652b5a236c460850311b2215401688e310e2187401c81a519c233946e68e05005249fc2058e1126de0a042668941058603c40dd844f055e30545f3969b26f251da05fcd9f035e393a006c01500962b5c003800d0266030c1cf8d9f005202fc1148e208187012c29c817b03aa2ac4557802902c2028e1c58dcc801b012c56b800d1b3e3784727400d8c3a012cad688db11b2238c43988c110aa21c4032800d014a169c82a8f2b0c763f5a006c503005a012c6708ce51b9a3814014927f08163844040936f0502250400680f1036e06ec1ea83d90419019612e8de1046d00560258ad700be0b7402f80150146030c0328dc48147017c00a8105000e028c03cc0a500f1028e6e28ce7002a017c08292c1235e435200ac05f01460f4c0258ad71b8a37340548029002a075a051c05f0146012c56b80d501a6389ca0e8eb481a7029406940d5814e378477a40a39b8a02a4051401588da0c7c157801527720a0408b40d3814e028e084804b020a001c6738dcd0052028c70280f9017e36cc09b95991a46087467691e7067a4af41a4832306420a241f940bf8b0a04b2051cce701f2053c81f833d002a385c38787251c21017e01a8ec28097001c1078007009600247bb8f410086001c0258f41030e0432025c00700963b5c0698de707ae140c78a802500be4eb47c2405f800e034c6f3802500963b5c1eb80091eee01f47a08d47020a02fc08480e91f3211bc3e3805f1f16035414084cd27e63e5c12d80a31d0d035600383d700963b5c05f81091e82034c6f380091eee03a47cc846f0f8e017c7c5816f0a06061cad68f9719aa34dca71405f800e00247bb80e91f3200e47a08d47020a188c41d87e51f2e061c266805e817f001c0698de7004a012c76b861d01b9017e28884c3160a1302025c0071e8202a40048f770072351c02f804b2029017e0038f4101a6379c1eb85031a8e3c54012805f1f0a183c05f8f8b218655c415588d9021255a40cf40bf800e017c7c2860f1e820f5c6a38021000e034c6f38f15004a140c05f405f800e3c547a080a907ae00247bb807d1a8e041406a8f8b01c604240748f99025e017c08b40e9800e2a9c9f98c3e81c7181c00380d31bce009406ec3d70a060d9a06ac0071e82351c08a40d3800e083c0038f4107ae034c76b80d519ba08a474340d5800e3d040c5935481a7001c0538f4080df470c1bb404b807202a4037804b2401028e08593ff21f20b2c9cd8acd0e55017e266916101ee0a04054813d00be028cacb868304f10126139800700925142060c27b037102de26182432039022601c92c0809709cc23682671e1a012a037c0072cba5142010c93f004101a62429199159501260ad80ae808709cc15681c7229d007605284f7166d003ea288007803a09bc0078009000e3d149f98f55003a003c387803e803b003c01a8287000e034c2658039008647dc0a4855b003a0224034801d01a600e4265800723ee156c0a480b700ce003c01a828701564c1c037910100922bda034c01d01a600e4265800723ee156c0a48043001e01a401a8287011238e200ec0e901c602dc06a80dd0262185c069800727e6003c01a82870072132c8fb855b0292010c004801d2c220ddc060851721da1a1479992ef054e2144427871521ba21bc7f587e501de0424225917702c210ec6ba916a81df155c877846b107103a638980e3816e035406e81310c2e034c00393f3001e00d41438039099647dc2ad81490086002400e961106ee03042cf8f091eaa00949d684d3250603f438787af1ebe3d64972824c81bb001c06993f3001e00d4b148ec281a7001c007800900d2391c7a2871529d502de0078035050e001c00480e301a600ccb0880dd0996010c8fb8149016d038e0048007001e007406e93f324be58fa06ec033081a37c206ac00f006a0a1c00380d501ba132c01c804323ee05242ad80e30113584404440e380d24d4472740dd8012001c0348e4702da3e9206ac00f000e03549f9804d085e3f5a06ac00f0012007401a8287000e3d146ac8fa5074605e2069c069001e00d414380071b3e033c723401d80d2007472340c189964fbc08f40b78ab60226880837680df00e426592051586089410b80c1095101a60378039099605240078035050e01f400e800723ee033c98380e301564814b1e80f126a201a405b80890a2643b434293f30c3a03bc13781b12a26155c3f780d32c12) (ReplayFast.packedGroup 6 0x4bc0328025299a5a949df4189826a04bc0cf80f2830b137444f414fa55a533209ac007009102960878007001e029482a8065009204960bd822901e5043e0869357001d042e383813c820b4264008400780fa0694025800681df1de4077408f827e023a034cd6500d10026054800881f70f7c58b40cf8a0a4d3a04cc2fb013103261b482ce80e3411c03840939aca033a008c2ed002102262778436808304cc0c2403786620f1200ec5190331005e16e8014800f003c00b801d021a1a54003401d802e010420d80348033424c3f887a50b91005e01a8017127e01040548adb014e09cc156831d059a3ada00bc04123d224fc0078041011204f425686dd0ce600749608017003200dc04982270d2204240328135025a154c9298bcb026e03ca044c27301524b048318017012605b40c44041809200d4007807f001e010409d92990112118409e4089825e533446691db24ee042423680a9259a058408782c3055e02a478d404180820192021c4c92c324f1c2544041809200d404486950082167c02180c383020432044c0410b3e010c06480890186041496582dd00bd032602080350b3e010c0a780f9015240fc09e82dd0e06042a038d07b0f0e0362020d1ab00e200d402080c280e301c48fc804909e6151c72a9231025a03cc102812e80e3012436e854709e639540a7919726a23b3407c80a900e2147483485b328ae40fc236845f0bfe0d34966866502c218fc1948263079e16040518e9d022101fe16e810c808303ec816804d088100a6021800f008246ac6f084f7034a1b74a6e8109021a41549e58159054604ec0b6893f005203cc2c991f5012202cc758817102a2461c023804501920342014c029002a112c16381650346049403f92f10aea187c42b885d025600fc45788c121ba4e8c24e82d70605038e0b780e28347112c0b2812523964bc2020cde10dba01041e540d382ca034a0cfcbb92999043e08794cc8317164c0d1418983e60ab48e18189059a0b2c1bf418983e60ab4134414b88f25622000c0010295061e00095d882f300046b7417780023f2a0bac0011a0105b60008d7082d300046af4163800235aa0aec0011b7905560008dac82a70004700414d8002359a09ec0011f8d04ee0008f26825f00047cf412d80023f02095c0011f9904a60008d26823f00047dc411780023ef208ac0011f6d044e0008df8822300047e2410d80023dfa085c0011f0504160008ece820700047e740fb80023af207bc0011ddd03ce0008e9a81d3000473640e380023a5a06ec0011d2903560008e9e81a7000474640c380023ba2060c0011f9102fe0008dec815f00047cd40a78002354a051c0011f4502860008f2481370004783408980023aca042c0011e45020e0008dca810300046e840798002335a035c0011c95010e021806580023eea025c0a70069010e00080431dd501260008eea8087054c00740418e0e005200ec08904e63b34050401580023d1a004c14f0011003e0008dfc801b0a7c945802280130cf48d84007830200d2000c04b001a0bb40008ad700390006006804b00020024281800f0082001a004c00d0e1a0054281800f0002012c00493f308fe3cd2020c811002900b615393ff1cdd0026281800f00960004006800918b65b1200ac503001e012c000802715ae00341768035002a09bca89861d2192080429991d6802b140c007800100960034003caf72d8900060258ad7001200540008d9f1c8e0304025800d00022b5c0204001802a01240168043001a09bc006870d00020afca7b827b00120414003834b02ee2a1cb2f811301ea03f4a56865d09ba1384271873506ee57b45cc83ed1f610006006826f22d20424082806b009609740008fad1561010e0168015001a0bb401a804b046e4c04246402d809200540168043001a09bc0328109020a45a4035c0690003003430e95ad11b2238c42a8871092e0002034c0390a220ffc09f93c501661664758818d00d500060258503001a3a8cacd80010e1a0b14041406583a20032024c015001a0bb401a8dc5001a0bb401a81690182003417680352c51010e00394f7057e05dc9218112802b00540258ad7001a0bb400ec0091c8e001c0424015801a09bc00a804b00924fcc03280430052007413a8015007214441ff800f001a041405195ad11b2054442a8ea302ca4bc200ec04b002a012426693f300ca010c0148511298a19ec5cc855700720ffc00e800f020a13dc2c6815d0f8256b47f785d080cb587c0064049803a003c006802d0e26028ca6e8fd680870074a6e8042805b586c006401d801a09bc00a801d0212003c00681050c3a56b44718871092e1c349f980390a220ffc0a88eac803b0054288801d001e0034016871301463f5a021c00f01463caa016c1090096003427b858d04c600b4014861d2b5a4f2c46d88e3118221c4148849b092e4ccc12a402dad3e003200ec04b001a0bb401a8007260243d41608069099a2b0a00ac00f046e005402594dd02510056084804b001a002478e802902521874ad688db11c623044388499092e14cc8db8e90801f0034176803502d21c4c77d93f329a500360258ad7020a0054006800f1c7234bc28180091e8a00746ea96b91e9a1874ad690c911b614cc8ed826d01a50076007801500962b5c71c800d22d23d345588cdd02c205bc73a813f07b9)))) (q (q (ReplayFast.packedGroup 6 0x320c6428571164900ee03e805904c204fc059807b011e139c277803b008a05c402680e503861bf2026c28d2bf90106130813f016600e40b88041011e418412c8eb1023a01ec566816b2b6a0a4c271927c808300e4059859b007601441f84011804e18b4059800705da01f40558055002600449f9807108a62b9c2408b9b0282505c55c825f0905004600887110279009e01384f3051646ac8cb854721ae001c03e818b0082056482a817f2c8e01440be80d92a4a01346264041800e0bb403e80ab00dd009e01384f700a60a2c27b93cb20aa0564003807d0122030c0cd80410c5e01c4229861f17da0efc2e685cf0f6e2ca42154071822230dc0514053804e13dc289840900fa009c02993f3279641540ac80070186066c02a862f00e20044229861f17da2fcc1df880f17e90156020800680a713dc1588090804f0154049800f021a009c029409380aa001cac58161001e04340978509005e2e9457d40558126001c176807d01564fcc04e80f3001e043409e8165024651fc965892b25f6213c09d85330c9221bc94f810902b6585c54980550f39027628b803907fe027402b858d028602ccac58eb101a20c4c0c68b8c81932b5417a8ae6813b03f407a851700720ffc2c681430166562c75881711aca0ddc12286891a0e07e494e855704ed024e049812d186e04ba049c00705da01f4055803927e6024c037c06f0c1604b2049c1432b164ccc54b8acd087a0dc407a80c904ca0a12037c07d0336030c0038aad009b18bc020c7fb0021005e30586130229001e00a80171bc2001a00bc01500ca005c0928006805305ec0794007800e003a00bc0170029006e27a809327e6227a00bc007021d0036843806c800f01f400b8007005205dc00a810d27d6001c0bb800d0036019402684f3025e30dc145812c803703cc09d8025000e05dc2cf8613277e00b40298849109e03c426581850072559c81b926d00ba2e2c096956d061a4fbc20a85770c62326a006c13b00fa006c155800c803704ec0128f3b00ca4efc427886f10a222c4424800702ee006c0978c37025a166401e401b9e760194059807d0996061444f956717160b4400d84e1025a10540848041025500f6098859f0a2e53f4080884902c2232c7f8946126c618c2016c16503ca21b40ab4029927e001c0bb801502da043414080290482197c16a80da80534fcc09791ab00ca022c07980b3026200bc284816d027600949df80ff25fa2144424884f025a0584458885510de0e54b64901302120b0c1558041172604aa006c01b0211002e0bb8007800e012403e802d00ce00a4032802d007a002c24a800d000e184c29c806f013a03cc03e813f1be6032c1c48108819704fc0b682c70dba01f409c8133025a1664069816b16f9027601e8613001614e4037802d001a001c079813b028a05b403e813f1be602cc16386dd02120fd42258139026604b49e280d303262d8c5bc914d167e0342016c00b007a032c007809d005a03ccac5816125e2215c8ed944d26d22bda016c00b007a032c007809d01e6562c059816125e2215c8ed944d005a2bda069c0b3273a0bac1b881a88197002c00793a700c902de059813f02d647bc06b960706ee461c0f8830e8053167c01440a58262112c15494fd10a2213c86e886f06c501be0b2956d26be4bc2005c10d001600f4006806f21f6010a037c00b00ce00f40378065001a001c309804309ea133ca1a948f016e0e1c16380a4816f150c03e813f1be602cc09f92b502da477a052c44b2a6603ca005c03d021a003400580652356010a005c00d00fa001c055800b0482010e36e82088017184c2cf800d00fa001c05582c70dba0294065800b0072132c90280430a2202da005c0e30a1e034c42b885910b6233c437800a81c7049c09881548017219447691db0c26038c0b2956d293e07940b3800b096202fa071c0e9034e0552069d0d301a64bc2065c07d0c5a066c55680c382ca038a021c4cf0b3e00e40a58147240a49b46b290d90292137427084e301ea1bac7c084a90086032c06683b70fda1eb406181090f7e18c49978ad481870ef409982c105f10296085800d00fa001c05584cf0c26167c0528109280216646da40a5858e1b7403e83bd0272000422582c1025a05b449f8abd15824e7418596e2805345a4014406f80fa167c014403d801a005200dc1411be60abc05994012d5e0ecc0a083af09de166c1668c2f2aaa0a7c1ba84188027187c3098116801b0034052807d002647a434a80c280270e340f982ad127e09cc09a86dd0026210c09e812f02da067c0a780f30586006c833803d00dd004e139822b1ebd003600680a5002601f40614013814a06040c4813b004a0a0449f81350a1e1b740b680650262184c9df8849109e2154806886f180e03cc0098f5f02a203c4986812c802700949df884910aa403460380f30166213c4378851116204c40b684cf050224fc097802f20264e0c07f82c302c204b4ab1910f072a4e741d796e302120aac020812b0026066418d8045051a02f20ccc4cf064e0684a1c4189801a04f20c0c00d014a01f40c0810d001a46ac09e4053825e4bfc079400d814a01f416e810d014a04d400381890d2a143c36e9351099600e40c28b8b226205c409d806504ae03cc01281650b0a338c029884905464034006418983123cec05281350276) (q (ReplayFast.packedGroup 6 0x3c4017804880631f94141402f82624dea016c00d00c90066083929c800f00040068029001200b40008029000e0034004801906e20d8404f80350c5a135c3ee802f20d2483c142402f80020034014809f006a18b400484d700321f741b0802f099e0a0c3c740198a36038400c804f005f0dd41b68361197250e406f9644800f00040068009000e00a4016c1952c89006602880e0800f00a404f8035000e13d410340078052001c1ba837106c2003465c809f006a49a48ca905d0cc218b43c680192642073a00cc0290a360dd41b68361013e00d4019826322f602e429880eb200a0b4c01f87fb09063222006c4f328c649a425284cf003200b41b08029013e00d41b6848315c60dc482e837509e632e401780310a32163400e93f1052a0654076800c806300a404f80350fee18bc64480c11eb21c1c081402f805213cc65c964506ea0dc41b09337011207fa016c7fb0052027c01b87fb00320dd427980291972027c01f85190b1a0bc413540198052027c019802d00620a0c2799269094a133ca31802d06d64174014803300320ba405d86f8803313cc25284cf15c600a404f802f24d200cc01680310ac600d400c87dd00a2023468f820b1912478c07b80a301aa04440908c02806314640cb92ba805f00a404f802f006200de311803e806300bc018402d89e612942678029013e00b4014809f006a00cc0188039006e016c0ce403789e61294267926928c632e428c858d0c4600449f885c9220e18fc3e186650e8202d4019802305fa07c401b4039806213cc25284cf24d2518c0148033007214642c68edf0c464fc42e4800d0c7e1f0c07383090cc900e6014809f007d00c6014809f1eb213cc25284cf179e0302017c02909e61294267809f005b04f43888014801b14642c68263275617f431186f1001a1fca015c08108a6054a014c00100d5000e0328017030e038c2d588eb11e6403489f800f03d2000c01280e9264a0282013c2e50dae14142a986010a36160c46588d5019e177c0b087d7012a1c0401592068043000400fc0970066437c004401b80020022008c7390b2e00344fe85f2801b165c3d182628017462c0ec8740801301ac04f8065002a00d40bb800b00122bd4024861305f600cc00694b102820ebca0081710c5a55540fb83990306007c03c814d014e04c42a98bc8801b2bd4071861305f60ef40b6817902c6003c079809900c2161409d92ef004a0a9c4248325250614cc29d800d025e122428388610d9a1b3c19f870b271d00360198515099643b4254959300ba03c407a80fd04a60032005c0150016003c0bb8031021a09f4021400b82122a0c00a8af7021201b4427886f0092184ca5b816102ee00c408680330c26041476f82c3014a133c021400980620432003c4cf2b190006005800700960002003c001006a24fc0b6800f000e145c00d800100c600240328f13253204ac09784890a12418c0798585004204240ef88eb11e6232c430913f28521b2c93b866f0276223c75b4009803642e4003c01b000204b40b68035015a001c097802700223cec07982230bfe0022013c001003600d40568007025e04b487888d310be00bc286816d00ca494c01380f28023004400040078152001a013c00101f202a449f8137067a07ac0f0862b02c2479c04382c3243d006e0008035001e01f403f4011a7d600d2003c5130072132c56d926d09820b6c0be8ff2800301240058011004e001c0008029021227ec016801b0076184c079812f02ca161424b8509072500ee22580dd015e059476a885910b6233c43781b52c2900b64fd800705da01f4055815f008200ea014c011221a00040088027000e0bb403e80ab00ca184c00780f3005a022c078926d025d00060088027000e0bb403e800109ea006c09f802902120ac4225862d002e00f40998bab239a2d0c0b7812c807b02bc61b81148053000488680108003004400382ed00fa02ac01481090896000402286130266003ca7e884f06aa21bc09681bd0b3203c4936803d025d011601380648053001c013801105da01f4055814100ca184c9b48341280216643168a99026202fca16811280230044013806500520432020c2ed021227ec588844b152100ee542816501e50046013800705da01f405980110a2e166401d813f278a37cc758818d008a01340208047002618c488380b722b60ac4039805301fa3114a0b92dd01a24af485284810cd64acc2f996790461014e1769097062e08c2023d3c5031a166409f8eb12662145c05987e50562138c37b86fd19e2092c05b915b01fa1e1414992dd0b72011c0b84041827e37cc02284d10b3204fc75880b305da0ac40398145256a0424225805308f601045d34053821213441af80fd23de311496e80d1090a4af480b838f25a2548c57e83db0266047a026c13f1be601149e2818d0b323ac4998851701660bb403b807509c6013402980130c62441c8ad8ab500aa0dbc7714055a82e0fbc18b80c880a70a2420a404d827e01dc27180751d624cc4268814523ea0a2462481710b6e4c62022d3c5031a166409f8eb10a2e02cc01c806907fe05c40a281f702120ddc22580fd188a4b7406895ed071e548c18080418266019201dc011004e0e02008c027000e0bb403e862d002204fc020801700b201c4229803b09c2418412c8eb1159a4d0484b8b2d2b6a) (ReplayFast.packedGroup 5 0x1749f791dd06c217f4b2785f90c8203bc318401980520b94000802915ae04340198297278e0cb424f87eb0a96150c8bd96110a363984380801d06721a0484e8247057a0172008c00100522b5c086854b00660a5c2a1917b0006146c0fd802301625914008933723aa1a1c87686470032093a008c009021200a401982970002069456b810d0a8e152c001873703f6150c8bd800705ca4ae400583fd07de105400086310f0e10040954007899e4362001c001034a00a456b810d0a8e146c0338033052e14cc0048109000e000c0a080b302e20ecca0b80110afa2ba40fc93c6802300cc0b8809505265552003c009000e00a2004c0290002005401480090022021400f80210105007e014809f0136000429982a9023202840b983a501d100461de81a500520034014803303e6008c05a80b1000203140638171052e152c6b0801b0a36081c2be964505ca4ae4595963d03ba0cbc14c822e8013007c00481a50052006c56b810d05f60004299809f03fa0ef42a5854327fa0b042be82e5238a002c1dc80028013006c0d280090c621f9448480288013006c01480332c22069456b810d0a36027c00083bd0012120423d914d0fca0e3c1cb8b4f00ba015c7af89fb093e128404b8011290e057c80b93e5079900260d280290036027c00081fd077a009c3e88763202e1f7ca2c8b4f27fa27ec00482c102be0f045b480250791009e014809f000205cc9fe83bd034a27ec0fe80090582057c07d8b6916de009606681b31631007e0148001002b151c006cad7021900261de8347054a0202000c001000b043456b8028800300a401980050002025c6b095bd209a087c11280bd00ad001eb138108800300a4000851b000a027c01a82072c4e0b949b081aa800300040068008800b00040068029003e00040068009001e00a40168007013e001426580150276009409881a710924034014964502c21b5c1728033025e009c0968191253a063c07940258052027c01a8048800b00a404f8035009204ec0168613095219240148033026200949df884f10de59140b081b701e20174128809f002a00a40988025277e213c437964502c206dc078885110ee0b94153835b0422001408481ed066a444c8e783fb01b1001e0168007001a133c25284dd09c604ec000802f0012133c014809f006a32e403c83c302ba00cc172964521461bf405d803122b600ac08d805d1d9618c458f84df06ed00be26780291972027c0198025005e04a402f8131277e213c437801b05ca591437e8161017600c48ad8f5900ba1844996402f80024bbc427886f001200a404f803500660b94b22857d0dfa0584222915b00ba))) (q (ReplayFast.packedGroup 2 0x42a585430a8e00a401982970c26005c00981690fca45ec014851b1095000e01480010006005400d400380520004299800902122b5c0868547000652c4003816902ea1614a494007800600040d2802915ae04342a585430a8e146c0198297001204248bd8011278e165c19687eb093e0f0c00c80fd000e) (q (ReplayFast.packedGroup 1 0x4240008ad7021a2bd40074001805200cc14b80010012042400182a3000a151c2a1854b00360b948e283b10afa002a001c029001a000c00085470036) (ReplayFast.packedGroup 0 0x300020122001c035013e00a2000c0290012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39699 : (runProg 6 (evenMask 217) (s39699,get4 s39699 0) p39699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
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
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h36 h38 h44 h54 h56 h68 h74 h85 h104 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s39699 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3268,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z890,Z4412,Z890,Z890⟩,⟨Z1537,Z5331,Z1537,Z1537⟩,⟨(R u44 Z2436 44),(R Z7015 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩⟩,⟨⟨(R Z322 u8 8),Z3515,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u68 Z1034 68),Z4732,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1656,(R Z5714 u36 36),Z1656,Z1656⟩,⟨Z2627,Z7353,Z2627,Z2627⟩⟩,⟨⟨Z618,Z3763,Z618,Z618⟩,⟨(R u56 Z1219 56),(R Z4882 u8 8),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u37 Z1961 37),(R Z6264 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2858,Z7501,Z2858,Z2858⟩⟩,⟨⟨Z755,Z4068,Z755,Z755⟩,⟨(R u27 Z1398 27),Z5108,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2276,(R (R Z6677 u54 54) u118 118),Z2276,Z2276⟩,⟨Z3074,(R Z7746 u104 104),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u56 Z3284 56),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z918,Z4488,Z918,Z918⟩,⟨(R u27 Z1558 27),Z5387,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2455,(R (R Z7065 u54 54) u118 118),Z2455,Z2455⟩⟩,⟨⟨Z387,Z3579,Z387,Z387⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4766 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1752,(R Z5776 u36 36),Z1752,Z1752⟩,⟨Z2656,Z7384,Z2656,Z2656⟩⟩,⟨⟨Z671,Z3830,Z671,Z671⟩,⟨(R Z1252 u120 120),Z4957,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6392 u54 54) u118 118),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2916 57),Z7538,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z775,Z4148,Z775,Z775⟩,⟨(R u91 Z1430 91),Z5135,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2341,Z6900,Z2341,Z2341⟩,⟨(R u121 Z3138 121),(R Z7774 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3317,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z970 91),(R Z4564 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1596 91),Z5452,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2523 121),(R (R Z7134 u54 54) u118 118),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u74 Z489 74),Z3633,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R Z1147 u118 118),(R Z4802 u8 8),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1813,Z5850,Z1813,Z1813⟩,⟨(R Z2695 u120 120),Z7429,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u74 Z703 74),Z3875,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1331 u10 10),Z5065,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u74 Z2150 74),Z6554,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2945 121),(R (R Z7649 u54 54) u118 118),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z806,Z4248,Z806,Z806⟩,⟨Z1502,Z5159,Z1502,Z1502⟩,⟨Z2369,Z6941,Z2369,Z2369⟩,⟨Z3194,(R (R (R Z7809 u54 54) u104 104) u118 118),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3403,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1013 u4 4),Z4640,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z1636,Z5559,Z1636,Z1636⟩,⟨Z2587,(R Z7299 u104 104),Z2587,Z2587⟩⟩,⟨⟨(R u91 Z546 91),Z3694,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1188 85),(R Z4842 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1891 101),(R (R Z6089 u54 54) u118 118),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2808 56),(R (R Z7458 u54 54) u118 118),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z724,(R Z4000 u8 8),Z724,Z724⟩,⟨(R u91 Z1381 91),Z5087,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2220 u108 108),(R Z6609 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2977 121),Z7695,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z824,Z4320,Z824,Z824⟩,⟨Z1518,Z5190,Z1518,Z1518⟩,⟨Z2404,(R Z6993 u104 104),Z2404,Z2404⟩,⟨Z3240,Z7844,Z3240,Z3240⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u56 Z3272 56),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z898,Z4428,Z898,Z898⟩,⟨Z1541,Z5350,Z1541,Z1541⟩,⟨(R u44 Z2441 44),Z7027,(R u44 Z2441 44),(R u44 Z2441 44)⟩⟩,⟨⟨Z331,Z3540,Z331,Z331⟩,⟨(R u85 Z1070 85),(R Z4753 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5737,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2639,Z7360,Z2639,Z2639⟩⟩,⟨⟨Z640,Z3780,Z640,Z640⟩,⟨Z1230,(R Z4887 u8 8),Z1230,Z1230⟩,⟨(R u37 Z1971 37),(R (R Z6282 u54 54) u118 118),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2867 56),(R (R Z7509 u54 54) u118 118),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z760,(R Z4084 u36 36),Z760,Z760⟩,⟨(R u27 Z1403 27),Z5113,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2291 37),Z6688,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3100,Z7759,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3296,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z927,Z4512,Z927,Z927⟩,⟨(R u27 Z1565 27),Z5397,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2477,Z7083,Z2477,Z2477⟩⟩,⟨⟨(R u68 Z396 68),Z3593,(R u68 Z396 68),(R u68 Z396 68)⟩,⟨Z1109,(R Z4775 u8 8),Z1109,Z1109⟩,⟨(R Z1762 u66 66),Z5796,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u56 Z2665 56),(R (R Z7389 u54 54) u118 118),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨Z679,Z3841,Z679,Z679⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5014 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2100 121),Z6472,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2931 121),(R Z7545 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z780,Z4164,Z780,Z780⟩,⟨(R Z1473 u21 21),Z5140,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2350 u38 38),Z6922,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3149 121),Z7787,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3372,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u91 Z979 91),(R Z4584 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1606,Z5463,Z1606,Z1606⟩,⟨Z2541,Z7144,Z2541,Z2541⟩⟩,⟨⟨(R u74 Z497 74),Z3641,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1170 u21 21),(R Z4806 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1847,Z5872,Z1847,Z1847⟩,⟨(R Z2699 u120 120),Z7440,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z707,Z3880,Z707,Z707⟩,⟨(R u74 Z1349 74),Z5072,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2162 74),Z6562,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2949 57),(R Z7665 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z811,Z4268,Z811,Z811⟩,⟨Z1506,Z5165,Z1506,Z1506⟩,⟨Z2376,Z6945,Z2376,Z2376⟩,⟨Z3203,(R Z7814 u104 104),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3465,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u68 Z1018 68),Z4664,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1643,Z5596,Z1643,Z1643⟩,⟨Z2591,Z7309,Z2591,Z2591⟩⟩,⟨⟨(R u91 Z555 91),Z3727,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1194,(R Z4857 u8 8),Z1194,Z1194⟩,⟨(R u101 Z1896 101),Z6098,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2815 56),(R Z7464 u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z728,(R Z4016 u8 8),Z728,Z728⟩,⟨(R u91 Z1385 91),Z5091,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2226 44),(R Z6616 u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2981 121),(R (R Z7720 u54 54) u118 118),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z828,Z4348,Z828,Z828⟩,⟨Z1524,Z5205,Z1524,Z1524⟩,⟨Z2414,Z6999,Z2414,Z2414⟩,⟨Z3247,(R (R Z7849 u54 54) u118 118),Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3276,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z906,Z4448,Z906,Z906⟩,⟨Z1545,Z5366,Z1545,Z1545⟩,⟨(R u44 Z2447 44),(R (R Z7031 u54 54) u118 118),(R u44 Z2447 44),(R u44 Z2447 44)⟩⟩,⟨⟨(R Z349 u69 69),Z3563,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1077 85),(R Z4757 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5754 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2645,(R (R Z7367 u54 54) u118 118),Z2645,Z2645⟩⟩,⟨⟨Z647,Z3787,Z647,Z647⟩,⟨Z1238,(R Z4896 u8 8),Z1238,Z1238⟩,⟨(R u101 Z1995 101),Z6328,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 Z2877 56),Z7526,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z765,Z4100,Z765,Z765⟩,⟨(R u91 Z1422 91),Z5120,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2310 101),(R (R Z6701 u54 54) u118 118),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3105,(R (R Z7763 u54 54) u118 118),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3303,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z934 u66 66),Z4528,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u27 Z1572 27),Z5410,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7090,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3603,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u85 Z1124 85),(R Z4782 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1787 u36 36),Z5809,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2681,Z7401,Z2681,Z2681⟩⟩,⟨⟨Z686,Z3860,Z686,Z686⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5026,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2112,Z6488,Z2112,Z2112⟩,⟨(R u121 Z2935 121),Z7559,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z789,Z4192,Z789,Z789⟩,⟨(R u85 Z1482 85),(R Z5148 u36 36),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2355 u38 38),Z6928,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3174,(R (R Z7794 u54 54) u118 118),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3378,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z989,Z4600,Z989,Z989⟩,⟨Z1623,Z5476,Z1623,Z1623⟩,⟨(R Z2562 u54 54),Z7163,(R Z2562 u54 54),(R Z2562 u54 54)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3647,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u85 Z1178 85),(R Z4812 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6044,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R (R Z2722 u21 21) u54 54),Z7447,(R (R Z2722 u21 21) u54 54),(R (R Z2722 u21 21) u54 54)⟩⟩,⟨⟨Z711,Z3884,Z711,Z711⟩,⟨Z1355,Z5077,Z1355,Z1355⟩,⟨(R u44 Z2172 44),(R Z6570 u104 104),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 Z2953 57),(R (R Z7679 u54 54) u118 118),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z816,Z4284,Z816,Z816⟩,⟨Z1510,Z5175,Z1510,Z1510⟩,⟨Z2380,(R Z6974 u104 104),Z2380,Z2380⟩,⟨(R Z3208 u118 118),Z7833,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨Z287,Z3475,Z287,Z287⟩,⟨(R u68 Z1025 68),Z4684,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1648,(R Z5670 u36 36),Z1648,Z1648⟩,⟨Z2597,Z7318,Z2597,Z2597⟩⟩,⟨⟨Z565,Z3746,Z565,Z565⟩,⟨Z1203,(R (R Z4866 u8 8) u36 36),Z1203,Z1203⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6138 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2847,Z7474,Z2847,Z2847⟩⟩,⟨⟨Z737,(R Z4032 u8 8),Z737,Z737⟩,⟨(R u91 Z1390 91),Z5099,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2233 44),(R (R (R Z6620 u54 54) u104 104) u118 118),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7731 u54 54) u118 118),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4368,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1529,Z5283,Z1529,Z1529⟩,⟨Z2427,(R (R Z7006 u54 54) u118 118),Z2427,Z2427⟩,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3280,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,Z4468,Z911,Z911⟩,⟨Z1550,(R Z5377 u36 36),Z1550,Z1550⟩,⟨Z2451,Z7054,Z2451,Z2451⟩⟩,⟨⟨Z381,Z3570,Z381,Z381⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4761 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5768 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2649,(R Z7373 u104 104),Z2649,Z2649⟩⟩,⟨⟨(R Z666 u69 69),Z3823,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1248,Z4906,Z1248,Z1248⟩,⟨(R u101 Z1999 101),(R (R Z6340 u54 54) u118 118),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 (R Z2881 u54 54) 56),Z7530,(R u56 (R Z2881 u54 54) 56),(R u56 (R Z2881 u54 54) 56)⟩⟩,⟨⟨Z771,Z4120,Z771,Z771⟩,⟨(R u91 Z1426 91),Z5129,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2317 101),(R (R Z6708 u54 54) u118 118),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3118 57),(R (R Z7767 u54 54) u118 118),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3312 u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u27 Z945 27),Z4548,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1586 91),Z5432,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2499 57),(R (R Z7115 u54 54) u118 118),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R u65 Z447 65),Z3616,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1132,(R Z4794 u8 8),Z1132,Z1132⟩,⟨Z1799,Z5818,Z1799,Z1799⟩,⟨Z2688,Z7424,Z2688,Z2688⟩⟩,⟨⟨Z699,Z3866,Z699,Z699⟩,⟨Z1325,Z5059,Z1325,Z1325⟩,⟨(R u44 Z2128 44),(R (R Z6523 u54 54) u118 118),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2940 121),Z7633,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4216 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u85 Z1493 85),(R Z5154 u36 36),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2365,Z6935,Z2365,Z2365⟩,⟨(R Z3182 u54 54),(R Z7804 u104 104),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z3385,(R u68 (R Z189 u66 66) 68),(R u68 (R Z189 u66 66) 68)⟩,⟨Z1002,Z4620,Z1002,Z1002⟩,⟨Z1631,Z5530,Z1631,Z1631⟩,⟨Z2577,(R (R Z7170 u54 54) u118 118),Z2577,Z2577⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3689,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1183,(R Z4827 u8 8),Z1183,Z1183⟩,⟨(R u37 Z1885 37),Z6078,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7451,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u74 Z715 74),(R Z3984 u8 8),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1377 27),Z5082,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2209,(R (R Z6592 u54 54) u118 118),Z2209,Z2209⟩,⟨(R u121 Z2973 121),(R (R Z7686 u54 54) u118 118),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z820,Z4304,Z820,Z820⟩,⟨Z1514,Z5181,Z1514,Z1514⟩,⟨Z2389,Z6986,Z2389,Z2389⟩,⟨Z3233,Z7838,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3508,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1030,Z4704,Z1030,Z1030⟩,⟨Z1652,Z5705,Z1652,Z1652⟩,⟨Z2621,Z7347,Z2621,Z2621⟩⟩,⟨⟨(R u74 (R u68 Z602 68) 74),Z3753,(R u74 (R u68 Z602 68) 74),(R u74 (R u68 Z602 68) 74)⟩,⟨(R u56 Z1210 56),(R Z4874 u8 8),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R Z1957 u104 104) u118 118),(R (R Z6159 u54 54) u118 118),(R (R Z1957 u104 104) u118 118),(R (R Z1957 u104 104) u118 118)⟩,⟨(R Z2854 u120 120),(R (R Z7480 u54 54) u118 118),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z751,Z4052,Z751,Z751⟩,⟨Z1394,Z5104,Z1394,Z1394⟩,⟨(R u44 Z2242 44),(R (R Z6661 u54 54) u118 118),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7739,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4388,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1533,Z5305,Z1533,Z1533⟩,⟨Z2432,(R Z7011 u104 104),Z2432,Z2432⟩,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u56 Z3269 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z892,Z4416,Z892,Z892⟩,⟨Z1538,Z5333,Z1538,Z1538⟩,⟨Z2437,Z7023,Z2437,Z2437⟩⟩,⟨⟨(R Z323 u8 8),Z3536,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u68 Z1035 68),(R Z4748 u8 8),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1657,Z5725,Z1657,Z1657⟩,⟨Z2630,Z7357,Z2630,Z2630⟩⟩,⟨⟨Z621,Z3773,Z621,Z621⟩,⟨(R Z1222 u8 8),(R Z4883 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1962 37),Z6274,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 Z2864 56),Z7502,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z757,Z4072,Z757,Z757⟩,⟨(R u27 Z1399 27),Z5109,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2278 37),(R (R Z6678 u54 54) u118 118),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3089,(R Z7747 u104 104),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3291,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z920,Z4496,Z920,Z920⟩,⟨(R u27 Z1559 27),Z5388,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2464,Z7070,Z2464,Z2464⟩⟩,⟨⟨(R u68 Z390 68),Z3586,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1095,(R Z4767 u8 8),Z1095,Z1095⟩,⟨Z1755,(R Z5780 u36 36),Z1755,Z1755⟩,⟨(R u56 Z2658 56),(R (R Z7385 u54 54) u118 118),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨Z673,Z3835,Z673,Z673⟩,⟨(R Z1253 u120 120),Z4963,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u57 Z2067 57),Z6452,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2923 57),(R Z7540 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z776,(R Z4152 u36 36),Z776,Z776⟩,⟨Z1447,Z5136,Z1447,Z1447⟩,⟨Z2342,Z6917,Z2342,Z2342⟩,⟨(R u121 Z3142 121),(R Z7775 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3319,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z971 91),(R Z4568 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1597 91),Z5457,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2525 121),Z7136,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u74 Z491 74),Z3635,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1148,(R (R Z4803 u8 8) u36 36),Z1148,Z1148⟩,⟨Z1814,Z5851,Z1814,Z1814⟩,⟨(R Z2696 u120 120),(R (R Z7431 u54 54) u118 118),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u74 Z704 74),Z3876,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1344,Z5066,Z1344,Z1344⟩,⟨(R u74 Z2152 74),Z6556,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2946,Z7650,Z2946,Z2946⟩⟩,⟨⟨Z808,Z4252,Z808,Z808⟩,⟨Z1503,Z5162,Z1503,Z1503⟩,⟨Z2371,Z6942,Z2371,Z2371⟩,⟨Z3196,(R Z7810 u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3441,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1014 u4 4),Z4644,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1640,Z5561,Z1640,Z1640⟩,⟨(R Z2588 u118 118),Z7301,(R Z2588 u118 118),(R Z2588 u118 118)⟩⟩,⟨⟨(R u91 Z548 91),Z3696,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1189 85),(R Z4846 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1892 101),(R (R Z6090 u54 54) u118 118),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2810 56),Z7459,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z725,(R Z4004 u8 8),Z725,Z725⟩,⟨(R u91 Z1382 91),Z5088,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2221 u108 108),(R Z6610 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2978 121),(R (R Z7702 u54 54) u118 118),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z825,Z4324,Z825,Z825⟩,⟨Z1519,Z5191,Z1519,Z1519⟩,⟨Z2406,Z6995,Z2406,Z2406⟩,⟨Z3241,Z7845,Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u56 Z3273 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z901,(R Z4432 u36 36),Z901,Z901⟩,⟨Z1542,(R Z5353 u36 36),Z1542,Z1542⟩,⟨(R u44 Z2442 44),(R (R Z7028 u54 54) u118 118),(R u44 Z2442 44),(R u44 Z2442 44)⟩⟩,⟨⟨Z334,Z3542,Z334,Z334⟩,⟨(R u85 Z1072 85),(R Z4754 u8 8),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5750,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2641,Z7361,Z2641,Z2641⟩⟩,⟨⟨Z642,Z3783,Z642,Z642⟩,⟨Z1232,(R Z4888 u8 8),Z1232,Z1232⟩,⟨(R u37 Z1972 37),(R (R Z6284 u54 54) u118 118),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2868 56),Z7512,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z761,Z4088,Z761,Z761⟩,⟨(R u27 Z1404 27),Z5114,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2296 37),(R (R Z6690 u54 54) u118 118),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3101 u108 108),(R (R Z7760 u54 54) u118 118),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨Z88,Z3297,Z88,Z88⟩,⟨(R Z930 u66 66),(R Z4516 u36 36),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u27 Z1566 27),Z5403,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7084,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨(R Z403 u104 104),Z3596,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1112,(R Z4776 u8 8),Z1112,Z1112⟩,⟨(R Z1763 u66 66),Z5799,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2675,(R (R Z7392 u54 54) u118 118),Z2675,Z2675⟩⟩,⟨⟨Z680,Z3854,Z680,Z680⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5018 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2102 121),Z6480,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2932 121),(R (R Z7554 u54 54) u118 118),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z783,Z4180,Z783,Z783⟩,⟨(R u85 Z1475 85),Z5141,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2351 u38 38),Z6923,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3150 121),(R (R Z7788 u54 54) u118 118),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3373,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u91 Z980 91),(R Z4588 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1620,(R Z5466 u36 36),Z1620,Z1620⟩,⟨Z2551,(R (R (R Z7149 u54 54) u104 104) u118 118),Z2551,Z2551⟩⟩,⟨⟨(R u74 Z498 74),Z3642,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u85 Z1175 85),(R Z4807 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u68 Z1848 68),Z6030,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2700,(R (R Z7441 u54 54) u118 118),Z2700,Z2700⟩⟩,⟨⟨(R u74 Z708 74),Z3881,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u74 Z1350 74),Z5073,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2163 74),Z6564,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z2950 57),Z7673,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z812,Z4272,Z812,Z812⟩,⟨Z1507,Z5167,Z1507,Z1507⟩,⟨Z2377,(R Z6951 u104 104),Z2377,Z2377⟩,⟨(R Z3205 u118 118),(R (R (R Z7815 u54 54) u104 104) u118 118),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3469,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1019,Z4668,Z1019,Z1019⟩,⟨Z1645,Z5606,Z1645,Z1645⟩,⟨(R Z2592 u118 118),Z7310,(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨(R u91 Z557 91),Z3742,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1199,(R (R Z4861 u8 8) u36 36),Z1199,Z1199⟩,⟨(R u101 Z1898 101),Z6100,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2819,(R (R (R Z7465 u54 54) u104 104) u118 118),Z2819,Z2819⟩⟩,⟨⟨Z729,(R Z4020 u8 8),Z729,Z729⟩,⟨(R u91 Z1387 91),(R Z5092 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2227 44),(R (R (R Z6617 u54 54) u104 104) u118 118),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2982 121),(R (R Z7724 u54 54) u118 118),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z829,Z4352,Z829,Z829⟩,⟨Z1526,Z5233,Z1526,Z1526⟩,⟨Z2415,Z7000,Z2415,Z2415⟩,⟨Z3251,(R (R Z7850 u54 54) u118 118),Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3277,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z908,Z4452,Z908,Z908⟩,⟨Z1546,(R Z5374 u36 36),Z1546,Z1546⟩,⟨(R u44 Z2448 44),Z7033,(R u44 Z2448 44),(R u44 Z2448 44)⟩⟩,⟨⟨(R Z350 u69 69),Z3564,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1079 85),(R (R Z4758 u8 8) u36 36),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5759 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2646,Z7368,Z2646,Z2646⟩⟩,⟨⟨Z656,Z3792,Z656,Z656⟩,⟨Z1239,(R Z4901 u8 8),Z1239,Z1239⟩,⟨(R u101 Z1996 101),Z6332,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 Z2878 56),Z7527,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z766,Z4104,Z766,Z766⟩,⟨(R u91 Z1423 91),Z5125,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2311 101),(R (R Z6702 u54 54) u118 118),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3106 57),Z7764,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3306,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z935 u66 66),Z4532,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u91 Z1580 91),Z5416,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2488,(R (R Z7092 u54 54) u118 118),Z2488,Z2488⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3613,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u85 Z1126 85),(R Z4783 u8 8),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1788 u36 36),Z5814,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2682,(R Z7403 u104 104),Z2682,Z2682⟩⟩,⟨⟨Z687,Z3861,Z687,Z687⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5029,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2117,Z6512,Z2117,Z2117⟩,⟨(R u121 Z2936 121),(R (R Z7561 u54 54) u118 118),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z796,Z4196,Z796,Z796⟩,⟨Z1483,(R Z5149 u36 36),Z1483,Z1483⟩,⟨Z2356,(R (R Z6929 u54 54) u118 118),Z2356,Z2356⟩,⟨(R Z3179 u54 54),(R (R Z7795 u54 54) u118 118),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3380,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z990,Z4604,Z990,Z990⟩,⟨Z1626,Z5478,Z1626,Z1626⟩,⟨(R Z2563 u54 54),(R (R Z7164 u54 54) u118 118),(R Z2563 u54 54),(R Z2563 u54 54)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3651,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1180,(R (R Z4816 u8 8) u36 36),Z1180,Z1180⟩,⟨(R u37 Z1879 37),Z6060,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2738 101),Z7448,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z712,Z3886,Z712,Z712⟩,⟨(R u27 Z1364 27),(R Z5078 u36 36),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2175 44),(R Z6572 u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2954 57),Z7680,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z817,Z4288,Z817,Z817⟩,⟨Z1511,Z5176,Z1511,Z1511⟩,⟨Z2381,Z6977,Z2381,Z2381⟩,⟨(R Z3209 u118 118),(R (R Z7834 u54 54) u118 118),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨Z289,Z3489,Z289,Z289⟩,⟨(R u68 Z1027 68),Z4688,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1649,Z5677,Z1649,Z1649⟩,⟨Z2600,Z7332,Z2600,Z2600⟩⟩,⟨⟨(R u74 Z592 74),Z3749,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u56 Z1205 56),(R (R Z4867 u8 8) u36 36),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z1936 101),Z6156,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2850,Z7475,Z2850,Z2850⟩⟩,⟨⟨Z739,(R Z4040 u8 8),Z739,Z739⟩,⟨(R u91 Z1391 91),Z5100,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2235 44),(R Z6622 u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7733 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4372,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1530,Z5295,Z1530,Z1530⟩,⟨Z2429,Z7007,Z2429,Z2429⟩,Z3259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u56 Z3281 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z4472,Z913,Z913⟩,⟨Z1552,(R Z5379 u36 36),Z1552,Z1552⟩,⟨(R u44 Z2452 44),Z7058,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨Z382,Z3572,Z382,Z382⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4762 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5771 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2651,(R (R (R Z7374 u54 54) u104 104) u118 118),Z2651,Z2651⟩⟩,⟨⟨(R Z668 u69 69),Z3826,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1249 u120 120),Z4910,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z2000 101),Z6362,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 Z2884 56),Z7535,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z772,Z4128,Z772,Z772⟩,⟨(R u91 Z1427 91),Z5130,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2320 101),Z6886,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3132 121),(R Z7770 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3314 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z954 27),Z4552,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1590 91),Z5441,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2511,(R (R Z7125 u54 54) u118 118),Z2511,Z2511⟩⟩,⟨⟨(R u65 Z450 65),Z3619,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1133,(R Z4796 u8 8),Z1133,Z1133⟩,⟨Z1801,Z5820,Z1801,Z1801⟩,⟨Z2689,Z7425,Z2689,Z2689⟩⟩,⟨⟨Z700,Z3868,Z700,Z700⟩,⟨(R Z1328 u10 10),Z5061,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u44 Z2129 44),(R (R Z6524 u54 54) u118 118),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2941 121),(R (R Z7640 u54 54) u118 118),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4224,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1496,(R Z5155 u36 36),Z1496,Z1496⟩,⟨Z2366,Z6936,Z2366,Z2366⟩,⟨(R Z3184 u54 54),(R (R (R Z7805 u54 54) u104 104) u118 118),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z3386,(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,⟨Z1004,Z4624,Z1004,Z1004⟩,⟨Z1632,(R Z5532 u36 36),Z1632,Z1632⟩,⟨Z2581,(R (R Z7171 u54 54) u118 118),Z2581,Z2581⟩⟩,⟨⟨(R u27 Z531 27),Z3690,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1184,(R Z4831 u8 8),Z1184,Z1184⟩,⟨(R (R u37 Z1888 37) u38 38),Z6080,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7452,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u74 Z716 74),(R Z3988 u8 8),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1378 91),Z5083,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2214,Z6598,Z2214,Z2214⟩,⟨(R u121 Z2974 121),Z7691,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z821,Z4308,Z821,Z821⟩,⟨Z1515,Z5182,Z1515,Z1515⟩,⟨Z2392,Z6988,Z2392,Z2392⟩,⟨Z3234,(R (R Z7840 u54 54) u118 118),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3509,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u68 Z1031 68),Z4708,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1653,Z5707,Z1653,Z1653⟩,⟨Z2623,Z7349,Z2623,Z2623⟩⟩,⟨⟨(R u74 Z603 74),Z3754,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1212,(R Z4875 u8 8),Z1212,Z1212⟩,⟨Z1958,(R (R Z6160 u54 54) u118 118),Z1958,Z1958⟩,⟨(R Z2855 u120 120),(R (R Z7483 u54 54) u118 118),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z752,Z4056,Z752,Z752⟩,⟨(R u27 Z1395 27),(R Z5105 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z6662 u54 54) u118 118),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7740,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4392,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1534,Z5312,Z1534,Z1534⟩,⟨Z2433,(R Z7012 u104 104),Z2433,Z2433⟩,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3270,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z894,Z4420,Z894,Z894⟩,⟨Z1539,Z5338,Z1539,Z1539⟩,⟨Z2439,(R (R Z7024 u54 54) u118 118),Z2439,Z2439⟩⟩,⟨⟨(R Z324 u8 8),Z3538,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1037,(R Z4751 u8 8),Z1037,Z1037⟩,⟨Z1658,Z5735,Z1658,Z1658⟩,⟨Z2632,Z7358,Z2632,Z2632⟩⟩,⟨⟨Z634,Z3776,Z634,Z634⟩,⟨Z1228,(R Z4884 u8 8),Z1228,Z1228⟩,⟨(R u37 Z1969 37),Z6276,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2865 56),Z7503,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z758,Z4076,Z758,Z758⟩,⟨(R u27 Z1400 27),Z5110,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2285 37),(R (R Z6680 u54 54) u118 118),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3096,(R (R Z7756 u54 54) u118 118),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3293,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z922,Z4504,Z922,Z922⟩,⟨(R u27 Z1560 27),Z5389,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2465,Z7071,Z2465,Z2465⟩⟩,⟨⟨(R u68 Z391 68),Z3589,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1106,(R Z4771 u8 8),Z1106,Z1106⟩,⟨(R Z1760 u66 66),Z5789,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u56 Z2660 56),Z7386,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨Z674,Z3837,Z674,Z674⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5005,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2093 121),(R Z6462 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2929 57),(R Z7541 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z777,Z4156,Z777,Z777⟩,⟨(R Z1469 u21 21),Z5137,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2345,Z6920,Z2345,Z2345⟩,⟨(R u121 Z3143 121),(R (R Z7784 u54 54) u118 118),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3339,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u91 Z973 91),(R Z4572 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1598 91),Z5461,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2529 121),Z7141,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u74 Z492 74),Z3637,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1154,(R Z4804 u8 8),Z1154,Z1154⟩,⟨Z1815,Z5854,Z1815,Z1815⟩,⟨Z2697,Z7434,Z2697,Z2697⟩⟩,⟨⟨Z705,Z3877,Z705,Z705⟩,⟨(R u74 Z1345 74),Z5067,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2160,(R (R Z6558 u54 54) u118 118),Z2160,Z2160⟩,⟨(R u57 Z2947 57),(R (R Z7657 u54 54) u118 118),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z809,Z4256,Z809,Z809⟩,⟨Z1504,Z5163,Z1504,Z1504⟩,⟨Z2374,(R (R Z6943 u54 54) u118 118),Z2374,Z2374⟩,⟨Z3197,(R Z7811 u104 104),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3443,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1015 u4 4),Z4648,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1641,Z5584,Z1641,Z1641⟩,⟨(R Z2589 u118 118),Z7303,(R Z2589 u118 118),(R Z2589 u118 118)⟩⟩,⟨⟨(R u91 Z550 91),Z3725,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1190 85),(R Z4847 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1894 101),(R (R Z6091 u54 54) u118 118),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2811 56),Z7460,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z726,(R Z4008 u8 8),Z726,Z726⟩,⟨(R u91 Z1383 91),Z5089,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2222,(R Z6611 u104 104),Z2222,Z2222⟩,⟨(R u121 Z2979 121),(R (R (R Z7709 u54 54) u104 104) u118 118),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z826,Z4328,Z826,Z826⟩,⟨Z1520,Z5192,Z1520,Z1520⟩,⟨Z2408,Z6997,Z2408,Z2408⟩,⟨Z3245,(R (R Z7846 u54 54) u118 118),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3274,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z904,Z4440,Z904,Z904⟩,⟨Z1543,Z5354,Z1543,Z1543⟩,⟨Z2444,Z7029,Z2444,Z2444⟩⟩,⟨⟨(R Z347 u69 69),Z3543,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1073 85),(R Z4755 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5751,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2642,(R Z7362 u104 104),Z2642,Z2642⟩⟩,⟨⟨Z643,Z3784,Z643,Z643⟩,⟨Z1233,(R Z4891 u8 8),Z1233,Z1233⟩,⟨(R u37 Z1973 37),Z6308,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2869 56),(R (R Z7519 u54 54) u118 118),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z763,Z4092,Z763,Z763⟩,⟨Z1420,Z5115,Z1420,Z1420⟩,⟨(R u101 Z2304 101),(R (R Z6692 u54 54) u118 118),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3102 u108 108),Z7761,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3300,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z932 u66 66),Z4520,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u27 Z1570 27),Z5405,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7085,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨Z406,Z3598,Z406,Z406⟩,⟨(R u85 Z1122 85),(R Z4777 u8 8),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1765,Z5805,Z1765,Z1765⟩,⟨Z2676,(R (R Z7395 u54 54) u118 118),Z2676,Z2676⟩⟩,⟨⟨Z681,Z3858,Z681,Z681⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5021,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2106 121),(R (R Z6482 u54 54) u118 118),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2933 121),Z7557,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z784,Z4184,Z784,Z784⟩,⟨Z1476,Z5145,Z1476,Z1476⟩,⟨(R Z2353 u38 38),(R Z6924 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3155,Z7789,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3375,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u91 Z982 91),Z4592,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1621,(R Z5467 u36 36),Z1621,Z1621⟩,⟨Z2557,Z7159,Z2557,Z2557⟩⟩,⟨⟨(R u74 Z501 74),Z3644,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u85 Z1176 85),(R Z4810 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u68 Z1854 68),Z6038,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u37 Z2712 37),Z7444,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u74 Z709 74),Z3882,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u74 Z1352 74),Z5074,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2164 u108 108),Z6566,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2951 57),(R (R Z7675 u54 54) u118 118),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z813,(R Z4276 u36 36),Z813,Z813⟩,⟨Z1508,Z5171,Z1508,Z1508⟩,⟨Z2378,(R (R Z6956 u54 54) u118 118),Z2378,Z2378⟩,⟨(R Z3206 u118 118),(R (R (R Z7816 u54 54) u104 104) u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3470,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u68 Z1021 68),Z4672,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1646,(R Z5663 u36 36),Z1646,Z1646⟩,⟨(R Z2593 u118 118),(R Z7312 u104 104),(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨(R u91 Z558 91),Z3743,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1201,(R (R Z4863 u8 8) u36 36),Z1201,Z1201⟩,⟨(R u101 Z1899 101),Z6126,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2821,(R Z7466 u104 104),Z2821,Z2821⟩⟩,⟨⟨Z732,(R Z4024 u8 8),Z732,Z732⟩,⟨(R u91 Z1388 91),Z5093,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2229 44),(R (R (R Z6618 u54 54) u104 104) u118 118),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7727 u54 54) u118 118),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z830,Z4360,Z830,Z830⟩,⟨Z1527,Z5261,Z1527,Z1527⟩,⟨Z2418,(R Z7001 u104 104),Z2418,Z2418⟩,⟨Z3253,(R (R Z7852 u54 54) u118 118),Z3253,Z3253⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u56 Z3278 56),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z909,Z4460,Z909,Z909⟩,⟨Z1547,(R Z5375 u36 36),Z1547,Z1547⟩,⟨Z2449,(R (R Z7034 u54 54) u118 118),Z2449,Z2449⟩⟩,⟨⟨(R Z352 u69 69),Z3566,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1081 85),(R Z4759 u8 8),(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨Z1712,(R Z5761 u36 36),Z1712,Z1712⟩,⟨Z2647,(R Z7371 u104 104),Z2647,Z2647⟩⟩,⟨⟨Z660,Z3803,Z660,Z660⟩,⟨Z1241,(R Z4902 u8 8),Z1241,Z1241⟩,⟨(R u101 Z1997 101),Z6336,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u56 Z2879 56),(R (R Z7528 u54 54) u118 118),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z768,Z4112,Z768,Z768⟩,⟨(R u91 Z1424 91),Z5127,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2313 101),(R (R Z6704 u54 54) u118 118),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3110 57),Z7765,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3309,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z936,Z4536,Z936,Z936⟩,⟨(R u91 Z1584 91),Z5424,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2490 57),Z7093,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3614,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u85 Z1127 85),(R Z4792 u8 8),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1791,Z5815,Z1791,Z1791⟩,⟨Z2683,(R (R Z7408 u54 54) u118 118),Z2683,Z2683⟩⟩,⟨⟨Z691,Z3862,Z691,Z691⟩,⟨Z1307,Z5033,Z1307,Z1307⟩,⟨(R u44 Z2118 44),(R (R Z6521 u54 54) u118 118),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2937 121),(R (R Z7564 u54 54) u118 118),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4204,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u85 Z1487 85),(R Z5150 u36 36),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2358,Z6930,Z2358,Z2358⟩,⟨(R Z3180 u54 54),Z7796,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3382,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z993,Z4612,Z993,Z993⟩,⟨Z1628,Z5479,Z1628,Z1628⟩,⟨Z2570,Z7165,Z2570,Z2570⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3661,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1181,(R Z4819 u8 8),Z1181,Z1181⟩,⟨(R u37 Z1880 37),Z6062,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2740 101),Z7449,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z713,(R Z3976 u8 8),Z713,Z713⟩,⟨(R u27 Z1368 27),Z5079,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u44 Z2179 44),Z6588,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 Z2955 57),(R (R Z7682 u54 54) u118 118),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z818,Z4292,Z818,Z818⟩,⟨Z1512,Z5177,Z1512,Z1512⟩,⟨Z2382,(R (R Z6979 u54 54) u118 118),Z2382,Z2382⟩,⟨(R Z3210 u118 118),Z7836,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3491,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1028,Z4692,Z1028,Z1028⟩,⟨Z1650,Z5678,Z1650,Z1650⟩,⟨Z2604,(R (R Z7340 u54 54) u118 118),Z2604,Z2604⟩⟩,⟨⟨(R u74 (R u68 Z593 68) 74),Z3750,(R u74 (R u68 Z593 68) 74),(R u74 (R u68 Z593 68) 74)⟩,⟨Z1206,(R Z4869 u8 8),Z1206,Z1206⟩,⟨(R u101 Z1938 101),(R (R Z6157 u54 54) u118 118),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2852,(R (R Z7476 u54 54) u118 118),Z2852,Z2852⟩⟩,⟨⟨Z740,(R Z4044 u8 8),Z740,Z740⟩,⟨(R u91 Z1392 91),Z5101,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2236 44),(R Z6624 u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7736,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4380,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1531,Z5296,Z1531,Z1531⟩,⟨Z2430,Z7008,Z2430,Z2430⟩,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u56 Z3282 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z914,(R Z4476 u36 36),Z914,Z914⟩,⟨Z1553,(R Z5380 u36 36),Z1553,Z1553⟩,⟨(R u44 Z2453 44),Z7059,(R u44 Z2453 44),(R u44 Z2453 44)⟩⟩,⟨⟨(R u68 Z384 68),Z3574,(R u68 Z384 68),(R u68 Z384 68)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4763 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z1737 u38 38),(R Z5772 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 Z2652 56),(R Z7375 u104 104),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R Z669 u69 69),Z3828,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1250 u120 120),Z4918,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2009 u104 104),Z6380,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u56 (R Z2885 u54 54) 56),(R (R Z7536 u54 54) u118 118),(R u56 (R Z2885 u54 54) 56),(R u56 (R Z2885 u54 54) 56)⟩⟩,⟨⟨Z773,Z4136,Z773,Z773⟩,⟨(R u91 Z1428 91),Z5131,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2322 101),Z6897,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3136 121),(R Z7771 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3315 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z964 91),(R Z4556 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1591 91),Z5443,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2516 121),Z7132,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u74 Z486 74),Z3620,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1135,(R Z4799 u8 8),Z1135,Z1135⟩,⟨Z1811,Z5837,Z1811,Z1811⟩,⟨Z2693,(R Z7426 u104 104),Z2693,Z2693⟩⟩,⟨⟨Z701,Z3873,Z701,Z701⟩,⟨Z1329,(R Z5063 u36 36),Z1329,Z1329⟩,⟨(R u44 Z2131 44),Z6534,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2942 121),Z7643,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4228,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1500,(R Z5156 u36 36),Z1500,Z1500⟩,⟨Z2367,(R Z6938 u104 104),Z2367,Z2367⟩,⟨Z3187,(R Z7807 u104 104),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3388,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1011,Z4628,Z1011,Z1011⟩,⟨Z1634,Z5535,Z1634,Z1634⟩,⟨Z2582,Z7296,Z2582,Z2582⟩⟩,⟨⟨(R u91 Z541 91),Z3691,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1186 85),(R Z4836 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1889 101),Z6082,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2806,(R Z7453 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z717,(R Z3992 u8 8),Z717,Z717⟩,⟨(R u91 Z1379 91),Z5085,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2217 u108 108),Z6600,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2975 121),Z7693,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z822,Z4312,Z822,Z822⟩,⟨Z1516,Z5184,Z1516,Z1516⟩,⟨Z2401,(R (R Z6989 u54 54) u118 118),Z2401,Z2401⟩,⟨Z3236,(R (R Z7841 u54 54) u118 118),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z300,Z3510,Z300,Z300⟩,⟨(R u68 Z1032 68),Z4724,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z1654,(R Z5709 u36 36),Z1654,Z1654⟩,⟨Z2624,(R (R Z7350 u54 54) u118 118),Z2624,Z2624⟩⟩,⟨⟨(R u74 (R u68 Z605 68) 74),Z3756,(R u74 (R u68 Z605 68) 74),(R u74 (R u68 Z605 68) 74)⟩,⟨(R u56 Z1214 56),(R Z4876 u8 8),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u37 Z1959 37),Z6258,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2856 u120 120),(R (R Z7486 u54 54) u118 118),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z753,Z4060,Z753,Z753⟩,⟨(R u27 Z1396 27),Z5106,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6664 u54 54) u118 118),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z3052,(R Z7743 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z883,Z4400,Z883,Z883⟩,⟨Z1535,Z5318,Z1535,Z1535⟩,⟨Z2434,(R (R (R Z7013 u54 54) u104 104) u118 118),Z2434,Z2434⟩,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3271,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z896,Z4424,Z896,Z896⟩,⟨Z1540,(R Z5342 u36 36),Z1540,Z1540⟩,⟨(R u44 Z2440 44),Z7026,(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨Z326,Z3539,Z326,Z326⟩,⟨(R u85 Z1069 85),(R Z4752 u8 8),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5736,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2633,(R (R Z7359 u54 54) u118 118),Z2633,Z2633⟩⟩,⟨⟨Z639,Z3778,Z639,Z639⟩,⟨Z1229,(R Z4886 u8 8),Z1229,Z1229⟩,⟨(R u37 Z1970 37),Z6280,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2866 56),(R Z7504 u104 104),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z759,Z4080,Z759,Z759⟩,⟨(R u27 Z1401 27),Z5112,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2290 37),Z6684,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3099 u108 108),Z7758,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3294,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z924,Z4508,Z924,Z924⟩,⟨(R u27 Z1564 27),Z5390,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2471,(R (R Z7079 u54 54) u118 118),Z2471,Z2471⟩⟩,⟨⟨Z393,Z3591,Z393,Z393⟩,⟨Z1107,(R Z4772 u8 8),Z1107,Z1107⟩,⟨(R Z1761 u66 66),Z5793,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2662,Z7388,Z2662,Z2662⟩⟩,⟨⟨Z675,Z3839,Z675,Z675⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5013 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2096 121),(R Z6464 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2930 121),(R (R (R Z7543 u54 54) u104 104) u118 118),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z778,Z4160,Z778,Z778⟩,⟨Z1470,(R Z5138 u36 36),Z1470,Z1470⟩,⟨Z2348,Z6921,Z2348,Z2348⟩,⟨(R u121 Z3144 121),Z7786,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3341,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u91 Z977 91),(R Z4580 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1603,Z5462,Z1603,Z1603⟩,⟨Z2537,(R (R Z7142 u54 54) u118 118),Z2537,Z2537⟩⟩,⟨⟨(R u74 Z495 74),Z3639,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1158,(R Z4805 u8 8),Z1158,Z1158⟩,⟨Z1817,Z5866,Z1817,Z1817⟩,⟨(R Z2698 u120 120),Z7438,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z706,Z3879,Z706,Z706⟩,⟨(R u74 Z1347 74),Z5070,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u74 Z2161 74),(R (R Z6560 u54 54) u118 118),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2948 57),(R (R (R Z7664 u54 54) u104 104) u118 118),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z810,Z4264,Z810,Z810⟩,⟨Z1505,Z5164,Z1505,Z1505⟩,⟨Z2375,Z6944,Z2375,Z2375⟩,⟨Z3200,(R (R (R Z7812 u54 54) u104 104) u118 118),Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z247,Z3446,Z247,Z247⟩,⟨Z1016,Z4652,Z1016,Z1016⟩,⟨Z1642,Z5587,Z1642,Z1642⟩,⟨(R Z2590 u118 118),(R (R Z7304 u54 54) u118 118),(R Z2590 u118 118),(R Z2590 u118 118)⟩⟩,⟨⟨(R u91 Z554 91),Z3726,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1193,(R Z4852 u8 8),Z1193,Z1193⟩,⟨(R u101 Z1895 101),(R (R Z6092 u54 54) u118 118),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2813 56),(R Z7463 u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z727,(R (R Z4012 u8 8) u36 36),Z727,Z727⟩,⟨(R u91 Z1384 91),Z5090,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2224 44),(R Z6612 u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2980 121),Z7719,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z827,(R Z4332 u36 36),Z827,Z827⟩,⟨Z1521,(R Z5198 u36 36),Z1521,Z1521⟩,⟨Z2412,(R (R Z6998 u54 54) u118 118),Z2412,Z2412⟩,⟨Z3246,(R (R Z7847 u54 54) u118 118),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u56 Z3275 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z905,Z4444,Z905,Z905⟩,⟨Z1544,Z5361,Z1544,Z1544⟩,⟨(R u44 Z2446 44),Z7030,(R u44 Z2446 44),(R u44 Z2446 44)⟩⟩,⟨⟨(R Z348 u69 69),Z3550,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1075 85),(R Z4756 u8 8),(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5752,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2644,Z7366,Z2644,Z2644⟩⟩,⟨⟨Z644,Z3786,Z644,Z644⟩,⟨Z1235,(R Z4895 u8 8),Z1235,Z1235⟩,⟨(R u37 Z1974 37),(R Z6318 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2876 56),Z7522,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z764,Z4096,Z764,Z764⟩,⟨(R u91 Z1421 91),Z5116,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2307 101),Z6696,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3103 u108 108),Z7762,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3302,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z933 u66 66),Z4524,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u27 Z1571 27),Z5409,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7089,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨(R Z429 u10 10),Z3599,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u85 Z1123 85),(R Z4781 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R Z1786 u36 36),Z5808,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2677,(R (R Z7396 u54 54) u118 118),Z2677,Z2677⟩⟩,⟨⟨Z685,Z3859,Z685,Z685⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5022,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2109 121),(R (R Z6484 u54 54) u118 118),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2934 121),(R (R Z7558 u54 54) u118 118),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z787,Z4188,Z787,Z787⟩,⟨(R u85 Z1481 85),Z5146,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2354 u38 38),Z6926,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3158,(R (R Z7791 u54 54) u118 118),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3376,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z985,Z4596,Z985,Z985⟩,⟨Z1622,(R Z5470 u36 36),Z1622,Z1622⟩,⟨Z2561,(R (R Z7160 u54 54) u118 118),Z2561,Z2561⟩⟩,⟨⟨(R u74 Z504 74),Z3645,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u85 Z1177 85),(R Z4811 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u68 Z1860 68),Z6040,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u37 Z2714 37),(R Z7445 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u74 Z710 74),Z3883,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u74 Z1353 74),Z5076,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2170,Z6568,Z2170,Z2170⟩,⟨(R u57 Z2952 57),Z7676,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z815,Z4280,Z815,Z815⟩,⟨Z1509,Z5172,Z1509,Z1509⟩,⟨Z2379,Z6958,Z2379,Z2379⟩,⟨Z3207,(R Z7817 u104 104),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3472,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1022,Z4676,Z1022,Z1022⟩,⟨Z1647,(R Z5665 u36 36),Z1647,Z1647⟩,⟨Z2594,(R (R Z7317 u54 54) u118 118),Z2594,Z2594⟩⟩,⟨⟨Z560,Z3745,Z560,Z560⟩,⟨Z1202,(R (R Z4865 u8 8) u36 36),Z1202,Z1202⟩,⟨(R u101 Z1901 101),Z6128,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2824,(R Z7467 u104 104),Z2824,Z2824⟩⟩,⟨⟨Z733,(R Z4028 u8 8),Z733,Z733⟩,⟨(R u91 Z1389 91),Z5095,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2230 44),(R (R (R Z6619 u54 54) u104 104) u118 118),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7730 u54 54) u118 118),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u1 Z840 1),Z4364,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1528,(R Z5270 u36 36),Z1528,Z1528⟩,⟨Z2421,Z7005,Z2421,Z2421⟩,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u56 Z3279 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z910,Z4464,Z910,Z910⟩,⟨Z1549,(R Z5376 u36 36),Z1549,Z1549⟩,⟨Z2450,(R (R Z7035 u54 54) u118 118),Z2450,Z2450⟩⟩,⟨⟨(R u68 Z380 68),Z3568,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u85 Z1083 85),(R Z4760 u8 8),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5765 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u56 Z2648 56),(R Z7372 u104 104),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R Z665 u69 69),Z3805,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1244,Z4905,Z1244,Z1244⟩,⟨(R u101 Z1998 101),(R (R Z6338 u54 54) u118 118),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 (R Z2880 u54 54) 56),Z7529,(R u56 (R Z2880 u54 54) 56),(R u56 (R Z2880 u54 54) 56)⟩⟩,⟨⟨Z770,Z4116,Z770,Z770⟩,⟨(R u91 Z1425 91),(R Z5128 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2316 101),(R (R Z6706 u54 54) u118 118),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3112 57),(R (R Z7766 u54 54) u118 118),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3311 u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u27 Z941 27),Z4544,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1585 91),Z5431,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2493 57),Z7109,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R u65 Z443 65),Z3615,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1129 85),(R Z4793 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1797,Z5816,Z1797,Z1797⟩,⟨Z2687,Z7409,Z2687,Z2687⟩⟩,⟨⟨(R u74 Z698 74),Z3864,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1318,Z5039,Z1318,Z1318⟩,⟨(R u44 Z2119 44),(R (R Z6522 u54 54) u118 118),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2939 121),(R (R Z7565 u54 54) u118 118),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4212,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u85 Z1488 85),(R Z5151 u36 36),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2361,Z6931,Z2361,Z2361⟩,⟨Z3181,(R Z7803 u104 104),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z3384,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨Z1000,Z4616,Z1000,Z1000⟩,⟨Z1629,Z5480,Z1629,Z1629⟩,⟨Z2571,(R (R Z7167 u54 54) u118 118),Z2571,Z2571⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3663,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1182,(R Z4826 u8 8),Z1182,Z1182⟩,⟨(R u37 Z1881 37),(R Z6072 u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7450 u54 54) u118 118),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u74 Z714 74),(R Z3980 u8 8),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1371 27),Z5081,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2207,(R (R Z6590 u54 54) u118 118),Z2207,Z2207⟩,⟨(R u57 Z2956 57),(R (R Z7685 u54 54) u118 118),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z819,Z4296,Z819,Z819⟩,⟨Z1513,Z5180,Z1513,Z1513⟩,⟨Z2388,Z6982,Z2388,Z2388⟩,⟨Z3211,(R (R Z7837 u54 54) u118 118),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3495,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u68 Z1029 68),Z4700,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1651,Z5700,Z1651,Z1651⟩,⟨Z2616,Z7343,Z2616,Z2616⟩⟩,⟨⟨(R u68 Z596 68),Z3752,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u56 Z1208 56),(R Z4871 u8 8),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z1940 101),(R (R Z6158 u54 54) u118 118),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2853 u120 120),Z7479,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z747,(R Z4048 u8 8),Z747,Z747⟩,⟨(R u91 Z1393 91),Z5103,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2239 44),Z6660,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7738 u54 54) u118 118),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4384 u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1532,Z5297,Z1532,Z1532⟩,⟨Z2431,(R Z7010 u104 104),Z2431,Z2431⟩,Z3262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3283,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z916,Z4484,Z916,Z916⟩,⟨(R u27 Z1554 27),Z5385,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u44 Z2454 44),Z7064,(R u44 Z2454 44),(R u44 Z2454 44)⟩⟩,⟨⟨(R u68 Z385 68),Z3575,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4765 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1749,(R Z5774 u36 36),Z1749,Z1749⟩,⟨(R u56 Z2654 56),(R Z7376 u104 104),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R Z670 u69 69),Z3829,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1251 u120 120),Z4941,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u56 Z2019 56),(R (R Z6390 u54 54) u118 118),(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u57 Z2915 57),Z7537,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z774,Z4140,Z774,Z774⟩,⟨(R u91 Z1429 91),Z5132,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2329,(R (R Z6898 u54 54) u118 118),Z2329,Z2329⟩,⟨(R u121 Z3137 121),(R (R (R Z7773 u54 54) u104 104) u118 118),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3316 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z967 91),(R Z4560 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1592 91),Z5445,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2519 121),Z7133,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u74 Z488 74),Z3632,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1138,(R Z4801 u8 8),Z1138,Z1138⟩,⟨Z1812,Z5841,Z1812,Z1812⟩,⟨(R Z2694 u120 120),Z7428,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u74 Z702 74),Z3874,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1330 u10 10),Z5064,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2148,Z6550,Z2148,Z2148⟩,⟨(R u121 Z2944 121),Z7648,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z804,Z4244,Z804,Z804⟩,⟨Z1501,Z5158,Z1501,Z1501⟩,⟨Z2368,Z6940,Z2368,Z2368⟩,⟨Z3188,(R Z7808 u104 104),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z3390,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R Z1012 u4 4),Z4632,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨Z1635,Z5556,Z1635,Z1635⟩,⟨Z2583,Z7297,Z2583,Z2583⟩⟩,⟨⟨(R u91 Z544 91),Z3692,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1187 85),(R Z4840 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1890 101),Z6088,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2807 56),Z7457,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z721,(R Z3996 u8 8),Z721,Z721⟩,⟨(R u91 Z1380 91),Z5086,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2219 u108 108),(R Z6608 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2976 121),(R (R Z7694 u54 54) u118 118),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z823,Z4316,Z823,Z823⟩,⟨Z1517,Z5185,Z1517,Z1517⟩,⟨Z2403,Z6992,Z2403,Z2403⟩,⟨Z3239,(R (R Z7843 u54 54) u118 118),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3512,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1033,Z4728,Z1033,Z1033⟩,⟨Z1655,(R Z5710 u36 36),Z1655,Z1655⟩,⟨Z2626,Z7351,Z2626,Z2626⟩⟩,⟨⟨(R u68 Z608 68),Z3757,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u56 Z1216 56),(R Z4880 u8 8),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u37 Z1960 37),(R Z6262 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2857 u120 120),(R (R Z7487 u54 54) u118 118),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z754,Z4064,Z754,Z754⟩,⟨(R u27 Z1397 27),Z5107,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2246 44),Z6676,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u44 Z3069 44),(R (R (R Z7745 u54 54) u104 104) u118 118),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z887,Z4404,Z887,Z887⟩,⟨Z1536,Z5329,Z1536,Z1536⟩,⟨Z2435,(R Z7014 u104 104),Z2435,Z2435⟩,(R u56 Z3266 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39699 ok39699)
