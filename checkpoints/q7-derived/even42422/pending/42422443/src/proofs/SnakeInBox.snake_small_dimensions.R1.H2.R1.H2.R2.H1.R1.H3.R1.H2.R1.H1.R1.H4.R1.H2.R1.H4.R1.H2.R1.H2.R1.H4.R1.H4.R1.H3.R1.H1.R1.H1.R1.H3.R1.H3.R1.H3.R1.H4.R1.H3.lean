import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s40663 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539287) (lf 57349) (lf 57349)) (node (lf 15235063971) (lf 9150593984532266614870) (lf 15235063971) (lf 15235063971)) (node (lf 12953575583) (lf 8191147077034557440008) (lf 12953575583) (lf 12953575583)) (node (lf 1908841) (lf 1153009474127659040) (lf 1908841) (lf 1908841))) (node (node (lf 95118293082253) (lf 864783497096069160) (lf 95118293082253) (lf 95118293082253)) (node (lf 8560118009301034123428) (lf 1112497969141694478) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6376005711) (lf 6493992581253686394892) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 1153018270220681264) (lf 2056419) (lf 2056419))) (node (node (lf 14429642887) (lf 9150548914451132366872) (lf 14429642887) (lf 14429642887)) (node (lf 3288719401) (lf 1112492473865175088) (lf 3288719401) (lf 3288719401)) (node (lf 8255135771) (lf 6493992582353198022670) (lf 8255135771) (lf 8255135771)) (node (lf 16980549853) (lf 9445777922907221852254) (lf 16980549853) (lf 16980549853))) (node (node (lf 1302559) (lf 1117002670025932840) (lf 1302559) (lf 1302559)) (node (lf 16711622837) (lf 1071984262045827123) (lf 16711622837) (lf 16711622837)) (node (lf 8657838175) (lf 792718202181648410) (lf 8657838175) (lf 8657838175)) (lf 3260685))) (node (node (node (lf 872488965) (lf 3539303) (lf 872488965) (lf 872488965)) (node (lf 125905424130211) (lf 1112479277041090568) (lf 125905424130211) (lf 125905424130211)) (node (lf 96718788228420168508112928) (lf 9445624753240890982408) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 136904835899561) (lf 8560081973902582349860) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 783713206245908614) (lf 1116991673299042356) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 33538393350157) (lf 98416626106394) (lf 33538393350157) (lf 33538393350157)) (node (lf 184724396580942) (lf 9445525676248111906828) (lf 184724396580942) (lf 184724396580942)) (node (lf 16980549845) (lf 9445624781828193304636) (lf 16980549845) (lf 16980549845))) (node (node (lf 17044376608787) (lf 9150359765465805717532) (lf 17044376608787) (lf 17044376608787)) (node (lf 797232803100295312) (lf 1112497972228702268) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12839492374438441861148) (lf 9445525677347623534606) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9445881521099734106302)) (node (node (lf 105014166282383) (lf 8264979109117012951084) (lf 105014166282383) (lf 105014166282383)) (node (lf 16845856923) (lf 8559919828922833928200) (lf 16845856923) (lf 16845856923)) (node (lf 123710025212065) (lf 8781541976481743814682) (lf 123710025212065) (lf 123710025212065)) (lf 3522847))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 15503532199) (lf 806232303625043980) (lf 15503532199) (lf 15503532199)) (node (lf 811075) (lf 5682236762817187397644) (lf 811075) (lf 811075)) (node (lf 7449927727) (lf 990882084149657636) (lf 7449927727) (lf 7449927727))) (node (node (lf 792713258540826760) (lf 1117010364996714582) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12685025453) (lf 98417028759584) (lf 12685025453) (lf 12685025453)) (node (lf 16443482325) (lf 1071933684510752780) (lf 16443482325) (lf 16443482325)) (node (lf 8121032761) (lf 990900775847329862) (lf 8121032761) (lf 8121032761))) (node (node (lf 1286173) (lf 8486511165991677591580) (lf 1286173) (lf 1286173)) (node (lf 103916265447589) (lf 1153024870713393212) (lf 103916265447589) (lf 103916265447589)) (node (lf 1826911) (lf 1071934784022380558) (lf 1826911) (lf 1826911)) (lf 8658067521)) (node (node (lf 35736342749213) (lf 8264979113515059462196) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723839311917) (lf 6051225685288554807304) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638241507) (lf 7305649331493499338784) (lf 15638241507) (lf 15638241507)) (lf 3375413))) (node (node (node (lf 110512261177481) (lf 711654512695427100) (lf 110512261177481) (lf 110512261177481)) (node (lf 92919941079177) (lf 999897532962947084) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575462789254) (lf 7305604284502109274124) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8657952817) (lf 846773492338098224) (lf 8657952817) (lf 8657952817))) (node (node (lf 12147990681) (lf 900818891721572376) (lf 12147990681) (lf 12147990681)) (node (lf 97318524477583) (lf 90165322604580) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167513) (lf 7305604285601620901902) (lf 5839167513) (lf 5839167513)) (node (lf 17114816699) (lf 1044956066809086032) (lf 17114816699) (lf 17114816699))) (node (node (lf 12684861595) (lf 9150593953745941037086) (lf 12684861595) (lf 12684861595)) (node (lf 1564823) (lf 122053777408080) (lf 1564823) (lf 1564823)) (node (lf 140202699612319) (lf 720660608143589402) (lf 140202699612319) (lf 140202699612319)) (lf 1157564758855778496)) (node (node (lf 106113677910161) (lf 9371909865326282195008) (lf 106113677910161) (lf 106113677910161)) (node (lf 139100905971869) (lf 8191075019440519381000) (lf 139100905971869) (lf 139100905971869)) (node (lf 57731273482311) (lf 846764696245076000) (lf 57731273482311) (lf 57731273482311)) (lf 3408193)))) (node (node (node (node (lf 548869) (lf 3195229) (lf 548869) (lf 548869)) (node (lf 29140078338083) (lf 9298276029010826690656) (lf 29140078338083) (lf 29140078338083)) (node (lf 17114325179) (lf 7305757404690416893960) (lf 17114325179) (lf 17114325179)) (node (lf 8121032807) (lf 9445723845626832846880) (lf 8121032807) (lf 8121032807))) (node (node (lf 94568470151309) (lf 1035920282936459304) (lf 94568470151309) (lf 94568470151309)) (node (lf 8560118009301034107016) (lf 135799216144398) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7449731143) (lf 8117306059743079727116) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 9445723854422925869104) (lf 1859763) (lf 1859763))) (node (node (lf 2214797321) (lf 6420223628153316507676) (lf 2214797321) (lf 2214797321)) (node (lf 4362477609) (lf 135801497845808) (lf 4362477609) (lf 4362477609)) (node (lf 14832853147) (lf 8117306060842591354894) (lf 14832853147) (lf 14832853147)) (lf 2089087)) (node (node (lf 34636831121423) (lf 9150593959243499175976) (lf 34636831121423) (lf 34636831121423)) (node (lf 12416524441) (lf 1153052355081388083) (lf 12416524441) (lf 12416524441)) (node (lf 70925010329633) (lf 9445525683944693301274) (lf 70925010329633) (lf 70925010329633)) (lf 3211535))) (node (node (node (lf 1006706695) (lf 3441003) (lf 1006706695) (lf 1006706695)) (node (lf 125906229502117) (lf 891811141637423112) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557105825) (lf 1071931485487497224) (lf 106115557105825) (lf 106115557105825)) (node (lf 1630370142700265570) (lf 846766895268331556) (lf 1630370142700265570) (lf 1630370142700265570))) (node (node (lf 927837191354310790) (lf 963875883037933632) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11879686285) (lf 1071941381091909658) (lf 11879686285) (lf 11879686285)) (node (lf 14698602707) (lf 8191201122429109239820) (lf 14698602707) (lf 14698602707)) (node (lf 16443416757) (lf 1071960072789819452) (lf 16443416757) (lf 16443416757))) (node (node (lf 85232590957988797898440714) (lf 7084360458003596869660) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1466419) (lf 135802303152188) (lf 1466419) (lf 1466419)) (node (lf 123709890977949) (lf 8191201123528620867598) (lf 123709890977949) (lf 123709890977949)) (lf 2105473)) (node (node (lf 105014032031887) (lf 1035937877001551916) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738222026797) (lf 5903597689503081414664) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709958095008) (lf 1044919782925271066) (lf 123709958095008) (lf 123709958095008)) (lf 3277089))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 792710503654096908) (lf 15503581351) (lf 15503581351)) (node (lf 1867976) (lf 6936615359831718608908) (lf 1867976) (lf 1867976)) (node (lf 69826438324271) (lf 1153011673150914596) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1204243) (lf 1135030261064368224) (lf 1204243) (lf 1204243)) (node (lf 11611185293) (lf 1044923081459916832) (lf 11611185293) (lf 11611185293)) (node (lf 6376054855) (lf 8781641047976964751372) (lf 6376054855) (lf 6376054855)) (node (lf 1153058410315284664) (lf 1153030364848586822) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537051025421) (lf 9150611967044938924060) (lf 33537051025421) (lf 33537051025421)) (node (lf 9002857885867424759972) (lf 1112510067527876678) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825364418591) (lf 8781641049076476379150) (lf 69825364418591) (lf 69825364418591)) (lf 141304359002361)) (node (node (lf 35736342732825) (lf 9298167918430513791028) (lf 35736342732825) (lf 35736342732825)) (node (lf 95509714830349899919622172) (lf 693629114774667272) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15369789605) (lf 8560027928508030550048) (lf 15369789605) (lf 15369789605)) (lf 3408183))) (node (node (node (lf 900812294115631238) (lf 837755302262030364) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 128104447402121) (lf 1112516660705427468) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147913) (lf 8559982881516640485388) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047094321) (lf 8781496952580097933360) (lf 7047094321) (lf 7047094321))) (node (node (lf 116558702772370) (lf 9150395792063801491480) (lf 116558702772370) (lf 116558702772370)) (node (lf 11745419407) (lf 1112510065246175268) (lf 11745419407) (lf 11745419407)) (node (lf 8120967253) (lf 8559982882616152113166) (lf 8120967253) (lf 8120967253)) (node (lf 68727731888189) (lf 1071978764487606352) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 121508719730843) (lf 8264916056523206393896) (lf 121508719730843) (lf 121508719730843)) (node (lf 2023575) (lf 130849266335795) (lf 2023575) (lf 2023575)) (node (lf 9371954918371161194702) (lf 8781370839695903424538) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3227907)) (node (node (lf 106113677893785) (lf 9298167925027583557696) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808194401632412) (lf 6493992579054663139336) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 108203214782563847118798886) (lf 8781496943784004911136) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211591)))) (node (node (node (node (lf 548871) (lf 3162463) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 135805658841139) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581121) (lf 8560136001704948105224) (lf 1581121) (lf 1581121)) (node (lf 7047258153) (lf 8781695102167609573408) (lf 7047258153) (lf 7047258153))) (node (node (lf 9961593097067773902854) (lf 864785696119324716) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 102266259734690) (lf 1112519959374577678) (lf 102266259734690) (lf 102266259734690)) (node (lf 7449731087) (lf 9445471633052583362572) (lf 7449731087) (lf 7449731087)) (node (lf 8121131061) (lf 8781695110963702595632) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893321) (lf 8264898035527627112476) (lf 10268893321) (lf 10268893321)) (node (lf 106114751783081) (lf 1112511165563125808) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698569883) (lf 9445471634152094990350) (lf 14698569883) (lf 14698569883)) (lf 141304358985951)) (node (node (lf 86441664369572614550765582) (lf 9150611973642008690728) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11585104751533025091634) (lf 5903588682303826657288) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 70925010313297) (lf 8191201130125690634266) (lf 70925010313297) (lf 70925010313297)) (lf 3326223))) (node (node (node (lf 1543626759) (lf 3482023) (lf 1543626759) (lf 1543626759)) (node (lf 1026919682631049378) (lf 1044933528968298504) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 141300197695665) (lf 8781641045777941495816) (lf 141300197695665) (lf 141300197695665)) (node (lf 1867948) (lf 8781496945983028166692) (lf 1867948) (lf 1867948))) (node (node (lf 88520417992841) (lf 1135012668878323776) (lf 88520417992841) (lf 88520417992841)) (node (lf 1417381) (lf 806241101060374560) (lf 1417381) (lf 1417381)) (node (lf 1744981) (lf 8117459182130410602508) (lf 1744981) (lf 1744981)) (node (lf 974951) (lf 8781641074365243818044) (lf 974951) (lf 974951))) (node (node (lf 120409073885339) (lf 8264979100320919928860) (lf 120409073885339) (lf 120409073885339)) (node (lf 417811) (lf 999902479355985980) (lf 417811) (lf 417811)) (node (lf 123709890928797) (lf 891790796914212878) (lf 123709890928797) (lf 123709890928797)) (lf 8658083961)) (node (node (lf 122608365592719) (lf 9150593961442522431532) (lf 122608365592719) (lf 122608365592719)) (node (lf 33539064504349) (lf 7305550239107557474312) (lf 33539064504349) (lf 33539064504349)) (node (lf 7181475939) (lf 8560280126788628873242) (lf 7181475939) (lf 7181475939)) (lf 3309861))) (node (node (node (lf 9740061028098481635332) (lf 123154966773827) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26940786647049) (lf 846775145632071692) (lf 26940786647049) (lf 26940786647049)) (node (lf 12027736550504854511682) (lf 8190993956846249820172) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139654017630382) (lf 9445723847825856102436) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1269907) (lf 1144050654458658936) (lf 1269907) (lf 1269907)) (node (lf 61026049777679) (lf 1071944679626792992) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609976631447) (lf 9445732841830971326476) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389615723) (lf 9445723866517553774662) (lf 8389615723) (lf 8389615723))) (node (node (lf 51129505521677) (lf 7084324430306089467934) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564857) (lf 1071965570347876403) (lf 1564857) (lf 1564857)) (node (lf 105785658223678075989245982) (lf 9445732842930482954254) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 141304358772929)) (node (node (lf 87046201075363972919820312) (lf 1008916280579457088) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 139100906021045) (lf 8781343808202534502408) (lf 139100906021045) (lf 139100906021045)) (node (lf 15638241445) (lf 7305703374689027883040) (lf 15638241445) (lf 15638241445)) (lf 3309881))) (node (node (node (lf 122891) (lf 1116978479159509020) (lf 122891) (lf 122891)) (node (lf 101716168319113) (lf 1153019920293822476) (lf 101716168319113) (lf 101716168319113)) (node (lf 745551) (lf 6936696424625011425292) (lf 745551) (lf 745551)) (node (lf 111830139851395718072385586) (lf 8191246178216592326704) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2080579607) (lf 9298023787849274884120) (lf 2080579607) (lf 2080579607)) (node (lf 16040452239) (lf 1044933530847346724) (lf 16040452239) (lf 16040452239)) (node (lf 1549304248956272724) (lf 6936696425724523053070) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 17249050875) (lf 1153052355081388112) (lf 17249050875) (lf 17249050875))) (node (node (lf 103914654638221) (lf 8264979106917989695528) (lf 103914654638221) (lf 103914654638221)) (node (lf 8120639541) (lf 140749501890640) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918370892693662) (lf 7305649328194964455450) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3211529)) (node (node (lf 8264866511433774596240) (lf 1117010368754810966) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 4362592315) (lf 8117306057544056471560) (lf 4362592315) (lf 4362592315)) (node (lf 131407277777063) (lf 8191246169420499304480) (lf 131407277777063) (lf 131407277777063)) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 1112467182413004808) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 70922862567457) (lf 8117459179931387346952) (lf 70922862567457) (lf 70922862567457)) (node (lf 128108608659657) (lf 7305703376888051138596) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 96216999387271) (lf 864790094165835828) (lf 96216999387271) (lf 96216999387271)) (node (lf 12483674274) (lf 792718200235491354) (lf 12483674274) (lf 12483674274)) (node (lf 16040845519) (lf 8117360102938608271372) (lf 16040845519) (lf 16040845519)) (node (lf 16712114405) (lf 8117459208518689669180) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416393353) (lf 6641602571436743295004) (lf 12416393353) (lf 12416393353)) (node (lf 106114751766673) (lf 1112519961656279088) (lf 106114751766673) (lf 106114751766673)) (node (lf 68725987057693) (lf 8117360104038119899150) (lf 68725987057693) (lf 68725987057693)) (lf 141304358756543)) (node (node (lf 105014166282395) (lf 6862999537914772619308) (lf 105014166282395) (lf 105014166282395)) (node (lf 16845873339) (lf 7305541231908302716936) (lf 16845873339) (lf 16845873339)) (node (lf 6510223393) (lf 891797393983979546) (lf 6510223393) (lf 6510223393)) (lf 3277083))) (node (node (node (lf 11208302727) (lf 3408249) (lf 11208302727) (lf 11208302727)) (node (lf 6912598055) (lf 806222408020246540) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933595480224) (lf 9445732839631948070920) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7449960551) (lf 8191246171619522560036) (lf 7449960551) (lf 7449960551))) (node (node (lf 97316510998665) (lf 123158725263456) (lf 97316510998665) (lf 97316510998665)) (node (lf 103915728511141) (lf 891800691847618592) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832804051) (lf 9445624755439914237964) (lf 14832804051) (lf 14832804051)) (node (lf 2023655) (lf 9445732868219250393148) (lf 2023655) (lf 2023655))) (node (node (lf 981871590655615122) (lf 1008916278163537948) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1466515) (lf 1071960072789655603) (lf 1466515) (lf 1466515)) (node (lf 1008927827197329564) (lf 8781541969884674048014) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 8658083905)) (node (node (lf 8191210140627843072142) (lf 8265105211006091182126) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738221977645) (lf 8559928836122088685576) (lf 35738221977645) (lf 35738221977645)) (node (lf 15369789603) (lf 8781695098869074690074) (lf 15369789603) (lf 15369789603)) (lf 3506479))) (node (node (node (lf 110510650499207) (lf 864774701003046936) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727112224777) (lf 98415686582284) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023044231) (lf 5903651734897633214476) (lf 127008023044231) (lf 127008023044231)) (node (lf 8657952873) (lf 8781695104366632828964) (lf 8657952873) (lf 8657952873))) (node (node (lf 14161240211) (lf 6641539518842936737816) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 792723702357032996) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568553853078) (lf 5903651735997144842254) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17114833147) (lf 8781695123058330501190) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521223397517) (lf 8265006123018195828766) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564851) (lf 120958292295760) (lf 1564851) (lf 1564851)) (node (lf 123710025162911) (lf 6051252716781923729434) (lf 123710025162911) (lf 123710025162911)) (lf 1157564759124410592)) (node (node (lf 88521357631633) (lf 8265105220901695832128) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115557138605) (lf 6936696422425988169736) (lf 106115557138605) (lf 106115557138605)) (node (lf 16443547813) (lf 8560081971703559094304) (lf 16443547813) (lf 16443547813)) (lf 3309885))) (node (node (node (lf 1206980094170578948) (lf 1008893187614048286) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 128105521225897) (lf 806241099852414990) (lf 128105521225897) (lf 128105521225897)) (node (lf 1794255) (lf 8191075021639542636556) (lf 1794255) (lf 1794255)) (node (lf 2007219) (lf 990888681219424304) (lf 2007219) (lf 2007219))) (node (node (lf 10671546515) (lf 7896161310237346398232) (lf 10671546515) (lf 10671546515)) (node (lf 1450033) (lf 1071955128611618852) (lf 1450033) (lf 1450033)) (node (lf 6376104027) (lf 8191075022739054264334) (lf 6376104027) (lf 6376104027)) (node (lf 141304224719069) (lf 8781695135152958406748) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14832345229) (lf 9150449844055423057960) (lf 14832345229) (lf 14832345229)) (node (lf 94300641436780481642561560) (lf 1112519964609069148) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 53332690051153) (lf 8560027925209495666714) (lf 53332690051153) (lf 53332690051153)) (lf 3326217)) (node (node (lf 8265006124671490523280) (lf 8265105231896812109908) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8523341883) (lf 6936768480020026228744) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266394278) (lf 990879885126402080) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211601))))) (node (node (node (node (node (lf 90117) (lf 3227993) (lf 90117) (lf 90117)) (node (lf 1368227) (lf 9371954913417183887446) (lf 1368227) (lf 1368227)) (node (lf 17114341567) (lf 8560081958509419560968) (lf 17114341567) (lf 17114341567)) (node (lf 7047274597) (lf 8191345248612301635616) (lf 7047274597) (lf 7047274597))) (node (node (lf 94568470151309) (lf 109962438246440) (lf 94568470151309) (lf 94568470151309)) (node (lf 8560081976655523119240) (lf 78070694699022) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7449747535) (lf 6936714439023520940044) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 8191345257408394657840) (lf 2056403) (lf 2056403))) (node (node (lf 7895918115861830975622) (lf 9150593950447406153752) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362477615) (lf 891811144321777712) (lf 4362477615) (lf 4362477615)) (node (lf 14967087323) (lf 6936714440123032567822) (lf 14967087323) (lf 14967087323)) (node (lf 16980549821) (lf 9445804944504986124382) (lf 16980549821) (lf 16980549821))) (node (node (lf 18144022454287) (lf 8486466136592473571368) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526441) (lf 1071984266676387944) (lf 12953526441) (lf 12953526441)) (node (lf 6510338081) (lf 8191147086930162090010) (lf 6510338081) (lf 6510338081)) (lf 3293453))) (node (node (node (lf 2483101701) (lf 3178857) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436579) (lf 806241099449761800) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691323553) (lf 990866690986868744) (lf 106115691323553) (lf 106115691323553)) (node (lf 136904835670185) (lf 8781442902787499622436) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 927828394321764486) (lf 864793392700719162) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 33538124849165) (lf 135800021450778) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430150867) (lf 7305757406889440149516) (lf 14430150867) (lf 14430150867)) (node (lf 16980549813) (lf 990895278289190972) (lf 16980549813) (lf 16980549813))) (node (node (lf 85231410240267290920763402) (lf 9371720694350722990108) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864788446912544912) (lf 103359462211635) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12839492372788973043740) (lf 7305757407988951777294) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445881521099733975230)) (node (node (lf 122606352326799) (lf 900825490133614636) (lf 122606352326799) (lf 122606352326799)) (node (lf 9224227824150620029082) (lf 8781280757807751200776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345490593) (lf 9445624763136495632410) (lf 141302345490593) (lf 141302345490593)) (lf 3178785))) (node (node (node (lf 13355901063) (lf 3375485) (lf 13355901063) (lf 13355901063)) (node (lf 11745419427) (lf 1112477078286237708) (lf 11745419427) (lf 11745419427)) (node (lf 15369674953) (lf 5903597691702104670220) (lf 15369674953) (lf 15369674953)) (node (lf 8523735087) (lf 999889283538616356) (lf 8523735087) (lf 8523735087))) (node (node (lf 792721505079378060) (lf 1144031962760986710) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11879686285) (lf 135800424103968) (lf 11879686285) (lf 11879686285)) (node (lf 2007253) (lf 1152998479011381260) (lf 2007253) (lf 2007253)) (node (lf 113643749955258445950943288) (lf 999907975236288582) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 18143888236557) (lf 9150593952646429409308) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685090997) (lf 1153057306910392380) (lf 12685090997) (lf 12685090997)) (node (lf 69825498701911) (lf 1152999578523009038) (lf 69825498701911) (lf 69825498701911)) (lf 8658034785)) (node (node (lf 53328528793629) (lf 900825490670485556) (lf 53328528793629) (lf 53328528793629)) (node (lf 33538661785629) (lf 6493947543058389352456) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638241507) (lf 738678305187987488) (lf 15638241507) (lf 15638241507)) (lf 3391797))) (node (node (node (lf 110512261243017) (lf 756690508969213980) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402149) (lf 1112511163147206668) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035945575865442438) (lf 693631313797922828) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7449747505) (lf 8117414165925346115632) (lf 7449747505) (lf 7449747505))) (node (node (lf 14295474329) (lf 7822230218754297856024) (lf 14295474329) (lf 14295474329)) (node (lf 105015240155279) (lf 98417297195044) (lf 105015240155279) (lf 105015240155279)) (node (lf 8120967255) (lf 693632413309550606) (lf 8120967255) (lf 8120967255)) (node (lf 16846119099) (lf 1071977664975962192) (lf 16846119099) (lf 16846119099))) (node (node (lf 14832345243) (lf 9298167906335885885470) (lf 14832345243) (lf 14832345243)) (node (lf 2023615) (lf 135804584968272) (lf 2023615) (lf 2023615)) (node (lf 140202699579599) (lf 8117288053041151606810) (lf 140202699579599) (lf 140202699579599)) (lf 1157563659344150720)) (node (node (lf 123705863954577) (lf 8412724209487914467392) (lf 123705863954577) (lf 123705863954577)) (node (lf 139100905906333) (lf 8560009900915381501960) (lf 139100905906333) (lf 139100905906333)) (node (lf 61029942616135) (lf 8117414157129253093408) (lf 61029942616135) (lf 61029942616135)) (lf 3440961)))) (node (node (node (node (lf 90119) (lf 3244381) (lf 90119) (lf 90119)) (node (lf 29140078370853) (lf 9372063005305799114848) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 846751502105542664) (lf 12819226783) (lf 12819226783)) (node (lf 7047274537) (lf 8560289137286418513952) (lf 7047274537) (lf 7047274537))) (node (node (lf 11544002701) (lf 1116985076229275688) (lf 11544002701) (lf 11544002701)) (node (lf 11745468579) (lf 1044933529370951694) (lf 11745468579) (lf 11745468579)) (node (lf 5302181903) (lf 8191093036038052151308) (lf 5302181903) (lf 5302181903)) (node (lf 1728691) (lf 8560289146082511536176) (lf 1728691) (lf 1728691))) (node (node (lf 3825475609) (lf 7084306414808068325404) (lf 3825475609) (lf 3825475609)) (node (lf 11215908654132681343016) (lf 990890336124108848) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967070931) (lf 8191093037137563779086) (lf 14967070931) (lf 14967070931)) (lf 70927023726687)) (node (node (lf 52229017165839) (lf 9298167911833444024360) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711622825) (lf 1153057310265835630) (lf 16711622825) (lf 16711622825)) (node (lf 6510321745) (lf 7305757414586021543962) (lf 6510321745) (lf 6510321745)) (lf 3244303))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (node (lf 810742502202319010) (lf 98415418146824) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 141300197728433) (lf 1152996279988125704) (lf 141300197728433) (lf 141300197728433)) (node (lf 16980418733) (lf 8117414159328276348964) (lf 16980418733) (lf 16980418733))) (node (node (lf 79724190736521) (lf 1008911879311720512) (lf 79724190736521) (lf 79724190736521)) (node (lf 1450157) (lf 1071941381696372762) (lf 1450157) (lf 1450157)) (node (lf 14430134419) (lf 8560136003903971360780) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 1153024867290447932) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957989897410068490) (lf 900818891990007836) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 434227) (lf 1112510066856788028) (lf 434227) (lf 434227)) (node (lf 139103053766869) (lf 8560136005003482988558) (lf 139103053766869) (lf 139103053766869)) (lf 70927023841401)) (node (node (lf 122606218076303) (lf 1117002670294368300) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738222026781) (lf 6051171642093026263048) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564941984) (lf 1071941381092147226) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326241))) (node (node (node (lf 9740061028098481635332) (lf 3383707) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1384489) (lf 806241099718197260) (lf 1384489) (lf 1384489)) (node (lf 15302557896) (lf 7305550241306580729868) (lf 15302557896) (lf 15302557896)) (node (lf 69826438291503) (lf 8191345250811324891172) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5570256915) (lf 1144037460319125600) (lf 5570256915) (lf 5570256915)) (node (lf 12684992653) (lf 1044933530578911264) (lf 12684992653) (lf 12684992653)) (node (lf 5839052823) (lf 9445723834631716569100) (lf 5839052823) (lf 5839052823)) (node (lf 1121531563521933496) (lf 8191345269503022563398) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51129237069837) (lf 9150620974244193681436) (lf 51129237069837) (lf 51129237069837)) (node (lf 516153) (lf 1112511167039520838) (lf 516153) (lf 516153)) (node (lf 105785658228184424664186958) (lf 9445723835731228196878) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304359002337)) (node (node (lf 53328528777241) (lf 7896071256936496496698) (lf 53328528777241) (lf 53328528777241)) (node (lf 95509714816837451367415836) (lf 8117261021547782684680) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15369789605) (lf 8781388857392947822624) (lf 15369789605) (lf 15369789605)) (lf 3424567))) (node (node (node (lf 900812294652502150) (lf 864776900026302492) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 101716705222821) (lf 1071933684510515212) (lf 101716705222821) (lf 101716705222821)) (node (lf 15638012041) (lf 8781343810401557757964) (lf 15638012041) (lf 15638012041)) (node (lf 8657707057) (lf 9445579739234849751088) (lf 8657707057) (lf 8657707057))) (node (node (lf 116560313385106) (lf 7084387477402337886232) (lf 116560313385106) (lf 116560313385106)) (node (lf 16040452263) (lf 999897534573559844) (lf 16040452263) (lf 16040452263)) (node (lf 6510256153) (lf 8781343811501069385742) (lf 6510256153) (lf 6510256153)) (node (lf 70926889361469) (lf 1153043558988234832) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10805813389) (lf 8486276985408123666472) (lf 10805813389) (lf 10805813389)) (node (lf 9076653869361316282518) (lf 130853897093200) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8265145767599913156766) (lf 9445453626350655242266) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3318163)) (node (node (lf 106113677893777) (lf 9371954901322555981888) (lf 106113677893777) (lf 106113677893777)) (node (lf 9298010295745849426076) (lf 6936714436824497684488) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 131407277777123) (lf 9445579730438756728864) (lf 131407277777123) (lf 131407277777123)) (lf 3227975)))) (node (node (node (node (lf 286739) (lf 3211615) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 806221308240166920) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738222010401) (lf 8781496930589865377800) (lf 35738222010401) (lf 35738222010401)) (node (lf 66527500738601) (lf 9445777888822361391136) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9961593105863866925062) (lf 109962706681900) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11678351522) (lf 806232304564568090) (lf 11678351522) (lf 11678351522)) (node (lf 14966972615) (lf 6936768482219049484300) (lf 14966972615) (lf 14966972615)) (node (lf 8389566517) (lf 9445777897618454413360) (lf 8389566517) (lf 8389566517))) (node (node (lf 88520954929289) (lf 8412471988117571960860) (lf 88520954929289) (lf 88520954929289)) (node (lf 97318524493969) (lf 1044933531652653104) (lf 97318524493969) (lf 97318524493969)) (node (lf 16846119067) (lf 6936768483318561112078) (lf 16846119067) (lf 16846119067)) (lf 141304358985919)) (node (node (lf 86441664369572064459407374) (lf 9150620980841263448104) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819341499) (lf 6051162634893771505672) (lf 12819341499) (lf 12819341499)) (node (lf 53332555735073) (lf 8560136011600552755226) (lf 53332555735073) (lf 53332555735073)) (lf 3424531))) (node (node (node (lf 4764852231) (lf 3391859) (lf 4764852231) (lf 4764852231)) (node (lf 1026919682631073957) (lf 1112516660436992008) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 141300197695649) (lf 9445723832432693313544) (lf 141300197695649) (lf 141300197695649)) (node (lf 2064556) (lf 9445579732637779984420) (lf 2064556) (lf 2064556))) (node (node (lf 97316511015049) (lf 1144019868133081152) (lf 97316511015049) (lf 97316511015049)) (node (lf 12684992653) (lf 1112485875721568288) (lf 12684992653) (lf 12684992653)) (node (lf 6241820755) (lf 8191246158425383026700) (lf 6241820755) (lf 6241820755)) (node (lf 974935) (lf 9445723861019995635772) (lf 974935) (lf 974935))) (node (node (lf 102815008776339) (lf 8265006121918684200988) (lf 102815008776339) (lf 102815008776339)) (node (lf 1482931) (lf 1112511166368432188) (lf 1482931) (lf 1482931)) (node (lf 139103322218653) (lf 8117459183229922230286) (lf 139103322218653) (lf 139103322218653)) (lf 70927023808609)) (node (node (lf 8191075032088930599054) (lf 9371954890327439704108) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570860085) (lf 639585919246123016) (lf 68723570860085) (lf 68723570860085)) (node (lf 7181492323) (lf 8781641055673546145818) (lf 7181492323) (lf 7181492323)) (lf 3375401))) (node (node (node (lf 1188972293469052934) (lf 1008900880973979692) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 57727649128485) (lf 1112492471449255948) (lf 57727649128485) (lf 57727649128485)) (node (lf 12027664488512300269574) (lf 8559928838321111941132) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407076245678) (lf 8560289139485441769508) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1728659) (lf 1144052853481914492) (lf 1728659) (lf 1728659)) (node (lf 61027123585039) (lf 1112519960582537248) (lf 61027123585039) (lf 61027123585039)) (node (lf 1108007568553951430) (lf 8781695091172493295628) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615675) (lf 8560289158177139441734) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384602653) (lf 8264916051025648255006) (lf 51131384602653) (lf 51131384602653)) (node (lf 1515687) (lf 1071965574978715718) (lf 1515687) (lf 1515687)) (node (lf 140202833862875) (lf 8781695092272004923406) (lf 140202833862875) (lf 140202833862875)) (lf 141304224751809)) (node (node (lf 10625756967207516225564) (lf 7896161332227578953792) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 103916399599773) (lf 9445426594857286320136) (lf 103916399599773) (lf 103916399599773)) (node (lf 16443580645) (lf 792721500716531744) (lf 16443580645) (lf 16443580645)) (lf 3326265))) (node (node (node (lf 221195) (lf 774706006990356510) (lf 221195) (lf 221195)) (node (lf 128105521160357) (lf 1112477078420455438) (lf 128105521160357) (lf 128105521160357)) (node (lf 876623) (lf 7305631306099873546252) (lf 876623) (lf 876623)) (node (lf 2056437) (lf 8560181059691454447664) (lf 2056437) (lf 2056437))) (node (node (lf 5838725143) (lf 963880281621315608) (lf 5838725143) (lf 5838725143)) (node (lf 131403384938639) (lf 1044925281490239524) (lf 131403384938639) (lf 131403384938639)) (node (lf 1549304248956272664) (lf 7305631307199385174030) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16980599005) (lf 8560289170271767347292) (lf 16980599005) (lf 16980599005))) (node (node (lf 121506840682637) (lf 7822284270745919422504) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362543145) (lf 140754065293392) (lf 4362543145) (lf 4362543145)) (node (lf 9371950412022486253726) (lf 738675006653104154) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3227913)) (node (node (lf 8265006124671624773784) (lf 1117015866312949856) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592303) (lf 8191093033839028895752) (lf 4362592303) (lf 4362592303)) (node (lf 131407143526599) (lf 8560181050895361425440) (lf 131407143526599) (lf 131407143526599)) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 3342687) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044227608580) (lf 806229004821676040) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 70922862469153) (lf 8191246156226359771144) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108608659625) (lf 792723699739787300) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 96217938927759) (lf 109963243552820) (lf 96217938927759) (lf 96217938927759)) (node (lf 1417261) (lf 806241100657721370) (lf 1417261) (lf 1417261)) (node (lf 14966972559) (lf 8191147079233580695564) (lf 14966972559) (lf 14966972559)) (node (lf 16712114389) (lf 8191246184813662093372) (lf 16712114389) (lf 16712114389))) (node (node (lf 101715631349897) (lf 6862963500321660567580) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751733905) (lf 1153019922709741616) (lf 106114751733905) (lf 106114751733905)) (node (lf 12839492374438441861204) (lf 8191147080333092323342) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 140204578824415)) (node (node (lf 122606352326811) (lf 7084360466799689891884) (lf 122606352326811) (lf 122606352326811)) (node (lf 138001394393243) (lf 630578719991365640) (lf 138001394393243) (lf 138001394393243)) (node (lf 8657838113) (lf 8117459189826991996954) (lf 8657838113) (lf 8657838113)) (lf 3326235))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (node (lf 11342766243) (lf 1112467182681440268) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933327044768) (lf 8781695088973470040072) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8523735147) (lf 8560181053094384680996) (lf 8523735147) (lf 8523735147))) (node (node (lf 97317584773261) (lf 1035944472192270420) (lf 97317584773261) (lf 97317584773261)) (node (lf 97318390243469) (lf 891811143248035872) (lf 97318390243469) (lf 97318390243469)) (node (lf 1745107) (lf 990868890010124300) (lf 1745107) (lf 1745107)) (node (lf 2023639) (lf 8781695117560772362300) (lf 2023639) (lf 2023639))) (node (node (lf 981886983952629915) (lf 1035937875927810076) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1482805) (lf 1071960077420576828) (lf 1482805) (lf 1482805)) (node (lf 1135030266232520860) (lf 990869989521752078) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8658067577)) (node (node (lf 8191210140077751713934) (lf 8486466139891008454702) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738221977629) (lf 8781289765007005958152) (lf 35738221977629) (lf 35738221977629)) (node (lf 15504007331) (lf 9445777885523826507802) (lf 15504007331) (lf 15504007331)) (lf 3178801))) (node (node (node (lf 110511187370119) (lf 109961364504600) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727649128457) (lf 135799081926668) (lf 57727649128457) (lf 57727649128457)) (node (lf 1035945575865450695) (lf 6051225687487578062860) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 7449944145) (lf 9445777891021384646692) (lf 7449944145) (lf 7449944145))) (node (node (lf 14295441555) (lf 900812294651707416) (lf 14295441555) (lf 14295441555)) (node (lf 12819243183) (lf 1112485875990003748) (lf 12819243183) (lf 12819243183)) (node (lf 9076798001593970114710) (lf 6051225688587089690638) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 9445777909713082318918) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914654638235) (lf 963880282023968798) (lf 103914654638235) (lf 103914654638235)) (node (lf 1466535) (lf 135804450734160) (lf 1466535) (lf 1466535)) (node (lf 140202833862863) (lf 6493974574551758274586) (lf 140202833862863) (lf 140202833862863)) (lf 1157564759124410560)) (node (node (lf 106113677910173) (lf 8486466149786613104704) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472877) (lf 7305631303900850290696) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876133) (lf 8781442900588476366880) (lf 1876133) (lf 1876133)) (lf 3326269))) (node (node (node (lf 1206988890263601156) (lf 1144001176435408926) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 128104984289417) (lf 1112485874513608718) (lf 128104984289417) (lf 128104984289417)) (node (lf 1786062) (lf 8560009903114404757516) (lf 1786062) (lf 1786062)) (node (lf 2056439) (lf 999895880608383024) (lf 2056439) (lf 2056439))) (node (node (lf 14429642899) (lf 8265096191712208519192) (lf 14429642899) (lf 14429642899)) (node (lf 26941189365801) (lf 1071946879254511652) (lf 26941189365801) (lf 26941189365801)) (node (lf 8255152219) (lf 8560009904213916385294) (lf 8255152219) (lf 8255152219)) (node (lf 17249050845) (lf 9445777921807710224476) (lf 17249050845) (lf 17249050845))) (node (node (lf 14832607389) (lf 1008916278968844328) (lf 14832607389) (lf 14832607389)) (node (lf 12953526453) (lf 1112516666208354398) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329693) (lf 8781388854094412939290) (lf 70925010329693) (lf 70925010329693)) (lf 3178765)) (node (node (lf 1335331) (lf 9150548947436481200212) (lf 1335331) (lf 1335331)) (node (lf 4228243487) (lf 7305703361494888349704) (lf 4228243487) (lf 4228243487)) (node (lf 9076843046387410583718) (lf 999887084515360800) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244369))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 155653) (lf 155653)) (node (lf 1859747) (lf 9150621006130030886998) (lf 1859747) (lf 1859747)) (node (lf 12819325103) (lf 8781442887394336833544) (lf 12819325103) (lf 12819325103)) (node (lf 66527500755045) (lf 8560280130087163756576) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10470162573) (lf 1008898685172187176) (lf 10470162573) (lf 10470162573)) (node (lf 8560118005452542083208) (lf 98415820800014) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5436465167) (lf 7305649320498383061004) (lf 5436465167) (lf 5436465167)) (node (lf 2056371) (lf 8560280138883256778800) (lf 2056371) (lf 2056371))) (node (node (lf 1253401) (lf 8264852999531353325596) (lf 1253401) (lf 1253401)) (node (lf 35737416605737) (lf 1112497971423395888) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832853203) (lf 7305649321597894688782) (lf 14832853203) (lf 14832853203)) (node (lf 16980353213) (lf 9445804950002544263272) (lf 16980353213) (lf 16980353213))) (node (node (lf 52229017165851) (lf 9150548923247225389096) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953526425) (lf 1071984262649856104) (lf 12953526425) (lf 12953526425)) (node (lf 70925010329681) (lf 8560081968405024210970) (lf 70925010329681) (lf 70925010329681)) (lf 3326221))) (node (node (node (lf 2483134469) (lf 3309929) (lf 2483134469) (lf 2483134469)) (node (lf 125905692598437) (lf 1112485874110955528) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197744817) (lf 999873890375827464) (lf 141300197744817) (lf 141300197744817)) (node (lf 1049465172316979368) (lf 9445525689442251440164) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 927837190414786694) (lf 1008908580776837178) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11879686309) (lf 1112510064575086618) (lf 11879686309) (lf 11879686309)) (node (lf 14698586323) (lf 846753701128798220) (lf 14698586323) (lf 14698586323)) (node (lf 16443547861) (lf 999902477678149692) (lf 16443547861) (lf 16443547861))) (node (node (lf 85232590831888008332066826) (lf 8264925057125391384604) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864788446912512144) (lf 103366106153020) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 12839492374438441811996) (lf 846754800640425998) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9445881518900173848766)) (node (node (lf 122608365609119) (lf 8265006130714777223212) (lf 122608365609119) (lf 122608365609119)) (node (lf 1548349) (lf 9445363544462503018504) (lf 1548349) (lf 1548349)) (node (lf 141302345474209) (lf 990876586591518746) (lf 141302345474209) (lf 141302345474209)) (lf 3211553))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (node (lf 15503515811) (lf 806234502648332300) (lf 15503515811) (lf 15503515811)) (node (lf 15302557896) (lf 6051171644292049518604) (lf 15302557896) (lf 15302557896)) (node (lf 69826438324327) (lf 1044925280483409956) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 792721505079378056) (lf 1035951069262037088) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 103915460010125) (lf 990890335050367008) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761367) (lf 8191345237617185357836) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284712) (lf 1044943972181082182) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 33537319477275) (lf 9371954881531346681884) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416622757) (lf 108863664291910) (lf 12416622757) (lf 12416622757)) (node (lf 53332690001951) (lf 8191345238716696985614) (lf 53332690001951) (lf 53332690001951)) (lf 8658034753)) (node (node (lf 35736342749209) (lf 7896071253637961613364) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570810925) (lf 6936669400828223897608) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108474425509) (lf 8117306070738196004896) (lf 128108474425509) (lf 128108474425509)) (lf 3424565))) (node (node (node (lf 756688309946753158) (lf 774704907478728732) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 97318121824393) (lf 1044912086343639052) (lf 97318121824393) (lf 97318121824393)) (node (lf 15638012103) (lf 8117261023746805940236) (lf 15638012103) (lf 15638012103)) (node (lf 8657903697) (lf 8191201142220318539824) (lf 8657903697) (lf 8657903697))) (node (node (lf 14295670941) (lf 7896017195049270280216) (lf 14295670941) (lf 14295670941)) (node (lf 131404458762415) (lf 90167940087844) (lf 131404458762415) (lf 131404458762415)) (node (lf 6510272537) (lf 8117261024846317568014) (lf 6510272537) (lf 6510272537)) (node (lf 1144052860663316666) (lf 1153042459476590672) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 103914386186381) (lf 9371954882630858309662) (lf 103914386186381) (lf 103914386186381)) (node (lf 1368215) (lf 127555362160720) (lf 1368215) (lf 1368215)) (node (lf 122609976598687) (lf 8191075029336124031002) (lf 122609976598687) (lf 122609976598687)) (lf 3162371)) (node (node (lf 123708011454623) (lf 8486511185782886891584) (lf 123708011454623) (lf 123708011454623)) (node (lf 7084401006900703232156) (lf 8781370829800298774536) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 57731273252903) (lf 8191201133424225517600) (lf 57731273252903) (lf 57731273252903)) (lf 3547567)))) (node (node (node (node (lf 155655) (lf 3277149) (lf 155655) (lf 155655)) (node (lf 55528357437477) (lf 9372081019704308629600) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325167) (lf 8117414143935113560072) (lf 17114325167) (lf 17114325167)) (node (lf 66527500754985) (lf 8781650066171335786528) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1171471) (lf 1134999474738790440) (lf 1171471) (lf 1171471)) (node (lf 12550774947) (lf 1112516660839645198) (lf 12550774947) (lf 12550774947)) (node (lf 7449862223) (lf 8560027917512914272268) (lf 7449862223) (lf 7449862223)) (node (lf 9224480056518695862450) (lf 8781650074967428808752) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825410057) (lf 900812294920142876) (lf 3825410057) (lf 3825410057)) (node (lf 97318524526761) (lf 1112510066051481648) (lf 97318524526761) (lf 97318524526761)) (node (lf 16846151899) (lf 8560027918612425900046) (lf 16846151899) (lf 16846151899)) (lf 115457138711704186634747966)) (node (node (lf 52228882915343) (lf 9371954888128416448552) (lf 52228882915343) (lf 52228882915343)) (node (lf 16711622809) (lf 5239505895649074839560) (lf 16711622809) (lf 16711622809)) (node (lf 8657838173) (lf 846761397710192666) (lf 8657838173) (lf 8657838173)) (lf 3260687))) (node (node (node (lf 2617319431) (lf 3375473) (lf 2617319431) (lf 2617319431)) (node (lf 1026915284316102818) (lf 135798813491208) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 141300197728417) (lf 8191345235418162102280) (lf 141300197728417) (lf 141300197728417)) (node (lf 2064612) (lf 8191201135623248773156) (lf 2064612) (lf 2064612))) (node (node (lf 88520417992845) (lf 1026926277821235264) (lf 88520417992845) (lf 88520417992845)) (node (lf 12684992677) (lf 1112519960179884058) (lf 12684992677) (lf 12684992677)) (node (lf 14698569875) (lf 9445579719443640451084) (lf 14698569875) (lf 14698569875)) (node (lf 991351) (lf 8191345264005464424508) (lf 991351) (lf 991351))) (node (node (lf 102815008792731) (lf 8264952078723155656732) (lf 102815008792731) (lf 102815008792731)) (node (lf 483379) (lf 999902477677985843) (lf 483379) (lf 483379)) (node (lf 139103053766813) (lf 8781496933888400261134) (lf 139103053766813) (lf 139103053766813)) (lf 8658083965)) (node (node (lf 122608365592731) (lf 8265105209906579554348) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723839311931) (lf 6493893499862860808200) (lf 68723839311931) (lf 68723839311931)) (node (lf 140752589668512) (lf 1153006175592775706) (lf 140752589668512) (lf 140752589668512)) (lf 3195173))) (node (node (node (lf 1188963496369373188) (lf 3539327) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 22542605918217) (lf 792710508217499660) (lf 22542605918217) (lf 22542605918217)) (node (lf 1867988) (lf 639588118269378572) (lf 1867988) (lf 1867988)) (node (lf 140203773255855) (lf 8560280132286187012132) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10109185075051814371347) (lf 1117019161089736806) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1433647) (lf 1044923082466983968) (lf 1433647) (lf 1433647)) (node (lf 103367511432038389123694614) (lf 8560289126291302236172) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153058410315186360) (lf 8560280150977884684358) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 51131384569883) (lf 9372062967922403770396) (lf 51131384569883) (lf 51131384569883)) (node (lf 93696104730989123072213014) (lf 1044943977214443590) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105784551419033653416149022) (lf 8560289127390813863950) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304359002305)) (node (node (lf 10625612834976808796184) (lf 8265006138411358617658) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 95509714830349899516968988) (lf 8191047997842755108872) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16443580645) (lf 9445471644047699640352) (lf 16443580645) (lf 16443580645)) (lf 3473719))) (node (node (node (lf 900812294652559497) (lf 109961632940060) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 97318121808009) (lf 1071955127001006092) (lf 97318121808009) (lf 97318121808009)) (node (lf 127556839325832) (lf 6051252709085342334988) (lf 127556839325832) (lf 127556839325832)) (node (lf 1657395038999347280) (lf 891809488611885104) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 116560313417874) (lf 7896071238244798824472) (lf 116560313417874) (lf 116560313417874)) (node (lf 12819226767) (lf 1112511164757819428) (lf 12819226767) (lf 12819226767)) (node (lf 8120868889) (lf 9445426598155821203470) (lf 8120868889) (lf 8120868889)) (node (lf 68727329235005) (lf 1071984262045827152) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12684894365) (lf 9150359772062875484200) (lf 12684894365) (lf 12684894365)) (node (lf 1515577) (lf 130849870561360) (lf 1515577) (lf 1515577)) (node (lf 9371954918371161194654) (lf 6493992588950267789338) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3383707)) (node (node (lf 123708011454609) (lf 9372062987713613070400) (lf 123708011454609) (lf 123708011454609)) (node (lf 9298023808193998979228) (lf 7305649318299359805448) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 128108608643271) (lf 891800692518862880) (lf 128108608643271) (lf 128108608643271)) (lf 3260743)))) (node (node (node (node (lf 548883) (lf 3244383) (lf 548883) (lf 548883)) (node (lf 88255274414894044227608610) (lf 1112466082901360648) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35738221944865) (lf 9445579717244617195528) (lf 35738221944865) (lf 35738221944865)) (node (lf 8121032745) (lf 9445804910420125663264) (lf 8121032745) (lf 8121032745))) (node (node (lf 9961593105864873598986) (lf 1008900884195442732) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12483674284) (lf 1112477079225761818) (lf 12483674284) (lf 12483674284)) (node (lf 16040714439) (lf 7305703363693911605260) (lf 16040714439) (lf 16040714439)) (node (lf 7852564533) (lf 9445804919216218685488) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780617) (lf 8486258964412544385052) (lf 10805780617) (lf 10805780617)) (node (lf 106114751783057) (lf 1112516663121346608) (lf 106114751783057) (lf 106114751783057)) (node (lf 9224371956933029675162) (lf 7305703364793423233038) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304358887647)) (node (node (lf 88521357615255) (lf 9298275998224501112872) (lf 88521357615255) (lf 88521357615255)) (node (lf 105016045559963) (lf 6493884492663606050824) (lf 105016045559963) (lf 105016045559963)) (node (lf 70925010313249) (lf 8781496940485470027802) (lf 70925010313249) (lf 70925010313249)) (lf 3162395))) (node (node (node (lf 9597689991) (lf 3424627) (lf 9597689991) (lf 9597689991)) (node (lf 3154452519) (lf 1071931485487259656) (lf 3154452519) (lf 3154452519)) (node (lf 141300197630113) (lf 8560289124092278980616) (lf 141300197630113) (lf 141300197630113)) (node (lf 16913301676) (lf 891802891542118436) (lf 16913301676) (lf 16913301676))) (node (node (lf 97317584773263) (lf 116561655496788) (lf 97317584773263) (lf 97317584773263)) (node (lf 1548461) (lf 846775146974248992) (lf 1548461) (lf 1548461)) (node (lf 7852499029) (lf 8560181039900245147660) (lf 7852499029) (lf 7852499029)) (node (lf 2040055) (lf 8560289152679581302844) (lf 2040055) (lf 2040055))) (node (node (lf 120409073901723) (lf 9150449837458353291292) (lf 120409073901723) (lf 120409073901723)) (node (lf 1532083) (lf 1044938479656304700) (lf 1532083) (lf 1532083)) (node (lf 139103053717661) (lf 8191246159524894654478) (lf 139103053717661) (lf 139103053717661)) (lf 70927023808577)) (node (node (lf 8191210140627843104918) (lf 9150620983040286703660) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33539064438813) (lf 8117206978352254140424) (lf 33539064438813) (lf 33539064438813)) (node (lf 106993846205060452603936802) (lf 8560289133987883630618) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3359023))) (node (node (node (lf 1188972293469052932) (lf 702645114417414168) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 31338833158153) (lf 891811141905858572) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736546106338197510) (lf 8781289767206029213708) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139654017433774) (lf 8781650068370359042084) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 10403111059) (lf 7084252369413516525592) (lf 10403111059) (lf 10403111059)) (node (lf 11142328850567662002214) (lf 1153057305031344160) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1108007568553951382) (lf 9445777877827245113356) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8523833403) (lf 8781650087062056714310) (lf 8523833403) (lf 8523833403))) (node (node (lf 51131384569869) (lf 9150359766565317345310) (lf 51131384569869) (lf 51131384569869)) (node (lf 1515671) (lf 1112519963132674118) (lf 1515671) (lf 1515671)) (node (lf 123710025195679) (lf 9445777878926756741134) (lf 123710025195679) (lf 123710025195679)) (lf 141304224555201)) (node (node (lf 10625756967207516209176) (lf 8265096213702441074752) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100906021037) (lf 6051252706886319079432) (lf 139100906021037) (lf 139100906021037)) (node (lf 15638241445) (lf 8117360113933724549152) (lf 15638241445) (lf 15638241445)) (lf 3359035))) (node (node (node (lf 1155085) (lf 864777999537930270) (lf 1155085) (lf 1155085)) (node (lf 128104447385737) (lf 806234502782550030) (lf 128104447385737) (lf 128104447385737)) (node (lf 876635) (lf 720652911562194956) (lf 876635) (lf 876635)) (node (lf 2007267) (lf 8781541988576371720240) (lf 2007267) (lf 2007267))) (node (node (lf 10671562903) (lf 1008916277895102488) (lf 10671562903) (lf 10671562903)) (node (lf 131404458745999) (lf 1112516662316040228) (lf 131404458745999) (lf 131404458745999)) (node (lf 1549304248956256280) (lf 720654011073822734) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16980598973) (lf 8781650099156684619868) (lf 16980598973) (lf 16980598973))) (node (node (lf 121508719763613) (lf 7896071247040891846696) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362543129) (lf 1112516666074136668) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 8117306067439661121562) (lf 1843297) (lf 1843297)) (lf 3260681)) (node (node (lf 8265006124671624773776) (lf 1035953272043389028) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4362592287) (lf 8560027915313891016712) (lf 4362592287) (lf 4362592287)) (node (lf 131407143297191) (lf 8781541979780278698016) (lf 131407143297191) (lf 131407143297191)) (lf 3195211)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 1112473779482869768) (lf 95119098552483) (lf 95119098552483)) (node (lf 96718788228421268288241712) (lf 8560181037701221892104) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 136904835915977) (lf 8117360116132747804708) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113810124972175) (lf 963869285968166964) (lf 113810124972175) (lf 113810124972175)) (node (lf 33538393350181) (lf 792718204798894106) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040714383) (lf 8560081960708442816524) (lf 16040714383) (lf 16040714383)) (node (lf 16712114357) (lf 8560181066288524214332) (lf 16712114357) (lf 16712114357))) (node (node (lf 828750302635278472) (lf 7084324429206577840156) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 7084346957107568115856) (lf 1153057306105086000) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12839366271999406669852) (lf 8560081961807954444302) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 140203773386943)) (node (node (lf 88521357582479) (lf 8264952087519248678956) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819325083) (lf 8117197971152999383048) (lf 12819325083) (lf 12819325083)) (node (lf 70925010214945) (lf 8191246166121964421146) (lf 70925010214945) (lf 70925010214945)) (lf 3440927))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (node (lf 11745435815) (lf 806229005090111500) (lf 11745435815) (lf 11745435815)) (node (lf 9445602263833815416992) (lf 9445777875628221857800) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7449960495) (lf 8781541981979301953572) (lf 7449960495) (lf 7449960495))) (node (node (lf 97317584773257) (lf 1008923973939626070) (lf 97317584773257) (lf 97317584773257)) (node (lf 11879686309) (lf 891800695136108576) (lf 11879686309) (lf 11879686309)) (node (lf 16443482325) (lf 999876089399083020) (lf 16443482325) (lf 16443482325)) (node (lf 8121131113) (lf 9445777904215524180028) (lf 8121131113) (lf 8121131113))) (node (node (lf 981886983818403986) (lf 1117002669220626460) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 64325524299813) (lf 1071960073394044988) (lf 64325524299813) (lf 64325524299813)) (node (lf 1135028616763703452) (lf 999877188910710798) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70926889590849)) (node (node (lf 1318945) (lf 8486511175887282241582) (lf 1318945) (lf 1318945)) (node (lf 68723839311925) (lf 9445372551661757775880) (lf 68723839311925) (lf 68723839311925)) (node (lf 126459139874978) (lf 6493992592248802672672) (lf 126459139874978) (lf 126459139874978)) (lf 3211569))) (node (node (node (lf 110512261111943) (lf 1008889889079164952) (lf 110512261111943) (lf 110512261111943)) (node (lf 57728185999369) (lf 990890333708189708) (lf 57728185999369) (lf 57728185999369)) (node (lf 963883583378350214) (lf 6493947545257412608012) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7449944113) (lf 9445804912619148918820) (lf 7449944113) (lf 7449944113))) (node (node (lf 14295474323) (lf 8264916047727113371672) (lf 14295474323) (lf 14295474323)) (node (lf 11879702671) (lf 846775147242684452) (lf 11879702671) (lf 11879702671)) (node (lf 6510272597) (lf 6493947546356924235790) (lf 6510272597) (lf 6510272597)) (node (lf 16980598971) (lf 9445804931310846591046) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506840682651) (lf 1008916278297755678) (lf 121506840682651) (lf 121506840682651)) (node (lf 1466519) (lf 122052099571763) (lf 1466519) (lf 1466519)) (node (lf 123710025097375) (lf 6936696432321592819738) (lf 123710025097375) (lf 123710025097375)) (lf 9482770506747171569856)) (node (node (lf 88521357598865) (lf 9150548936441364922432) (lf 88521357598865) (lf 88521357598865)) (node (lf 139101174472861) (lf 720650712538939400) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443547813) (lf 9445525687243228184608) (lf 16443547813) (lf 16443547813)) (lf 3350935))) (node (node (node (lf 1206988891270258698) (lf 774711504548495400) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 128105521160329) (lf 846775145766289422) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695823) (lf 8781370831999322030092) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 1044931877553176624) (lf 2023651) (lf 2023651))) (node (node (lf 10671546503) (lf 9150539907251877609496) (lf 10671546503) (lf 10671546503)) (node (lf 35737416622125) (lf 1112519960850972708) (lf 35737416622125) (lf 35737416622125)) (node (lf 6241869851) (lf 8781370833098833657870) (lf 6241869851) (lf 6241869851)) (node (lf 17249050813) (lf 9445804943405474496604) (lf 17249050813) (lf 17249050813))) (node (node (lf 121508719730829) (lf 1026930677478359080) (lf 121508719730829) (lf 121508719730829)) (node (lf 12416622761) (lf 1071978764487606323) (lf 12416622761) (lf 12416622761)) (node (lf 53332690051105) (lf 6936768489915630878746) (lf 53332690051105) (lf 53332690051105)) (lf 3195149)) (node (node (lf 11208532131) (lf 9150593983432754987092) (lf 11208532131) (lf 11208532131)) (node (lf 12953575611) (lf 792708306576998408) (lf 12953575611) (lf 12953575611)) (node (lf 9076870068535266164902) (lf 1044923081460154400) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260753))))) (node (node (node (node (node (lf 286725) (lf 3178845) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 9150621011627589025888) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 9445525674049088651272) (lf 12819325087) (lf 12819325087)) (node (lf 57731273498665) (lf 8781641058972081029152) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11543904397) (lf 1026913083681701928) (lf 11543904397) (lf 11543904397)) (node (lf 8560118009301034123400) (lf 78073312182286) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6375989319) (lf 738667310071709708) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 8781641067768174051376) (lf 1859795) (lf 1859795))) (node (node (lf 1677910025) (lf 6346436651858344083484) (lf 1677910025) (lf 1677910025)) (node (lf 3288703017) (lf 98418102501424) (lf 3288703017) (lf 3288703017)) (node (lf 16846135515) (lf 738668409583337486) (lf 16846135515) (lf 16846135515)) (lf 9445872513900345000124)) (node (node (lf 18144022421519) (lf 8486511172588747358248) (lf 18144022421519) (lf 18144022421519)) (node (lf 16711688377) (lf 1112519965414375528) (lf 16711688377) (lf 16711688377)) (node (lf 53332689952801) (lf 8781442897289941483546) (lf 53332689952801) (lf 53332689952801)) (lf 3162383))) (node (node (node (lf 1105927) (lf 3359083) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 846775145363636232) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744801) (lf 1044909887320621064) (lf 141300197744801) (lf 141300197744801)) (node (lf 7449960547) (lf 7305757420083579682852) (lf 7449960547) (lf 7449960547))) (node (node (lf 927837191354318991) (lf 954868683783176256) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685025453) (lf 1112516661644951578) (lf 12685025453) (lf 12685025453)) (node (lf 14295916691) (lf 8117414146134136815628) (lf 14295916691) (lf 14295916691)) (node (lf 16443547829) (lf 1044938474622943292) (lf 16443547829) (lf 16443547829))) (node (node (lf 85232590957989897477251082) (lf 6862999529118679597084) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864788446778294416) (lf 103362079621180) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123709890978005) (lf 8117414147233648443406) (lf 123709890978005) (lf 123709890978005)) (lf 9408965512754617893054)) (node (node (lf 87421577519247) (lf 1008916279237279788) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738222026805) (lf 5682236760618164142088) (lf 35738222026805) (lf 35738222026805)) (node (lf 140752589668572) (lf 999883785980477466) (lf 140752589668572) (lf 140752589668572)) (lf 3244321))) (node (node (node (lf 7305658333200028598407) (lf 3441021) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745419399) (lf 1112479277309526028) (lf 11745419399) (lf 11745419399)) (node (lf 1736904) (lf 6493893502061884063756) (lf 1736904) (lf 1736904)) (node (lf 61030076833839) (lf 1071946878650286116) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 792721505079361672) (lf 1117015862554853472) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12684992677) (lf 1112510064977739808) (lf 12684992677) (lf 12684992677)) (node (lf 5839151175) (lf 8560280119092047478796) (lf 5839151175) (lf 5839151175)) (node (lf 9445854497302812360888) (lf 1071965570347958342) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129505521691) (lf 8486529180390187106332) (lf 51129505521691) (lf 51129505521691)) (node (lf 12685058213) (lf 135802974240838) (lf 12685058213) (lf 12685058213)) (node (lf 69825498701855) (lf 8560280120191559106574) (lf 69825498701855) (lf 69825498701855)) (lf 8657838145)) (node (node (lf 53328528793625) (lf 8265006135112823734324) (lf 53328528793625) (lf 53328528793625)) (node (lf 95507501207548606221221916) (lf 7305604282303086018568) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1876195) (lf 8191093047033168429088) (lf 1876195) (lf 1876195)) (lf 3359031))) (node (node (node (lf 900803498022609030) (lf 810733704497758236) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 128104984289447) (lf 1044933529236733964) (lf 128104984289447) (lf 128104984289447)) (node (lf 13490512009) (lf 8191048000041778364428) (lf 13490512009) (lf 13490512009)) (node (lf 8657903665) (lf 8560136023695180660784) (lf 8657903665) (lf 8657903665))) (node (node (lf 98966516727954) (lf 8264952076524132401176) (lf 98966516727954) (lf 98966516727954)) (node (lf 131403519221903) (lf 135800692539428) (lf 131403519221903) (lf 131403519221903)) (node (lf 8120885273) (lf 8191048001141289992206) (lf 8120885273) (lf 8120885273)) (node (lf 2072701) (lf 1044957166320730192) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230797) (lf 7084324435803647606824) (lf 121506572230797) (lf 121506572230797)) (node (lf 2023591) (lf 135805256138832) (lf 2023591) (lf 2023591)) (node (lf 140202699514015) (lf 8560009910810986151962) (lf 140202699514015) (lf 140202699514015)) (lf 3195139)) (node (node (lf 88521223381137) (lf 9150593972437638709312) (lf 88521223381137) (lf 88521223381137)) (node (lf 9298023808194401697948) (lf 9445453616455050592264) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 61029808365639) (lf 8560136014899087638560) (lf 61029808365639) (lf 61029808365639)) (lf 3162439)))) (node (node (node (node (lf 286727) (lf 3342685) (lf 286727) (lf 286727)) (node (lf 55528894308389) (lf 9150621013826612281444) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325151) (lf 8191201120230085984264) (lf 17114325151) (lf 17114325151)) (node (lf 8121032805) (lf 9445732852826087604256) (lf 8121032805) (lf 8121032805))) (node (node (lf 9961448981879698046982) (lf 810742500590780460) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12550791331) (lf 1071934784022142990) (lf 12550791331) (lf 12550791331)) (node (lf 6375989263) (lf 8781388846397831544844) (lf 6375989263) (lf 6375989263)) (node (lf 8389599349) (lf 9445732861622180626480) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805780631) (lf 7895963154052764991516) (lf 10805780631) (lf 10805780631)) (node (lf 97318524526737) (lf 999897535378866224) (lf 97318524526737) (lf 97318524526737)) (node (lf 14967070875) (lf 8781388847497343172622) (lf 14967070875) (lf 14967070875)) (lf 141304358985967)) (node (node (lf 86441664369572614550798358) (lf 8486529186987256873000) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1531963) (lf 5682227753418909384712) (lf 1531963) (lf 1531963)) (node (lf 6510321697) (lf 8117414153830718210074) (lf 6510321697) (lf 6510321697)) (lf 3293455))) (node (node (node (lf 4764803079) (lf 3457393) (lf 4764803079) (lf 4764803079)) (node (lf 1026919682362613922) (lf 1112510063367127048) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 106115288670369) (lf 8560280116893024223240) (lf 106115288670369) (lf 106115288670369)) (node (lf 16913301676) (lf 8560136017098110894116) (lf 16913301676) (lf 16913301676))) (node (node (lf 97316511015053) (lf 1116998270368809024) (lf 97316511015053) (lf 97316511015053)) (node (lf 11611185293) (lf 1112479278651703328) (lf 11611185293) (lf 11611185293)) (node (lf 981902380739747986) (lf 891789697402585100) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1040503) (lf 8560280145480326545468) (lf 1040503) (lf 1040503))) (node (node (lf 120407194837147) (lf 7084387479601361141788) (lf 120407194837147) (lf 120407194837147)) (node (lf 417827) (lf 999902483382517820) (lf 417827) (lf 417827)) (node (lf 139103322218709) (lf 9445579720543152078862) (lf 139103322218709) (lf 139103322218709)) (lf 70927023841345)) (node (node (lf 122606218043535) (lf 8486511174787770613804) (lf 122606218043535) (lf 122606218043535)) (node (lf 33539064504365) (lf 6936615357632695353352) (lf 33539064504365) (lf 33539064504365)) (node (lf 140752589652128) (lf 8191345245313766752282) (lf 140752589652128) (lf 140752589652128)) (lf 3227941))) (node (node (node (lf 1188972292462395396) (lf 92368640958504) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 57727112241189) (lf 1112485874379390988) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 8117206980551277395980) (lf 1630279) (lf 1630279)) (node (lf 139654017630414) (lf 8781641061171104284708) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1237139) (lf 1135043455203901560) (lf 1237139) (lf 1237139)) (node (lf 61026184060943) (lf 1112516662047604768) (lf 61026184060943) (lf 61026184060943)) (node (lf 122609976631495) (lf 8781650055176219508748) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056315) (lf 8781641079862801956934) (lf 2056315) (lf 2056315))) (node (node (lf 33537319477261) (lf 8264898036627138740254) (lf 33537319477261) (lf 33537319477261)) (node (lf 1515699) (lf 1112516664597741638) (lf 1515699) (lf 1515699)) (node (lf 105785658228184424664121374) (lf 8781650056275731136526) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358969569)) (node (node (lf 10625756950164884652056) (lf 9298167921729048674362) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557187765) (lf 8559982879317617229832) (lf 106115557187765) (lf 106115557187765)) (node (lf 1908965) (lf 6936768493214165762080) (lf 1908965) (lf 1908965)) (lf 3522871))) (node (node (node (lf 106507) (lf 1008892088102420508) (lf 106507) (lf 106507)) (node (lf 128104984289445) (lf 1112519959240359948) (lf 128104984289445) (lf 128104984289445)) (node (lf 647235) (lf 6493974566855176880140) (lf 647235) (lf 647235)) (node (lf 1657395038999347248) (lf 8117459201921619902512) (lf 1657395038999347248) (lf 1657395038999347248))) (node (node (lf 116560313417880) (lf 8265006119719660945432) (lf 116560313417880) (lf 116560313417880)) (node (lf 16040583343) (lf 1044925280483172388) (lf 16040583343) (lf 16040583343)) (node (lf 8120967193) (lf 6493974567954688507918) (lf 8120967193) (lf 8120967193)) (node (lf 14020102025499227619388) (lf 1153049056546455632) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14832378013) (lf 8264925063722461151272) (lf 14832378013) (lf 14832378013)) (node (lf 4362543157) (lf 135805658841168) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918371161129118) (lf 6936714446720102334490) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3178761)) (node (node (lf 7084274890716363292816) (lf 1008923977697722454) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1564735) (lf 738665111048454152) (lf 1564735) (lf 1564735)) (node (lf 131407277777095) (lf 8117459193125526880288) (lf 131407277777095) (lf 131407277777095)) (lf 3293511)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 806222407751811080) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 70922862567473) (lf 891787498379329544) (lf 70922862567473) (lf 70922862567473)) (node (lf 13282196222757368004648) (lf 6936768495413189017636) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 81605370723245044522893318) (lf 1116987275252531244) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12483657890) (lf 1112479278249050138) (lf 12483657890) (lf 12483657890)) (node (lf 13893165199) (lf 792710505600253964) (lf 13893165199) (lf 13893165199)) (node (lf 16980582645) (lf 891816085681651772) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416458905) (lf 9150341751067296202780) (lf 12416458905) (lf 12416458905)) (node (lf 97318390276241) (lf 1071953475719815216) (lf 97318390276241) (lf 97318390276241)) (node (lf 1810525) (lf 792711605111881742) (lf 1810525) (lf 1810525)) (lf 141304358887615)) (node (node (lf 88521357615247) (lf 9372080988917983051816) (lf 88521357615247) (lf 88521357615247)) (node (lf 12685107355) (lf 6936606350433440595976) (lf 12685107355) (lf 12685107355)) (node (lf 8657838161) (lf 9445579727140221845530) (lf 8657838161) (lf 8657838161)) (lf 3195163))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 6912548903) (lf 1071955126732570632) (lf 6912548903) (lf 6912548903)) (node (lf 7121298999747529801888) (lf 8781650052977196253192) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1957999) (lf 8117459195324550135844) (lf 1957999) (lf 1957999))) (node (node (lf 88520417976457) (lf 117661167124566) (lf 88520417976457) (lf 88520417976457)) (node (lf 1417357) (lf 1112492472791433248) (lf 1417357) (lf 1417357)) (node (lf 14832804051) (lf 8781541968785162420236) (lf 14832804051) (lf 14832804051)) (node (lf 2089207) (lf 8781650081564498575420) (lf 2089207) (lf 2089207))) (node (node (lf 837756402579759250) (lf 9298023790048298139676) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466531) (lf 1112516663926652988) (lf 1466531) (lf 1466531)) (node (lf 1135030266232520916) (lf 8560181040999756775438) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 8658083937)) (node (node (lf 8191210140627843104910) (lf 9372062976718496792620) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570860077) (lf 8190993954647226564616) (lf 68723570860077) (lf 68723570860077)) (node (lf 15504023779) (lf 8781650062872800903194) (lf 15504023779) (lf 15504023779)) (lf 3440943))) (node (node (node (lf 84122371432583) (lf 810731505474502680) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999397) (lf 1112497969007476748) (lf 57728185999397) (lf 57728185999397)) (node (lf 127008023060679) (lf 9445372553860781031436) (lf 127008023060679) (lf 127008023060679)) (node (lf 1144045712428351662) (lf 9445732855025110859812) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14161207443) (lf 9150287705672744402968) (lf 14161207443) (lf 14161207443)) (node (lf 91277957943850287122137102) (lf 806241101328810020) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1108003719927611542) (lf 9445804899425009385484) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8255266875) (lf 9445732873716808532038) (lf 8255266875) (lf 8255266875))) (node (node (lf 10805813403) (lf 900818892124225566) (lf 10805813403) (lf 10805813403)) (node (lf 2023609) (lf 1153057307581481030) (lf 2023609) (lf 2023609)) (node (lf 123710025162959) (lf 9445804900524521013262) (lf 123710025162959) (lf 123710025162959)) (lf 141303956119745)) (node (node (lf 88521357631641) (lf 8486457142587358347328) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100906021021) (lf 6493974564656153624584) (lf 139100906021021) (lf 139100906021021)) (node (lf 2007269) (lf 8191147090228696973344) (lf 2007269) (lf 2007269)) (lf 3522875))) (node (node (node (lf 24740957888517) (lf 963857191340261406) (lf 24740957888517) (lf 24740957888517)) (node (lf 101716705222793) (lf 1112479277443743758) (lf 101716705222793) (lf 101716705222793)) (node (lf 12175328519692063621130) (lf 8117288045344570212364) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2007251) (lf 9445624775231123537968) (lf 2007251) (lf 2007251))) (node (node (lf 14429659287) (lf 1117002668952191000) (lf 14429659287) (lf 14429659287)) (node (lf 8781505959783715618958) (lf 1071946878650048548) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1794139) (lf 8117288046444081840142) (lf 1794139) (lf 1794139)) (node (lf 17249050869) (lf 9445732885811436437596) (lf 17249050869) (lf 17249050869))) (node (node (lf 12684861581) (lf 8265006128515753967656) (lf 12684861581) (lf 12684861581)) (node (lf 3825541145) (lf 1071977664975962163) (lf 3825541145) (lf 3825541145)) (node (lf 6510338141) (lf 8191093043734633545754) (lf 6510338141) (lf 6510338141)) (lf 3293449)) (node (node (lf 8265006124671624741008) (lf 1117019164847833190) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4228341791) (lf 8781388844198808289288) (lf 4228341791) (lf 4228341791)) (node (lf 9076870068535266394310) (lf 9445624766435030515744) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178833)))) (node (node (node (node (lf 10872832134) (lf 3309923) (lf 10872832134) (lf 10872832134)) (node (lf 99517145063587) (lf 1112477078017802248) (lf 99517145063587) (lf 99517145063587)) (node (lf 96718788228421268288176160) (lf 8781541966586139164680) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 136904835899593) (lf 8191147092427720228900) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 113811198713999) (lf 1008905282241953844) (lf 113811198713999) (lf 113811198713999)) (node (lf 26941055082509) (lf 1112497969947000858) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978770998018190) (lf 8781442889593360089100) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549861) (lf 8781541995173441486908) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269787) (lf 8486276978811053899804) (lf 1269787) (lf 1269787)) (node (lf 864788446912544936) (lf 891816092325429308) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 105181121531399715726983196) (lf 8781442890692871716878) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 9445881521099734106334)) (node (node (lf 122606352326807) (lf 7084387488397454164012) (lf 122606352326807) (lf 122606352326807)) (node (lf 16845889723) (lf 8190984947447971807240) (lf 16845889723) (lf 16845889723)) (node (lf 141302345490653) (lf 8560181047596826542106) (lf 141302345490653) (lf 141302345490653)) (lf 3490079))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 11342766215) (lf 1112473779751305228) (lf 11342766215) (lf 11342766215)) (node (lf 581699) (lf 9445804897225986129928) (lf 581699) (lf 581699)) (node (lf 8523735143) (lf 9445624768634053771300) (lf 8523735143) (lf 8523735143))) (node (node (lf 720655664502898824) (lf 1035945571703898198) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 103915728511117) (lf 1112497970349654048) (lf 103915728511117) (lf 103915728511117)) (node (lf 1810645) (lf 1044912086343876620) (lf 1810645) (lf 1810645)) (node (lf 8658034793) (lf 9445804925813288452156) (lf 8658034793) (lf 8658034793))) (node (node (lf 981886983952621714) (lf 8265105201110486532124) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11363716799950966136882) (lf 1112519962461585468) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1135030266232471708) (lf 1044913185855504398) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8658067553)) (node (node (lf 18144022470681) (lf 7084387492795500675124) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738221912093) (lf 5903651732698609958920) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876069) (lf 6936714450018637217824) (lf 1876069) (lf 1876069)) (lf 3309873))) (node (node (node (lf 110511187435657) (lf 1116976280136253464) (lf 110511187435657) (lf 110511187435657)) (node (lf 89464347826477860678582308) (lf 1112510063635562508) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1035941177416278150) (lf 6936669403027247153164) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8657952849) (lf 7305757426680649449520) (lf 8657952849) (lf 8657952849))) (node (node (lf 14295670931) (lf 7084360455804573614104) (lf 14295670931) (lf 14295670931)) (node (lf 16040468655) (lf 891811143516471332) (lf 16040468655) (lf 16040468655)) (node (lf 8120885333) (lf 6936669404126758780942) (lf 8120885333) (lf 8120885333)) (node (lf 17114816731) (lf 999920069864292432) (lf 17114816731) (lf 17114816731))) (node (node (lf 10537361549) (lf 8486511167091189219358) (lf 10537361549) (lf 10537361549)) (node (lf 1564839) (lf 122057803939920) (lf 1564839) (lf 1564839)) (node (lf 122610245099679) (lf 7305631313796454940698) (lf 122610245099679) (lf 122610245099679)) (lf 1157564759124213952)) (node (node (lf 123705863954585) (lf 9298122889031309770816) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100905971885) (lf 8117288043145546956808) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892455) (lf 7305757417884556427296) (lf 1892455) (lf 1892455)) (lf 3375425))) (node (node (node (lf 9887652997285959254020) (lf 837761899331797032) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 6789194545579406164104) (lf 891811142040076302) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465223) (lf 9445453618654073847820) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 1071953475720052784) (lf 2023603) (lf 2023603))) (node (node (lf 14429708439) (lf 8265105198911463276568) (lf 14429708439) (lf 14429708439)) (node (lf 35737416622121) (lf 846775148047990832) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376087579) (lf 9445453619753585475598) (lf 6376087579) (lf 6376087579)) (node (lf 141304224522429) (lf 8781695136252470034526) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8117414157133615939724) (lf 1035937876733116456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12416622745) (lf 1112519964743286878) (lf 12416622745) (lf 12416622745)) (node (lf 6510338129) (lf 7305703371390492999706) (lf 6510338129) (lf 6510338129)) (lf 3244301)) (node (node (lf 1351843) (lf 8486511197877514797142) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 8117360100739585015816) (lf 12953575599) (lf 12953575599)) (node (lf 9076870067985174806694) (lf 1071944679627030560) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p40663 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f943e7479790821e5a3d4d0390f5141ee1578fdea0df41bc0a681531ac141be6fc81451b493dce3d49039009920267b988089bc7143c0d5906e994f363c6388c5f028e329a6c7cde3028605446c74de39bc6052c6ae507984b6014a83bc77120eb21043be50738042410282fc02f20bd3c4619a8f10a0e313ac291506f827241b600c80a29f8f065c7ec49978dbe1c8a4cac0211f8d1cce4ca898b0e66265a835c2ed06d50e161c29027023941a609a847aa0cf00d403247178e2e0bd432a50658ee2013282ac40120aa06e21d1c335080e0e8a831c02f20c30084828505f8042413a82dd05b029e05140a98c64a0bb0bc4787505ba0b605540a68c58a0b731dc0a48d62a0b31a042fd8656a0af0cd41d1505586aa10da26bc6bb09ad414e19d80eaa0a31df44208771209f0424026504d9d463f560a58fd51b19412e0ff8296a0930d14115504782ba3f62822c4a30d19410e138811900c9410612d8f2e906720cc338503f82be03440765013803608b240ec2f120251e7e40e879ea07b0514631503b88d63e7281cc82b0ee940de2c7851ca06b166c0e950338212014a818c185205f160c816c109039d40ae28e90299fc61fe23b9c1ab1fa9015641b877300a7015400080529ff31df420a814f1ff1409e1b08436a04b12fc22650238b0626927fcc8410f4a3fe2810c7811fca07527bec6bb1ef9407e46f83b311d540760ff822ea037081400f47958f2a20fc3d15019806a02ac052501785e219527c8c5031f211eae3ee87aa9ef71aec7bd4fbb83463eea80ac41503a5404e14c801b015140468078ec7091a3b0a807c48309023b52806c1791fcd402e286847aa0130414074413b8a1e04ea803c20505313eee2d18fbaa00b1c5432a50038b423d62800c6a10d193ffe281847a9ffb00740734ffb855e3d8a7fcc583021207527fbc1590109074608281d09feb0e1421b4ff38af614827f8c11906d53fbe08a80669fdb12c42914feb8a1e04fa3c2c7dd0f093fa608a80e89fcf0abc0454fe590561ea27f1c84110113f8601a80c68adf140c38a859f0add3f7e1788f629fbb00d405580a29fb717542244fd981a23d827ebc0350162028a7eac0d11fa7143c09c4fd182e602127e7c02100f53f3635d86b70ae53f2e0ff801e9f9317bc3294fc780f21dec3be883f10821e543b88125001a013a7e2c0b51f870b9c0524fc183463ea27dfc021009d3ef61cb813a8f3320ac3cc4fbb8e2a15ba7dcc03b08ce117a7dbc1ff04593ed6213843306d53ece19c8337003d3ec612882129f5f162c2cc8e029f5b046c0334fab8bde119422f4fa985e202a27d3c2f101491efe40c87be9f4b068c2b54fa38ffe203c25084710a393e867d08fa30afe162c77b4fa39f423b942bb8eea9f4316042cb858d1dbd3e7e789836b08be118411d8493003e12ac26a4f9d897e111a7cdc19d03420daa2b8c389023915b62b884790ad93e6607d84d48f8f1adc20487c68e471adc3914f97809a1e1e3c3883f0edd3e56637814b1ba93e4e1aa835103753e462d0853a9f1f01ec7c6c4a11f171e143ee87fe879f0f3c07346238d6a188a7c4c07b1f0f1dfc0278f85906e1dca796c6b51e591f863f0833e9f070e347964f81867e1f8420e4f7f89fe063409241eb83d610e2480cf170ef5188e31189009efb03fc7bdc4a309ad3de63f588370f153dde408883f0fed1f1641e87c48fab212c3ea4f2382962efa0dbc1b7067d20c635a838b10611ece2f5868c8d071a0c383440d881a194a12fc25f069a3c8c3d9433f86560cfa41dc6b70db21c7a3f1c7e3107a20ea41cce211c5e0a8464647c38d3e1c1a0dbc7c3107106ce0d98361036d3dd63be8f7390821e927b8c6a30e0d3dbe6d88cc7028638127b6c6b50d3a0e043634f6b8b6e17ea3f0c7e10f8721143e147c78dc21c8a3b6c76d0f8e0d32418c6970d8d20be418882e9ed3040c1b54f67866a1adc370868c86930ccc1a44f658da60e4619683909ec707fc1494f618a1204e27afc6bb01ee128c26a49798d6a1a6447e48fb8d6a23ea4b9c6b9048a16ec2fc443d92f225d426f8972887310f41a884389ebb0e2408e836505093d6e1a8835f05093d660b784bf0a713d5e0cd8f5581a204e27a9c16b01093d460718084904b10c4212836a8ed71dac4124f4f8592021a481c17901091b361c386cc85af0b5c1a687b7107a1f2a480c38b0d9923fe07b811c851309042fe428385060d4c14448fd87161b2a47cc8f911fa240426e890291f70e3436548f989d223fc26f88fa89d3138c27488f89e9b09242db85f89e971a6436247bd8efa21043de4f4981460294034806701fe102c1c48f129e8f0b7c3294f458f022036415880c9e87008c12c804e9e8308143464f3f822a039a3d8c8190f613cf6285868c9e770e540cc81369e7300cc79bc2cf01253cd6287847a9e6708ec1404f15804a3c5403dc06f00f53cc61288f2f805e013a796c6970d91024e03880929e570b740524f2984f601a2793c38905013c9642288328fcf20fc3f34f2390961f1a790c03301253c7e2f189a89e3b1dec78dc83f0f0d3c66089836a9e2f20fc3ca4f15842e1dfc3d7c8370f5d3c4e35c824106d53c4620486e107453c3e24e80a89e1b190411c82d49327180c30889929e1709042fc4f0981ee1352133c27904ce0daa783c36f074e107210ec21d003d) (ReplayFast.packedGroup 6 0x4a28aec4f90a393c6608d8f18a22b13e488a420984121d928adc78500f1455e2e88630a283329414d81412282455c7148025053e398416f9133052a18cc36e914522b60c8c18f80bd0496302c7ad9057026211ec24a80791d2e1dfc7c28f2ea2b71b74211843520ae05743835157853644e28a0cca505363aa48a091571c520a7c73080bd22663a9c8ac91531d2d456624885e3226d455e248829b0282176c224897903fe0b341168061229914d614d8534a2830a6c8a0913322a6119c897915581c6111a8a9cea7194a050475491531c52009460590cd005209647c351538922176c2248467229a45461668978a29f101482b514d981620cc866514b8a9a452640b87eca28f04c428885131e820a5a8a2c5d70c6a1a842265141a2823a5a8a1c5db03fe11340728230a28332947548491053644cc75385e3028244e471480250066115489fc7e9227b41d403c513b8d421c1a89cc5db0c6144de0198c0b04b23efc22a91358fce1dba899c5cf0c6114d62ed86350a6a1132898c27500c944be233803b00cd15a638a8568a25b1b8c1d1512b86d644a607c80fd003d449e78d8090a24b1e643c68090a24700a46055121816e3d4a88fc5ef08b5447624c8f34a23713dc27c847b223312647525117859a024a88ac5770a39444e258844ca223111c0338f5f08b9443e0118251009d08a607486a704520dfc1a4510d89921dbc3f38452a21713f427c8d8d10063a92884c0bb2209441e2588446a20b0aa4043510380523cda880c14b00f943fe2d381f08b8b08042e250fd886a02f40fb50fb9b1a43e60ab8f54a1ef194c2ef8454a1eb11e416e80a683fb07f400f50f3859a42e2878c4fd024d43be25d868ca1db169c0fc50eb886a0c92426c7d7109943a60ab8fba8bbb172c2ee868ca1cf1c543af50e58aee1482871c1131079438601d846700d1436678b84fd21b2049286fc4f721bb12c428e50db9e2e13f409490d9802a1f2a86bc5e308a94356125804ea1a709b403250d189ee13f4867cf551b194276211909ca19b302c865c02100f1432638a864ea18f045403250c588ca3e727e4c4951f91430e0148090a183043c08b836aa0b3125422e45c58b8a17ac2de482f816a0b9c24e80a6869b20bc1a6501780520132808c0290125403e24b80411f4d3f1e24b804101513eee06880e89f57141428385cb0d193dfe0198f498992114a783c49909263aa474b8de3859e3c82425c18d0e1a21160068090908317bc22f483f80821f7241ec26504ee0daa41bc03308a520d624b8041014520ce014877b1e36024a415c49d1039097e010825e905300d47a448278cf6416238bc49d0e2d207e24e8fba8e1b01cc7bf44e989de13a22f4c6b10bd1133635984cc8d871ab436146af8d5e1c32095c0730255048e0398122825301cc094412780e6049a228c43f08a1115621f8454824b01cc092409580e20252047c071011d025e0388096812301c40484453887e114a40cc3f11e0d01e6037807880fb01bc03e407f80de01fa408c1571f8d1f963f29010900b127480b48038936378a3f2c47f201d1f7624a8faa8adf12642b747d78fca1f5a3d0c7e50f4119c641e86708f2720f43c940cd907a03323e4c7dd0f911f6e3ee87da8f371f743cd47918fba1e4223bc84108ed005e42080168f5b21043d647f5908a20ca314c84b0c511ed642587b48b6b20642da437990320de23ecc8190fb11fce41588048ed320dc3b447eb906e200a3e9c8370fd51f2e41f87ca8ecb20fc3b247d1907e2042338c8350ce118a641386288f9b20a431445b5903e16d223bc7f508ed1f2e3f9847686f31f441bc47c98fa60de21a6c7cd06991e4e3e5834c8ecf1f241a640cd8f26033200bc767002d1da63b480168ecb1d9400b4f21891601c47904f838d6a3e0a7ccc4ab1f313dae35c8f6a9e971ad47a546cd8d6a1b3247ec6b511f93d3635c8f4c85131ae4144471f8d6e1c7a393c6b70e4d1c8635b87208d971ad436546c78d6a1b1a362c6b50d891c9635b87248d931ad436445fb8d7217ea2ffc6b90bfd17de35c85f69e171ae478545f98d7217e22fec6b90bf93c2635d8f0889a71aec26944db8d76136a26ac6bb09a9136635d84d885e71274179497985623d8a310c62112f142fe05a90bd8082125c79548179056205a85dc01d051a04f285cc2a51ec541961a280e68efb01ec3be884120c942de25e85dd089942d624a847aa0fb141c83e50b3832a0daa858c5b9003d42be13b8064862302d408a906704ee09947cd831103dd42b62358ea6a15711e429c50a985c20daa2e9c5c30ba61a32853c46d0891429615282dd1ec53e9624d85030b423e92851c49d21430b9c3294fc3893a3f0a188cf9b016a108c188836b007a028284fc16f022a07e2847c115211d42762179094a1371b7414b509980e21dc43c4804d012204140c081f0a12b00dc84a509788da3e727e8c0b71fa1425601c836aa11f423c074425f9f7e01341bb825ea1270d343e5883d0f6e0b52848c5032005423e00c8064a11b138402647798fba1de2845c15d1ec1422613d806ca10f0b7c1495085805e3efa841c1090b1e0752840c02f209d3c961a686711e4a1f22139c27306d50bce01f82f3014941fe0d3836aa0fb1414346503d8b064052808d011090e12247745039a072053c81e503998ea05246b047cf869a)) (q (ReplayFast.packedGroup 6 0x1dc43b790751e364334790809102960b340c08d8d21f211e432951cfa2c21e1c02551cd8a0614247528d8d232b123c8ca51cb87021b228e4c0d3095d471e06091c58506220a87bc0291f7e1dc43b790751e3643da8e1c01d045947068a88092a37f2c8c7ce5103853e09448819084a37b3c6c8ddd1511e4146e624585e322a246de22a8f899ef23c82591cf8908ca2c8a7e5c0d11f9546d62e290f4a3670ac411651b1853e09448d7cfcf20ee3efa8d6c2cd23530aac14951a78ba24462826c00f1e292c9e379868c96473a9c7c48ca518160084037811316462c9c8268497008242fc730825b234e3a8c8d68e29053e3f3c3c1877f0f021efc3d88f85101a013c029800f005600b4082810d0426085c19d8695067e03bc07387c1096203443b691a91b1a02a427e814b059a26541fa830aa35b3a9c730865d2357465c75451a98346065c7528d8d029644528d3cb25165246968d19024a343065c054504d9f123a9c6528c0b00423494014904d1c52096402787710ede41d478d90f71cc20a7c7e750f7a1ee3aa424a8c0b234a3a8c7e790cd053646340a585c70bae363416f829520d246828d2c4951f9e2c94594918d2347171c2eb9168a1ef302c01481130922458404980911cc20b340c082ab05260a5400e8205228a43dc75191a1964a2ca4866814b1b1a43e41d0919f8a221a3287bc181164a2ca47b0907d1b1a11ec0c684931d49413660580290042044c2ed844d21ee3aa424a91191cc2096c02787710ede41d478d91512022023c24781811f9e4334752904d0536467631a852b08f543de2ed802909224544808878b1f0a3efc125825b1cc20af47db4f89994a43dc7c48d24a33741dc03d4267816a20bc17382f3034206747cd8267085e0c928cbc2f112f143d6316870122d143460cb90f89f13302c74b802f00422c9459491971c5211b42e790d11d521274316847b231a1b6c87a8e6104a23e2287ac49d016a20bc17381a10346067432a826721d61c8a868c5cf004212248128ea321ea398414f90d0a1eb02d48c6919b0ef601fc0a58d8d032e43d487c519b816a3c5c88550d1804201ec88990d0a0e7440c8395199893a02d441782e705e6068c0cb86530caa17ec36f86870a29442e089910b05560b7414a8293071e006c0508181032e36340a58126a32f2c9459485db089a11b48cb8ea9093a171423d862d230b12948c2519798163a5c24491531d46176c22684b121a245368c68fcea1a300bc01081130ef61dfc3c087e71f0a2034229804d0992139475281a31faa434428e5119857a18c287bd0f71949440e83b8fcea1ef3a5c2458c0b005e45348818ea908da173c8c68fcf0ef63c6c3f38f2108a60b34264911921ed46560c68090a207122c60591591d4e464c730829f1f9e3c748815193855644ca8c6c29b0c6145367148e970916302c017811322a63a8c8a89011229a1e2c0a587d31b1a114c2648ea503363f528a9c5db2049044e8a99121022545be15b80868f9b12747ee46718892111c23d85c70bae12940edc50d0d19075e33887cc8227454c5928b29228645bc23381131a4a464c0eb4113a2a645bc23384490b9e3a9c2eb85c70b7e111c65291431c5200940ed8141164a2ca48c68495022611ec73084a504a61a3403f850d0a261dec78a8ea51b1a3c5c009870ca31b454c23384490b9e3a9c754917f0cba39828b7d14322a62c94594918d1a4a00d48c98e6103ae45bc754849d05e245ca0ebc0b1006a112403380690b9e075c08d80a105d20a028b7d15308d645ba8c9c0b1006a0b748c380a0a31b3a5c65291431c5200948c68ea9091600cc0ed814100fe1dec78d8f21059a1f9c22a84530bbe132475291918932194a8a1c2b12285463665281db0282463473082cf00fe463e78e8f20a31b00cc2458ca503b6050415591331d4e178c22a918b8fd241d403f5189804a38a28c3c0b1006a075c0d0819d230720f40324f9f8df618b238ec46705cb176c2244113892a02f401d8467225e111c034845d0236044c7af8f9f0e3a0b9432a517f817a0454897515382d6302c5928b29194a454c15582b11cc238a48bf8e972306125c020917305e23aa432e8ea70bdb11942e7847b08be1174222862d0bda128c8c2c6db2001460e6058ca503b6050401091530556398403f877f1f0a0ac471482511a4a4606014804ea2ff076c0a0802100fe1dfc7c2917d84a242128bdc6e70c5945e62ed844ca1ef122c605802f21ed45de78e807ea2eb1d8c3b086d90e4d45ce05281d9015145c620486e10e4d45b62db85f8a2d71d24383515383b6450c8b591531cc245b46928497008211ec8b982f11d5245c43185173852a02a4098912ca2e3173c8b7c65d1d4d45b66058e611c52094404680c110fa44cc1415153a2d6450c7148c0b194a00840ed814100fe1e0c3d890bf1a4a454c84381fb22ca18c28a9d16b2266454a8b5d1431c52302c652802103b6050474b802f22d639841288f879f0e01fa8b5ce97228638a48998ea722d607ec149908705ba3aa48ac8d24a2d744cc605802103b6050403f87830f6245948535169a0fa11ea8b3c0a3007a0daa8b2c5bf0b9e085c12c8ea6a2c71b9c29141db82d6076a8b0c491220545062df863083b745046928ca505364584714829f1cc202d416e8293003602840ed8322a2c30a6c8a1515f89fa) (q (ReplayFast.packedGroup 6 0x46e60c284ff0249446e4b98462a1af00f401f836aa19b144c28885dd089941fe24490d6a0c306a483f4573857a08ca29acca50226378429a8ea302a243342b98001004a38a417285db0e3a4544235844d1d2e3a9c2588f210b1e46e43c48ea91fc6446c28e4573a19a32940898de10a6a3a8c0a880790f02203483085731d2e486e0898de10b1e111c25891150a3a3a9427b90ad892611ea2b9d0610ae645647535061822637847518151215a418474b50ad8ae642b23cac4fd030604943ca81cea19b14d475181131bc232940a88c0b219a008490cc02920a140760688b2516520e741d081ff003e425408c8271068a407407584bb0bb9485e27e8183224a04922b9c0330916044c6f08ea302a2481c03c8d8d0ef63c6c3f380912412114c22a81811d4a13142f1850f1d5212642b9856b0e2a16ba90ad0772101484e0c58583241248460e7920f9fca1e32906c76f1e3648227ddc1631f75482e022836aa413123c0c58090a40f00cc24581830286480e0488f1d00f114d67ce8ca5240614d2260c701098214f2901d2030226378483092058286363428480d123fe3d52901c14120c1433e591868c8a6b14d474b803309162c9459484bf204a433c2e385d70f1641f43e9853d08a61bcc26291fba3921a3288cc5db223147e600e82928a6b050474b8ca523f214d48fd877120ea01fc900c29b226547e601291531c5114d66528e971d4e47e43bd8534a31309647974535828201f403c8535231147fe23384bf01d203b407a91fd86fe0472891c109202d41862339123022637842338c0b20c243328fdc46b239a008460551cd8226378423590811815433e0898de1239a02440c08183219d47e6019848b0226378478d87e7012211540c1818b0bc6363475291f7a23a3aa28f9c293052e08f420282f69083125442044f1815a3d4a089c11309e247cc04551f5816e02128f9c2b709e147c615b808a8f0f1e1c02751ef853e01ea064c01d0192034414c8d8d071e13f40a58128964708142de44f189e22c8c8ac51cb8d3a472a8eed1dd1e41422605e9088964713c42358b2289e32c8c08a84f08ce313248ef44f1964619c4058803509e2019a8f6c2d9052519c63388d249e0f0344073821f003d1c3607386a901d10e8e36e83a28ce32c8c08a8ca509e20b947148025164611242eb85bf1d4e044c5928b291f3a3a8c8f68e61053e094c03d8f150f061dec00987b11e363c5c10d833b01ce03446c6814b0e1a3a947838670a3db02f4036806704ee00641a480e6a3d7068c24d8fd6a1ef132488a90f723bd4786058849d05e63e6c7eb44f19646478473084f11d4e400c8f4c0b123cf00d47d3c49d1f4d47962d2853aa3c70df41a451e1964613c40898b2516520c427e2c49d1f89477e24485e308a147763c491dba0ea01ea8eac0e701d246763548348a15f18cc23d86e709ee148a7eac6fb0c651fce22a82cd0bbe194a278cd25164632942338e97091600cc27887f3215e39847ea8e29004a0a7c03d877b1e361f9c0498455059a0b3c2ef86531d513f5675180330916044c2ed91511e421e243c590750fa6114c2648ea5231a3f5403e50af8fe632942788ea31646119c74b8d251d4e044c87d8e29004a04548578ea9233a47543bd880700fe052c6c680d1223644740748ea50962110c2bb862d23b31b9c28d51d59a4a00cc24591d4a15f2c8c2338e970066122c2f184550fd241d408a8ca521f638a40128ea3022642bc03f814b1b1a0aac06880e9088618c28eac7e708aa177c7a3519d8536463484382df0406475287dc0bd0bb60af4136822d0036431a3f9cca51a4a2c8c2338e970066122c75387f31c52009487d8e61053e01ec8ce877b1d4a1f9c7a450fb9d4e2c8c23384f11d4611e46928e970066122c8ec911b09323a94264857708a61fb440b854d0302063487d51d9994a2c8c23387f31c5200946928e970066122c0898ea9093e178c22a87e920ea42bc7ea807ea15f2c8c08a80bd02260a6c8a290af08864632857c0ef01d20d2400c90aea1ef1f4c40547f39d2e1fcc6924fd582963f540cd8d8c89e32c8c2338b25165213c473091a51d4e11e48ce90f70b4a199c755519d8932400e32e8ea88fe700cc245915123723c84754878b09321f4c7a48ea489e32c8c23384f10fe6110c155919c8fe72c9459491a3089913c65918d251d2e00cc245847909e2400c24f44f188f23a5c7538113164a2ca424c8ea50992114c3f687f321ee13c4258844d0a7a04542e385d70de603a4069868ca1ef3a5c75284c91d4e044c29d85390e021bec25b86c51d56134c35f8581140113c62ba85a509e21afc7554b239646456487b51bf85da02a28dac77f1f0a42128b2c5d12369442e2e79024a1ef43dc5918c0b194a46fc8858c0b1d4e398412d82e51c520a7c7e787830efe1ec47c29164a3af0bc414c516585ca38a40108fbf001e4594224510ba17e442a8ccc4771025442e7518ea71d2e00bc8858ea9093a466423d510b816a12242f184550fd21e5c88551d59ed6194a87bcb2322b243da8e9c513074204f289bc48f202143de59190f70182302c7538e6104b60b948e250f79d4e302c6528b231a4a46fc1728e2904b244dc87b8e96a3a30aac31850f7a1ee302a89bcea3226e45662e78448a26f122c60580291d4e0b94714825922b244dc8428ea90bbe) (ReplayFast.packedGroup 6 0x25740648113181602ac88841138192057c6c681131bc22c94752818502f23a8c2be84fd0212073c3d287a70f2e3e14092800524b9498e3738634a47b1b7482b4e97964a3a9474b84870192057c6c681131bc206140bc8ea30afa13f4264923ca4a3008c9025245815645ba90ec6bf13cd47f61258320a3ef42a4594c1af01452c964ae849b01922c9459482b722b311ec7b9ce290c613a9e2db868c9c53143428592529a4b00cc245809092bb34940648b25165238a47528ea7181625740af80d124a23a8c27c8f731d2e00ec233801f0892111c2dc86a5097648724aec1131bc238a47528d251d4e302c2c1818b1b1a06cc27f8f731d2e119c10385a912b93dce0898de10b06062c24780330992153440d8ea98f224822753c1131cc23782114c0d1207e08a40454e61821247f2714cd2501923dcc7538d8d02be0344287808b1c5200ec9314e299ee634947538d8d1c52398474b803323ee1e2c3e9911d1d5249148ac52519f3a12fc0bc925112053a9e5928b291d4e3a5c01d84670926117c22e8449088e16dc26790378d4a402c3464ea7822637840c18033091602443c4878b0f1a3f8c3e98fe524ce3a9c2358f9d088e3a8c25884fd206d499e0898de1164a2ca483f84531d5212648d28ea309fa163c915851c9ee7044c6928e2901920314042890302be3a8c6c681131bc2060c60580291ee538a60648e29239b057c7e54e29819232946c681131bc2302c0c192691c523a5c2328f9d088e042475184b109fa163c0e788090a3938a601481131bc2060c24590c30f163e149338f9d204a47342ea80231c5149a66058029022637840c18b25165249a424991a51d463dce2c781090f2a073c0028f72a4d3302c01481131bc2060c74b848b21861e2c7c2909724cf3a8c90b8005210149961678094a3ef00cc79b91f6a4c742ec00f4829892e00ec22f882908b93cde2488f36a4c30dc4361525f8bf2118a92ec00d00991c8637084090e414936203813ca22300d4233849722214916235924ca2b3349474b80331d52491473082cf1e421e2c3e991592499496e929925987421b92922c0c90172491404352578f52073a92ac5130a22494e2e385d70d19493683f8ea6a49340749048791101d491615480c8a4671374229521b8306430a909c0af220947f601492129f970aa40454ca581724412064c1131bc232948fe80c91f9605441038ea29f9747f40648467194a48cc7518fcb004a01e43c0880d243548ce8fe80c9040f119c7ce40c9994a3f2c10391fd022637840648141028605446c68ea301a2400a918c035016642a441e9248a00712fc81280e901da1a9c08c83488a6b13242a640c9994a3f2c01281131bc248cc03c87811fca47f429a8d25006a0324068801f03f648c4751858f20063a9c91cc46b22b1400e6528fcb004a491473080790f0220343c187b1053e094c10b85bf247103266528fcb004a044c6f09233248a398403c8781101a1dec78b8d8d249a3a8c0bf84fd0b1e14742588447096247f42358ea7200647f429a8d25006a329417880a50192494602f80e8a49f16fc78a524d994a3f2c01281131bc2491473080790ef63c5c14f91fd1f3a409423585bf1d4e094c78a801323723ffc752524383023d52919c5351a4a1274754849b1d4a47f474b8ca51f9600940898de124663a8c03c877b0f021f9c4069243220e40720d4c0a1034e06a441e924b86d6492608c9066a48f03fc26c52338a6a349424d8ea523fa13240898de10b061274754847d194a3e74921923f0fda48cc6c652458a6a34948fe8f2b806a3caa921c46b0ce23a9a7e5cfcb05ca38a2920c48d0f953f2e7e5846723f948fe0a184ff030a48f62a68813102a1e5c3e981252477003422950a9814642a40524fcb9f9638a28d9c1ff236541ae174906aa45713840e751ab835e06c41b550a9881642a27e5cfcb05c912ae25584d6a2bb12c480ec57d22b93f2e8fe85351a4a00d47e5922b0002407475181131bc247f42c7846b1d4e32940a88e970a6a34946c684fd0bb61134258851d100e1f9c83f91aaa4573a5c80e8ea32456044c6f0858f194a054403c8781101a176c91cc44d096248de28e923589ee11ea915d1fd08d63a9c65281131bc2054429a8d25093612747528ea921ee12c48bc501da3fa14d46928035194a044c6f0901d0282050c6c680d1097e4094111c01f044603b280ed01d1f393cae0598f2aa03b3a5c80e922aa4673f94918c509097e058c0688f5501d20414918522ba16e48aa80ed1fd08d63a9c29a8d25194a044c6f08479093612747528ea90992477c3f490750f2e01e400291b91b1a4074910c16301a204f28fec5351a4a32940898de11816008408491fd1d4605442c780790efe1e047c28fe52102073c74b8181092e01049105231822637840c081ab039e160c7525227a45e4202902d081005e4436243910ca3fb3e748fe8ca50226378491381412409489e60581131bc23294084922723fa1194753825900a648be3b89075219547f66528c0b0042044c6f085351a4a3a5c840877120ea432c0a081431b1a14240688f55097e069c07491fd01d948b626884aea44f38a49138e97216e14d4692849724572c9459490250b97172c8b4522981a6133c2575227889e489623692238baa4092910c83501520b74063521f8446007a90ed1d30d19)))) (q (q (ReplayFast.packedGroup 6 0xb2431847f380663c6c3f387f301254cee057808681130b2c0444ea99efe00cc75487f0a67300bc264914b08a54cde27e814702494cd60a7807ea667165c250456b8fce3c6c0198837012213142b5533183fe0e5c14b532f805e1152996c5c70bae4cae83e8536a6530084913c151244d4c9e05181f7007a00fc7da532581fe1352991c19710694c86290931fa2b6203a98ec0d9095d4c6e0d18834a633240403c53178dfa18ba93ac5030b3e49d2977d2ef00f9482e010911e8087010c9055315a41e074a989c01d01d54c460ff82309d4b128414d8ea4a61f3f9497cc7fd09413e367c68078a5ef010424b845c841b083410783cca23f00a42429291009907a601481e89f2f0c6421c4b2588fe29fe2cc84a093fb122c41b49f7890a128202ac0550efd26fe0c690c2933f0a8c03f491d82f603ba48cc17d01150f0e26b8b2509a90efe26a88f8876b0efc1e183b5137d1df63be899b12320e9c48e499b8efa0eac1d8899a930327dc4c0860912fd266615e8632923700a4893804e903b1204971477d923626641dd899e8ebb4be464a41e980421df206dc6fb01b607a4213c42d0ec507a60f480db14fe207428385090eba1d8c2138f9f25fe1a944fe82eb218107a606d881d0a7e07a43b14a7f86720ccc3a4c16f097e03b237cd2a30129187e24280928be300a47cb8092871b00a40178a7e821f0ccc19c80ec81b72074282850308f21ad41c686f913e205bc08a810f0d963c243a4853f01b6007c2f892f7008e447c30f862ca5ef0bc438b89fd066a0daa2f8c4790be20bac32947498d6a11e43a488050caa193c17582ef0bde4bda177c2eb05de0daa986c6ff0a7d4c2e2e185eb16451be637c869b13f705bc29f481d82de2072425cf171e36123c425475d9e224adc3ae49f38b8241f207dc0fb003d27c619b820520f92076283850908f227c417889fb13e6207437d862d225a23dc4fe49f393e20ad44f949fb88f21ae435b865693e70bc4282850908f20a4c14a801b066e08140528f0f03c244b437f83ed0a7e1aa483e8f670d6a1d724f8c9fb0a12140c4f889f3080e0a34984d12903754c1e07c801e93e727c44fd93070df227cc29f53078a12140c98381bb06d203f407c89fd0516007a4f9c9fb13e214ac4f9869b0ec527ce2848503084e06ec1b480fd01f2007c14589fd11ee18b24f8c9fb0a12140c4f8912d052e0a5419b820505de06ec1b4907d0df212f429f49f18a12140c21686ff07da0fa429f83330d52101c0dd836901fa03e480d907c91ef1be4352853e91e7102c203829889c723cc4f888f509c623da4f8c4e709ca27ca479c9ef11e613bc4f8530786c6102c4fe5305890a0252981c0330916025a4fdc9fb26054986348926093ef185430589f6a60712fc29f5301890a345297fc47925fb1ae435b864ea5f7008c8c052f786ba011c7d949fd8532401c19b907c93f707cc23c852b0df21d4c3a6864f25ee23e647c84e913f327e427284e113f927e64fd84eb140113a627684e909ce27e297cc4c919354bde35c85050a0613541ae907d0be6134a97ac77b00f520760f992b7103915ae0c0856aa5e7211409252f1829613f409252ef9e8a1472976c66b1c414bae27c848108ed4ba68088d0ca5cf00cc22a52e584be3f3a971c57f09414b862c584a0a5bf04d414c52cba0ea3c6c9658078a5bb1c2c2a7438987120a1296dc42906454b6671d882988ce20a296bcf1923054b5615b8296a5a712747eb4fdd89363f723edc7db101d4b4624384c9247d4b3e0f782fb822a108c214842f23aa4254067918284bf0084014901101223efc02683fb01e20bec11a825ea59b04641a180e6a30702f48c1478f8f061e3c03d92cb80020242964c01d052d4b1e0178452a58b0344961c3970279406624e9018a58309242fc52bf803e3ecc121836aa57b1b6c23d52bb85ea0684053484188d200ec42052b98ec21d7c34b88fca56f0ff482b52b58082125c05252b38d461b7482b8351080a25e41a452b19eee152a957c6d90e453fce27c8ff2a55b140c955c49908f549ae0a8926b24f54aa62078726a49b00cc04847e38dce18ca361d24d1ea9107636187e308394a9e2cf8568a54b05e404552a3a4fe1282950c4c321dd4a7e287929d82be3d5294dd2971f1649ea94cc7851f454a5e010929582a201e2949cf8521014a4693c84a08ad312642b45127a24e1dba7abc1571ead4a3e013928c8ed31da43bf528d8936068c051528b834607d2943d075250e1fe42505289896e1a32943c02f0ef61dfc3f38f8508a613940265285886a0c9a941c59303064a06242927d094149fe3c887fea4fb1fdc78d90c2a4f7164c25052798ef21ffa933c47f24cd49de2579252a4eb1bec29b45738bb615ca939c5db214d348e2428d22a4e31e0c3bd87b10fce1154305925d8c06085a8edc47f0042476c92e526f8a2212ba936c7d30ff549ae7c58078a4bb00bc3b887e924b949a68148524a4cf00bc03c877b0efe1f9c7c2925d88aa182c8424ea59f1601ea751c4fd08ed348e23f84810906377c74f8e5f1a463a6c74bc1a3105d3786386868c8f773c6c3dd4d8d8b7216dc00f846108be124c7cc4c0b8b3e14ea592c49308bd257678d8d248227143c0dc40c98192044c0a091f0813b11e404e8f54843b09c4130821d019e0daa089c11323e20322089ce97164a) (q (ReplayFast.packedGroup 6 0x12c493185249177213475f45f7a03239ac6cb8ebf09064f043fb87e70bee34bc46e8c152472081c75e93791d4117de75f88dd182a02cc91c84bf204a081c75e8f4b0b8e3a842f185f7119a22ea9e0d0191cd6365c75f848314fd365e46e8c15109a34bc2428a7f11ba30544268d2f08d232b43fb8f1b2232081c7198ea1004a00cc90393c11b2d4f5e3318ebf11ba305433484a11d7a11fc4208ea0a033237460a8fdda4724ed2234ceab27da237460a8fdd090a11fc2418d2f1d423afc23490191d7a19a47354fdda7de3f744818eb29fbb4f5c3fc93e9037a1ffc3d587f70fce3f8c9f793ed27d6365c46e8c150a2e051c27e85930a3a12c42358467089a3a842d78f4b118e137c27688bd106e073c42e80f71a5e06047ee84d8a7af128453f93d70b163aca9f7c8dd27de30529f6c8dd182a4fb49f7c0ab1a5e032424280b71bd6166425093eb1b2e237460a80b71bd602ac69781830192121405c8e6b0ff21fdc3cb8f1b0122025400682cf266e3afc75991f1255a05044258eb8a7db44b46f580c90b3222e448185aea7d7057c8f853e9a25a37aa9f3d08d08a54f961669010a13300a484c53e3890215e425053e1903a3ae29dec48127794f7e0149208a7bb13e4290537ba6f61dfa906d20d209d4f6e1648634a7b3057c3b953d79bd64f560b991f08d371a6c362537fa6fe3c829e8d3a50edd4f360078216a78f11fc010928700f547f616691fca77f10fc27c84870f95237646e8ea1277e4f342e785db278d4f3606493cd1d664efc46e8ea108fe00bc226858b09421fe43fb90750fce3d2475c93d11bd64a5c8278109195a008c0298e3304960b247f393d381ca08ca9e8d12d195a432c0a58d97279f143c7ab53cda77e237475084bf204a45e42e793c79c66462475e53bf91ba3a84064847f005e1dbc78d87e7258e13149df8deb278e3afc83f8ebd279a3acc7a48eb91f4a34bc8b091931cd54f3646e8ea101924f2e23f93c99f0a1fec97053c791ba3a84064847f1f0a1fec9e392e11d654f1e46e8ea1005e1dbc3f392ad278d15ae3f3856b278f3d2475c456b8a06168424c856aa783142488e847b1d7212749048d2ea77f11fc7c287fb14fd4be60178f48a30713e429148dda77e3acc06488dd08fa124c75c85790942237424b8d2f0052124c75c847908fa1fdc78d9183012248246cb818121f237aa47ac51d0902239e40692f891bb4f04656912d1bd623748bc8e33278232b422685cf1d7a008c06493431a5e19a49098e6a91bb4f0465693bf1d6603242c584b127923e8c3bc93c701c603940b58deb0b5e042442e805311ea239c040824b08862374119820b1c654f260a093c7a78232b404582c31cd60214064804916862d0489680c5008219a42f68ebca7834efc75980c90b162d0c5a08021278212ec26184b108f64f1c03d90cb0536052c6cb85130e0e494c31a53c7a0ea1e143fc8fa3094205040a584850902365c69787731d714f06064802122f238cc22384651d7a09649e0877f20ea3e143fc804f00a619a440e8029021239ac75c8d2f1bd602d498d53c1a7224f0473553bf897e40949e28ebd16862d042eb85c720fa4efc06453c588ca173c22253c18192464c75e8b4316820aac31986310bae171c9e0870720fa4efe85a93bea787119c22353c1855618cc06491931d7a4af424a93bf8cb63afa93ec48524fa49ea896c16b23e104d609a912ca77b161c25053bb81a204fa9dcc48524f5460e0468eb923064ede2478090a76b19a475e53b38946134a920c4f92481213601a80b31f85209e14f807e8dab209c82b46af87f21b541c8884d0d5d4ec6068813683fb01140fe4f49890e3d229d7c7250f8e100c1f453ad8c9a11ea85cc2df21711a5634a833e994f416c653441d86e61854348874508391a8e3518348a7571d4c1c38f2ca30734bc0c68eb8833f067c0d29182a7531a6447d534d802604a23b4c76900f548be27e934d120201f234ec021005248bc02743818d3a0e029d1d3a302490e061c086caa74f0e0434e8348a74b122c3f953a388e202429d0c6fd0c654e7e7c2804aa73b1c14319539b8d3623ea9cccf7920fd206e3c8881a8a6b13e429a539782a201f248cc2b312314e56150939382aa01f2466c8cd09be11429c8c02523dd3f7e14d8fdea5871424961538f891e4e360c6891a8f0f1e1c8b04fbd8a1205a47de538b868e08ca9c4c397026d4e1e0b092c4a70b010400f538382be02129c0c15f01154dfe1668ffa937f123c4df537d882a420a9bdcf85206540661739018a6f300cc83f5377820a07529bad0290a414dce05e811500ca009c0498091059a060484e831d03de0a6c9b8c14100f94dbe2c3936d899222f29b5c2dd01414da62f1897e806300c40c38090a24f449c02653678b1622e29b2c01b12e6117a8c4c02323114d8e244932ea6c300ec22f535f8b6e17da9aed13500a10a46148801d02790fce27e8183024d0b5e1f982d69e5f00bc797913520fd4d6e0b681f8833306640f7408f8306074c3d287a30f2e3c6c04a808f08e24d660068124a6af054c80a5355868e08aa9a9c1610ee54d460b6842d07d94d3e067811101d54d360a58124a6630b1c998534b8936028a9a4c0a903c602929a3c18b12354d161cb82948ad7122c2b553438b32042488f504b8562412a9a0d2ad267f265c23d533d8ba2) (ReplayFast.packedGroup 6 0x8ca8b3c6a706913c4e7cd916681fb0b9c24e90a31f8619541908323014e03f420783831e2545463fd93e2a22316b429d50e38d7603fc1b550db8dfa4aba86cc5ef214542ce190832307060a12823c825063d406638281751f213fde01a9307107936360889066807302f401c467d8cfa36327eec147242d1e560a387949fb3121c91f4fb1a3fe3e727ccc07321b53dfe03990d8883b20ec9d74309861210727abc14b245d3cee24393389d53122c754499b891e4d1a1dac3b513353ce623f927a9e53008493342298452113275fc49921913af62458f7e8b6b008499a44e9820a13a206dc5a501b5033619880cc888311042da4275856209d25a0c2b516813ae60568ff69d67122c9734eab81560212735c3d1256537ae24e92ba81ef03dc7bd4b898d763e62547c123151d2df64b9829291671c2c39ec8d111661cf44694b77817a10a41934b518a1242d25a1c14124852ce62498ffe962f1fe457bc59913ed2b463828b4295531c1431a4a6b89f2153251ac397259204da321c6430a9d28467bb854e87cb0344036842902ae0e5c15393b1052e0f9414a819500360d0c95f488f896211ba196c14b0659066614d908680733fbc08a8157007242740cc476985be4d12237c11521d10cb6198832d22bd1036206864e8247048c5b443f38b6e186c785432981a24e22091cb3916ee37ac58b83f314d612143b481230ef61fdc5a88aa906522b440a180792196009451a888f15ed0ca6508832902de11bc81284bf2156468a5a8c50914fe2b447ab92e316f911be2ba84a082472ce45bb84851e3612fc7ce81231552058c06885091eaa03a429c818103be49348ff8b5082472ce45bb84bf1e3612141f98a6b024628d40148021243611bc568818d02de2df4281832b8b4214e2091cb3916ee0cac1f98a6b00e20cc4197820702462d4403b843f00661d92091cf1716722ddc6f58b1706620cb4425812316fa06040c18ad1017a05bc08a85a103e12ce659c8e6b15ed2ce61958deb162e0fcc535876905462ce48c98b810c661bf43328b889cd739ac3c48deb162e12143b4888f146a45448084e6b865637ac58b83f314d61da483a8e6b146a432c0a0814b02aa2aa47558b3883fb0d1c0fe90c101cd3aae0688a1106524e1c8e9851124a618c2735ca110652223c57b8025054601e459c8141029605445548ad1268a03441cb806d05b24b3485993b0911f09b42ed8fb6865737ac58b83f314d61da41958e6b20ea01ec7e7807d004a28d457b915316ee4e5c0aa8ad1167202f41a3888e9d4317542254e6b8ff212143b486330942162c2cb8b770df62e226f5c3f314d61da4197832b1bd62bdc012829f23de1e0c3d89141043137ae6f58669170137ae3b4915687e71da40458deb162e0cb40a0816b02ee057c0bc8ad116722aa45bb841507e6060c78b87a303a6164c5b44deb96d237ac0148ca5146938ce2c9851c9bd712143b4808b066205040b5817902be2b445bb9217155132b60b18fd88ed31da41558b168f1f119c2244769856e0a6c5358769146a1e3c3c18fce8f1f008414d87b11bd60cbc1958fb08ed329ac3b482b516711da65b4848505361da43c1878f00fa06040a7815502922b445bb904715511da614d8cad16a21da40128deb85622bda3b4c033087e01c4198832f0ed132b614d87d9195a2b4408a87b1065e0cac01d846700d6092c1588af7004a084a656c32d0656053c6564d2f8a0e494a656c415078d11be0388331065e3c6c3b2846f0121305623f932e968714240b4853c80db056c79d40398072019c8718068807300e401b8f19107a01b25a0c393052923762c184c9090e153245dc181059a025a41bc03309164e6479c427584ea07fc2e8822c88d311a475545f79f164e5a2b5c46b1e5111a62fb8deb11ba305423487f9106e34bc058856a906f237460a88371fba39aa41bc8dd182a3af423487f9090a12843f487890bee37ac46e8c150cb63afc8bf8ea100663c8441b92e701220b342ef85450ca6126475c456b806a4a349f0446991ba30542b580350bee37ac058928d1d72120483a8469195a2d0c5a091110afe3a8425084c90fee1f9c229800100f205041888469195a01ec14d8e6b272244e4719456b91763acc2348cad20ea34bc2b58e6b2722454c719456b8bee37ac46e8c15022a15aa75ed2391d7915ae45d8eb311ba30542fb8deb017a44bc75092cf04f63af42b587f7203115ae019856aa59f237460a85f71bd602f48978ea1006601b42358ebd20321fdc2b5c7e70ad641fc75f5019903a196c75c92ad1d7d22ee2fb8deb11ba305445d93e31d7247ac6978d97890a4b8245dd0750fee22ec7358d970cc63afa6cbd07511ba30542fb8deb0fee22ec7358f1b1b2e3a8442093b49b2f11a46568e6b272238cc46e8c151b2e02c480c4d9791ba30545a18b411b2e40668dd8d2e9b2f0454833827123c122ee78d88dd182a17dc6f58469195a04545a18b4105f202f445d912f1d7e3a84691884d1a5e00cc0489373030209b4719802500f2050496748bb8bee37ac46e8c15017a1f9c08a88bb1d4248e475e907f23be009c01984c91a5e4a3475c48bb91ba44bc60a45f78bee3acc2c988bb1b2e1fe245dc5f71d66164c46e8c1524f64f5c24284831cd622ec6974d9788d232b40a890751fc64e5c03c829b004a38cc466d1790bb6))) (q (ReplayFast.packedGroup 6 0xce41b5427b84f60b045bb54e3858218c2195c50302de0caaa70c15102aa33c2a6fc16d085207e2a6ec6eb1fe5536e0c28ce2a50f11fc94354d985824c5a84ec4831a9d0bee08a909d05f5423e05e908ea9af1bac29254d5891e449aa69c0d129a3055c07354cf8b7e47426f0c20501ea3782a64d4c91d7529fe83a87f914fd2c5e83a8b16a99b0b6c5a041cb8386072c89354cb8de21a32a64c65f08d1531e3da82d4a98b197c16a51fda30247f480854c3a022530c8c04f239e462f7aa61c2cd04960c7aa60c0ef1cd60a5c00e80e8a97f06044ae52dd892213fc0c692dca97b263439c8976a88b177ca22535581664d52a5dca751e422b7a3f9c48b09321fcaa37c431063d48c60bd946ea3ef47dc24d835506a248c2a5cc1611ea952de1669344885710ac193422b86660cdc11554b5893606ac05154b3a4ce39329aac2dd26a94b0e0b492c2a9633c843208eb2a95f0a9c9a254ad8992383aa55c1410ee5517e199945ea0a3414403c54a98cb62f9283bc715294d071e03d90750ff21dec78d848520ee430c0e389f6a94f0b7c32a54a599fa196c67d54a38fce1deaa50c143039e3dd403c549f85ba3f1aa4ec4850ff21fdc3fd90751e363e1486590c3037e405aa4dc42b064552662cc8be4a92f1f9c96348fd82aa05246d24727a2ea4ae447e86730e4d0ae605a82dd064509ae15c826aa92b02d48ffc2dd23fd524e24787caa92317cc59150d380761182518ca3314620daa84ed09d21a5449e0149126a91f1adc328548d89f2146aa45c3471ff909be13782aca6ab0a941904ffd9ffa4d52847c16f211d422608a9088a91312647a350779f9e41dc80b5487896243a20cdc19b02b60e5c09d539b8a7e4e6c3b1548582aa2ebaa41d24d027d52063c5947f8fa63af2954d2a903e551f60a5869ca8f74f3c66d5479892a17bc7a3547789fa336aa07c04108b94f9e28481690a751c6638c8760a0d700bc9f34f9b82c6503a5a4d3f7169109f629783e684d309f41348f9b014241aca3ac10309a619dc2518111269e05b41a4405584a201549c8508da78200bc84654738b065082a37c479093642aca37853ca457137491554718286073a9eec57d27b94abe01a80b1255e4782a37c6ff0b594c360bd930ca8db031c8075441819e5102a35c25b1e5d46e60a19319237151a6100801ea8cf09242fe51b9828646e2a32c63b0a95518e3f38c14a8c305d429f545f86f60daa97fc335066e0a627e6d2ff1f99517624d81a301513ea60cb8fa8a8b7060441a5459a4da3d22a2bc7f927c551561788fc69f83126c7e0545382b60ca2a28c19721154abe08d92aea89f0034827544d882e3802a25c797237151261cc868c84e70d1c0bb80ef01da041400e8053049609caa23c4030e491f6e1788652879b1f6c1e65445859a1942a21d2912101510606881b4a57712741788805257602a247fcb8901da03a41bf88fea87f002c920543d8cc62f92a1dc4710a3550e62bc8be09817140c6054fb7855e3edaa1bc5c50d1950d63318c8ea5274a4c3fd5199893a1adc35c82f10cad4196039919882330464832519989fe4664a0654338b0e50cc9de40d581aa007aa19c4c90fee1f44a06543188fe1204738542f86720ccc075542d8b263a0aa15c005266d020e0bb80828223044406780e8a85300d482e54278992114248ec11906862472a12c11901d50986138826106d5508e0b0813ca8431324a06541f801e3d22156c1ff0559507600f80cf20d5040e08880cf0205410e052849b003e0a64050813381f204ca156c2ad26a906be1748035035e026c821504984e2412290bc2ad242d410e821836aa837051480a53f7892e4fdaa0ccb89003d505627e9414901307544048524a82f1c5440242b38566022aa0ac1470a39504e07a80d51ec1504620d858903a50b1604c801e84e70b149aa426384c609caa07c5090a7950360c284ff0a99502e159816501150d060398340a777143c9dd4133880e04cc0da540982be4ec2a03c14f03a548862849220a80b1654a01c41903a5435601a8fb2a027009c86a9012a803157c23153ff829e05546fc53fda77605fa594c03d16514fee27e814b0a414fe621483ec833b02d40208835033a42a29fbc6b90d7601042314d8f8282053c6c787731d594fd66f481551c0d0b8e05a82e3034202829f9c4fd09f22f329f8c65b0cbe3bea9f7c5790b2230e29f6c429086a11a2342c11520cd03f605a82e723fe37ac24e865501fa0c8c34284350e45438e2bc85911c1d3fde7fb80b3256a0b8c1708835092e00d46c690671f66046491890e327d31ae42314ff784ee09ec05992b505c60b8441a8497109a00d47d990e308c61ae44b98ff6a7c30b049ce53d782a240729e0c489258d4ed624d82e720094ebe240834189fe1f2a135c26b06814e66241847f1d9d4e26290937389fa13e46d351f7893600d405991f6a68f13fc0c28126a6730b7414a533585ba4d121f5c333066a0faa988c339066a04f2983c0f901ea039a973cdc502963562967c5870b3a3bda964c1971fae11e486852bb83021c242a752b389624bba836c15d032e41b47b052af84e20192946c5e326c5499e2849386a49b144c8cf514f852e453c1495243846239ac31a523f835632b251ac197146948be0b681970651485e1a39310a3ff126c0d180a6a3df126c05443418682) (q (ReplayFast.packedGroup 6 0x6a428080b301064fdc01a856b025a47ac0d484410166020c9fb80350ad604b48f581a9102a196c5bd48158166020c9fb80350ad604b48f581a90cb610fc059808327ee00d42b5812d23d606a4037884d0fca13242bf82dd014206040cb8aa709fe27fa0d4c6b90d762d1c5b388bf16c504b69098083035204b405980350ad6140632d8a688883196c5a7412d825a06a432d80b3006a15ac041951516f504b60d480b3006a15ac041812d0cb62bd2096c541035202cc01a808306c60da416e80a1036a196c01a80b305ba02842b58083159e08641558397025a2cdc0a782a310c906a604181a92426296a0d4c083035254545b141a981064fdc5a380b3006a15ac0418b670bc6020c5618541016600d41b183690d720b7405081b504320aac1cb812d29ea03240a7891e810700d47d984410166213404181a910520b8e9098cb683530b8c2808083088202cc42688291c7a06a48fb8ed48353213405988291bea009401a881d0ff241d403c81431b420b740d490428aa341d43fc881c8a03020c22080b3109a20a47634083888221348fb88150a022134059844123ee0b8c40a8083089e1f94a938551123b484c63e4551a86621342a84083889e1f946608dff1dd2020c04285830192057c95f8daa902b0b8c8fb8441109a205448e8e0d1caa009459287f920ea01e40a195271b6d247640a82e308822134a93891d1b9635ec2c392d0923b549c40a884d089e47dc3f282e3016600d42b58441099224747088d6905ba13fc2bf80350166213405081810a9a204c83a833d1bd2526ca85491d899215fc012884d1fb212843fc907500f601e415181511b2a36cc9188f2a902b0b8c8fb8441109a37fc77495272a1a36aa2a8d21318d514069098cce8883435490981d0849f02148aa806683a30b8c12791f71fee00d405981d10ad63b4c32d8ec283a30b8c1278ff7006a02cc0e8856b196a196ca90421985564ce20e8c2e3049e3fdc01a80b32a4e15ac0e8821907df196c6f9433d8292419210cc0b3006a15ac7fb82190623196c6cf42198b0e0054012865b25b10746171824f016600d42b5952723ee3fdc4268ded1b32547c0a18185004a160c79582dd208611e4050801d12e6491c0e885a91d8208643bd880700fe41949c493d70536032437384b1052a18d4257839924a5086627f848d0fa23dfc2a786450c9226f20e8cff7006a02cc16e904303f63cac6f68583004a050c81292310b7e0324151807f030a1e0c3bd87810f623c5c7f2821704324d1c12583a703a2419a00ac4ff030a050c037848d237201e400a877b0fa24ebc31d854e85c747dc7fb803501660b8c3428311107a09dc8c39474849f02cc01a856b2a4e12248fb8551102a093c32d8cbc849f47dc2449527016600d42b58551102a093c32d8dfa849f47dc2449527016600d42b58551102a196c8fb84892a4e02cc01a856b0aa220542f1884d1c86369c0a182dd208625cc12785a91dbe163c462424fa3ee00d405982dd0142060482181fb04063cac0128b5d16c2409491885bf01920a8c83285e30f061dec3d88f170fce085c10c91df20fe092c12b824f067a131c265800d1b1a04941f784750a021d9c22087f4902b33347058ee71ca636d42cc802502863e322a8c4892a4e154440a865b18c631d40c2951a902b02cc01a856b18f632fc63485870992061495f940d1956204c40a87970fa63d240069337198e12fc48e90a88aa3549c05980350ad63fdc426854105ba410c05089730302491c4dc936f0cb6178c0378489087e358433884c909fe1fa43f689bb102e15443248476a6df01bc244843f1bfa359c27f857f099227fe2a68813102a11dc3e9952293733fdc2a0803501660b740509247030215ac426904312e6007479589b90bc64dbc2d489fea6df48c480181410cb60324a8c877b20ca546c6b95065804a267a4dcc5410912545c2d4936f091210fc6d48583099227fc83286471371545e91890030282545c9de87f90fee41d43f3807900023d22854c035016612fc0bd9231022242a2918c4bf2461549e01a80d1003e06a601a80b305ba080c0d449ff8b0627faa92c2ab052927fe26489fe917f178c26488beaa4718e422855178192545c6d45521905232baa8fc8291c69546e27f951aaa3b29fc03d518ba31619c2a8dc4c911ba45248ef55198fce19c2a8bc583257d020e15f8082a57f13240c2940d09fe051440988150f2e1f4c95f81249653126c594551589363caa51eca3f147a0daa502c2dd2351260e4c186151409544e2c9857918f154463328cd6aa1f32ac0a28c7aaa1b160c96852e782a24b9a925c53101d51a0e33b86829b1b3634925550b8cb654263328e1488570b04215550781fe118a6c7c1511b1d526e160949a9cd71b74735905707ae039aa82c65b1cbb199472e54f5a9ea2b9a9f3c70527cd4b3e2c992ceaa07165476f5501854e0a4aa70d4e119ee053c69354ff8972034c0744f239e4605440a18bcaa06b106481a54fd822604f2a7dc66508d153e62489126908b060c4229336a9ef0e3c8af54f585460322a79c485266553c623f84a0a57f00347a44247a57e091c1b54291872e0a42a77d4a31d7953b678d94eb8fee4ccaa74c14b1095426e84d914ea9cf4fbc61685851865079e00e931303ce03b28fdc4c10a7a1bcc8fd54e5855618ca5bbc11101da) (ReplayFast.packedGroup 6 0x23520bec931018d015e558867906b20d3c1ae8333072210ec58d805714461b2408e810911d21d1446f405787222c6c1ac834f08760ccc1f384d707220d641a7843b15620ccc0be8057138505f686a80c280af2c6c19b8333067202ac00f8a7900ae238419b8339003e1214013841915fe07240e280911e361fdc19993b9125605f458544d787560e4458d8359069e10ec19983e791320ccc33c834f0d921d144504391867e0f9c349839114462c3c558835906ba0ccc3ea85a90212139c54d81b5030a23621c8c69314460e4406380c507ce2ac426b87d5161e19e41a7868b06ba0ccc26a810911ca238c26484df160623a402084970d96187423147d5869e0d7408e44d7866640fc26b469387ce0e4434987d51f662c3c558835906ba0ccc01a8a790372062c4ab47d580be50ba349c3e7161e0e4419f8ab106b20d7419984b10d262c2c2738a9b036a06141d589568d272ac43ea8141028e1a4c54d47d5961e2ac419b833921aa29e492487c5804e007a349c35906ba0cd419c81370372026c97f44e78a620eea26bcb0f15620d641ae8333153606d40c2895687cf0e4419f8ab106660ce42cf8b0b07ce3ecc01a805714f2030c242927b0ff21fdc07387971e36057c4228a9a87cf0cfc2ba8ab1069e0cdc1ae833306720314511811d0212007c470802700822c0c23f84a10ff63e148278053285e008c1258443045e2b5a1d5c0591f650e461d583911f650eae558834f06ba0ccc511811d0212215a1c8c679069e1a2c1ae83330076135c44e889b00b611ac42b86cb09ce228219fcab1075621a41f3859906b20d3c21d8729086e0e945258ab1066a0ccc452889f0fc2232436986930dde211c42187c50faa0cfc1a583908fc31bfc1ee8b0b02a221ba1f3cab110d2292c1d5892d15fe26841f38b0b0b26054443787e111920f8c40cc337066a0a5a3f0c333113e0dbc19a88a50fc21d0440c47e18d261f821f3cab1075624b457f83350666166493786e702f60f9a937c705119126862cc88aa925b2ac41d58335066624b4451889911560ecc2ce859311622c6c37d8b0a925b2ac41d58599066a0ccc45283a7113d21a61d5916e90cf0cd4199886910ce0e9c43543ab875649bc4968931869e0d74199833902ee0474073492d86660ce40bb80e700ae3eca1ddc50926210eae558859915fe0d641a78437066a0ccc1d589c7139a0ec41d7893324ee26921d5c337066a0ccc19c83ab13820eec1dc89311342020406180c7006a007a1d5c333074e0eac1d4899d125a49de040926f8186435406352579446198c51b437f81d20dfc07652318b9a45a28c3c041092e461a912c10923ef09640295187a81e4d94a0c5155a4ae014a1cdc0d10736508a854c1ab293d3f6e2328fda9ffb3b942be8eea81670a9c0594f7fa42615ac0418f7f17ba3ff432d8be29ffb3634041856b1efe2e445ee8bd90b9e40942268bdf0962162c0aa91a70c5a2f5437390651e8a14927bfc56b23263dfc7fe93c70cb60a6c8548de70cbe18cc37e8e12a1530a8c8528dc89ffb15ac6fe90a502d2370a7bfd1930ad631ec32d8c749e5f4f846f348158cb631ea2b5d2130ad612242278083102a464c7fe8f7f0cb630bc0a8927b0ff2429c83a85db00f200945fa45f78bee49ea4d4c3a1135212ec92949a9874249bc929484d89ee126c23d48158ad6113c31b80831736464c6138f2f184605448528bef214e00949af881505360a8c06482dd0432281499a838f00362f2498c884c902b020c5cd80251846178c03f877b1e2e1f9c83f91df001a131440a80c90582247c0b0821929ee2f2240ac0831736009403f877b145628b424483a50556086450289a9123e205400e84431fed410e32d8c2e9ffb020c6db4f8d804a49aa6dbc65b174127ce2e689f285130a249af8973045915ae90984890ad62ab42b58489089e020c8c990a70bb636dc7c6802302d2331c949927a9fef175c8a383a124ed3e3632d8c8c9b6f020c2278b61a326425a2b5c44f0106464c85385db0ad6008410c8a0505560e3c6db8b6102d2489c7704db7889e429c2ed8db70bae12fc4f8847b09363e341f580c89f1b0084017814f21961dec3bf8f170fce3e14946804d1dce04149a38fbb1b5115ae041844f2326429c2ed8cbf190e008c2b54f7f889e425a797c44f1e57020c84b4b619c8a2d8472043eb82f61c141f58d2e9b6f2b9c0b48b669b1b173ca714d2f82f61c1425f9025234611e429e4b8b80420d1c0179085009a092c0828ffc96ff48947ce4b61a51a528c94b4b5d8bb618ba592c6e70a492ab6010892294ff141469749ffa50e01ea4dec49b1ffd00562c3801493770e3c09f49b98582173c55449238b32510a45fc48909924be438587ed102e152a426d34721e230940c091ee902b0e3c5cd8bdd184605445e4817f1e223e6448f8645124515ae084812c8a0306ac9dd4169804605a2148c2c1266906a6068942282d30964797412d805e09649ae907e816714240b482908107020c1369354810700d4059884d01064fdc0968afd16aa15ac9098b8716de29bc23f81a915a647ac5bf84c90afe0b740508181032e2ab427f854d102641d419e8665167e526c5c541a9810604b4426921314de2dbc9fb8b5508fe2bf453f802500f601e414d82a302862cfc99a8aac825b020c9fb8035016615ac909812d23d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1df625f908e8773055c0688f071e66007a1dac1ff28390ebe24784c9229627f21d4c77d076a0ebc49383a912510ebe1dc83af125d227644e88a113ce1ce450548a18e6e1d1c4f6489d8e8a1d0c39889ea91330d1c11848818e5622c2434d2530f1d15be2348665299115a628185691efa15ba2adc0a50816028a2a9c55b0aa611ea130c5db04590356116837d04c2425406a4867810e022c0b580c4833b125c0ce485f829601e242cc149054201fa42bc02903063f740029126908f11fc94d47e180524eda3eac041092e117a3e2c79702491eee1998339022a53423cdc2cd0e931214808469389324012344c16f18150eee382946082e3009c166945c811305c4044438d866e0ce49c2435d82ba0eea1adc7f725c10d6694c90ca808f0e34344835900521214046835b066e0d7419a833920960a94364881925fe007c14d82cd008e024c31287890f1641d47c286930f362bc2349c02900463d0c03d8a6686b302341ad8359069e0cdc1ae8339054a007c51180470cd2189451846898d121d2434982a50f3719a456b4749a4720cd48258af08d1348e43a486c914ce0a9491c874916260e349c8877b1e361a241c88b4c8e930e3415287490cd21b2452547499086009403d877b1e3619a41c88b030d1317fc790438d854a1a2453c838d142e48e43348a8a8d270b94349805d1f650e361c686c914710e3653c83370672210c1c686251516096c3e291ae871b01241c687488d131a2419b8339003e010401390d50f361d2642191af04961a4c9e387488f3743541d592568e931e6c5814693866e0ccc2ed822e8d131b24344833520962912344d0d5066e0ce400f8041004e015c19986c914262954525802304a211fc027876f1f0a1f9c3fd8453098a1d2452e93e30942198c530866b0aea29b40d1856d0e2a29c2312c5cf08ca11222ffc2cd25fd0ec619a8339032e056c09b43ab866e0cd48eb4057823a015a106c49d1e1e3f84053405b8b9e18b202bc6c900ae0cdc19a904b05320b3402d8a5115ba4e443bd8f1b0cd22cd4106866316760bc453e8f2120222c7c4208a26841b12142418a7d05e22cea02dc05b0d920d6c1ac834f06ba0cd4106814f028a054c51e922114b9083602b805b082a0cdc19a829905f20d641a784370d9208343f080c301323eca106c6930762015c02d8415066e0cd414c82cd1032412c17c8359069e10dc421868906b61b9c31587bb05e217fc423807d0f061efc3ec830b0cc619a412587d515f22e0c1068625075622b2423c6c900ae198c53647bb8d92015c17c833301862264456884700fa291451c820f1e421eec18548478f061dec3df87d91e360c2c10694ba8d270ec402b805b082a0cdc19a8299059a206482582f906b20d3c21b88430d920ccc52a8adf029e01f43c187bf0616198c1258b5305e2030c3f086930c5622b21d8c05700b6105417c8359069e10dc364884707620e4406343b1892e0cd419987e11132228c41a83b108f6219c296812f02fd211e40c8337066a0a648258359069e10dc1ad833301860bdc3f088991146125431583b108f622b4433852d02fe0e4488e812f04fe21d43498a7503162baa421c29b1031016e08e805a8a5f0b1c297411d856a206202dcab500ae1b2452082a1108601f483a87f90f0a016c562858b0cd212847d18acb08fe12c49e28aba80b70d3c1ae8f9d097e50bc08e805b1f65210e19a815502922b149108a928fc30cd4199889911460ecc45847d5946e094457c479b9452094456f46c9866e0cd496a46939102083c44c410f897e043a345c14315ee19fe3fc92cb0fed072e03a84850092008405f949d09b612840e590ca8cf300849a141c78042071a299c5330fee4ee230ec4bf285d14ce78d8f171089044e1ac835d066a0ce409b8113262114c64ae877a8a5f0cdc19985db0461139e15492a480af015c152c337066a0aac14b422b854a08aa26dc021090a1dec3bf8f1b1f0a47f2115c26d0455135e250926d25f10f9e23f8aac867f00848dc8143001a414213ec481253505f62ef90a280af3ecc558805702fa2c3c19f8575004e010453c9209038b3c6c3fb89f680af2c0c0be833f00ae288c2d4868b06ba136c5818b0f15620d6419a9221153606d40c284c912b60eac43b405782fa2c3c19f857515620cd402b8b0b24422a6c0c284ff1e75043e0bc810e80af01240be8b0f0902015c558833327c64a6c3fc8a4b1fc61e5c4988aff02a64f7480e83b309624d1c81f8a9a82fb015c19f8575156205f4585827d14460f9c581847f038a4a6c93d8a4b0ff21ffc7f187ab12624f6457f8a9b02a613f428e852109620ef49bb942e87cf2ac413e8a2302fa2c2c7d9804114f2121419a929b24fa292c0c0818328122a6a13ec27d16060e4601d8fb284fb43540e2c47f02fa2c2c5588a7924f61ffc19a83390f221e6c4228d25153606047f5417d867e0d641a783330672167c21d8b1b02fa0714082924b01cd071602b833f0aea2ac419a9221153609f457f8419028a07141c881790a62292c0ea87a520ea0cf48bc8ad6872324dc1d9892e84fb0d6c1ac834f0cfe0cd4199817b04fa2dda0e2c35b06b20d3c33f83330a6614bc5bb417d869e0cfc2cf86790d922c6c1ac843b00ae2ac41ae8a23023a04240e28aff02fa21643a2885e838b0cd41998419203e23ac47883b10a66) (ReplayFast.packedGroup 6 0x7160e28001138635e40048e530afe235457a8a29191a12843fc907500f201ec0a4829b07d638ba514cf9d038a240c5148e3b08da02ac0198d0c945307141038bf5005228a468641c58012394c4e18d790afe235451c8d0d031a07140484a3da0fa47ea51cc0091ca615fc46a8a291c7628dea2c84a094633d248a488dc9453125c57a8af12349289e0688fb0944703440b184bf15a2400a4e1c5091386288c85a8e590cbe396c37d84bf1f35288e5fa80091ca615fc46a84d71c75270e28480091ca623544e18e210cc6396485a8e3b1426343450bc49d08f5270e46a80091ca6020c68689c3142715fc250926d1d7927b637d91e49387081c71d49a9831615e427c851d100e203c78d87ab012a0c0c0e949a182b247d2493c44d011618ac29e48f1889a18b441cc4b123b120ae05a82e721d51a262cc9291209d12ae261844c85ff060494f40099c8a002483a87f911aa128400490750ff223542c593330b32393472d8dc903971bec344413ba7fa04ea03bc50f2159002646a8af515e223c400084ab1c9a249c0048c8d0042072c5fa807705fe37244158d790a1e03444d08d0d107239148a2847b092638ec57b87f70cfe3c6c3f381810126114c9dd82cd098a0e848d489a9040a43bc2264839a70e20e24d0d353010620e2415c4ab1c9a23c40048c8d05fe37242c78927000a000446a8af515e23f744158d0d0dce126c4aec8ad0c690bfe0048c8d0956393449393cf1af239142c587e310550026493808b001205ac6e4400991e2249c04584ab1c9a0014000800911aa25746bc8fdd1a1a02bc71082ff02ee38ba4aed381124f12ac726829b03962572255c8f100122bd45788503124e0a6c15b8c8d00422fd425f8f9d204a081c02f85c726e212aa4aec2b71919249e28188f10012235457a8af1212237249528c8d00422fd425f8f9d204a081c93a805f0b8e38ec72d8e451f7612ac2ce8d79028205ec250807d0fee20e478d808311423432478c9271c9a23c4646817912b916e62dc914e92bb268437d895c9343302c4aed2a51cb6391416192ec91e3249c726850300f223c46e4814f028638bc6bc94b927ce256e2ae847a924f256c6469295124e01e24adc95b225a37224adc2b7011605dc7178e450012022c0af8d7905fe38840578ca51a1a4d0c5fa42ff85fe39142c9800911aa10544ad8d0d01562fd484188d5261d256e0c1941b0f4a1e8c49bc7971e36211217fc15305fe0b2c717492f9e363cda17fc14101150746249803b08be0fcc03441cb80fa4e5c49340099c8a45bc64680091af24f3c6e4850f270e38bc0a780d103962fd417f8e5911aa2bd4578859909421fe43fb90751e361f9c03e8079053620e400081d11a1a11ec8a2867f0126124c0c082cd1c764eec14984530742081426284558d1a12ec2574009a2de323403782ff1cb223544978001001224dc23c849b092634347228e3b12b61fdc78d87e70126228422a86471b921f2c27e90911c99256e46a8af7094237242ba858b1eb239324abc7890fd252c249bc2ff126e3962497c2ff1cb224bc49bc9371c8924be8b78c8d0936124c4978d0d12b638ea0e5d16f191a00844ab84790936124c4978d0d1c8a38ec03d81cb1af2256e42f92071c9a42446e441cb8536343464693cf270e37240e5883892af45bc6468957089a11ec57a8af11c51255e01088d5097e393423d850f1af2217c83a87f925c2391249bcaf515e2198c710893188f638a48e8492f8ef61f9c78d82ff1cb2126c2498d0d296238ea3a3c17701090bfe17f81410e8e0214646474785fe24bc6e4814f1c5e050c6bc8747296524be3a38e4d05fe23c60a08f9111e21c1471748f1829223c23a3c2ff0e8e32340a88927924e37223a3c14101090bfe3a38c8d05fe4414710492d8042224683a885e8e8f0bfc71094e505fe388415586e7125a126457a8af10c62219434f847b223a4ab495e85f71af239343838e5b10560f743a38890925b2bd4578892b853623ae31888e5893222b2471c49920ed0bfe24c8af515e20bfc6e492ad1c9a2394646892711d644746bc84fd08f638a4494807d053618d42fb86e711c6396a494c781101a45ec2914927829623c69e78d7891d7126457a8af111d311ec714911291cb0bfc7a98dc891c7163441548e18b46439a2fbc50b0a1a126438a86330c62193c37b8ea685ff4ab472685f711aa391493d87f90fee1e5c78d82ff11c2479c68648e191aa211488e8d7885ff2354722927b0ffe1eac3fd8f850fee3c6c3fc90750b262fd423692970212323402980850282073c0ea818105fe20d497445f78bee4ab472645f78bee45bc6468e4511c219ac72d48e18932235438a86fd0caa193c319862d04920a6c7b593970ef6447478d8f171af2211468692f7106a157c85a45f7a2de323472282f911aa20e42fb48d985964e8246ac8d51a1a121472248d591b2235471d48d991c2236472948e19c8a11f42418e59216a403ca2a809b11bf158432a48d98902391246ac47f1c8922b6714847a9147052c865484989064b82377c8490ddd20ae0a584fd27f6201c4078f170f0a217c03e8001000a008409492f117ea0e3c0c08e45114634340418e211056198c72c48a3871e0a6c78d848501260b3414a45fb804201fa2ddc03523dd091612285bb0bf522860c18d24895703a408884ab23f5)) (q (ReplayFast.packedGroup 6 0x7f60b681fc932b01cc4ca4af98f1241d49c84af584a200849c88f150efe003c9cf4af38b1e4bba096c02302592bc690c929695df062c473863d01292bae4518adfa0ea1fe49704adda122044256bc7f725c52b2e0c684ff0afe0eba0efc509097e32b47ac81df21d1248e23f8922956300cc38a849914eb195432782cd0bbe46da52ac4851425292e2a29496946f121c01789298afe28da473c48f00e23c6c3e58011241110c601282c4877f3e2c6cb41ad835a0e749dd42c589320b1401080050002446488e8d6f17d6020c68180c9090a3f742c584a11b7e1fdc8bf93a51c4d0b161df80211c2e2fe438e9179223a032472f84b11afa162c23f814b09fa0b121dfc021077e2fac8bc85db096244745e2814b09fa10c4494807c88630a6c52a8634877f2ac491c911d1c5e364c38e9179029613f40648e9d0962162c23f82c591ce147211ac4b120550446064843119520b14694848502223ab42c589f70fee3c6c11a8001004a2b2a11ac2c51a52044475680c90b1610c465489f70ff241d494a80791bca044475682c51a5210c46548235019205040a58a4a822308d4088903b1d69044611a80c90c0229d42ba85991bca12fc7ac816f022a141408880ef07020efa53ac4bf046a2b5c0a082c51a52032453a8e9b086232a44fb87f70fce27f42628f1b1a4a06043008cad1b22050c6f2811501de0e0447c85a529f52b5e1628d29019210c465489f70ff241d403c802522a638b253ac23514ea3adc5998b2f00761254233845f278617cc25e8ac5a0fa42d255dc03523c202c47d642c5846a020c7328235058a0322525ca4b1b2129d60648a7504692a2e1558fd494eb196c91c8eb484e3098413883b4926f1fe449b87f68bdb060c4824431819208d46528e65058b48e454542358192303c21882351a520b1465480ad015e379473285ed1d3600bc23f8a751d5a49ec3fd8f851536443c7164a9b8bb64cf48534a7594ea442c75a4a75886208d469482c5195202bc5588e648bdb10c411a8d29058a32a40578e650192189454545b98b8248c2162cc0f004208d469484310bda01ec2dc8ead252a228c6f28d91016a0344732829f1c5a25e40ff82c48b73303c2f6802100f60a6c53a8a9b1d6e18cc11a8d29093a303c010807b05362ccc597869f0de611ec28485b920f92a6e53a80c90cb6173c75a4a758bda453460745ed8192303c0108a9b14ea17b47168c0f05ca119475a825b2232399253ac0c90bda38b411a8a751a5129f610085f30b7929d653a8e650cc6465c75b4a758efe303c7c282351a5210c405a8a748bdb1dfc7c282351a52303c5998b2f1576009c0178e9b092e29f46f28ac504b217b475a4ac5a066303a53ec2351a52303c21880b514fa399255dc77f1f0a303c01082351a5210c47df82511cca02d48278de4846b2aec155808d08622b1405f81bd019232a4607802115760be40148485165a2cc456b87f90fee1fec83a8f1b1f0a40440488fbf009a0fec11a80f106ee1e4c3ce818f10be3ab47ea846900523efc2429011046a00840268377012203c41fd87930f6e531256bc0c9090a2b5c2348fd525c23ab256bd4f301912b1655d84310176379460782c30192022c0af92a51b224a0c7564abb811a10c40608aad856e219a26dc25125f510c60648abb1d6a2b1406484db05362aec75a8aad1cca446433282df052611a41918321040610c41424acba38238b2562c65b1d6d2aee55691931cc9136e5568c0f157632a4064802100f639945628d290556136a562c02100f62b1485e8e9a958b0324010928695772ab48828e64956b008c9a14a5d893a2972558c66901912ab6607916f195229f606480210cd23ad453e807b0c4a2a6e9438e9a951719a475a4a7d85360a7c8ab8e2c94f3193c206899694eb40cc6f24a71883611a2536cf4b0d361132530c38f209529767d382f1003611ec0538135053129560ff909a94a312449324a4b94a201bc3fb87e71e361fe406881150e1a039c24293cf043e292c21f8f211a4a3acc16681810bbe43e423c84f708ee191c3298eb6843f00ec233801f00d6087c8f14a518b164f3c52889f71a5129469e7819725c211fc2418e9b28aa3ada525ce9b279e377a3b4c2a70ed1290608a816d03dd28e60aa9064946b13e42648a298e12152a46ac4fd0aee06341d74645830243e20e2c1c51c8914e628481630a710ee69eb81512492203c0008785252907160048e53038a39349f183b9191a19145148e3a8c8b002472981c51c9a4f8c3fb87d10fce13e42bf88d509923d2497c8a1314d6152c228800b17ea34340c093bf0f9a191472c43b99472002472981c51c9a4f8c3fb87d10fce1fe483a84f90afe235457a8af100de4a5403c885f1b9205040aa8d791c5e03441dc8e3b09924be450993bf0a9611445fa8d0d0c8a4b348f08e58877307147268a390012394c9f187f920ea01e40aa8e2f10be35e403d829b02824a546e487fb1f0a1fdc78d88d515de2bcc1dc8bf504be28d468643b981a2119c01d811522fe4b341dc806a9473002472981c51c9a4f8c3fb87e70ff23f8c57a8af100023d2471d8a29191a00845fa878f2786175c2e384b109761a3488a814b02aa35e4717839b8a260e6a514d1f10ffe1eac3fc8fe3038a39340048e530282445425893c302be05ac5fa8d79206237224e1c4950ca9) (q (ReplayFast.packedGroup 6 0x3eec6be8dc91b9e030c2cc8143139226f40884ddda04a01d45808aff0182377472f8de5892e468a6eec075018e37268488111146e29545fc80b11a253626088857f090237246c48bf9146e128472f87f9092e010441a907520da156c865814128823ec26e4cdc9092e4bdc41a906d1712058c7d84dc99cbe044426488b7248e32b26c4c0351b1236467d38e689b13196c2358e6682cf059c8f84d2983165352690c181195a35f2654c2b1209607fc31886330bb2172484d86dd19431a34288847a94eb00cc2458a74991b4a5c0a89020981702ac0434a5183162942603c7c70ca12fd623f8ab129f52c7616f8294847708ec00f4b1b847a0bda585c2b722651abe2c9926924f5192632486ae843752b46fb42158c6218cc2e685c12995012e011804a800f086c003821495df1b8c8a74a31946238745858bf0946328c47428251185d28c6129825917fd284e24392be93cb3d4422349d78b06272627f8991830a121ca108a3110260034a25468793920e9c4f445598ab2491a340c6870d02145226ec9e513ae13744ed498f8c1626423d4c18b030636d23cac6150c12183c4c744599712007c22c810109b107f60fe8e8084d3051c3ca8183000a073c3d4912283fb09a40fe8e8f14263a240bc84bf0a06249a509c269056e09a40fe8e8f16362c74045816b1bba284c93d848311d63a52509c26902be36240b58ddd127234840fe8e8f0936164c27e814116362c743fc8fe311d214724e1c8ad089924e62428532879f05dc15942739a4a49fca78426984d23a246508273079e3772466c2590d391be6010913f1d650f3e74081fd1d1e4f3c6c48b1b163a0f3c8bc844d1c4a38a49558e9508f600940a581fd1d1e124c24d8e771a4244f44ab43cf83fa3a3c9e78d8909fa052c258858b0a3a203c40687850ffa228c60391eb181509ce1348e8919420544139858f1d020f3c2338e7708fe49ec3fc90751fc601e403e80250536233471244e989622c921e7c2e5088e3894258802522b63e8a139cca104d23a240a881bd03fa3a3c6038021252e1dfc3c08f851fca163c0849123209e073c69080270302031c9a5426983fa3a3c7409025255a173c5098e9483fb24e46ee81fd02d60f3c69082731d123a0424082691cee4484603802925c21fec7c28fe70c4a38947a18e9283fb328474082731d1207f483a945683fb2c6c49c8ddd04e63a24274814b1b12034458e82691cee0554234806d03fa38940128141079e34847408579090201ec14d8329268a060416686f889d309a473b84e90ff241d403c90cb004a32346034939879e34841398e891d0212040c589391942054433f927a927309cc7448e810af20f3c6908541037a16ac6548d891272054c5fa493984e63a247408579079e34842a081bd0b5632a46c4815f01a221bc06289c3203a12c4074805f1271270e0de83cf018a34840c58e8104e63a242bc848109f209a473b88071e361f4457780950a9e3a541668709138532a60c581bd0a82047c0a3884b03661e8c4038879120a074c9ee80c3010205dc4a983c108d10f3e740848104e63a241348e77079e32842788ddd1952301c97087ff0f5634a46c48d79828e40c2694c2731d123a0424083cf19424b843fc8fe309e23774a0584690452054c8ae4ca9815620a21e7c3cf180e09cc74482691cee34a46ee8ca90f0220349eb8d6f89624f0a694c3cf180e09a473b8d0d822a02c48974ca9a52a0094646c71d1c4913a61398e8927c63a021e7ce8104d239dc24b8041090209cc744854116362c742d392e125361fe46ee90751146432c6c4814102aa03448d0819708d2007c03683cf0486430226bd253089109ce74082691cee09cc1038c0684e713a465082731bba2c6c58e802109ae34844088d89103a1fe483a8079029234bc23444e984e637747e88c0709e2348474084d789ae15fc94044d78302063426b42739d0232346c481850b0e12040de82691cee15049de87f70ff61ffc3e88f850f5650342628f9d097e409410384651e96301c2d68e9309d20cfc81780531942051412c846904e63892646c2691cee32345a88e94991b3a041348e771f3a1194509c65b1d251d1e0bc91f089af32b46c4426984d232842438a131a4213c46ee85830e8e02ac74084d7180d1d1e2c182691942121c9c187471b124afc2344a13890e284c740426984d23a02607c02124090f3e06881f3079e4ec2134c26914aa3482134c44f0a822c6c58e8c0f146e301c01a91e9022a1a140588e950cb63a4c8988268981f15fc26484871bba3f642508d890ff21fdc83a87e708a6000494a80791d12053c910839708d12bbe78d848109f202ac5778d20981727dc6904bf5a81611a25c1c2f51e1d2dde0af8fe696a70df4351445788ae17f41b28f7a88430ccc1be836a883f18648b6434b88420d2c20f46e58e722832348c4790dc906de34881b724c12d362a08fa080d300ec233912f00d23d7c1f990d29677399c59ac65b1cd12cce9de927f241105ce15b91f1010e05cc0624b3182124552597c4b10a352cb602092b528ba031a58fc0231e612c4e233803b00d52c3e1288b0b84b607122b5c1bd0ad527e62c990e2833b4fdc0ce44e989d227e2114c15f045129f62e48a7c8d8703443614b038a1648a2414d0d51051040e24c8fcc806f00dc081468581621a12560c0571581) (ReplayFast.packedGroup 6 0x379a321c6b50d6e1d62308c6111bce364c0a38eae8c2318446b3814d1c0918460a981451b61181e395898c867f2484302891e85c3252c3038916826f53f409b42c58f2a264c4c78a0e847f08fc162860b13e90b164be823f8c0618444bf423b8476290c52f815314a508ee11d8b2b029e2b1a11dc15102aa2ada0f8c0211f1d00fe01f82e10141074636e92b6835f487c8b340b7847e08ea033c0b700ce373c7a980c903a204440338dcf03e2398c0ef8d7d204a06bc5fc8b0115fe120451b857f0942397c3fb8f1b137e3794689424fa582118a0f8c1d1022215dc64981af17f200840338dcf016e03242408a370942397c3fc907510be35f412781af17f2324c064802103a20444240857709421fe483a807902821fdc78d8f8f0536145c0338dcf016e00a488f8091020a06040f881ef0b4e1d54319424fa646344a0e8c0c900ce373c05b81d1090a348c98d8d1283a306bc5fc80671b9e4f3c6be90911cc602dc7a98aeb192506be0338dcf035e02dc91c8e6703a2032432d86651cd211a495685a326ce398a0e8c0c900ce373c0d791eb1a2648e473384671cbe196c5fa8e68835f074406481af022202dc233846b1cbe399c52a865b1b22344a0e8c1af00ce373c05b8fee835f00d4689803b1cbe044452a80c8814b13944fe406983a201a2033c0671cc602dc5808aff049e324c0648599058a044419f8e5f08fe12843fc87f720ea3c6c3218d13093648fc6be814300f2432c0128bf91c2e00d49a5855b035e0292321c0671cc622846908d24867f093c64980c900ce398c19f8d1315ee081c5fc84318042527219fc2c50222093c64980c90b3202dc41a8829030206ac5fc8d7d02120084a5042c5849e324c06480671cc602dc2a093bd0fee3c6c2188e5f040e2fe419f93df058910c61278c9301924ef43fb87d1090215042cc80671cc602dc7549421058b344c6c48d7c849f019c73180b71205019e03380c88443008457840e3831615f427c83ae80cf038c033923917f1019e0338c9301c6211c3128e5e80cf038c0338d13016e08845fc8109058a2fe405b808708ca397c15789230046385a110c46b006a093a071c0671a26164c05b80e3010a050471793831afa088441480351cbe11fc4eb927b02221fe43fb87ff26963f8c3cb87e70f5606041b7c51d266e48ac91d4221816e038c04281411cce019c689859316022bfc5fc8109058a11b441a84970302073c7f287fd103a0882162c9e510b5038e64981511cce019c6898b0115fe038c5fc8f291cbe4a6c24b8481044338b459d40e380ce344c05b88291cbe11fc93d87f90fee41d43f392950002009483f8f491cd20b140884067816e019c9dc89390ff235f483a938319264a5c94a8bf90002119c23582211cbd019e24280b700ce2fe449c929b1afa4e0c6494067816e038c033912f004e397c91c8221890a399c9dc8b330fee044478d87e701263acc83f82cd0bbe464473440e3890a164c28b81bd016e04144f28c9302a24ee445c886d0ffe19fc2d780e301c21eac0c48729116a226c0ea84b506de3e0210fc0251f1d045e0c584f9090a164c3c488130c86025205bc1171392398c3ee8d1300e22cd43fc87f720ea3c6c3f380c9090a389405b8c93043e397c21f8f2114aa3acc08893cf1afa13f442f87cb0862191c734421f9c4a045c59a87f920ea02dc649811501921fdc78d87dd1a26119c589821f00f201f47228001004a0a6c258861f1c2e112c16682210525087e71281171392398c05b8c93022a05040a58d7d08de0344261821f01cd39164e48e63166a1fe408b8e25016e324c064858b0fba344c2428fe30cfe14740c084f709fa43e46be4e258fba030c59a87f71e36344c06484851392398c3fc87971b9e21149f58d7c966b1f7468980c91392365c73147dd822e272473180b11b9e03242c987dd1cbe11fc250811701921f7472f847f1392398c0558c930162373c0a887f920ea4a549cb80250536385c8bc85db0962498c35747dd822e119c59a811125ee133c3ee4b35819220744e48e63022e02ac64980b11b9e1fe483a9295004a1c7470b47dd822e03245808aff2472399c32d86651cd211a4434870f1009045e59a8c9317f203244e48e630b1603040108b0115fe045c8659075250e1fe472f93e30942010424b8111090639a43ee8e251ccd045e59a8c9317f203244e48e630182031c5808aff0296045c6be84c3097643449e780d10a2604443468a371cbe010480d43598b160d6208bcb0115fe05040a58d7d21a2034487490cd01da045c8b3844c9c7713f483893fa966b38ec5fc89c91cc611240648b351cbe11fc2e785db1cce385c9e49188966b18945fc8e671c8a2cd46894e459cce03242428bf90052272473192e10fee1fec78d8f850c3e3d0c1668ffb1c2d38ee5fc8e3b225a031271dc0ad1b9e03240848e451cbe248c23f8e3a9c8b119459a8e669c77272473180231c2e03240568dcf24f61fec7c28053049638ea717c4f909fa04449ec8d7c966b272473180c9015a373c0848e2f24f61fec7c2805304b2385c83d8b349c77176c7db4e2f892e03245808aff090612047348e2d82223896332846925561c54285850d1c52193c226862d0be640024e4c9c90e8e324a710c5070a0a377692990249b93008c12c938c9393032403a8f9d097e3774233805f1cbe)))) (q (q (ReplayFast.packedGroup 6 0x2662c847d0012356c5df8a951ab12efe62c8bbf267a359a62ccbbf1ace11f414d80091ab6316414f82a11ab235740ff85d111312efe0048d5b0cd2358254ac29d1529090e12182f6952b0f3c6ae4a93a09607fc2ed92429127156c0da447d88fa358222fc35105ed011602285f508bd21b616682b7052511f623e8d67001219a46ad447d88fa3564436933d18b121b64368d5f1ac2224c9e38bbe90db21b4449c47d04ea3562436c0091ac23364063846508fa35640048d5b152a2a4c44982c710da198c6b4849522c921b60bf8ca710d9336623e933d1ab111f623e8d608f374e9497a447d8012356c5858c5927221dfc7c2847d1ad2348c6af8841177e136c3cd8cd89a4700246ad8b0b18b24e44012928724722efa434c47f099215fc2a6479b88fa20fc6b447878b7e3e7a23ecd610012198c6ad437780521e1a004c0090f35076e2c58f8e8013358488c8d5900122efc0418cd9090a329462c80250cca35ac0ed8f8f0b1615fc6b18d65042b12fc93a41db80122efc6528c592232356414d82a327423572004c00918b2076c1bb800918b2358454a8a930cb6197c6b38d6b058608542e784bb08990dde6ac800918b235846b4837719b200a423e8d63058644cc6b38f430ede3e143328f1b0ff635ac30f93e3059a21a223ec00918b23f2c004817918b10dde004921318b10d661bb909283b70b0c7f3904b12f20b6c595863280131e6c6be8d5f1ac200841ac807b0cb635a424a877f1f0a1dec78d87830f6201d454a8a9303b617cc88c8d591e8609640078029042e33642df82e7142e18b487a8fc70caa1b9c6b180090ac2294c6b243599ac20d646be8d5f1ac201d424a8d231ac611f486590750ff219949f18d6b20ee35926becd6100ea196c79491db1ad211f4691cd2321723562691c2a327c23572690c02523364622689c0291e85328601793d1009d21a63498d648f37464c6b3447d8536329c33286330dfa35aa004cc591ac6020c0048f2286b3196c6b441dba142194c3cd8cd8813b21a425d93c28013027424084850012076c67c400988fa02742428ca1232e00220edc09d090a11f4650800900ea0124063917909620d640a581da88fb02742428483090211f402b8cfd1c1a2b4c68988e906b1344e0a0814b0ee635a2650d1932172027423e804900ea0aac16f94a71e8e0a4c14a8203048a3284a4f80bf2165328611d87c708f618cc37e81348477158423d409d8b1612843fc90752196228c3fd8f8500423e3c14d851700ea0274653870d1ab20a7c11d8ca08e1b176c90b409d8b1612843fc9075219605540108f8f0536012428b807500ae344c386809d017d344e2c584a10ff241d486581550ff63e140108f8f053603446898067053e36fc0ff85db2026007a689c58b09421fdc78d80211f1e0a6c998934527ca0022386c4a10ff241d486581410ff63e143fb8f1b00423e3c14d80570e1a050402491331bce344ca708803217a16a423688b89a2700a48088f43059a25e46df470d81a24d141cb829106520b6c14b8137040a0da407a870d1229328603a8d5b2266184c7a191890052357c85e8cd884770504024807500ae02fc063821905ba46a400e8205013a2a546539133228a0e64309868d04b212ec8048052813b0b748d482050432050403a8291074208ec8a2809d194129f6a34868c83b705048bc8057090611fc6898803152a357c6b484c3097629f40ed8a169a2733f488e8cd88013162c68980091b79344e2c580211a42344c6779391250e33cc334862519f53486010858b0a2e16a4690807b1f1e4a1c2408df11bae18943348e0a9a4301d402480c705360a7c89982831bb209644424d138042344c2508f8f0ff20a7c151907500ce228c9a98d5a9a2701d402480c7090611fc689829f1bb6403c6e84d1388fe120c03a8049018e344c6908251235e009c006934b296a06047ab8fa71ad134863128dd09a2711fc24180490506344c6ed8dd11bb2285c41a82590aaa2212689c47f0906094433488851c2237cc50b8555106900260108d1300f63e3c94384811b82371c33486250011344e14d9133192719a40e24bf98b521a4c2d74b3b80e2524a59ac3870d8d100e20189968203102c89540fb820203ea595c3d724792c0641d863288e7132423a84730afe2c04583c81728c92c0626484730fda548a45fc581117d2bfe21a88e095e31b9c9904ab784b2266a529c4f90af24c82507c5bf000d27d62c593fa93cb162c99049c98dce3fb24c9c2a51295263e2359088817702ec043497f808e2d12419c8331f9d25f6010946a925f00cc497437186660ce479f41b786e206da4a5c047160d22d66eb88b51ba906a628781a89293100c39145ed828e17b24a3c40107fe252a48ac1a90736467a489c203052d184e7b7861318d205446b346139ede051c0a58c7a8c1b2e5464e8259190118167018cc5028636ba170c60505c22522302c60d1226181448a460d8c1a184c4a3494b806a028248fc01d053122d62be85791ba521ee2bf8fae90ef0804346454997962e740a48c0c8a8f019c0aa814d18b9150e2a4854710f6150c43b45478a8a151c461489b98d232ac0a68cc6905331f47bf8c728fbb05240aa8db08f2b40e40644549919622f42a488788eab434c22e849512e51cae395950f18d11cae3958d93029e359a395c1490286) (q (ReplayFast.packedGroup 6 0x46bc83a80270ff202a49f185611be142f685d8df320f637046fa8c7304b242c434e866502aa37dc7f08ddea12718c431982e7093a428c50b88e5257a3dac929836506a60d7c2888e689beb41ec6e090bb1be609641f790b100462afc02b82c30c624cec4728cf31be246045e9d27927c52af624e8bd321e92ae61f790b10c6e0be483d8dc100462af455c8df519e6121401490bd1bde162c6cb911f0fee1fec08681071e363e140488093009e0fec1269092a17b139c8584df5a42642c21f7cdf507de42ee8c990b1a0f637046e88251009242c463980c7122a46bc013802919e6198c7d38df4a163374458590ad8cd237ca850c5bf214d423e32d8df4a11319a46e8507ba0f631cc88c8dd1122a3f3c83a87f90f022034024917905ca12c423692231bde016c2c592e10dce50ea83dd11900923d3c2ed8b2b018941de1008230a0e30124939506fa3263dfc1f747658932529a119c22d04660804354868c8c37034400f433182ae4ec2197c32f06621d92120c2410c363daa733c6511cce12541225045831a123c0a592028d4b1a94822506d82f24a94284903ea0a339ec2c990511936054401280790efe41d43c28f850ff23e8c912927b096230049e19430a0a30adc73d8593011641448368141096230047d187792449414673d808b20de300460590511a3541be2268e7b0b26022c0a085cf22f23a2c70f92250ee23e147f187fb24f611c46ac506d9cf6302c68d808b20a324e40af8d82a08f10640a28932a07f034409c86c3037242ec89450399d8215dc76148cf8e5e1cd44674fdd8066122c7ee8005240d1c8639092ad0f8d089e1be822722cd39a60da8e68a0431c543ae4f959f2a002200cc0192041409e24580311a4a3c840c49092a0434b3484a501f88ce4bda80ecb0f1d16096c12c8e1e802b009400a4f8780423e1a650c0211941406e0108f8182a23e0208bc18b022d40562bc8272a02705dc695500f86aa409a7cbc3db1f2d40262cb858d1c8140160238ae2a00741bc06450018db21a5c8b54ff786ae0d8c21b4fed9cfa39b42f18e7e9fd71ad435b875a85f70dc417d4d8f837a363a74dc1431d353f8616093a08eab00ec3aa4a93890e51ca3a9c2b11525157e34b8752866b12a42af4045892a0112199c3351fed035619980d49563122c55842fb817a0bea2b4c59f0ad13f3628b92e69f77054ca0240398f7600e27dbc18d00113ec63cf87b89f5f1b747b84fada35a3c827d5d21500f53e060c592029ef33de44504f7d9e361f9ca5845f1804217c27b7d1b50b693d8e0c0905c9ea74e943fb4b5396a603aa7a8d1bd0ef53cfe32d8d569e0b19a43318f049e6f3bbc32e8ef09e67096c1bb4e9b8026003c78b8f1b1d353cc624d900a907b20f482341af866642c4a2481ae8dab0b7c36a4f23890e00cc0c580911e0f483c80a4eb78b06284a75ac66319a53ab66ad87f89d4f521c6344e9b83064e8a19cc33901b2177274ac435017d3a4e33281fc849309247b5864e8ea71d4c59a49b7936e26cc39889b0936f1cdc3a189b69d1f23942244d5f85ba357a744cdd50b16374a740c35106a60d3c1ab835525ad0466824801d0231186630c935e9cef05bc73c47d7857a0712131d30704c51bbe3eb86ee87b30dec1ec84368087010c2314e69a1ae02a2124c64f04921952733d4a712e5399601282a300f518ee122801e822f13e424280710b26045c975863d0c76025440d854e8b2b1654a6b4e638de218b236ac2992a023c4436a4e5f893a4bf483e8a1697a727cc50b419d833a2f2250dd0251eb242dc7d548f7858e2aa20cec19d00123c8c0a78bc5143a286c697426f8a0e14f20cec8f7179605545e282b504de23dc5e58155178a05040ce489988520ae20cec899143a286c2e786330dea1bf49298bd30976034c335844701da2f0c1a1819d08d9226644c862e9cb7068c0f948998dfa2f4c50e8a1b1afa19ac5e1821911320e4c8604899940a086400e83931cd521de37a870322f2176c25d8877113109be47b8bcb02aa2f141378bc11cbe162c72d4e5f85364e845e9866522662f3a137c347058e09bc5e986fd26a109be332866b179e09bc5e14e5b974e121410f4e4d8b1612147c748f78282442c5e786691786287450d8e5b17a6169421a89ed1faa3e7c47b86fb08f2140c283907d0b6e4e6c7268653061e07e272dc665179d39660c081ee9ca739144f643ed87020ad41f64e4d8b4a1d7c9cd92a88cfb4f0c25b84bd0f1e00ec23384790a0e116c1c8867d0d19238621688e09c8b27cc7cf4e2f856a4e7222dc6bb0d72116a716ca7f0c693896929862c95eb0a7c57a4e178dfa373e15a86329b23140c2cf85690a6d36263348cfa91330b1c44c4d7d84060ba41494d6b856e12741788293052a35a600d80a91acf04d423d4b2b856e18d47f3897920960bb40af8b2a815b09440118376811302b40444d6582be4e0c7e580c49ac7059415f808a9ac33d8c18982ac8abf157c9924d5f816a51440cb801901410f4e1e986349abb1214048927f2771356e7f18d598fc61482491c0231245348e017804f0c16305247ac57909f223d266cc1630a1232b436181b898b3153c1668bbf8e12195254ac2f11659117e3fb93e2850f426c319423d847a117c14347c58f8a1e2207dc0fb006d245614f918d0bb6173c6498dc288fb0e5c14b82051229) (ReplayFast.packedGroup 6 0xbac27382eb017206645ef8a1f00ae0b0c045814119fe2f9431888e514862f8267fc65b23262f8a67bcab117cd0bae3a382ea994346f43fb42eb879e0baa63fc7f71e364dfa577cde90cb6379a175d3eb05d517763fb8d9685d7177406282eb15dd2cae2c5902b1b2d0bae00485dd16560baa63bc84b0fed2cae91c85dd18ee42b491c8c7f23e20504650800909fa2cac3348cf19c2629545588e0a994319a46f34c7fa472362263bd2391be90bae6e88cef1baa019c27e814d05d6375c5958c43956207f2595c6eb0b224dd44fb467b8a16174a177c4fd0af246546ad878885d7063480a41018cf6453a07dc97903fe412417582ef020203ea577c5dd018a2b1e91c8ac7159b376c564c65b1bb12b1e91c866321412a6e5778296881744948784243852e102c12145dda426177253fc4b111e9249e3e68a17025e0212414c58b17bd17762ee8765879e35aa326c4f90af214822eed245033212b6a1e8bd6813325e482581ff1656027c04c847b003e1b8c25685dc857f11fc2f492e082ef0afc0bb808a8bd3008c017843f0fee0cbc1f7c7f70b661f9c3588c1486b71d9488e8f1084371ae4a47419994fe06641ad89270046086c1f7847f10522a6c2f493e10c9a2b1c6908fcf1f1e1dec78d87e7274a349496384990a8a382a563c29b05463f54a7d8de68c9b33ec67882a323b517a632685e902d2255c83a8e651e5d2a6e23f8c7b188646240b4876f18fa1f9c96393a50932132463c482994fe06641ad892704360fbc83788290c9a292e851824514091936708864d23b520a663d8c7d2312428c3b785df28c5193615193e11bd106661ad8a7f124e008c10d83ef08fe01244148199017e292c5638ac9231209648ed876f1942246c557866505361f9c54d84990c661284963864d0a8a0c8c3a68e0e959318dc23f8acd159238142d984a127c616447058ab11c252b1e67d8f2929c219947f08cfe9497008c63d8c7718864624557866527c61dbc63f8c790e2a2a6a0ccc82904360fbc8518a4b048a0662414c92704360fbc41485e9158e05a463d895720ea197c7328e131fc2379a563d0e3004611fc7088c7d04b23ca448d814102964fd40c08a7386520022414c3ef124e438c10d906f10523844794814b27ea0a440044a4b88fe428c2ef8c150fd21f4c83a87fb1f9e128463b95130b224ed463f494988da111a1adc35b09ce086a1adca7f124e086c1f7802308fe0b0c99d835b0c6618c45258a7312924b82539c05719f629cc8c488e51f0a454467c4a4b8c6218cc011847f00ae38145638cf72312096447289490ede246c7018a4b094131c62a292c686b70b0c99d847f21c617a41ad8c709a473df43fb4c71a1c6008c23f8e1110432abc97045e999f605a467e45b380e2008c017847f087e1fe43fb87fb1e361f9c7c28f211a4a3054963804f04720fec07982550f261f3c3ce88210bd216cc23b92eb09fa063a1adcf7d06b5252601787f70ff64e9454d8f8508f212649d686d9009e092c4a44c6d858644ca4a4c31f0e9a2522593ce050cb6381a557c7f70ff61f9c7c28d22924f29fc8388a7f04360fbc0e2892718da476c14d8f290cca37347ea8fe11b8a05546df492794fe071410d8ad5155e015c16186311f9623940a08dc7124e290c6e24ad58cb6372a54dc02f1e361f9c30f9445182929fe8c9821a948713e49f185791d5927fe28192a68437086c1f789ff148600bc8858dd9231205a43b78ddb0fce4ab47a48dd684370fbc23f8a43163e1dbc3f392c713fe19a4331866b14fe4ab410d85cf25f2382a10dcf9f043529fe85885cf14fd290e4ff8a4322a636f2521c9ff0092015c33486630cd6290c2ed917905ca42dc25b846d14fe17147cf862d15aa2c9a53fcf9f1c29290e52186fb1b99290e02d81c4924f40345578179897e05e48128a7f124d27fe1f78a9b13fe290c8758c6f18e23764794918902d23e547c28ddb223a1fec9f18dd698e327fc8758c6f004611fc7448b8ba4023e3a521c3ef153627fc5218c6f1b7a008423f8e8925c24a1c7c787fb21960a6c7c2814102aa2e2c0334a4387de2a6c4ff8df11486012433490ba9487015c2e7862d18e200842268a4318da1a842e284bb0d1a398c3358c7e98e344cc14d847f03b6173c31686e7226611fc6369179058e12c4638858b25c21fe43fb8fe30fce149497c905b223a31e240ac81518f937c689180211be1448e23f8df1122a076a4ffcc771baa008448a89fe9be3198c63e4a9b87de37c454d8b0b224644ac6ec91890ede3e143f387fb0cca30549f181fd0bbe3afc6eb512b963e19a43b78f850fce1fec3358c1527c6384c2ef8ebf1c15448e6ea8b0b1be92a6e6f883ef224644ac3348049153636f2895c04915360712891c47f267a173c6e2858b25c21fe43fb8fe30fce23c497c84f72556371a875c47f2179439e6ea8df58cd238126f8c3ef1be22c2c85881691be9438e70381691c09435e15b90cd889a12c4045863502822c9285ed3c9163d42ee93981c4a163376c850c6691c2137c66f8907b859244e26face110cc637626f8cdcb0cc636f255cc5d116550fbe1f78def20f6370485d8df304b242c402493e11bbe2ae463982a3235e003c8508f14957f0a8c9f08dde87df41ec6e090bb1be609641f790b1157e015c6fa8c73217a33cc173849d142e424c32a829b1f9e))) (q (ReplayFast.packedGroup 6 0x48e41ef8c531d5224e4666911d18d10f7e91c8a69033211fc93d87f70fa21fe47f1859300ae00d450b84f707be33347b188dc87bf285c27b923911ca4474226861321b90f5627c84c906df152c22887090bbe193a0e4c1c9061307144918ba08393031c2c9913300b60dbc1d286fd07be0f541ed83e30b5e227c45588a510de07241f881c110ba21e407a8f830ae2231c184888486df016c37385cf08fe0dbc0a991130d5d0dbe5cb80671b82320a165c1990b2611fc02b8a31247249ec3fc8fe306de0e9416582b3181643340b29013006624e46ae87a9154e23921b7c19906de491468e8ea9127231ea1b7c19906de054c23f927b0ffe1eac3fb87e70ff23f8c2c9841526ae07540c087cd19e227f4270851d09ee4aac9f587a899e306642c9805719e24fac6744cf1951a3adca0a8d4d124f12c4472844c86df11fc93d87ff0f561fdc3f387f90f2e3f8c2c9836f1a563aa449c8111223a364a1b7c0ab1d561f3450b89270282060427b836f1b252f6e45081830f1a3f949ab4a318332164c23f8a31038a11b46f9844724f612c43fc87fb1fc63e141e7851d02a6019c58f8c10946306642c9847f24f61fe47f185cf2266016c478844d05961b9c27b84f909624aac3578153022125ee67b819912f6331c6448c9924722e740118b1f240a1dbc66287e70cd6126460a8bdb199525ee0cc897b247233c24bdc19900ae2c2c5ba8283146211b474785990b5225ea67bc19919ee3cf4751923919a6198c64e4ea399ee3a8c0e28c9d1b822e82751c47f1d46248c2e791131f163d4c5cb4f8b82a61abc7b3c6e700b53d4e15a91329e7b11fc0cc80571e7a48e493d8f531ece4fac6c24f67926e491468e4f5388fe49ec2c986630ffe1eac3fc8fe324723d4c6dc940b1d76054c9ab8181253a437c1144f53a4722e1c3fb87d10ff23f8c49b94151526354c2588eff089a126c4564f3d8332164c23f927b0ff23f8c79e81c508da248c22384b1282a4fac5e74f3d833211fc93d87f91fc63cf22cac1530b293d466bd8e5527b2359279ec5930b9e435a67bc2eb161633da797c03316664e94756c49919893a8e6478e158cc63202538c41514e137de2eb8df09be713dc27c92ab1d16370461a4def85e20a4a6efc49925fa3cf423d43cd82a60f349ee4dd58dce1aba3d9c6f70f65370679c9279163d33de77c8cf38cc63a12678ce85248a351c0198b331de62ac43358efa98f73a2c639d11d1b092f9e622803316662f7e9d2849919152f6e2ef90c8978b054c0a38bc4957f1d9455ec0c522dd20a637393dc902b01cc75144ad856e18c2175cc990cc633220cccabd105242e440a82eb095a31cc6e0802503322f6c55e808319e6121455f807b20ea1fe49998a8b1bed20562568dc11bde0bac2568c73004a20a40cc8bdb157a020c67984850b16365c7c787f9054641d46ef885f102920a641484ad211d2f568a2847c959f12648054abd905212b48444829895a37cc256819924722f6a40ac769001108ce13682328a574ab42d644ad8a5612b44148083102a09b485c8acf00ae2af432d8ad30466196c5ea8e06957b2af4567ccfb21722b3c02b8bd5164e08ce15e91790bb612dc31a86f304652f566cb87f71e3643cc7904815895a20a4175852b102a2bbe15582df23520a543199145040a091432886531ece12643e3874d063e0c8c03084bb088d29f616086f50c65205640a808314fa52945ea8aef0cb62a2ca844aef80ae3844567895720ea39946978aee97ab00945938ad505462bbc7f0950b1c22197c7094ad588fe076a53ecad5038920a6295819917c62f7c4148ba914aa2f843328cf69053066429582eb172212b45ef90b917aa009450f847f00ae424c14d8a7d1f1e4ab44144bdf833214aca548be297af15fc7c74ab39b2e12647a9479b89321e6a414c57f17c114ae8c984ad895a14ac5598cef1052376452a8dd7158f2ac4749482990522ace29584ad15662b1c1589132956714ac2568ab3158f19a43358cf119f52ace8858c7b122a066491c8a7d88fe2f545638bde8b974af428a452b8a562f9c256849d18f6015c53e8bd71b7a409485b8ab30b952f5e70a9075255a1fe440e8dd694fb2f9c295819917ae00d42568c7b08fe0bac02b8e8909421fe483a8fe31c2a36f46ea8ab3142e45e427b84b1094a130c28e8f9501a2144c53e4e159566015c0128e6500f6019c14d8de7a28a37c25f3c52b1053066491c8bd68a5712b463d882917ce379c50b91790bb614ac3164de797ce245433490e7142e45e427b91390962162c16392ef02aa379a5f3cbe7093a015c81286690b8e175c567916897cf245423f866921ce0714563c58b043d20a691c88288ad315a4223482998f612b40cc88290cd22f8a414ca1f093a015c50b85cf00b64af44148025089a2f5426184a5286d20a648a847f1f1e19ac4148f9f17cd12b60cc8ac70959383e0a5800887270e4c17682949beb0b1c43b86349be30ad470b849d142e0bc45a0829505260e6410282450d1a195c285933e9bb726ac03088969ba300d424e8a1705e2417409a82991b9b09143294c7b85d606645c8923918f619a46374dbf93f238226c4cf8b10bd33fe178934495933d4403e4abd8cb633f2521c663159109c601a81ff056209c44bc49f38546019a33aca17157a27cc33a85eb13e216f2175d16f0173) (q (ReplayFast.packedGroup 6 0x1c415f4877800632445588c7e838f3f3c0e38f8f20ea21dc0cc4d5d94aa2e7a63fca55191531de8868b1e982b173c5dc4aaf8b9e300a552c3a1123d2a5e9ce8286932307ec6f74929871e2c72491c38f052915c62c9819888eb060443442358b1608d497043d398ee4f8a157c3d707a509d66a38083185d02e623f8928815f0d5c8b340ab9c3e4ab47114073a55a30d2001c747055e32941579213055e05dc13a80b90156000c5da844f22122ddc1618d651a1246240b4876f1a921f9c60a85df1795000e652847f089e44240cc927b1f964414161814102be02bc3fc844f0332164c23f843f08ea01cc0018aaf0ae111d632d8d5b08ea13dc27e8c7f255633aa157c275089e2ddc4919245055e248c05583cf0cd238745ff81691c41248e15780ab017223c63348d18855f09d42278b7711e1027e15781ff1ff62a6c04f847a82030b247a7809903fe0402478c0ab017209d423f844f124644840cc927b0ff22a5c9228fe3079e019c0a98593008e196c68f88f119ba4474114915d1a3523c653d84fd132223c44728d1a952f19a40554923879e113c896819923e2057c33489231a02196c6b58e22924711fc93d87fb1f0a1fe47f18593089e46245e194150962252205cc0ab124609d422783cf152e3f2c8828ca5058644240af80b924e6113c85380470066196c55288a10f163e143e98eb30bbe2f2c6188f431c9d2f2e16f8b1d1e221942552cbcb1b6635d4552802311ca09644cd8dae9817008c0c1825912352dde7f38f4f0592176c1729179214e01849e94a978156248c2278eab2242066432d86690cca3a1c0fe8ea915623a0a491c275089e02ac54b927312452a5e01980ab0cb611fc2278ca52242066493d8b771666357449c87f7030219a460587f320a1248e019865b008e113c7558fcb220a44240af80b9166624e479a8923152e3d447978d769e6b2f345e88a1d1e5f23948534eab811a2ab2055c075089e02aa751c6691c392dde23f927b0fee1f9c0198d5d12722ccc9bc81810cd2199460581fd1562387c5bb8d829c4335ac7434e158cd22ffa6eac66917d133ce5588acf0e0d328624c8acf07be1c1c2f590c89907060487f4c7fa5d6205467348778aea42622eace8d279e361a13ac075089e1804055d12d10ee066463f81c90baa02ac13a8f390fee3c6c8cb91bb18a5319e163938a989316bc21c8a31115521de0e48877033231fc6508f3890ef07249398c7f03921754055847f0332015c6338a3b00b645e4373887709621abc0a98c4898ff07242ea80ab0332319c627859929e23cbc3fb4c678392465c2ea420d859a0832139d17908f6461402d40ab833202ac139847f18fe49ea139d33d00662ccc779911d156236c477d81830b3a09ca055c47f0332319c055933d1a8d302e6c3929f1d1917562ea81c9181611fc0cc911905d649ec3fb8f1b237631543318c4698170664605847f18cf3f9c2ed9179028212c454986ae9817319c77c82e5181611b2633c2751e9e464c0624c0b994a33ca2eac1991816164c0e485d50156015c6ea8cf11be6320c7bf923922f2031c9d98c669be7333491c8b9e99e333c45d14dd58332302c0e485d5015600bc79c87f70fce37547bf8f490cc6326a6eacf49199d302e0e480ab1815319e2d4936c8bab07240558057181617546338c8394d209c45d04c678332164c24d847f247245e4258927b0ff23f8ca0a8f35171d17560cc81c90156302c02492731e721fe47f185d498bf054c9be45d58b26126c8bc84b1282a17540a992368bab175402b849b1e6a317c51f8df4981733247bf82ea9573020c61840ab95723d3c17280ab08d92a4e37393da87c72a4c75488a118cd07260cc81c918160f8c02b910b1906314c7548cf7a55a3332641ca691c42285a620cc451d52322a549cc511526310233ac49d25fa19d21f1cc0b039206646418dc10cc637541f18c9d0cbe2a2c66a43e387c6198c91c85cf19ed375688581c49b83442c6694cf7a3a22e52641cc0b039206646418cf71b82198c6ea8f7f18a6314491c92511719375664d8c9d24a248e45ca4dc199e2333c9288ba29ac70ad45544cf7937a442c6294cf1a472334a641cc8f188a3dfc70a4c7b8092425a1f1c02307c531b60e2923917ed302e3a381c897bf03144814a719f3a442c2364a3194e207f420c806692f748e46a9491f9a4a3c840c082cd123e04fa46ec0272575229681f808a82cb12648058dde810b358c0b280c501091f361e7806686131ac435984508597113425590ee839306640e482cb061248e40418ca518a600cc534847f00ae3aa46cb8939199a1fdc6348f1b0fce143c7908453059a131415591a9052a451400e820507421152184c199059607243e683092326072244fc7e7188a3d245ef47cd858606642c9847f113e0714236927b0ff23f8c99d84470962505449187cc913f0b0c23f81990b9e022c226862f028221762588dd48f9b35945e745719aca2e9a165c1c9059632941f8d239198d0b2e0e48199059632245ce8023240a4204662876f0fce30542ef83f11992126485193a5189d0fc67bf8f7d189d0b2e0cc805705860b2c3188c6d038a2dd46178023240a239477942cb833231b40e28ef9185e008c7bf90810596351a1f1c2cb21010d361a6866e87bf126495e8dde85973df43b741c9833233dc4bd82cb0392) (ReplayFast.packedGroup 6 0x66491c926b1d0915a603983d5004a11fc91c8e850236162c2508e8b0ff241d49e7885f1b090f56039844f07aa15a42e18e1f17d20f9c40fd0910331170e1ea8073089e207c0cc85c307ce300a2e1c5cf0b860094311481f80e60f542b487b31d16300c80c89f3278d1ece2e7865f1f3e07f22b4c3d500e615a451b8be88ad30f54039802503ca0a8c0338d63146e2aba1eac07307aa1cd44a5844f004a15a40cc8623054640ec0338b151a5d188e23f951c8ad300942b482a300ce48e480c8e8a8ad301ec83a92391d1647ac4ab8d1c87ab01cc39a802503ca0a6c151939d00cd0bae378875a80e7198c03982eb053e0094032847f089e0f542b48ef903ca3e3c77f85750b32140c7ac81988ad30a7c0128ad487ab442c14f9103004a11fc7c7858b247230c2175c07300ca198c0e28c6d278e0a847a98e3080e701cc032866305d50d662d286fb117a4ecc26985050a6d0bae0018dc080e701cc032800305d6000c23f858b09421fec7c28b1f0cc633c208dc47308fe162c25087f7087e50fc05c407380ca000ca1a406580ca01cc08d849d12960d6401283d50ad240ec58a92ad08f63a2c283850503ca494c2e1c29b05462aa40334569929619d49568c03146e3a2a1eac359004a252c23f844f07aa48e458a8e850b163e3c25ec29b0546379c03343f1a0ea4a521eac94b089e0f542368b15180628dc7478e8a87ab009423f83f117fe162c5c543599296071456d83591c3a0f545f4846b09790f5651b85b286b311fc2c584a10ff241d40e3923917d1071e22783e7146e228c0cc8e1f279e35b208dc07300ca071c23f844f1a0234740129201278e07947c78bad1a36165c2c5846b03fa15a468c407380ca046c23f844f06b2009414f83d50c460a7c881802503ca011c33a8072897b12742238449097a170c8b443d586b24e4483a87f9053e440c012847f089e0f54311cf8f0b3247a40cc43d588fe07949998f8f008e162c6178a2f185a30cc50b805b1d7e3cc428587b286b3071440f9239093a11fc1ea913300b60a6c37393c717e22fcc2c5911d09420d645e043d588fe28dc2bf8bf109421fdc3f387d107a9046e03281c708fe113c08d86230e6a00949c8829f20ea1fe40f29333247235346aa86fb1b211cd681d81c48c47188c881866b182a3e7c5de4623838a0fc45d5411b88fe046c012910327220a7c83a87f90a6a48e40ed8d468a6b11fc9708bb483cb11fc5eb411b88fe0714684858b09421fe483a81e51a16046c22783e7114651ec0cc41e5946e046e91c8baa80cb071c22781c9000601946238c9d190212748f48b95005e008c08d8c9901723ffc64d411b805e000c23f858b25c202e43fc87f70ff6326c7f187e71f0a41ac081d3cf18ba13f47b3851a80cb113c0e480030206314c0e2849d0a6a331c0328ccd1f4a47ac2628beb17410196001849d0a6a331c5338a69089e1504264857f17d62e8401a8fd70162478455d81a1248e046c45e80650b4a07943118cd5267e22a44608735118514d6001847f0b1612843fb87fb0fa23e1458f8ba123d63f5c66681810a69040e5528103103f011c33a4103889e072455291e900062b646218103103e19ac5d2481f800611fc58f8f850ff619ac9708cca820731cc0d18ebf103e040c2f5850d0a16011c6ef85d30dee18b2639c00308fe331485e8b9e9887000c621866b174a13245f54c43893a011c2e7862d08f64bf473186f726161a34252844c95b3127422781c9000611fc644858b09421fdc3f387d115b2322c8f58b93265e177c75f866b192120e641c844c95b313e497c8869172606047eb4aa580062b646278c45154a4ab46284aa5800613245528beb88fe2c7c89a92c695b3000c622847f0b1612843fd8f85163e2a9691c8b8c949b1dec3e892ba945313145144237806a4aea0e3c1c7046e29340e28aa514aa4ab47454aa5804a00cc23f9391053e1dec83a8f1b0fce1fe404982cd14aa4ab4023847f089e2dec9998af71f1e3acc78081990aea177c37d80db1f3e194429b85d70b8e1c3c9444a4d846e071c0018a5519ed29260ae89ec8b674ab470f43f180424a1c9008fce846f442c0e3c23707e2071c74281c5004a0a7c52a879b1de50fc611b83f1038e07140128a551d16365c3fc907510be31ca2a2c15529b90fc611b81c7060207120e3d239038d0d6681493fa86030efc9c842bf8a262a9211bc1c700060fc40e38a551b2e1fdc02480030fe637ca0e3c1c7046e0afc5ff8be9180644cc012829b1c990afe11b81c7057e2fc49c88025053e1dec78d87e71a4a11fc7c7879b13fa151461642bf846e071c6cb87f920ea4e440e28f5322662fac14d9392846f071c0018b950cd62e945588d5c838f00cc038863708fe10fc15f8021038e0504865869d0df2480c3bd877f0d6208dc78d87e7065e3e1404992c7009a0fec18080f306b1071e15f802100060234060863708fe113c2d98a491d0a44cc14d81c6949300cc88181c522660a6c8d78fcf0602463a2d9c5b31b2e211c010803300e211fc21f87f90fee1fec2f490751e360cbc7c28ad925c916ce0198d970ff21fec83a8f851f9e0c1c7df42bf8c6e000c23f844f039206f415f8c811932292452685b309424f8c2c888779886326a15fc003057e322426d876f0fce4e9475e8eac857f18dc22781c9037a0afc3358876857f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa6c15180fd116e2eba039c1e50cca2a2c03980831d2e30e2018c47f0cd20094037843f089e0d640cc88c30066196c09192070c462bdc3fc87f70ffe41d478d87e700f23c8469280311d6627f41fd81bf03821ac42f284c705aa409c3db82570d821f2406682089187113c1ac8199004a180423f86230546166425087f920ea01e40a1865b08663cac9338cea86b3180432d866506b229542f4829b05463f542b790191e050d66332865b004a230c14d8fd506b1230e22781e50eb2020c05a8c3f186e2ca47d28f7b24e91d665458d568867304c0418d2c86b33cfc041865b187d085600b8669004a113c10a8359033219940fe8fd50536188a1acc0470cd2180433281fd0df63e7c2d285d70b8e190c83e8537096e494c38787590ebe10cc3654215802e011c334865b0cca30140fe83591a3e295410a8e8c86b3009422783590332188c15188c300cd0d6622780b123d63a342bf84c906b1230e58c8d2e8ad3196c00b4535889e15a405e853491330a6c1518898918318c431985d70b8e0b7c8d48245116522f62eb85c7147922de05e856891670b7c58e83df180d22c63e280a11a9122667ea93e108d11f1677e85e91fc20a8c7584723808e18042278a2f05be0aac2f491a90c6618c4151824511ca303432894cd21b51b8655c8d4888130b7c15580a123a246a458e86331432239412286e7176e1944529840921b65212179c0b505e51b567f081108bd300cc012847f00f61dec9388f1b03f63eb22b4c2df0556421c58e8323048a108c21a8f470ca21264370872287df1da4672439f85e237346f741c9881e2e0a032ce2d0a79005e001847f089e019400b81c9037a0e7c2b481c514ca17a436a8cc725c21f1466983ef1d2e314a3e2c0031a465254629472b8f8a349236ac72b0bd3005c00185690bd23332179c82f1f8a37ac179849d032e006c36a479b816a4a2a395c44f002e42440e447199e361f9c6388d248bd328dc1cf45b99e82426a050c2ab01411096a768cca873f019400b8003073e020c8c98ba0873f113c00b81c900ca000c2b48ba118a610946638d9714aa1fdc6668f1b0fce3c8469289fd059a06042628cc7017a29a417c899305560a548d49145003a006c1018e810d9616e4211879b08122d041cf8cd50e0e32ac37588b1119e234a2dccf191ed1109600b844f039242440018a551999005e03280172326071215ccd0b01062fca13acd0901062fc207bc4fd1655005e032802501ee15a400b827505360a8c15c92070b720be44c98b751d5e2f546d842b988fe49ac0de82f91326113c5ba8d470ad6424c77c427581ee15a413a4017804a0194227819904ea0a8c15c801714aa17a439583bf00f2217c21287188e5710a405e8d97148252fc3fb45e98222365c3fc93cf20ea217c6c94017806601bc23f843f1d5e29547798fe103363bec6d893330ff21fdc83a8f1b00f23c846928121059a005a15cc27505460a6c2278199004a019439585e9116622dc44c88bd1182217c214819b057233a2460c025250d22f6a4a8d2a9133353444c8110916f2ee4a4a8c34916711fc04188b31a56066c2c58ce91b1212822f4c72b0a8222cc9f187f920ea01e442f8a370bd23042459c083017a34ac2148fe102da0454876472b9a8e2264757427580ca009413a8ad50e551e6e2d183a28e5701ec83a81e512ae3bcc3cd8ef884eb2b549e382748e3328cc1f2819c8bd32ee4148819c884b10946cb45b9962e4a5200bc01703f646a2212c06f1a4617a21d1c4250e31099e8cc8266814302d410c8a0505ba006c19180a1085218cc0cb83a281ef0094001844f01ee066402b85690b72481c57b87f90fee41d478d80791a4a0604656872b154e34ba2dcc569089e03dc0cc8065004a113c311829b05463cac2dc466f9d762e1c1f545b9951a0fac69542398b7218c207bc0250ad203dc14d82a3047229549ce8adc8ab338b423d4239853601942278c7b0cde08e42ac466fa73a03f469545598ab2020c4de8c348ab334ac80c8d4c847311fc227857f0172132425080270ff241d403c814104722ee423680b5116e22e416e8559014108e67ea8541010602f44bd8d2b1aaa29b42148705083a22ca07bc02500ca0be423f807b1f1e1dec83a8f1b0fce03dc4ab8eb31e42349411c83fb0b2e19bca63882c81ef009423f8f8f0ad2019422793c701ed17566aa865f1aa503de2ba82f9132615fc2cb85d5010602d45198c35187a126c0d18fa524ea03dc99345d5951635522b4d19300c90f5623e8cdc82071bec2d289fa80e74ab46a84065800611fc227806500e60f540e48c9f193a32042b48c9924722e54011811b0b164b8464d87f90fee1fec7f187e71f0a423408145c3a26a013a2b4c00324722e5401780030172424464d43d580e6019422783d51d22388c01285691d0e48e4602884703324a1c51b885f0ba915a6039806507aa388c748844f207630141f393c7146e06641518e8d2032019a1eac07307aa15a42e18be91c3a008494381c68b8715a41ea8073089e009445e81990b86300c74292870236217c74593cf1b0922f623f859909421fe483a929507ce2ffa2e1c0250b9e170c44893c705360a8c03393170cbe07f2448c47f0236162c60084a1279e1fe44488bc28b872ffc9e382a31ea6019a2b4c569247207122b4c3d500e611fc22780250ad2) (ReplayFast.packedGroup 6 0x68c11f81c681731bec7cf85a50171071e0d18001002e000c32d86651516335a0d1c0470002005c001844f0cb619a43328a4f193e07f45588f9f1936175c2e38ea9159641f40cc8a4918b902e62eb85c708864caa018c0470002005c3008003089e02e40418c4f0cb608fc01840b98002005c300800308fe113c32d86690cca32646238c9f03fa12747cf8a17255a092427b8c9b0eba1c242bf854b1eee53c2055c2b51bcd00fe32d8669193d00c65d1808318a9000600b80010062008423f8820806300fc00080170cd2264c2278601006211fc51b80ab0172068c24c8ab1274a1fdc999823f1ca1068e11f8e4a817316cc70e40ab802e00c432d8669042a388a01fc01700023ca40a091db05360084334865b0062113c01f8847029606640d18a37250e02ac05c81c68347343c6bd8a370ee6395201fc001002e19a479489930282113c32d8031007e0f9c0cc81a30932075c74b8fff1a11075e9568e1c8347113c00080170062476c3348f291326196c0a0803f07ce066451b829b0157387c07e8d0a807f113c7278e231a1e2bf41f38a37033239542d080b50346126c3cd803f084610bc7894001841200040558121829613f42c58d970ff2356c83a829b00f902ae055812100022acc10440ab815604840008047041200c46cb8a550fee2bb46bb82ab210e2c741d080d11e361f9c9d282051a4a27f423c8631030213147aa92a10665048600b80010cb60824018847f087e048c57d858b1b2e1fe43fb8fe30fce3acc4fe85e1098e04846bd814b09fa20549fd8b2b0da212d40eb4121802e000432d803117ee08246cb87f70fce27f42628f1b1a4a060401b8eb30bca3c8416687f920ea295472a8afd15f6048c055804705f2113c9e78199272e0a6c1499027035a080c1b6836a80030824055803108fe162c25087f920ea000415c85690242095c05c814b09fa01f414d8d5a84af00c405585690242000415c849925fa0be4104801708fe162c25087f9223a264c83a8601089e06647e693970536356c849947681733a5ca3d4001802e11fc10480ab0062162c25087f70fa21fe483a844f0172132432d8a6b004e0004090818100f249ac0a0815503323f145d58a771a0602f417d8a40841308240558017008e00c4300844f042a0b7c155823f0526392c1229488847f0b7c15591d1052618cc7ea869f048a081445942158062005c32d8e4f15163972104ca55015600c413a80ab0062082415c8569255a0482104c0ab0062005c23f881d0afe02e4264865b0fee00043f38f8f08a20a6c2ef812121463f540e0c6651a2104865fb80831a1d02ae018801708fe02ac0398be90b1612843fb8f1b0fce0484680865b1e423acc52a8e23059a177c8c88e1e824300c400b847f0b1612843fc87f70fa23f8c01a8adb008e113c0908e1f23d6126c0cc847b02a213dc71491131c65063e280828f0b75048627c865b10d23d8c71140cd832e4b4a055c0cd14aa005c32d803100e602ac70e40cd8062005c0668ea3008e00c400b8601089e01cc5f48adb1a02374450b82b501e71c1471640cd8062005c039865b1c4501ce33480168063005c23f803123123e143fd92e1002e00c412c847f23121dbc3f3932f0c1217943588f850ff612849638665005e01bc012843f065e3c6c3bb8f2923b60a8c33483e7146e132c272807312363c841fd8f0d0f6e1ee43da87930f3e1f7c0c7834b024208241bc4073889e00c400b847f23b609648c4876f0cca3e143fd84a10092180423682a30fce4b1c99785df00e603cc8518899019903ce227865b23b619941f38199146e0a6c4588fd50eb226f478140738c020a0c4c0823f0d3223ec27288da806311fc00b8669004a00c493580f300e6113c23f8017004a00c493581990a2e011c300858b15aa128414d87f920ea01e442f8215038222dc20442158282020c05a846d033a22e440181970b4e00fc21a9285071207ba0e0c02508fe162c25087f920ea217c56a82a3089e49ac0cc865b08662a441f28cea837f04449e78cde80e711fc00b8025006249ac334807301e7196c6cb8a550ff21fdc83a8f1b0fce217c7908d251d6627f407983fb0bca046e16a8fb1031d01ce227847f002e0094018926b0332011c33480730b162b54250829b05461fe4033907500f2217c08d8bad19fe067208dd14523d229ec1ea4073889e11fc012926b033219a42c584a10ff241d442f807302362244602411b804a113c23f926b033247ac012847f0b1612843fc907510be19a456a82a300ce0a6c0239145037e046c6c18b1108f906fe58c847d1b0d01ce68f8cdd02364f3c68d4031802e0094001844f006201cc0df81c10e4617a414d82a314aa08540cc8af70ff21fdc83a8f1b274a01e47908499059a18149a28110842b18040f2c44f116d07060df8047004a180423f844f03820a6c15181e50332166425087f920ea01e40a18215010628bc849421587de349a0f2c0fd116e2ed20e0c0250c02113c311807b033241d43fc80a10a6906fe0df865b0cca1f120dfc65b0dc103366a58fe11a4d01ce01880170cd22ffc2b48e8700e6346452a8ac71d0501ce00b86690ad23a1c5868047004a180422791e9033212f43114031802e009422782150062033403981990c46199444c40cda7c229542f482a317ea0442039c03127c20094300844f00e6)) (q (ReplayFast.packedGroup 6 0x3562ed8753056207fc825839d01a916ee92a92c48a4f4aac4728acf0a16433a018c527006244b40008cf51a76163c15b83cf01922a24542808b0c62057c4728ce3142634f22d9cd3d0ad3447467145278062149a05dd25508f500c6018844f14961d9405d44bd8b6603221efc569097a309a05dd197093a00042278a5b192e296465f8c8704a616ec23d83df1736429c017910f004616fc92a82490ee21eb405d82171e2207ec8eb45bb800232fc129844f0b762e6c853802f221e008c2df87710f5a264410b45bb893a11ec0008cbb14b2296c22785bb0bee18cc3188249197a4af43a584c90aee494c25489ac8b7700046618cbf228a1b142dd86bf1bb61a122ddccbb18ea163c65f8cc30b5e1b1435f89b08b6728c4a268dd28b4313244ec4535910e183c44544bd8ad22ff41298bee87bf113c15a8dd08177296452d8df6806300c425e829b00020a9488c91450c6218cc2e385270176022c65283df1a7e34ec6838bb319ea35940a08d3d2312338c27c8771030a14063cb8929024d12f614d844f0a6900c600080310536113c89c84bd0002113c2808c9680630a6c6268a851a2e2a241e7808b010e03240b580c5053a00c46834569961e39f412c8e1a8a932c3c3064535854a03f685180fd0d72424a293c0011899140652d8a59190e0a7405580c8897b285c24e82f1103235ac8cc8def1be24d1400d82450cee19cc28a905d0ac2195a25ac35f1ed6103223ac65b1a5511168d39272886706740a58548885f052c0ce4423893a29e450b440997fe19a461743ef9fa616a443743e785ca07fc158875304c2017430d43e382aa019a1eac6691df10de62ed8df4845f05440a78eb0843b0e6c95040dfa2f2130c01a849d0bb64af438392a10e2e0804a349139043a037c1174257a23a095a1b7c6691d250db678d93a51a4a11e4322420d837a4d5c20a8181041a0c2a1acc65b18a50d2e39485ac8667199462b42578a12058c6568a170d8606e40ff912882fb199466540d581aa08c207dc669193102e62bc948c807f19a46234031856203ea00bc1ff056225e48258405163608b2000c00100070ac489c4001800600040188a47148a005c227803f191202e40cc8569191e05f43328c911f3e175c2e3907d142e31020bec001000600c401f92ad191102e60008003006200fc64480170cca32445238a4501723e7201fc003000200c45238a45002e1804227803f02fa322c12b80491e5d095e01f80030062000423f844f1726095c0cc927b0fee2f9c00b8001000600c45c980830cd2320212bc03f000600c4000817d1916005c8f58c45156208de3328c90838f12d425987f482fb4f8c3fb87e725f200c40008003172600fc9f187f700620004001817d188a00cc44f417d807e4f8c3fb87d109f215e423f8236807f000c00080310ad2323a018c333038e05f400b803123121dbc78d803f1e420b3423f87e7265e177c02380010c02000c22782570ca6126411f8cc484af005c01881690002000ca888003002e00c40b480010666332437d82570c650cce00b80312796462212bc2ab02f9071e00b803123121dbc01f847f1f0a1fec38c84a082fb00c4024844f002e18041418259000600fc04680c102f900fe018801708fe46243b787e7258e131499785df1f0a1fec0008003007e4be49708665038e428c6288c4f13fe315a0e3c017006246247c287fb0cca0124227860108fe4b843b787e725f200fc963932f0bbe096400080030506018c300846d1106030424e864f0cd240820bec46d1105018e66892ad199500fe00b8031231211fc3b787e71f0a1fec0b480010006315497c92e1199e26f466440318002005c300800308fe113c02380310b1612843fb8f1b0fce1f440be803f0106018c0e38a551a4a3c844fe93a503020b34262849914c6199466888b7033200dc1f141c7807e018c0be8083002e00c423f858b09421fdc3e880010c02000c3328c5705be238c8d48e67146a3142031c03f02fa005c018847f0b1612843fb87e71e36011c0008003089e071c52a8d251e424de44fe8181059a29bc2628063033224dc635866519ae00de15591a9052a080c1ce80371079042e3b3810b09e9085636086bd1e49018e0c08ccf0b1602f43328cd7086a168c87e832500c622e20e3c17d007e020c00b80010006196c62a407394da281a01fc03f038e113c12b8199007e00c423f858b09421fe40238001000601cc6238a4f093a0ccc10a911d18b90cce227847b09ee000c000847f0b1612843fb87d10fce326c3ae836e857346640558dd084af00fc12b81c794aa071a13acb232541095e01f817d006211fc2c584a10fee1f44000800300e6311c24e8a1723d63f5c27b8475193500fe00b8001000600fa10acfe311d250520bec017006211fc2c584a10fee1f9c02380010c02000c2278a15042a15a45d1817d1e5e2e7a0bec001000611fc2648a5508a205f45c64215802e000c00082098cd22e520ebc01b1bdd071e00b86650002005c001866910ed068e15a9344806300040018031173a15a45d181a3255a2e7a0d1ca550062113c00b860108da00040018b9d142a011c5c681a3142e4ab42838505173e134c2bf84c913de149c9298444834700c400b80010006196c5d140318062068c0008017000615a4664866519962ac452a8cc48347011c00b8601089e) (q (ReplayFast.packedGroup 6 0x36a477383cf058644240c6861102d517a624580010bd244246318b9b190e372465e45e98066122c00085e90bfe122c000860d17ba3724004460d80660004904878b1f0a1f4c8c48eb31736177c1e782c3179517fe6438dc31ae60b0c0c1814702d517a62458001184a369c7218c0b1bf516ce85385c709324bf4124871b2542252219fc44f24e60234000833f197e12d68848d64867f4474000833f22122e6c643918906da1dba19fc08d1aca31d45cd8c87067e32f2205c44f03de49cc853805d1326037c245800116122ff41ef8e1b0046460448d88e50ede060473d8f1b27be06346e98d8124aa43e20f7c0df000207bc2058ca5197e318c46a8cbd09322ac453a8cc314da163435f84b5017a154c46344b598ea16bc0c189610ac24aaa205c05d1326037c0008b091cfa183420583cf224223946e98ab1089a1a6c2c781fd097a10e42d7921c83df037c000911d0816329452d8cbd0aee13e475483af18ea060405e811502ae0bec0f7440b81be0174000860d1cf644847548dd287c30964a3e439f9a420a8c1cec76901910dee78d87f301d50cfe0118ab6855f36a48228ee682d724a420540eb8066000490488a11b4d037e02e8001089e264c06f8e7d067e34fa06fc031000203ac06480df22320abc1bd80011a0e05ac5d9437b81be01744c9844f067f0aac07e4305893a0b9c32a92fd142e428c47280bb096a09047b5899706ca0d4c4158e68855f037c88c8031000203ac064805d1326020c6838e650f02203415580830192446454481550c6218cc8a285c70dce0abc37892532542034c1828cf5017a04545a99284860b163c9ee93fb0b650abe0648d430e0e151436d92ab1a79037e00080eb019200c402e844f01be49cc5fe8e1b02d70a8c69040eb80ba264c0188001089e05ac88c8fe114fa0b04319863101fa1c0c2e38a891a0e1a3401292a101a6111c0758bb323121dc483a885f0ed2338a075cd430d8a1afc075816d1fd103ae6a1858d19ea16bc0a888c71286017c1f080ea839b16349fd416b80ba264c000844f161202ac68b40df80ba00043608d16814b4004162405d8002037c02e82af23e205041e793eb02d603246d28df91142060c20a878b0f1a1f4c7f281d3014a0732157c00100ba3b845ad80df011a0be422785e90d0a39041298025055e032419f8da5060a11b48e3433f8002052442c877b1096199c76f8ab11dc90c160008b5b16b2034488e8edf1d7a3aa43f88df90f22055c08a846f1a4a0afc8ea80e709764a840c0837b09ae08140f7805980b2186a157c05d0002037c17c85e9089e2d6c77086851c820a7c12982b51c2e3b9453686bf073a11b44d5405d81be0be4000805d060a18341e780c923e205041578da902d637f420a88a10306163c98a430580022d945b3844f0d0a0714012829f27221dec78d87e71e420b3418280c902aa3af477386932556239477784f7089a1634959430580022d945b38033089e0ad49a29145052636a412290450a4e3b9a157c141223a0564773860f1bf9017606f839f00ba0adc8f8916f079e4fac0b5800101920abc14e8253060a002433388d51c022ac46fd4305811a0be40628001019210541828ab10b52163c4d3806112d10c1617c86bd03d601844b342af8002370c6b9858f17b50a367548da680bb0e7c06f808d05f20004227805d08da188a02ec0df05f217a400083050cee094c9c8877b1e361f9c79082cd0bfe0abc333833f1e363c8416686d10d261f9c75993a50bbe11e432886b70e1e3af402e8f11200e0a6495081fb0e4501760008d2503023c84166808d21f2247c0618bf91bf60a342c7861b110a017445c46d1852618c40fd924e867f2dcc75e8eb30da23baa157c001089e0ad470b9345228a0a4c14a86c503f6091410283991e2a16fc22682af25420cfc0a58aa28cef0c1406f839f05f217a40468001200a2b9c33b80c902aa01f43bd87e71d7a3acc72186d18bbe126480588e516460b2a33bcae7200a0ad470b91450d8a392423e86bf201235cc33b814b02da2482182c0df073e0be42f4808d00020a6c14f82a11086451457380c91c2e392436286bf201219dc23e816d1ae6052c438893d128601840f68917060a24d21cfc44f16ee037c17c80010bd21c341cf46bd81920be40f585af097a268c4e8829d0b1a3922311c0c10c450e7e06482a102aa2b2206fc2f90002113c018839f1a7e037c0e293910efe3e1435e8c2707be42121cfc03100020e7c69d85691a0e0a7c12993910ef61e043f3880d0da2385c06481550dc24aac69e8f49222a1d2e00784b10e473c5438cc5bf08991b8627b86e10e2f11344e4862c8dc300045448a850b7e38a478a941f1a791b463338d428ad3176c8bc870d227218b425880c905361b9c0aa807d0f02203488a85690a450e7e018844f01be1b04000844f0cce0e7c24e907317de30ac9c8877b0fce201417887150ca630942ef8487284d1b0622786bda1aa0ae206fc49d25fa0b942ed870d08da18b486a80de873f127414d839e8d630544579468585ca035423645699a7a13f42b446778b5e030c463462385060f7c441460f8afa3c8a306c5e900611816340847a8bd3000465d8cbf192e122c3338cc3156232f475484f91d7a132446a8577075e31d43f68c630302205c87c854b08f21c2453a439d8e5229b435f8ddb12d9) (ReplayFast.packedGroup 6 0x33d46838ce3036634f47ea8185053a07aa09fc001089e313452c8675093a374417882b51c2e358c5a08d7d26823dac32b40d98002036401b8747192d036601b8001027e447406c83710002059c6438b9b0046094497c91352301036688e800106e203640b380011d5231d206cc9a10002057428489ed198603643338cbe81b300044d08a5b02ba14244f6835d1d7a1fc43c88d251e420afc48f8181059a1c84845865101b217ac34685d30e0218b209fc08d006e04fc0f28bdf006e4f540f2413f811a00dc00081e51fa24ab40d9813f01d634943c68fe5051904fe000803703ca246406492ad011a3f440d98e431b4e37ec14e8183027d0a3648c80c91fa20adc09f8fd5051907960008c6303ca4ab465e437182ce32f2146c29d1ae6370c7248145282104fe09f91f083d712f421c887512a20adc061413f856e45bc7ea81eb097a2542075c18b1f6d00de2e6813f01d600dc1828001089e0a345448a850b810a3601b830501d617340ef8001089e05bc1b8828d03ca2d8c2e041e580660792146c16f06e22a8c2e041ef9ae64654721413f806e47a4075c037060a454c2ff8037060a00040758cf500664ab46fd8ebd0fe21e448ca8a23001103ae2ff80010b9a03ac721813f1a0d03ae2e685ff03de00dc1828025053e288c000860f01d61e2483a807f02860a32307cd3d2a1a338a306cd3f0d7e350a2ffc037060a285c2838505000217fc5618ac11bb917fe01b8305247217fc50b85090002113c26485831fb22a8415c45ffa55a00042278b5f057117a67cf85c90bb2397a2e6c037255a0c1206ac0d51c3507be00081ef1ba600dc1828b091326113c95685c1822a05bca7f84bf204a134c45e41ef800200dc18292ad1cf63aa426485831a2e3f6450b85091b0100de01b800103de374c5fe80210b824ab49028e7a8b8300dc00081ef1ba62ff40109227073907be2e08031000200dc5fe844f24e6386c0f7876f0fce4be42e645c1a21617022e6d2ad1cf5170602d86e722660a6c000803717fa0084017839d00f61dec3bf87810fce3e1440692f9009a39ec9e78d810ad3052c71d436d92f23af41668f88806f00dc1ce844f14e100de1b693910ef61dfc7c2917d0fce145c01b80010ad22ecc9d28ebd093230922b4c5cf089a016c5158a2d093a4af498592a086db00041b6856900062fba2b4c0010a2e00dc2b485cf00b6113489986a105363f3c3bd8f1b0fce000c7908ae3059a4c2c0b292f90b8115a62b48d0686db145c01b8001093a4bf42e7919715c64c2c1b645c192f2390a2a1c197066114069e78d8087c303440ab91d4873f1f44066439d80020e7465d8765155a00043b28d3b00622d648908df927d612b46d285c10b9a22840b2878b28fe3b7a1cec0011cf200c403a839d1a760c1461180c100420e7c72085d112f2485c16680c9054247721cfc001060a308c010848b16b62d64018844f04a2173c02d8f53089a4c2c3508ca109764a8476f84d31236398c36c81810b4e150a1cec00116b62d64018849d06f70bc432985eb0b9e0db602d833f889a4af49504305a47200c20b5cd3d27ae33d20adc2b501be18c428885130ba5037e0ad92c4819b12740c0809b177e153a02ec0cd13423132018c001089e00dc5ac8ee101be308c017803100420174245816b1c8209648c4891b0ede16cc78d8edf031a48246d2836d1bf1017601b800101be2d6402e8e79089e34ec157c305214d00c601b800101be017473c8031197602341e782c322123f2c31886331bf235940a0869f19e636940758edf030613fc280878883cb52048ca40df806e000402e8e79194a32ec0b58e41004a07946d280831a76113c90380de83cb00dc000805d1cf2020c69d8b5b223a3b7c75e8ea90fe237e43c880bd022a055c69282fb1cb105ae000803700ba42e473c40df916e37e201bc05d0002113c06f8033132605ac01b90a724e6175c2e381e5067e16cc1bd8025055e00940198001073a41145e491891a421dbc14d82a30fce18cc0648eb31fc2177c459439d984a0f846d3437b97de35cc721802120890cfe9398bfd07be51f46c041ef800239f48c48bfc83cb113c93990a7132607940f7815700020db43bd876f067e03445f78ae700423f3c80b925500f20a6c082813d02aa18cc07383d1019107be88e844f24e600cc245800103de00941bd8ee71f0237f21bdc025223a00cc245800106f63e041cf8bdc86f730946fd825902a21a720f7cbef1b86406c72141e5889e49cc8538993091600045848bfd07be4954010869d1686246a01bc05d01be05ac0f79119006e07940198001073a0094205877b06f6002482287f31bf5102e42f929500110e760008dc31fba35ca01bd11d00ba037c0b581ef2232264c22788b7000200dc09f94ef067f39941ce413f9d52370a01bc0d10066122c0008b631c8637ec0128151252a480c3bd81811e361f9c9d28f2113fa3acc23c82cd098a177c09f8651006e1f1a0f7c0011cfa07bc6c0814b1fba13f446a8dd31cf6045455881fd14da163435f833f1c36009403c93210ef61e0437587e7101a03244fe851d02da138446b433f961203520f7c48b0002447473d84f909923af42bb8ea90fda1fc41d78dd3102e1e440c0854b1e4243e438482cd08f219520b5c05d1326037c019848b0002113c0f7927308160cfc2d985e9197e)))) (q (q (ReplayFast.packedGroup 6 0x365c0c5867e8d3f10ac310875a8d0b087c42084950076076c9e1878f08ce171c82c804508b61a9453e80c3225e19de79390e08933126410f80470c231254233845b1d1d12660238499043e174e420849500764f0c3c784670b8e4164022845b09461a9453e82488933076c10f8047079b125401d93c30f1e119c23d905908b6129492a8b891e1213540bf835523a909de1e780c8843f48e410f42458062328c65c84191962054c1878319048a126488e865502fe154c49942459972106465886eb0b5632cc4f48977079a18ac10789e2843f076c018821f1c6a00c47628245194a0adc1e780311cda37b4064829d082a09dc9568fd51d8616b421c902284ef00c46f68e6d019210545a38b451a623b042c786671d9209dc76185a90ced09160188ded1d8a34c46578025048a39b40618253053e174c06482b500623b149d091451d921b1435f88968ba700c420a814f00fe1e0c3c087bf1fca199c1858ec9059a1a4c761818b207909160188b45047e0b7c1558ec12352054494a82450f023d1c40684990c6620a4761421f8062087c0e28aef0435087e5778031043e174c68a421f95de076c0cc8031043e39cc3088cb5056e1a1446c866b1db51a160cc80310b3239cc5a780471d3a0a7420a866b0c663b6c37d82770b523b4c33bc9a5031641544a946118b321214012852b853e3e3a1cac415280d087e0ed819915de00c410f8669056e4a949f5860e843f076c0cc8aef0062030c10f82b50a56184414f83948c2312140cc8031192a1844012926b24ce39ba295c1992742166444a852b0b5d087e10f85c5192a0a74651421f8cd2121464a8599043d195e7cf8eda8c47447476546118332011c0188b051a5e183e73789391afd17fe65a86651971076e89081da8bef199c66145eb8cd6355206dc0db08f517a616689228bb30a3470e82a11c5517461558b1d0f8e529a2e4c43505be0aac19145c5851a38641508e26890f394c1aec66b1971079614d939d0519076e0ed81e5069f19f485a41e583b600c40f2834f168a2d1c01b434fa472121c0238036851b0a8c2e441e583b60a9491c823e83b748e414681db08ce01140f28115069e0a0458942bf808a09267af8b1305020d5426a41e5a786119c01d9059092a116c251804524720454589828106aa3a3c26a41db80620a340ed8e6d1c6a34c46578ec1004a0a7c03d8781101a00c491c8ec504a60794761911d1b3213f40a582490cce3b22124c4990e2a092438b41e5804a01ec3c0880d0f061ec43bd8b47168a04541ae8155029603246cc94d301a20cec1a1806d042607ec84a861a83b700c491c828d03b639bc3348ecc83b700c414681db24720afc0f2911d247200942e285d1090a174e3348d368ba32b7c9c845c59a2a35fc182cd891b2d0796625911d18c213f452b804711ca11342588b2b03ca053465141db806248e414684870b8a00c491c81db057f071410dc6691c31076e01882bf008e48e4012830502da076c018829b053e45149d08e7308fa3e8410d85cd829635fa182c025060a076c2e4c29f00cd1716018828d192a00c491c86691969121e5828669169d0e763348066872b32d41b8c66919290db6233912f21c20114793435d909644544478d98851b0a9405e923922fe0a32182c0250546076a15fc481090a34d2146c2df0556421c8a286330646091410288b30e9a194213cc6e7017109de24c85f708f509ce0aa90651e8a4452131c115204a12fc0b7877d044e03ba12bc277044e467422642418dfa238210dc1fd14da169c35f894283cb0ad4318413f889a130c29340b7816e0a0201bd0910b8100c601b813f0061075e16f82ab2352086c58e801b0406201482e87c720c209e4a3741d1984613e487241a98b12500a01bc03705f2264c227823f027f464c01b405d85be0aac5e58b1d0c6618c40e88241063d00de02e8037267a4034018403780ba00dc0008a5b14b204fc0eb850f255a00c42e881e5035205841a394b918ce0e5413141e580ba00dc00081e5027e075c956839d006e00049e78c750b1e023455880c31891075e09f805d255a00c42e8921700ba04fc95680310ba207fc158909b0c5d04fe000803700ba32f409f81d700620e742e88257242e032212bcc750afa171452c8c9714b6054c7918c4d093a09ca0ebc037000204fc52c8a5b00ba075c38282c711ee05ec7ea85c90bb241f488841d7806e000465e813f00ba095c63184ff18ea061452c8c970f2a298409387991e2e1e343d188a1282231342f48cc2827f00dc0008cbd14b2296c02e813f1736075c018839d0b8a13e497c85770fd23cec7f1818100b645e438692a10dce1b7425880c90662147c0f5c14d18c507968cb8c4c83af454c02e413f806e000465e805d14b2296c957836d1899017602e912d027e2afc02ec13f00ba00c401b8001192e321c5cd8a59005e443c3b787e725f232f42e7805b089a130c7a98ca082cf3e9c15a81d6827f017418240d98dce2cbca60405d806e000406c813f0a12447450b8d171a0e059c2848a17189a447402e906c827f036401b8001027e325c0f28d1682cf00045d98d3d005e31da09fc03701b204fc3a3816683cb24646b54167800231346438b9b14b2008c33a92ad197e32f482084870ede1f9c99785df093a1f6a09fc0d9006e000409f891901924ab47e89245056e) (q (ReplayFast.packedGroup 6 0xc042e48a950cd2326a2e4c259008212541738fc5060a3f1c32a840f030211ec2b0899718f2544c7f0811102a62cc2180c03f01fa0114180883f17410c0607e803f008a0c045cf8a95276a075a180c0fd007e011410480b989f215e4052c48100820b9c7e18fc7019a205c3fe881c807f03f405280b9007e0c043128c52860300fc312831b193900fe180803e8b671afc1a7ca6d11150c0612c8023090a00a48c082b90cd20dbc3b7834f193502e602280fd017218945d040b9808a0824052c30101fa02e405283338c4a125497e804718a633340148d970fee3c6c30f82cd0ca619542f9871b25422c0c929844c814b011c2a98c510666125497e869311ca02922a9c259004612149e491808aa3125402384a59fc2126205cc4f90af2120407e86250602008c24a92fd008e4f8c3fc87f71fc63c6c3e884a518a600a488f89bf012631a416680bb0caa18b438486e70a96138405c44a5a7c61fec7c28023008e09648c084991fc20cca24cd2fd294e0aac58e91d101763c42180c0fd008a0c045cf86251742238c0eb439f858223aa180c4f90af201145c680fd092a0c045c8818b0bba0d762428f1b0fa21292180c04501fa18945d08579008e27dc18087f703ae125497e8fe1172e0c345c780bb216a18c431686db0a220c3c18bc6f70d1a17cc329430d829a212a180c04501fa18945d085c903af19945d240a59fc2125497e86310c5a113418686f1254217cc052864e81fb075c18b80310602011460c80fd1cde154476593910efe3e1414f8251206646bc0cc80271f8103f6012849d05ce19545a4804708f603f476586231d2e4ed447285530ac2366c0cc8ed10c62538c053859d1d3205fc18c904681fb15fc2408611008e180475280fc862f011418081d706ba12642d9858b008a0e7c012849d006217fc18b93910f02203414f8251004a3e3c8d78471001e3c542df883900b50c5e7388317223a17322ffc04700622d3c7398ed32722239488e87811b3e20348bd93fa8b6712640eb804506020d743348601008e00c45828f2f1ce112660eb804506020d7424e8031093216cc97e8579090200940238f8f0d4a49ac2e2815b033116ce2bc8481004a14ac73944998af2120401280470c0219a47c78b05015617121cfc0310b662fea1aec025055f127402382af04ce06642c98151062f11ec02d84f715e10abe02382ae848b4a6c0cc41d7860201140188cb11732075c1228cb300623254a0b835c848b01140188b99192a12042bc84f909421fdc3fd87d11f0a237488741d7806232c402381d719663a5c0cc8593276a3a5c24e82e70caa00c452b847b11ca18c42b0829b0582029c18b824483af127417386550e12011c2a084810af213e41828cb504ce066425087f70fa2153c0c281d718c10c1627c857909020b9c15c802727c63f0c787839f0fed0c060228031060a12649c8877f1f0a0c0460c84db1a650c0601893910f0220342a883011a6a447467086691a6e016c37389f48aa315449c845b3a72241d43fc802527c6306c88e86690bfd12666258cb117320c6e24292e124f2136a182c04500620c6c1828c191a6619dc7374305808a00c418d8305093216ca2ffcbc70d8230722d9c5b30bfe345433e8d7e8bff00942ff8d3719c21b0602d814b09fa1b9c4f245ff8bfe19f61df88a28bff464c6cf45b397f6464c60e4305893217fc0128031060a09642d98d1528fa35fa2d9c6010062011c33e85b31a6919f612c869d0cca052c6d188e31b390c160188bc7060a2ec22ffc4810062009433e8c191a6639bc6cd8029031a480c2ff81491d9a363474c467d8062009433e86a58af212049f18f8f0ff20a6c83a885f2266367a33ec02527c61fe43fd90751f0a217c03c819d19c209648c044998062126433e911d1ce119f601886230cfa44748c98ed28cfb447460d8d3504b21a7433281550daa3b5a24cc031004a120424c8bfb1a2a39bc014857905722e2c73944998062126433e468580523e0233ecc191a6619de2ff8611a3263b322ffc02904b246bc33282a31da23f8474c4499806212642bc8481004a3e3c14d82a322661da474e45d38dce539224cc6010af212040128f8f27c60a6c3fc8fe308da18cc373910701710c6e64a831b17310f360c6857925010c6e6258cb1063600a424286011e860ae43b785ff19660d3e78d91170d250c6e8c98cb485732f4c7a14045808a491418d81bd0572011424e8391069d0c6e02282b9093a47a4560834e857300c418d8045168a0ae218dc045248a0c6a1d4d2391ce50d3e308834e86db224c051431b8636011c308831b008e011424e91e9069f11ec33e85d307990c6e0228047057348e415c42bf997e1afc6614257892a087e54585d083b721041b64045843e0d3c0224081830617b40408952808b087c0228391057d0116360821f007601147d98684808b087c9e1803b08ce416424a845b008a1e3c42081db02fe095c7af831b018619da18dc2a51159095e24c80c9043e1254233845b007641643c785c72786076c8978b130186095c18b831b054a18cc1d486dd0d491b0610f849500763ecc360847a8db31e943d187971e364bca24cc499008e0afc10f44a598b24c1215fc611216a3294420803b2786119c25282bf20b11b063c7846708b6495235ec00d2405126610f834f09311ade240926a8d43) (ReplayFast.packedGroup 6 0x174c99040d9817200fc00580fd008a03c406c84850c4a162c012852b180503c605c803f001603f424a804501b203c4a3c85790a821214012811b1f1d08ee31681bf896209e208dc2a3182203ee7f085d081e3011407e803f01720364005858b004a27dc3fc907510be51e461a911d179d03663128bb8817300fc00580450c6e02e4300825901b2030414180fb090a00a434e929b057246bc1b780f1051a146437e888c81f70114300828304b2009407d8541090215e47c7888505360a349d085a681f70114300828301f6162c12c86010cd2221468d85a30b6607f207dc66904b2009408d8cee81b302e4005802501fa125402392fd01f612042bc84f927c63e3c3fc87fb053641d47f18f8500f247dc0a081050c6618c405d80d881f702e412c8601001600fc01280fd092a011431b80fb090a00a434e891b23024a6c8d78665028205540c0876f01e20a6c78d85750e920b3432985f5216602fc9f6815b83e60e2418f40fb8172002c01f80fd0b1603ec24a92fd004a011c0ad8e6510be01ec0df829b14fa18c492985c70176339c9508b0282b74bf412c80470efe1e0483a8f85101a1fe47a186650942003c238815b05360a8c31986310dce02ec9fd8ce719da090466f415b804a3c542df86310c5a0b0437393fb264205540df40fb8b160964012815b19f2447420580090efe1e140a584fd1f0a3e8c9908f4309621b9c226800f01f618ca0adc259004a046e9bd929481f70a6c92740b9801600fc01280fd092a02e4240857901f63f2416692fd0d6e51e408d92a32021046e012804709423e3c3fc829f051a41d4677885f02b6337207dc0b90af21204005803f01fa046c11d8301005215e42408025008e03ec7c791b105360a3458a8bd4860300942958d1c847715e42408541004a125440e8f8f0ff21fdc3fd829b054641d478d8f8510be08ec3a49181059a092c18f82d7886a174211dcd2b0ed233a208dc0b9001600fc07e85790902009424a804725fa1adc67d8029208a002405d8ea50c6102e62c5803f008a02e4060800b01fa046c31281bd0c6e0a0c0788d4d1a3a094444285a30bd503c624280250a5603c208dc0fd0c4a00fc05c811b1bb20c6c67d411b801600fc05c8025252a41d43fc8d970212015468e40b98b1603f401f800b017251e40de849525fa0be4023863701e2353488e8ce91146052c3c289271f4503c601284850052447c4fb87f90fee1fec83a8f1b1f0a217c0488093230203c41fd824d023502e607e803f0016011405f9479004a0b7c24a80450ca617d405c8f8f053642ca05cc471090a353467d869302a22fe46aa8a6d26421cec463403f801603f4022803f04760b5c05c8579090200947c784a10cd20a6c14687f920ea0bc49a2885f17850b5e27c85790602011401282d709f215e42408041180629349c842d789f215e4240804121b23f140668be307e2204a11dc03f09f215e424080fd001600940228637060208ec334825905720c14250802b005a0a0c3fc87fb20ea3e1442f91f705e2023495a8fc7018e078c0f0819712de25dc54c8a9d06ea0b5a180c481008212542f7864f08c61c2426292b1094108ee07e800b007e02e402282f1256a3f1c063819701f715e424080251f1e128414f87f9125a361201fc0fd008a00fc07d823b152a20fc61a423b892a0b9c86c86551f8e08ec61a40fb807e03f4005804501f62a541788045256a3f1c7e480c70302065c80e80631b6903ee02090d91f8a03ec2c985911c164ed470940fb892a0b9c32a8fc7030201047e290d904760094705929502a21e047f2902c807f002c07e8045007e03ec54a8669180103ee9fb8041092a0b9c7e286551f8e0604207817d17c2164c07d417d85ce3f1c24a823b0ca903ee012804717c24a540a8877b0f023c5c7f281d308f64cfc27b8fe12642044437383ad0c5a43c405d8bcc807f162c01f4063829613f44ca403f8016180407e8045007e0a0c1788259256a3f1c59680c703c607640cb8911029619a46c1403f84b2009424a82e70caa3f1c207847b09ee15844cb8fe1022205541519321235e1b9c007924f0c59002e07e804500162e7401f8c4f090a00a40318cc501f6331c7e482cd0c3e3c6c56b40fb80c6331401484850046297c24a804704b23d0c48d876f031a3c6c63280930cca0b34665847b017618b42898511062d018e0148485092a018c6638fc90bde0b34327861f0e2a1092031c029090a3d0c3b78f1b01260b34349817c807f002c07e8063001600fc07e80fb0a82125402382fd85ce3f1c095c655081e129499f403f801603f401f8063907e331a01fc00b198a011407e8a95198a4ed433280628017188c27c85790902172418080fd007e010424a804527c61fdc3e880cd28da002c2f785dd0c9d002e9f187fb1f0a1fdc3e887f90f5a1e5c7f185790902008c24a8c9d0a920a0c8878053001e002c0068011020a4bac17884f900824ad47e3917323424d244b782fd030207844888c690962153c4bb814d0256146c397864885fb010495a8fc722e64d244b781e101de25dc19d82fd0425033602082e7019a3f0a311c04501fa00fc2e486230c4a2a546664623892a0b9c86c86551f8e08ec66645c9807e03f42e485ff890215e49f187f70fa213e42e6c2f10b99177651484628b9b4ad4066c0cd1f8d172601f80fd008a))) (q (ReplayFast.packedGroup 6 0x1414283848100463f3c07e8f8f0ef63e7c2c28f1b1aaa26fc6dd40cd8016125402380cd033b17bc327840d25fa11ec7229340819b002c05c8495008e033423d92ad0a0e1414090829f16220362066c49508f64ab4283850516f60332078c0f10015056e0f2812184b202943c3836e81e3285c2828507008e4fdc07880fd808e494a078d3f7092a524487a40d985360a349298aa8819b011c74592531f3e19ac78040b9a55a095a052d04d235d00fe24a92fd214617cc8b485d721e9002e0228031001600fc5f680a502b62fa2052c49517e22e4c05c8bf30af213e40528bab1b2e13e42bc8a21008e1fe43fb8fe306ba06345e080bb0476113205cc17d223a2eac0908bc0807f002c018803f1c6e322401080b91a12033406c8e1d0cd207147e482cd0e921e243c590751f0a3f3c183918081b300c471b8551006238dc24a85d0819b002c01f80b91a1212140188e37092a033470e8669038a3f242f782cd0c9e1d2438a8f1b29d63942066c00b007e02e46848c89019a40244718e50819b00842428ae9008e24ac7c740b9801600fc0188e370172033441f8c931c390336020849505ce3f147e386551b8a06043848587246a03c205cc00b007e00c471b80451c962a5401f800b1c9600c471b808d01724ed43328e50807f002c018803f190a033462280d901fa32040adc625192503f624a8a47008e4f8c3fb8f1b137e316c07dc0bb23a103660188c851916311401483331b2e1fdc78d861f059a1a4c11b40cd8062002c01f8c850bfe002c018803f190a01146458a95191643649da8237038900fe0058031004200fc0668e1901f634142428669038a036471c8579171503ee01f800b019a00c401080fb1c7212042bc93e31f1e1fe414d85c520ea228c17893451ae103ee0188e190cd6505c71f40cd801600c401f80cd1a0a1214014802101b238e47c08199208a35c42bc8f8f13ee482c14d87f9020a18cc7f181bf21d1036688e867d1ae1033601f8021008a0aba01fc00b008a036401f80c1019a12042bc8625038a4f8c94d87f90fee41d478d90cb028205541ce8669090200847c7829b0a8234046de920b0fc24e840828c82819b18940e286690c4a07140668d011b2e44743fc892d1ad900fe06c800b0bfe011441f8a95092a407417892b5007e031a06cc4950042002c023804501b203ec2a084810af24f8c7c787f90fee1fec14d90751e363e1445180fd0e924604166824b0642195418f80bf086a100c23d40fda5fa090466d40fb8016036401080450c4a071407d88e30b1607042428d971f1e1fe43fb87fb053641d478d8f8521961d248c08155059a092c190831f017e10a4a7d40fb801618940e285510cca395a06cc49505ce3f1c32a81810e1203642bc84f901e103660208fc50042036494b90cb081652ac6e340d985ce3f1c0c080411f8a1e047f2817d1b8e164c0a8902c819b19a470f403f80823f1c8d0818100c635da005c04501fa002c01f80cd01b2056c70a8495033a0a8c07d8c0c833b30b42408025092a011c1808f8e82b70364300840911c6199461940d98c4a30ba066c03f0016009407e849501b2150424080cd0c0209640ce808d0052460434e891b235e1dbc7c2814103020a6c78d87fb0e9227dc16685750ca617d40ad836f1c2e17620adc045216602fc16b815a833b036406684810cd200fc07e8495033a346423d84f7103a15fc3fb87d10b99067600580d90902150401f802501fa12540ce857f1f1e0a6c15186331a4e533486d94a6833b150424a804105ce3f147e3865503021c2423d84f710f603c62408a110941033606c800b007e03f4066802923620dd42bf819c819b0364005803f01fa09e4066883f09020094742829f17ad033613c80410902125486c8fc508f6381427b8587277a3ddc06640d9801600fc01280fd092a011406c8485005203c430082591e861a7448d91af0cca1dbc7c2814103020a6c1518f1b0ff61d244fb82cd0aea070c32985f5060a1a4c1b78e0908d210a40ad4305860a1b5477b40f181e200a48d8831706eb18947424317833a18942cb88e31df50676242802513ee3e3c3fb87fb08620a6c1518f1b1f0a1d248c082cd04963f2418f8e0508523aba078c6251de50366005803f01fa03640788305033a23c2182c6691d0509e63128d4681e3011407e800b007e03c20cec0fd0237011454a40f181b212540788a951a32351c2f7864f0e2a19ac6a540f19a8a20fc77940d9817203c408d817d0b2e036208dcd4500823f1443d40f184b203c40be88e30cca352a078c4951a8a01041738fc51f8e19547018181081e4cfc7f08d8f166103664718d4a817312543128d471de60b9c50b88df1f8d00fe0058045007e02e406c80f1023619a451285790902009402393e31f1e1fe414d828d20ea217c5ea8bc28237046c33482791801046e3348bac81e302e400580fd092a0114078811b0af2121497e8025008e4f8c7c787f9053641d442f80790482067208dc11b04f3162c012848524d627dc7c787f9054641d442f807904f2067208dc495008e046c180c4a529cd046e242802513ee3e3c3fc82a320ea046c42f8bcc84f3143c9e7938717b1046e3b4811081e302e401f800b01fa011408d8bb7090215e4012849525fa011c0788f8f174e0a6c120c0bb0c61046e012911d174e162c078c4fd0296) (q (ReplayFast.packedGroup 6 0x20340958717004a01ec3bf8f850b7e3c540adc00f221d04c619f862c82571a7468b40d9892a011407d828300160f7c00980c108f603645158c27145a03c206cc495008a03ec141800b07be004c060847b01b204ac0988843053e2c240784131808a0304090412b9cfa046e14f812081b3125402280fb0506002c1ef8013018211ec06c8ee116b22d6c078c0bb110e14d431686030d2e067444440d981f6011400982830182002c1ef828d01921254012815500f6218c3bd8781101a0364146800b02ae44740b540d988f60554431813110fe447427b884f0c6e2d945b38d3f1dce02ec59d8545110e16c436b8629105a03c2009c04501f60a0c00583df02fa04ac6138c23037e004c5fe8e170cce30aa009c00b019200940228bc9029601fc3c08fe50ef63c5c3c187b10f7e2ff4020811b184a03640ad8a5d20ba2f74009818103c2076410990f1074e242a0dfc045001603ec1ef828302fa04ac6138a2b03a2011400581bf184505f6020829b053e0a349d08e7903fa3e9c178934520ba031c5968d8103c6076473d814b0af62442095c041008a03ec141800b07be05f40e18209041a04aa0d0c4950341083673c8e17041906867e3865503424cfa106c6671dc904ae0058da51cf20114064814914ba0bc482e80c703c20764095420981f60796022849505e2075a0e1c1c3008a03ec141800b07be079417882b50da107960f2800b019205540208495008a059652e82f120ba059406341cd8dd607320f2c00b1b0203240aa8a1709ee010482e81811329070e02280fb02fa285c141800b07be06fc0e181d083af010495a91a1018d070e1d88ac1018e070a0e8c49527ee02ec50b862d0e061bf49268a6d0be60b120dfca17008212540058045019205540df8fa9018d06fe0df883482fb285c27b93f7001603ec5b28ee11f9e1e0c3c087bf1fca20340be8da90296074477388e50e2d07460058da90296010424a81d11b9e1b9c37e8ff31ddd07460058da9029639f4022828307be032406c8dfd14ba0bc40b2905c82fb03ec0058e7d1dc22d9450b93f70082011414183df092a447405d8ee702fa07448d082cd05ea0c2c208862d0dfa436c5a685a7297a3bba0e8c0c71bfa070e41a8151037f04bc431417d801644747738e7d008a0f7c06480d91f5237f20b2d17302bb0784095c9090606242a07dc49525fa03ec0e182f913260e7a07dc00b025601145cd8cbf197a0574626848f04b2008c07d938d18c503ee24a92fd05f2264c07d415d892a0be44c982fc82571254005804502ba04ac17c899302c904ae0958bb3004a125497e82f9132601ec0be8c2511ca47420bec781101a1dec611817d29d22f220becc23092a4bf417c8993017618c431682c10dce03240aa81d082570be44c9849500820b9c0be812b1e1d0576005849525fa0be44c9815d05360a8c06488eb274217420aec00b037e05720e1c2f9132612620dfc02500f61dfc7c282591e86003ca678f14833b17cc926416b804a01ec3c0880d0efe3e1412c91811e8634ec3a5816a82bb0be44c9849502ba059614d82a30c6203242e385d71fc205942e8415d9dc2009403d87811fca057469f8029101a12540f4819d1b52052c8228ee7044238ec6fe86e715fe18cc77782c10dd603220cec07b0f02203497e82f9132602ec88e847b0c6218b477384f705821b9c0648155264213ac8c1415d80820b9c7e2817d1f8e37f4773818102a240ba0adc04105e23e9c78780c70302065c9788bc881fb1dfc7c2918081e318dc33640d98afa0832066c6eb1f7610640c089bb0791002e005910b0062033407881c50016036410d40f18016011c24a819d019a03c40e28a470016011c0e0823681e312540058047033a002c0668045038a03c407e8dd481e3033400580f1092a4bf40e2804703820dba078c49501e20a6c9f08b1d06b6087a078c49525fa011c01f8fcf0ef63c6c0788749059a194c2f9815c81e30714023866503823442066c00b008e011401880cd01e22e640ad8675037e2fec3358c210b9e3e7a0dfc031008a4f846048e6520ea1fe45d8848500b61bec9998c2082b7011401880cd01e230740ad866917f5056e0df80f18016011c24a819d008a03340788ba102b608220aec495216a43d42eb907c82b7033402280f100162e8454581d681e312540058047033a03c2090c2b510f903c600580cd008a03c40ad92ad0241056e7178481004a0a345eb4121980219a461a40f18172002a066c00b008e00c401180cd01e2295c09086751896056c64a825109b61dbc78d92ad196626fc4cd8c6103320574243415b8062312c9568cb327c200a4599819900ba32cc284857f0c8a4a02090c0f1019a00c465a8371037e03c60058047092a0674090848100162d440668023008a03c40ad8549216a141c28281c314764e3451f41c3808e37720adc12102b6002a0e0cf9f0bae171c562415b8a82095a090c0cd0016011c07e90b5255a141c2828a63193633349298f9f0cce334207ec495008e4f8424c40cd8016442c066800b006203640908a1702b603f2090c04703820484334829b0b8a2c1407941c18a0a141c0238b4f1ce6494c335865681fb39cc07e8d36837f002c06cc047047d03360058047092a02e407880cd033a056c5a881bf01b242d20dfca8d162a03f601491b081b31414283804701b2) (ReplayFast.packedGroup 6 0x844332865f04ae464c3948cd31df20544536816100f5084606c87290b56197c00582470e520b0458082112326199439486130d9a01ec1ee86328423197c39482c11602161444e8159134a27a438186c51e5a472c2e7835506a209ac4e389e3036a08444ac81851af5036632f872900160b045808047037a4f842149109048e036444e86b501be49548e840d9a7c20362123c00b0cca091c12bc1990c4a3842123c72900160b0458085a708521994160858502f202d405e919319a63be46dc8d531876052c01482ee84730c5411c41bf837e06cc4b242419dc6198473c41a983164f7c90781a884774dcc27f8da484730adc2568633052a1b743e14237855608e2119c65b0389074637581d08463206c04b41e5937e206c96e41c3846e08ec73e86611dd904e609c800b046607fc82582b112f21b742028b1b05ee0d941b38353038618c454b8339048d070e82586dd03860ab43e141c3a42e070a09cd153057a08cc09c81ff20961b747b887c3046104e6119904b07ae4cc44bc82db03fe10a498481e5027101ee03d87430e6e253211fcee30af63ba211dc6590cce39fa11bc66b06de197c748423385622d72117c7250e3e0d4433986c684571a6c8bc416b82d6232c39888c6843f01d4219421b845608ca080c6c90201083686a827081331b2404c4209845e4fd20acc74102b107be85f82f283d714bc1bc40d78a16035a0d7c6a7035d07961538d6080d3110c03440d781ae48b20f0c1c102aa0782005c003001507860a68c6083b31abc0cc41d182aa4c820e1d04b1f5e043a0e0cca31b16052c74c41a1833237b20cecc9507c639ba018c031033a0684a818dfa837f03aca6d8cf4806300c47fe8e00834316242bd8df8833b16744fc85851c0505f645a8587285905e64558739119505ae3a1873711a1059e365875a82cb0074257415d82ba28243a289e882bb1d0439f873b13cd0566396873f13d504fe39e88cf110222ba09ec7330c0e262209cc5a703e904c635d93e882570344926813c82430344078411b82361a1c4e7411b82360ef41d989cc823727041d689c6821f07fc158823081fb226c3ee8d9302963aba07dc0c911fa07ac65d40f1a49a04e203dc9430e62251202ec3c50782271a022d313269e3fc2018d2cf1b7d002e00583cf0016011401882b710ce01ec02e40db821e05e203dc00b079e002c03d800b079e0be44c98495093102ae2d4888480bb02ac02e40b980522cca055d1cd001500fe15b803e80f700c40228aac807f021c0458159018900c66b5800a8027164ca1c400b8016004c8028ae700f634bc022800b00262fbc01f8d07005202ac6438e1b006238d403d8b511ae6008406488590ef63c6c95681ee807f002c009807b15ce4014697800b0062004c71a803f00f502ae009800b006238d405c807b801600c40098e35092a01146438ae7200a39040558625038a0f7c141807b018211ec06d814b01e235ca06dc0450016004c5f7807b1a0e02ac0188e350c4a0f7c34e8c8680f7002c0098c87008a2fbc0558e41006238d4312828307be071403d900503a235cc0208f6300c502ae03d801300163904643804517de00840188e35092a2b9c80282c10c623f8431980bb1c921b9c6b9814b09fa4024990407b8016004c6438e41008a2fbc01080311c6a03240aa807b00f21dfc7c2862507be02ac8c08d068157002c00980451c3600c471a862507be0a0c24a804102c901ee009800b006238d424a90050931004e00580450062004c60b8023195e02ac736829f04a23f3c3bf8f8501f612740058031002601ec5a38b4506f502ae8c9807b80160114018801300f6425c760407b8062002c0098caf008a305c06d8e6d053e0a0c7628259004601ec3bf8f85015603ee8c08d30815700c45a38b45015612740188ec5195e305c736829f004601ec3bf8f8504b203240aa8165004e443a06dc00b008a00c40098caf00622d1406d80c905823f8446040db80623b1460b825905460aac16f86d081b31ca42d340138c4a0364009800b197e296c52c80b9192e07042fb40d98026002c02280d927c21c141ef828301b6030485a8121053e2c2414d88431c59036e00980d907564fdc69740d9804a004c24a800b008a032415180fb01fa0f7c14180c1255a42d428385050236052403f88630f061dec29685290f620364095866702623e7c32180db0b7e494c10b8a851d362b02098cd4310963baa095cd3f10963b9a06ccb0901b1046e5a88aa11546377207ec0b9002503ee009803f94ba011401f80c7092a036c95682f1034103664a58ddc807f0be44c9803e8027002c02280fb07be0a0c0098cbf01b203f40608e17057e0d3a07ec04501f60a0c00583df002632fc06c8167018e0bc470b8b2d0341036600580451736008c52d8a5901b2313406080fd18c64e3c65e8acf11ca113426192a10be6149a07ec49508f6296c52c80f081b3002c0648cbb00820794631814d20ba29740058c97008a031c0ec82f102ba4172009c04501f60a0c00583df0026030406c80fd0256046c5fe412b818204ac08d8e788257030408d8d81029604aa07ec0d9092a011407d800b07be004c01280c901fa28ac5168c2317662f2442f877b061a3094472813f0be604c207ec0c9004a05ac69d8e791b4a03f442c416b851a032424a847b09ee00940aa807b0f02))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc0c0872b000a480a124d3cf01f5091e0a493cf1b5908ee08a935a8337066c6d64085a24202120b5c0011d9d02160b580852472002c18c8085001605ac91c81db8cd23ad20b5c0850016330464b80b1a4720c5a042c0850162011c0009025022a454c25f820702de170407783570d6a2d5c0ed916681630214058800b022a09240b5800b022a09243f28085016201bc91c823b048e196c73a42478002021211dce911d0a39cc2bf8314816348e40058115049219a400086631db102160429025022a454c25f82070c3a05bc2eb803701de0d5c35a8b7303b60d22042c06f010a39ec73c84f90aee39ec0058e7f091a48e473e8115049239b421f84c90ce21fa43f68b0708ed021691c800b010a0c047744085801604541249239010a02c4964823b05fa48e4964824705e7197476242478aee10fc264865d1b52052c123877b100e44542589179038a0b7e0128826848f12343e89465068102c6042800b022a092491c82df01623b8469d88371d8102c60058115049202c41234249a472119c9e1878f16261c7401d84bb0b8e3c2c23083c306ca0922123c4f92472197469f8ec51b5200cc0c6814b208a001439540b1822a48e400594d3070202c4897878f1626091c11340b18f7615dc27c92390016127c32e8b67017618c414d8332810b045491c800b1de23bb40428ee309f215dc1798d0d0162419c96487e51d8e092c6d5814b0672000c72343398992009403f87830ef61ec43f38f4908a2003c92e42f380163b8c0428b6b16de0ccc1798dab0ef64402199c46f096212ec977815501921bf41cd8e24862b132423983148633327432d8c9e862f197465f4315887e13e497587e91026114431f854a860f121484e43059d1a196c74543038cb63a12180c65d1dcd0bf632e8ee085e735046d58ee329d23ba2177c07f0f7a0c2a16fc00b1e6d0b5e32e8eee858f063463142c59a2e06346c042af8fe21e44981428d8a6201f205cc0b9188d09e61c086cb29a63e4a123c115048d09de35c84608447409451184bf02c603441114271975206145d3426b8002312a0a2c583091e13fc0a286d92835091e216816d048e078ca2942478ec245d420781f284830084342423f944e32b211cd3cd1e8508be0af924d114908ae01d84a709461d5400f4225850621f2108c3b3025107465c481d101d9076e2d286ff084d01a69e1878f010e4384034822503b504ae1d0812a83a33d7c07341bf8dce4fea0d4c3f3022a2c4a0bcc18328350566233901f092e05643ea416b800239c20aecfdb16fd05669b28458806300c488587291f4205640058031247201ec0ae866104822ff427c88bf0c4a39b20aec15d02b2002c3948031048e48e403d8e7f185244cc0b580c90d06105c31284d31d8e132450189d90e624eac500416b8e52002c16383db1c8e22741288f2d071652f20aec05b006105668c980318e52002c01881c2810b002c150829f01921c3472340318e52002c0ac883b02ba329416191091f964cec0a092a500f61ca4018816b0e1606fc0428659019237f461381a91a7d05ae0058c291bfe35040d4827682bb002c3948159107601ec0bc815d0e16160400587291076196465f87050192454c0e282a3055626ca0aec00b1982160438280c9001605746ff841902d618ac812416b80161c1406491391c8e0a8c4db855f1349057638280c90016454c0ae8e470abe0a8c0b58319136d05e60bc865902f21c2c005872902b220ec37382f9132601ec7708cbf16ce13e42bd88cb042237f405a80bd1a7e309c0f280211b524c840e891d1028216ec064421189f205449908945004a450c0e2417980161ca40ac883b00f63304771823f09f208e40058ee30dce05e46ff81512642009489c8e4682f3002c0ae855f085226dc06491390546391a0aec00b1dda1ca444e8179045620c405e8e47297a0964614415982b20b0c319415982b2084417c899300f61ca4005865916ce05720acc2110e1601ec00586591dc232fc27c857b02b20b043eb822f019105663948b010c5e056450685d70e762cd45054211801601ec5b782f913261ca4135815d84e21a6c319858102ba511c1084271a65a18b2135c07b00163304771823f09f218cc11cc2c1057a0324723822f804a0742105c78f00d24f0a06ccdcb1c9e0544647407b80f61ca4005866b0386197c00086251ce901ee8c980d900f61614394800b0cbe19942b78e1108320d2c117883b0472082c44e8271136e4a94669816b05460c54107c9790389082e394822b1eda20c42af81c5297a271c107820b13c618ac4d242398dce197c3328e110e5215bc20c85851df2054c9ee880f0f0a09ac44e8271227226dc0e282a319a608e40434271913a1ca47cb816a84d71ca41158f6d1062157c0e294bd138e41941058cd305862692117c5850e5209aca23822e84d71614394815904d609c4506873b141509c63968731141109ae59a85d70c59036632f80d884af176c8b3422f845e057206cc66501b1091e41d805a8423056418c88cb0e5a23220acc1590dca27a206cc07b090216148c980012212011c394800b1d76334c76c917f187600847c782a3038a429409c407b85820e94005865f0cca01ec4dc866e80f705dc06c87290b56002c1608b010b0a01ec20887410e722274506870323261b1203dc0d90e5216ac00582c11602) (q (ReplayFast.packedGroup 6 0x46a2088c0b5022218940fa4111816a18940ec80b5022202fc31280210cbe196c6cb87fb26863e148c08e13049610aa0ecc6370cb607ba088c11103b207d2104c01d040608141cc834083eb197c32d8fe119a9076624186370cb607640f7cfe10ba9076601084290582365c3fb87fb1e363e14a6141118c4a02d64c98111016a07060508f7e816b484c8c981930906091400080750a2e464c05a846d10921fe483a90cb028205540e08b21032e3d5492a8448816b464c000846d10921fe483a88a3016a2a7c85384470b8e08641cc92a0816b21243fc90752196050421480b50a2e065c40181f51fc2169a088c483022207bc0cc800103b211b442482e50ff63e141048d37244a3412104c1991092000424189370326359418841d9800207641048c4a83b3173c1618fcb089a18bc0a084b10dce0762104c1990002469c1ae41efa326000488481938cb632d2088c4832536264c0cc919310921fe483a90cb02aa000423688a30622429c22385c70962064c9e78111169608720c9c0010c6e150424f8193150223d405d814b0621064e31b8541093e00040108029208a0c4422080ba81b303640f7800b04c2125c9fb8993032624742c982090c4a484c6698ccf021242a463584fd028e270c2588e331f46202c3bc87eb00a6185427a42098c4a484c6698109103a1fec7c291f72232323a0c9c44f011a264c01082090b264a5c0a8877b0efe1e0483a87851e2e3e143f58fe50ff209f43128109209e40cc84192e11f46073c016802b07ea0dcc23884b326421d0415c861509e61acc26688010f421f3c196819285732e145c0834c8413008424b93f70b16082470690a9081600243c2814b11d23e8a104c0210a2e20743fc90752196102c148820884c3002c06c800105c603640f781990ae24a5c3c281511f46097e2588201889a111c2e7846c824b1e943d387971f0a513c09241ef83de42fc1008001049b442465b4201a232080485f8001016a38f412c825f1b42228c031877f03023e141268f43251e3b5212fc001016a065c12691ff1da9093615c802726d508060009193217e3b620f7c99304ce07ba06cc35b01b20d3c0058a8f040244640008cb70052323c6cb87fb0c4a3e147a18cd2840300a42428993049a45e42ed82bd1b2e1fe43fb87fb20ea3c6c7c288a3219602447df814102aa0604125857304c2470c3548201068e2cfc0788d94849b00840148485132609342a98afd0b16365c7c7920b0ff21fdc14d810520ea3c6c45190cb012235ec0aa818129a638c419890f907a2495431a424d804200a4242858b1b2e3e3c90587f90fee1fec083810d20ea3c6c7c288a3202202447df83fb049a2bec12f424d8546093416a87b70f261aac55583e516790d9e234807b02210d068608340869f03641ad899300020d2c0058c55069e18946a9434f952200041a583671a9e20743fc90751146432c1a7815507ca34b21b3c58b00422a449e78ceb09fa052c45193210f0a1b9c7d186650962355c2268b03086a168c3af871124a50d0695080e881b30d6c28b8341090a00a41b38199001631f4010858b1b2e482c7c787f90ff61894082829b20ea3e1470890cb009e3d0c0a080d90412092ca4543678002002c33c8029196e24e45998c6b00ee333a1a0c00106820d2c2c9800b18aa4a5c0a8877f0f0a3e140848fa3096218948bc8d5323ee343a1aecab519090d6e884899306b613f41ae81990682002c56982c30116050459583d30962383416bc2d708990d7649c8001028e164c27e834b0016189416183cf1aa634b408491391a1e47dc12c87710eea1de47f187ad1fca3e8c290908309620ef41e08a0f08990d6e6b28009069e002c161808b15ee4d0c08487fb00463e146bd805322f2176c12593d2869f002c675434b801634e21a0c00b19f90cfe27c88e6867b0efc732433982aa06ae56f90ca831f00d40d5818f0c350cce0a9857d066504ee287813a8667062c7838a50862f124c80543158df6169425f89fa860f11fc98042fd8906347a179c481060d0b5e24988ac810b48e404282498e52002c0e141a9856a47ca058c0011a6502160588085001606a412480011cea0a3632d83a88493021400581a90162002c000923903e5091e33186691aa507ce331819b8cd23b6206ac14b1eae001435e40b1a242021405881fd01aa145c2818e7713d903562d18c971cf2035406486fd085a1d7c38882fd1612252c0f9809d1cd9035691c91eb1a2e002c08a93cf1b02035473684931f721e3c58985c71e15035691c8e7d001639fc58493790fd241d419e80d48163066c05841a989263ee40d4878e8163002c0588cc08337021414681410336406428180c913da091a0cdc28d010a092416b8ee50296066a16bc2490282168c37e842d0ec648e41f6428d80160a34778923905ad0a36042828d0dfa168c216876324720e0415a9350851b0214064828d00163bc48f58d43054201f43bd8f1b1bc63b242498b7116e6402c04e428d810a168c00591eb022a4f3c91c828d09263ee458983f30f1d0a36064828d05420bcc32e8d3e85e701f43bd8f1b1bc60bca146c0c90542002c6a08ec71dda00cc245828d00fa06043bd80031e361f9c723809313fa009416684c50ada3c4414c81fb24e10c061d6915e85fb052c28041f3a3d6345c9e78d8109fa122c019811502da) (ReplayFast.packedGroup 6 0x264c4e1847b0aaa0cd42318973003e090406e854710dd040628b812f019e069c2d4817d079e019c09a84970082040415b847b228a1a0454d92c1051e118c25484d50a2a0d5480792bd0692046a09ac497008204d20d3c0cf0a2e16a40be812f018e069c2a3817f10dd079e28b821e825f264c9fb8497025e07668f882b708f645148a341a7818e0982097c0cf018e20d40d3849703b204bc23d40cf845a079c11e80ce84830ad48ac423d8082125c805945d27ee264c4e188ad25420ad411e8b22819f01040f3849720164fdc28b8993138622b4950945d05d20bb410290c1003e033c06e862d2276168c7da8e5a83cf079c28b8993230e05b424b804127ee0ad423d8d7d07261a0486085f908c62e2425480e90a2a110c37a863483cf145c24b804103ce04d67e3847b026a0cd488d829883cf09048c3849700821d4c23d82e90d0217e42318b890952007c28a84d5051619cc95e8355069218d422181e6848320d495a8497008211ec1748681066a497a116c497008208b48d0423d9e9a18c2116c54303570a3c30d40b5802606ac05a421f8b263a2205acabd016906ae009912d016904c615b8130817308b46c340b5801602d40f880b90356008456f840a8357311c62e928318dd02e605c81f1016a06ac94d8cee835702e405a81ab00ee00849a18dd6835707c405a82410c4a2b3205cc0b518de02e403b8c9a816b002c05a821f03e206ac5758cdc8357189405a821f03e21d4c0d58e910aa6388a0d5c1ab029608b632d8d84843f189418c40b5801602d20f8c48505f902d603b80b50c4a0c1205ac625063202d403381e3856a037a06cc9790bb60ac40ff823d045902d627c8579090200840aa93210dce18cc14d81f0802702d4009800b01b103c60008c1e81b3000460f80012326196c60e4013816a03c4909800b0025026e83a879728564a52009c0b503c6264c078801305aa004c85f82a88027004c24b93f71261004e85f80130a2e329c0bf849701362f445f28c37030a16a4122890481374fcc0098517194e05fc24185170c4a036404d84a11f8e1fe41878d5a83c702d40788117052203c208bc497048a527a078c0f1022e002c8848be51776121425a853317a107768bc885d1331045e078800b1776045c3128c3b0257002c3328fe1187d045e0058ba31826045c5f2812b186e01dc49c8bd08257055424286a0822f002c6098155022e2f4427e8d970ff22cac83a84b120ca45e45fb4117a79e002c6098155186e055c0688a7f01f903c607889932212045c095820f1432287c49c8a1c825701dc08bd1090c4a045c32d8c3508be3c6c5f18c35031604ac19f40f19326189407840f781d609c2078c0f701e1037e1cb80df28a60a5c23c83350036446a08bc65b177103de7f0865b0cbe30f2078c51701e202fc0ee8ca7022e189407b41dd81e202fc03b8116832b1c4492c41178026145c2d488510c4a196c5f18bb9022e30d2078c0f10c4a145c0ca821f03ba03de07b862505ae196c51940f78962196c5dc80f7179d077632d8bb9186a0f4c5e741958c4a36da095c63d260903c60ab80d1279e189407e84c309760ae422485c7025603c40ca84d5050a078c0ee827909c50a160ab93cf05c610d4172844902ae034407e84bb29ca18ac3788323064e135c16c835705090b8e28b93ef0b4e0d9c0aa886e81e303447aa80f108f2116a095c5c701a203f425d84c3142a04ac92942b982ae034407e81118886474207ec44d06fe095c07640d9906a125c02082b8816b036407e811101690b5624b93f705824562154c517092e010431282a9293e09f613e94cd03690aa616093f702c20aa47aa92550c610ae613e836c84c3125c020855b106a510400f82a906da03fc13042a982c2069c0ecc49700821dcc30d81d904c34bdc231846512e5026e24b80410c6e21ec2d4886f0136249413e81b506be103c4a2864b04c2250213ec36501fe118c130c6050bf109166b38218843b41a410c41118c4a04420ecc8ff09761352088d49f0c6e281424b804112e6118c19a847a81fb03f40bb811101fa02d44c981d8841f0b0c249915883b318948e682a90262162c7e581410552120c25087f91fc6076432d8d4c83b31f8c3264111932602d407e81770c4a44241549119270204c40888023046504c68a2849308f6402c2858a9b00360814098868c8223145c43d80290906128488f87f71e36024407581090cb6382a07ec48301fa02d4088820f0a2e0764a7081aa83b302d408880fd041e18940ec420f841e18941ac420fa23202fc10780290906365c3fb8f1b01260b3405f919309260aac14a900b00ee4adc82b8f5b0639083e01484831b2e1fdc78d8093059a162c31b85170b5222e423282ab23520a544b99171118a192c46541f5840a0a4a0f7c4bb160503f608880b5132607bc8c98359055644e407e82328243493487c40fd855607d401484830a2e008c32d8a690b16365c88f87f90fee45140828fe31e3602440498181059a46a410280fd0242333424989c320164a82090d115061a3a9a07ec141024203f20fac65b195507be08884832326076419c847483b3120c4c981ef03b20554865877b1e36404432d82cd041d0766241865b03b107be241865b067a07661558029166e365c3fc87f720ea3c6c8a288a3219640440488d9302820b340c08121040a))) (q (ReplayFast.packedGroup 6 0x2c04680d903b600a433491b1038904a600586250026011c0ed800b0026091c00993f7092e11ec09485070a0a494c005866b1f3e3c12094c01302520ad4005866b0c661bf47824129892e11ec27b93f70016004c331866919523be475d81c5272a055483a87f902524f8c77f41298042002c00982f9165a01dc16681291b7105c61db915e826b15c4290412f83fe06a4156410f8562412c4bc91b3021e35f42028420825746c40b881298542432c3bd8f170f061ec412891b105de003c0068213074e04a208bc2c1033a1bf434f94d881ef04d45e28bd881e7140c0b7832b09823e4425c86f30b7102e64bc810f068a0ed2058c65b0cbe3b6a01fc00b007d02460a381351bd1005680584ad0cf611ea009c00b002a004c048409981323d3a009c00b016202e400a8013000203cc58280da81e7264c24b93f7016b246415b81d908f645144f88a9a8163002c0589153016202e400a80f30002325473a80b50906008400085cf137a39c42bf8f8f1ac61712079d3f7092e264c8d240b9802a02e40b980b081e3124c0ec81308173002c05880150172347c07987b31a3d02e607880b1002a000407b80b91cea196c8858e72817343140f88305004220742bf87f90fee3e3c83a8f1b0536432c86189bf226e05040c080b9059a47e47b040f7802a000464a90c5063103ce32d8d1c81e30054058800122162ce473a80b58cb639ca058c00b002700540098e870cb63a1400086251cdd00fe85f8117167203ca00ac00b002600fc00a80b101e2464c05a40b18002306200ac015002600fc27380b0802b002c00a40b58cbe196c5458c3c802b264c01f8013016203dc095812f1672033c8a980b517762e9c5db8ba9002a2eaa097c0b5171904ae07b84bf217e28640a640f7837204ac0678485218a2ce48a9820f025e050407b865b293227da097c2ab019e05f409740f78ff241d4046867f00f203dc0128bf2841f12145f187a90d162f3a0dcc12b019e023405f8b91171e16640c18b39151606cc2d68878825743140dc81e70cb604aa0f3c16f03be0aac09741b9897e28cc0a6c2ab00ca05320d3c5c701fa41f45c491fa819f058c11f40b1801630c43129042807f002c01f9213007e004c06784e7273202c400091090586022c0cc81410b32042408d8d651b35033e01f8013019d046e0c192112435033e4c984e70c4a033c08d81a716f23f2c0a08e61041e3bd20d3c11b0c4a069c15d9138834f069c1198023021212148938d2903064fac6d741a782ee069c0118109090a449c17f8130834f2ba4107411b8c4a4424593403f801600fa079c4970082527c5028291299a25cca8381b4807f004c01f8b61023501ee32d8ecc807f00fc03d8993016b4fdc24b847b022e0aac079406585821c140ba806480f701ec24b8041293e42fc08b9193043a09f203dc4970082527c502919308f625cca00403f802600fc03d811b016a464c54581e6816b02d40008cb72326064a05ac0212686207a03dc013007e2ce4249899300f62de4498407b9326464c03d80a5892624c203dc65b16e900fe0098993007e01ec08d8e2f014901ee135811b005200046598445190a008c03d920d033101ee0008cb314ae127c2bf807b05821c142ac407b800232cc65b8ca300f632e40f280b518c1046e0008ecf0002196c308403f8026264c01f40f99f7a4b0c16d80f880f71bec4cc811a807f00fc717807a82731aec13b407b8c4a069c06782c105e606e4250821f086201ec9f881391c0d06e67f08fa080f7033c01481a70ff6087c7c293f103723d0c77c403f807e029403d421f8ff63e143fb8f1b00421d248c082cd04960c7c74a8320814b464c17980a483cf175432d86651aad029601091d122320aaca7285bf0de61bec38f83671e9606e41518f8f014a15d412c89b70afe3c020dcd505038901ee8c98a8b00f5046e21a85a50ebe1d8c8b893a7023501ee03d865b2a2101ee666807b19a905360ef814c819f352432d8d46807f0bcc8e8911923260aac2df81a70042033c01f8fcf1f1e1dec3bf8fa11e363e140dc874923020b34125831f086a21ea0dccd091a8e0964052403f834e0a8c01f865b1c9d069e664865b198d05f638282c11fc216b40be8634833b45c420e86fd07d105f629d853f08f238b4221845a81f303e40dc412f897e04ba0a6c4bf02de04be07e801d229e426c1374101897e14e2067ceb10cb63aba05ad19301a2055c0ef91d301fa12ec8e8925316ea196c5bc403f838a0a8c66340138016004c01f8091980a00045fd865b0c4a300a01fc00b002602d401f8091000239d400081011afe13f4241858b25c21fe43ff8fe30f2e1eac2788199028e033c841852102520eb43e641019d720664241800127b239c427c83cf00ce08a40a982348123000464a8e750042120c0488d7f15be217a048c0011cea120c0008c950a2e4b8494d87f9033241d42a190cb072e067201fc013016a04041838517000200fc68a80291b2e1fdc78d809103024a7c307912d033100fe0008d151ce20f3401f8d7e8203004c05a80011a2a0c1c0008c95004200a428b858b1b2e3e3c3fc87f7053641d478d90cb1146024c0ce94b71afd033e002800d0d1102d600980b500161894067812f0202125c9fb89930482264c098413582a6053400440cf819e04bc08081e7018e20d424b804127ee) (q (ReplayFast.packedGroup 6 0xdd60008a2c86e70004551437180022d6a064c00101910dbe0008a5886db00046604367800237fa1aec00116d50d6e0008a8686b300045b4434f80022b821a6c00115c90d2e0008b9a8693000463a43478002318a1a2c00119850d060008b72867f00045b7433d80022d8a19cc00115850cb60008a888643000473f431d800239e218dc00116110c660008cba862700045ac431180023b82187c0011dc90c1e0008ede860b000465e430380023baa17fc0011bf50bf60008c2485f7000477442f3800230a2177c0011dc50bb60008ef085d3000473d42e58002374a171c0011b510b660008e0085af00046fc42d58002338a163c0011b550aee0008d728573000455042b38002369a158c0011b490ab60008dac855300045e4429180023662146c0011b010a2e0008e7c850b0004613427d80023b9a13cc0011bf909de0008eee84e300045b3426f80023b1a135c0011d8509860008c16849b000471a424b80023b12123c001195d09160008ec0847f0004736423d80022d1a11ac0011d9108ce0008c22845f0004615422d80022f72115c00117f908a60008e42843f000470d421d8002392210dc00117dd083e0008dc283ff000472041f38002321a0f8c0011c8d07860008ae683bb000464b41db800232fa0ecc00114b506ee0008d408373000467a41a9800234f20d2c0011a7d06760008d068337000469d419980022a120c9c001150505f60008d3082e700045d94171800231320b5c0011a85024e0008d16803b442c000801d19763b846fc91090cba39e200ec001003a1d1c63a401da7aa0004626801d192e02145cd80ad0126321a00ec001197e007415e816a8127000452c8a5b2122077c50d8cbd18c615d42d281e5198500760008c4d092232fc6438171173600a4011816904b23d0c657891b0ede3c6c04982cd003905c605e8170803b00040c091a91672007465e908b058d05c60008903197e0aac0b5cfd50cb2330a02bc16f00ad04ae7ad8726816300040428dd280af0bec84f4019822e537a002c105000900060058000802702f42148a4102da04540d28019033d00160c194708003015c0099239000a02c4000812a800b05ac0098ca500ae020c058800502e206640008e9f1a722d5465b821b15ee38f43fc90751cc905c60028263002502c600080b08263020c80c842903be00dc1b4836303762902058c0570262015c0099239016200120b5d3e1000902c654580b080af004c10380058002004c91c8057000a020c095800100ae004c0028083026104d624d824080f71afc4da4005800a015c0b58057000a004c000923900f5001602b800502e2015c002813502e6004c0428001002643ec74f824d067a38f20b9c171002648e4000812b002606640008485194a32dc88c8f8d1c7904d6002813482e300041a5413580ae004c91c80010256000400992391db219947f08edc825707cc73a400580ae00140008013247204d2002c12b02e6015c0028d9682233c642b390fc800b00043fc87971fc641d4009808521f64424088803903c201e403e8005004a389c6b8858b02e24fea01cc11521f60f841ab80388223004c04282ab2212295c2c5803903c2318427e8d58807311bc088803882e704ac0098085085202f47f081730475045e08b85a682e729042d3855512b504ae02b812b000204c60098663051904ae02b81990256054409884831f1904ae02b800100263294095415b838e1d9a09ac65b1a6d04c624180132472196c0ee81c4825748e40c94057802648e4095805702620f547434131802648e402b812b0cc60c0a02bc01300ae48e4098812b2162004c02b9239025604c45214057826a004c2339239230e004c23384490bae171c9e184b1041648e4098812b026a015c01d81390186056c0be814702e505f60be88f51d1905f617982470cd226a477f41738282054c159822f1b29056e00984670892175c2e3813100ae00ec09c93c32472082c09580c304561a34331865f03fa1bc415b86328257004c09a813100ae01ae23384490bae171c10593c3007604e491c82ab045604ac34690d31ebe01ac18995250dba539209ec6f129c904d6098801308ce00ec2498057027222b43c780128263004c233803b010a02f47f7412b92e647b48b6412988ce00ec249845d099e3ee409c8449088e16dc81b404782b6085a009c0010026011c0058129183d024637687f48027024400580130002011c88581f2812304ac83d80130002011c00581291d9e04ac71e81f304a2002c00085cf089a0c6c258834b09e2066404881090fca4f2402940918b16002c00081990212014c3bc83cf27b23e8c0488da08257000c00580130002011c09587e502523b547678e3d196e15e4011852a8257002c0098001008e04a47678cb70336002c0008e3d02560c6c1a5412b8016000424d847b09ee143c6d0814b27221e04406802300160004335805b1dba1b9c37e813502563a7a094c663002502d603b8130808f011c00586250026198c3348c3a808f04a400982f9056e219c094804727ee125c05a812927ee0264278849708f60adc6be80410016011c00982f90c4a2c3c14181d9228a05cc34085a910f617e44b484630952135428a83550d9e4af437186df0d96262c4b8898d027a26241db83f91eca1a3c3774173892e4fdc12080f082531894094801305f2) (ReplayFast.packedGroup 6 0x1dec78d9161247208b2000c01906920004107804d232609e2026c02505ae2b04248804d045a09640b4869d123606840a0814b030229cc01c404d95820ce431b804d0342014604e804f862e01aa026c2d726f21fa483a8a3901923f841eb4019800201b40288019009e0214038807f043a0a2c3128f53047e0134064407f84560a149c886250ef624bc130407b851a4f3c1744071863a02b4119404f810a18dc3008131077a013c32e822b0d3a05540a580c903c60a32027c60108da03ca009c16d085202f4009811704750066028807b05f2264c03680250002124400c917f009e18941388285005201c40488fe109fa052c822885f04ee09f43c0858d0926203429086e7033d01c6155914522fe1894142802904e2009406480a502aa28e413e92030ef60c340c082e30242171c8e8404fa2fe124431b86010072013c12c8d130d3a1dbc0a58f1b20220b34160816d01be53348d4952506e60822027d17f007218dc8bf8375058205b430080df085e3f841178a6d0d7e16344a180a50b4d00e6064815514721dfc3c08f85101a344c1ba82ab014a0bf427c85771ab1006617c8993003200e40278d8d0495013e012804f00fe01c4048c2c1232609c45ea82e280ff36341424071887e124403884fd0296217c37c877b1e361f2c3239010809f05b42148637022a02f44c781f904e2004c08b403985f2264c00c80392326092a01cc0c914721e04406877b007201348c98284809b00940388a390ef600cc21f832f0f0220343bf8f850fce3c6c1518155092240449e0932f009e423402682d105a60c2426384cb09ca179c12a92ef0a4a1d9c27d8090807300cc0648155092204544c78271055600e417184fd039a025c0c68277019609f200cc01904b205a434e823d055605540a59145019211f414840198c6e01fc130823d022a02f400c8115047a032451c8781101a00e414881cd046a032ca7283ad037d01fe300863726f2178c3f49075147203240b6807f08da0dd41f282a7085e24eca338b7c80ff10a405e8a4103020abc16682a7017a4b6a03dc05100da000417c899300f601fc6c6831080ff0dc403f8233005205a47a182450ede0f9478d82b1232a0294183407f88520dc408a80bd225e004c52094df048a0c1c0c08575075e13dc27f9387056101ee1b882f91326009424880c9054601ec11980290556464c8a2831104b23d0c48d87710ede060483a8f1b00fe404407d82cd03ea048203dc0c9054618dc08a80bd225e09144c783110bc600e415581271e3e01ec94291d1050e089c221931280f70c441878a6d00f5049e9af91d080a301b40288085078a0772028c15d00da00040938050833f0b044ae4127a3263f841e041118a4648cc290405182220dbc0ec805102ae034407e91d30976067a028c5d30696464c0ed82590556008c014836f03b2124407d834709fa079c12380a5060a06342bb8097100e147c258871900a1025e78d8f17012e17a40934051805212443b7882300a213b427086170a9a190411841e784b2113c09693790bc611b485387e90fde111c2df8fe30ed612c430b84ef0a49067e92991d082230dbc0ec8637022a02f400c80bd022a0dbc0ec912f2472091c0ed8039068e235418283bf01970aac05e84350b4607dc143801b033d01b6000863703fe07cc0658085043e086c0f380210f1241d47e7885f05360a8415d80c901a2068c1cb806d12260bda065c1ff0222086c06580c905820084014900503c212441f282bb208a217c114877b1e361f9c8c99145202207141669379052a0a4c1268399040a07bc34640cb804200a4802834f069a07842488155240601e40c0877b0efe1e0478d8f171f0a203480882cd05a20b4c8c991a92a4a0aac0e28205071e4514090869d202e0aec12e81070ad23e648af87670dda1ba431380cb0fe9044680281e10c6e045405e8111003310a40b68013003104468c981ff019205540e282ab017a0454802803922fe451412693790fd23f8c08884b1050e006c98991e3218d087657c916083cf087c8b0821a8263197418e411183fe43dc11481e10222196410e4111817a10d48e892850b4642bc1328621074604443b040f3877a471a00ec2ab20324f3c0794001a21604c425f8517003a12440f3804900420ef41bb891b05ca0cac0ef800105d1079e09881e7045a0f5413c41e7810a0796115814d8cba0a12098d10b05f2264c7ce8517003a12440988049004211b40a6820f04f2033c12c891b167203ac17f414d897e077c18a814d03ce01941dd834106e615d40f2414d897e0cac19e814c82630be44c9813104f22a2c1ebc65905b104c625f863702620dd40a641318262098a1bbcb0f06ed0f5631b82e5018620dc10581a0826302f4105813087a71d1c0ae43d1804600a412891ce879b197411f828d07933de49bc43c387664d32157c2af26f1057618c82c507860f340ae834b021205c40f98023079253e21e6d03b07850f260c08183195a0d1a1e1c1db078619740ee43c5815a0d2a1e1ca8b0783076c1dfc65906890b1600e82c5225a0b5a162c01d0631000600082c481f7000407d43bd80020f7a1dbc00109790ed600093728763000430642bf80020afa1d6c00120710eae0008fec8753000480143a780021e521cfc00127fd0e760008b6c87130004515437b80023bb21bcc00116c9)))) (q (q (ReplayFast.packedGroup 6 0xa42039d3eb056501ae9f582e280cf0f3c0278001009a02346b28067055203dc2c7808e80d3016431b8001011a0134061804f00d2057403592390416020406483e700e5020603f8837048a08f44bf8d2e80ff0c441bc82711a5d01ce000814f054201cc41b83cd14460912039c24b038a378c012917680d708cc885814c80d30004046804d0186013c31b80692472082c1f3865d0496076c0e28de302a23c7416f40698696000c10d865d00fd019e0628903046501860a38151068d017615d82df068d016602c80610002013c115831b01b648e4145858f079e019c0a993eb051a13f40c1894b009a124404683cd0db201a409093c3013a3eec0e985a9036607f420885ed01021bc4072805d12c501860008075011a0f4c18e4059811a0164000804f009a18dc115831d018648e4105915314460f341454059800207740278001009a18dc046822b018648e4105828b047e4de400187e9043e41d40454051811a0162027c04f00920004026808d018a01441a482e5015a3d3c1074051809e023402880598a2e0f4a028c001011a18dc02880178bb6005a028c10900920134248808d00b20f440f981ff1aca014202cc10900920004046804d018a124418e81dd10ae4e0c146405190ae0aea027c04f00420004026805105ca3ccc885827880a3013c0108001092204242f89127059e06040c18cad0519013e000804d0922013c17282cf122a20ca027c0010922042411085f1059e0c72000d11900010116084858f191900ee0b0811300a100e607c80b28003016401c81090002008401d8491232601147ce846d1a52449c59c80cf03060aca022c4910002016401c804f05f2264c026808d008a014615380d1270e52bc1cd8161072e144416d813727620a5c1b48de0809f0424010822100c2449a022d19305f2264c01c800100b203240a78e61044207fc1b88311060e05a405282448077012488c8039a326011401c82850622000402c81c5004a4a543bd8f1b09223c5c42282e30f023f943c187d904e20be44c982ab228a03cc01d809101a2092c06480331e420a8c7c082cd04fa54948d4850f035a0e8410280cd08aa1a3413b84d11079011601c800100b201d40268045004a0aac8c9828504e2081c12583eb144603241d382e3054645dc45040458e6a086a01cc2f91326000402c849100320114028803b04360dd4119802500724a54160877b1e363c5c422847d055100ee17c89930c6e4f0c233803b0f1e12ec09c804f24a501860c182b0809f0be44c9804e80a301143008059009a023410380cf0552060c5458b39045e29b42d681b30b361afc4b0404581a60144022821b00d60982022c0d300a2006417c89930002016403a804d0922023431b8045004a01ac11e824502a2163c94a87830ef61e043ec8f1b1fca2034155847d01920a8c0308447089212c425d9255017614942ca9253093e1b9c0ca823480c3006411e82f913260aac23e80c901e603440308181031609ac28781ad02760e3c1d091d10c66171c22192530dce115426883cb06d60ceca12406183a6025420882cd0646018418f406b8002009402c93791d521fa43f890750f224a547908d25060e0b340c0850f03463d540648141133d0116069805101a2006417c89930002016403a804d03c209349bc8ea90fe208a43c882ab035a143c7908d2501e611f41668181027646a41d0820525421a3422a804509a2478ca2f831e80a3000402c849100d600940398291048a051c0c184fd10be03543bd829b00a101ce000805907924de403982b081a7006417c89930c02000402c808d0c6e40947ce85c708da288c03580d3047a0a4483e818305562a2c23d8d2f14da08d424f80c90b361afc15189b10aba2552069c05907922a2c32c82ac812f11b442d408b804a4a52039d4a3252901ae02c824d07920aea02cc00100ea01aa000d1190002034c06b82c30116050473082a5021212448c984e701d6163c02c8073030205dc9c0809705660b8c05a8169052103ae08481ff060e0c44011816929f209140c180770561035e88c81f30002008c248808d02ba034c084858f00b20d1c8c981db02d234a412380770609034e02680d32232083a069c06b05864e040bb80010046013419c82f9132612448c9827904b205a448d81a101d603c417f406b811a01aa04bc2bb253e08a2039d211218501660a3811a80a33c5c9ac80968003446409880010696464c142804d045a05dc06481530b1e0dd417c89930a2e124404686371f96057c15484fd03061b640e98fbb082208bc1e48261014a049c2d481b3025625cc4a7860b12bd000691c8ca503b20be44c9863700a20aac079808d0002163c0ed8517009a18dc12385fd26f2178c3f480e31fc60c1402c8fe10b5e0afc0394059855618c42e386330dce076417c89931ee611ec07980190b1e076c28b80c902a6149425884470cb20d14378868d01a6472406b80fd0aca158c2ab882502fe4ff495c8327063e0a3c02c4131811a0f4c0ae8ca5046504a698f9114809b44b40de808d0099049e155828682430e440944057817a015a08bc2a5046d00c62a0803081e7080c8f640cf83be033a06fc511263903360a980cc80e31ab410a4045866e0112036c83b0e3e1b7c29b406ba2320002026c003000100662eb84aa80030064107834900020b9432e939104f2) (q (ReplayFast.packedGroup 6 0xc62020c08504660c741778041048a25f47a9807e808305b41b88313245e0ad40208d7d07264302015c01f00561c340b68089010a0d2c0ee81f304a207641b7836d245e0ad47a98d7d0726076c14190c10082091c23685fd26d1010615a8d7d1ea6010424b847b04821a048c385f908c62e2425480e900e2110c31a402b803e01ec1d2808505e60c8401581f1067e07aa015d3910efe09447c2908504de1dec78b87830f620a7c0108359073a18941bd8f4320f2011c007800d005a00ac082810d04260cec34a94d30f820b1c3b6814b00c60fdc8af407b803e1c3400f808b011a052c27e811f02da087c012831b1296021415a8f531afa0ef4141890d08da010424b824108f60ba4340807b0aee17e4990891108c61b9c0f681d109522e2431a83e9068606ba046d22f0519022e00f808b245e3d4c046408b829605b404282b51ea6026c14f808a81370ef41418906803f000c0648085003e0bcc19082ef03e2026c278836c8137094451c877f1f0a42141378781101a1dec78b87830f62055414e80230c4a0dec83c8f43020a003c00682130676534c16384fd042215a200fc01f0166026c04284f106960774123802304a202e4278802f03b20dbc05d83050b864be205dc5cf089a00bc24d900b25422c8c2ef85c326c502e604a81dc80b7173c22684e900b502ce27881f2813713c40ee8625012b19740ed407b892e010498d92b5106a1a0419a824e808f09440118f850f5e011a00fc01f0192021403d81ff200a078410f821b049a0554150897d00fa07143bd85cf0fce113497c93630452177c047c49b201609d203dc0c900ea0214151807b063a08cc1228251210a1dc43b790750fce17ec97c814101f61dcc183407b819201ec0428a390f0220340aa81e50b9e1134258827305fa126c23d84f70b9e023a03dc0c914721e04406877b0fce05540428095013600bc97c91b100f5026e14890d101a24f3c0ab84f7075a437407e409594721e04406877b0fce055427e8095047e1224017936302223d9c1d5409594721e0440684fd0efe3e140aa8251210a001c11e897f04d6126c23d8e29214e023e22684b122c6016a00fc01f043e1894045c65d0389007e0648075010a18941de8283003e022c146808d8cba0b8a045c497008202140cb81d703560cc200fc625010a0794312801f00e60c7200fc149071a0064312849708f613dc15193f7008228e43c1877f0f021ec47c2880d000e022c25884bb0a3a023418b8e290d1a135c10285bd003e115c02980dd09ca243a046c2e90cba09f2045c625004a11344e185bf047209f2003ca390f0220343bd8f170f061ec40a48025054615dc13993fb096211342df80070786085a032c2cb01ca41da027c969050609fc300838307160df44d289b1133a106c20a81b680670ad444a40178bb6005a014d0251f3a442c6f2846c802f02e401e810e800b054470740018016000401982f30052013c190801703e200148d8836c800b44b400240178016023400b804f8016000401982f300520d7419f800522120db488c81f1006e0bbc02780c902aa0a8c51c877b0efe1e043f38f85101a344c1bd85cf0c4a113413784b10916114c0f4805b09ca2c92027c00100160014884836d067e0d7401b82ef00660bcc88c81f11b1a0dec466814b011500de00c9091097e40940b78065034d00ce000800b06ba0cfc0028085194a02f41b6923922fe00dc13782ef0026122c01990fb019207c40aa8a390ef61e0478d87e7101a3af417d93cf058e13f40e6811105da1b9c2d184350ec6013c316408b87ca0b1a027c0050d32188447d8325117607da002c0050002002c1b3400581160014005804f00020b1c177809b05e5022e005800101160cfc06d408ba216454c002800b009e0004163836d06f60bcc0f88143119900160028ca5079e023c005804f00020b1c17783a90192022c19081830b1e13f40bc81210db2122c1374005811e002c0278001058e0db41778095000a3f7413784670f1e124c1f99360811f002c0278001097e081c3a3833f06ba0b1c1b6826f0306050c692808f0f1a49d47f282ed206a02b669780c8813704242c782688117000416382fb0192022c19040718b9611ea027d3eb00e2002c027800106da0bcc11082ee809f013c038c00b0122026c28792390002048c19f839d06ba0db41bd82ef00ee163c0a8826f091600cc0688019000607c40129295240601c43bd8781030206240c384b10fce3f94a5c844d08a63acc06485c7098a13842f285e108aa0754367841302b501c6019848b02a2163c94a92030ef61dfc3c081810312061c3f387eb101a52e42298eb30a4a032426385e50bc21ba437680710fea042a04dc09100160256000836d05f60bbc07183b91ade09ba048d1531445023e00082fb1d52081c13740598a12034436180588117060c0a240518496094c126404f897e033c0b180d124ce3e6c5bf80ed06fe1a8a026c5830b1e0c1a002c001058e060c000858f1fba026c13787a5000a2c4a01dc03b01910006000804f00a201341168081a47201ae32e827880030144000804d05c901a614f886480cf0ad41cb81a304860ca202ccff507b2039a028c05900d20b3c1e780c9082a019c03a923900a201ac039c65d062101ae1e780c902a61054167858f011e0ccc033923900d620dc039812127d6) (ReplayFast.packedGroup 6 0x1dec78b814b00de096c83c80631f7e04340838569001a0044016915f07ee1b4c3b387930f3a064492081290c4e071a002c00f000a484c177800903820912004c025092e0c64041823306e20be44c982b1217e0b5c0a180190c4a0c4400480c903d607fc12c90330eea3f94818830703de402c7a08a0480130be44c983a500120052002c00f2426003c05080050046005c00f815100424a5c3c0880d0b1e020c10084b1025214744268032800b0014012c497043241a4a4f402386da3dfc123401781060092002c0a1002e00141b68f7f048e076417c8993014900160508083000a007c011802585e63dfc13040238b1e008494b877f0f023e1440690810522097ca0a401f86ce3dfc0d0400989360b7410c8d6914090016050800901060aa400290a50432527c10d838f03020094205890121e100260508021000a0864a4f838f0302102c3bd87811e2e3f94878801f0011005e05082f91326005c1b68f7f002a091a00bc2f91326020c00b82f31efe00541304017804600cc02081a1002e0a42020cf7f181e0d9a019c2ff05f615ac135402385f2264c00a401f8b1e40b200bd2971eea35e200ad3f7092e0aac10c949f1afa04cc20381b506aa03d407f8e6b25ee010c20f862e801f007c0078015248a0054119831d05ae0f3c064841502120dc404c82b703fe0a7412880530ee21ddc3d687bf00460c2c0fd886c802b005c00a80350c36034418c82d7063a0dc4177831324720c444b98033019207ac1cd935302c24b340ff809d0b52013405b8253048a178c4c34033873e0a8491c831105de0f9c035818f03fe091418380252315005e00a831d018e0c64119802105ae0dc400b877120ea00ac06481eb26a607fc2d4804d053e00ca015c2a10b69005e084908120f209143128310802b005418e82ef247201ca00ac2d706320ac40a1831d018e08cc084801504660c6418e837103d607fc14f8251056a3d4c1124015818e03240bf841510aa0e14435400f803e005418d82e5001e0f3c0ee815103d6087c012801700320c6c4a582b500d604d423e823f05d2275c146401785ca07740a8858f0456031c08492970efe1e047c28fe52102010200ac00f002a005c01583cf03b2006401a8fb3056a01ac23e8135048e0d1c03089d7060900ae00a8151002e003c00c80351f660ad4035802b067e09bc23e8135058e275c17d402b802e003c00a9239056a35f403585fd0e1a006401a8fb3079e012c23e81350055012e1ab81e1047a09c4140829f04a6178c4b5402b82a200ac02e82e305220acca8c877a805705442d487e5005609344eb8228805713f4037858f053e4e444d788530ef618e43e54017801e00542c783cf018e1c3400b8f5308da0ef48e24017823a1c341e780c7092e4fdc31283bd050609040554015801e0d9c04083cf06920ce448a822d1f9e1dfc7c281eb0056083a007c017001e0774922800f05ca005c0ee83210456012c11f81090636252c06493eb01320a3410f8eb7025a0ba4145849b0029012e172822b021203240a9858f0636252c9f58099051a02d431282e9077a06148aa404784fa0b8c75b824a801f005c007924506da48e404a400f8192011c20a81530b1e005c00782f306da317c08487a71f0a41e41bd86250b9e09bc226802f0962443c4048a9303e1003e023858f002e019400783750712032415b8d7d0132086c14e804b04c22c2c142846d0bfa3c7a025c2b70c4a03c41de85a9009d003e06481530b1e317c08487a50f4e3f8c3d68f8520f201c4007829b053a021c9c09079013e016c0e2400f8212032462f87a71f0a1e8c3f387a50f5a41e4364916f056e4fac04f800f03c209340e292f926c6173c11485df011e1132007c2510096003c011407181924fdc03c829d013201c203cd3f7092e026415b93eb08f62a6c0fd802300e318940e24023804609448a0821680cb03240a9858f0696317c08487a50f4e3f8c7c2907900b6076a023c01706920d9c922822d008e019417f849b00e2068413c8b7702d2083a038cac106720052032c1a1005e2b0419c84f925f222fc3f882d90ef2443c10785db22f23f9c1648e6300c9011e064804705360a740439381013e083a023c22d0c4a09e412d8ac10672026407882b705060bfc2d4857712d1005e064839f002e011c115832100d608fc17292390516163c18d80c9073e083410f82a314721dec3c08f170fce203483f8671001a0ba40c7828d00f60c049fd404780e200d47d9804701920e7c150807d0f023f943bd87e70f061f6403c858f082a0e540ea8181020a006491c807b0c36063c102807f067a08f41388671067d01fe0689483071e0e841e392a120a501ee001858f01920e7c03e87811fca075408280351f6601d40bf807b093611ec27b86b10962113407780af1c5101ee03a817f0b1e03241cf807d0f023f940ea85a9076a24cc358900f09c2136449f407981020d9a038c0c9073e0a8403e8781101a005c11682f30b1e016c0f2404781920e7c150807d0f023f9400b804700d70e449fb84970c4a11ec04e850d02b1011e03a822d018e163c41a81810729005e03a80490042031c03c877f0f023e147f2801705ca163c8408109008308fca2d81ce802f008403c87811fca1dfc7c28c5f06ce0ce4560802b002e083a015c251210a0684312806a803f007c01580410112))) (q (ReplayFast.packedGroup 6 0xadc952803a800f26f401d40018002001a006c0010019017600083b080b70004196405980020b5202bc0010375015600081b880a700040d4405180020692027c001033901360008198809700040b94035800205c2016c00102d5004e0008092801f0004016844d2786111c235800f00260d540048083010a0d8421d8a6d06ca3dac01a89bd0012020c04287250b5a227413b81fd0cba0bb201ac00921aa50a41b4836506aa46ac2114013801e0da4226800921aa1bec2e385d720fa14f41aa844d02f6095c9a7400f889a002486a801306c6003c01a86fb265900d69e1844708d61134009835f1ed6002401a804b05ea0724328404b888e11ac53680090106003c9e180350026012c26c808500da23e402f89470ab6040444e90ab05b208d415683030282275a025c49b036246fa007c00f002600241b190d51a5d003e00993c30012012c2cf84d9009a10441b190d5089a171c2eb907d06a2111c23586cb2392003a026c351088e11ac226804b0012020c01a804d1706175c365836321aa171c83e835f22f20a0437d93c31ed6013c1ff83fd0ea202a4348925302ca0a62027c59f00a610f4028823e809b012c223846b089a0d44200840f0df6175c0b3404b8012020c042804d0b59004e223846b0012020c12480090106021401a804f002649d411181b48027013c93a801327860024041823f088e11ac023c24b001619741374013a7861364027804b088e11ac0048083010a004c02380c90012020c01a841505d23adc111828c8027111c2358009010602140098047816209e4005865d06cd004e064844708d64f0c226800921aa020c042801300161bec2e385d70c32014c7fb8757086e1d441c1907d008e015c264805505d1015e4c186090c162612023c04701be496a029c0c91fd641f429e80570992276c029874f0c4227844ba863f0c160dea029c9df0eb645c44e58053076603844e2405785d209f402ac65d05f5014e4ee88ed09da274a009c0090106021402a80530b0609f400986990d960d4c7b584dd0bc650a417d401391f2017c00940559fea10dc1c388f880a727544ec84df09c2279c9d488ee809f012c9e180090106021421c83b705b208d402684d90b5a0c0c2c185a0809b26f4004404b95a2012c0048083010a26f40da404b801226f4223846b2786002401a84d90096013447c805f014605ec855404da61a29b2025c0090106021470b85ac8027229c45784df11510026000802d000200240428013018605c40dc80930096032420a82a1029e013416a816310d60164432404d800200240428013009606e40b880c9029e081c0be89d703520004004903b097e002c93a81c302d5012e000801302e2002404281b924ce0b540a180c302f60004049800b025e0ad4034819c802700040228747033500260009239034a002c0dd8009040e05f465281710096024425f82d50286275c0d492750025012e00081b9017a012c0b5800b0076013421482c104f61c140ba9019083a4fe41c0813e809b098c01d404b800206e4000832d0076169402b40458a2e00ea021c2c71efe0a42020c001001100ee000802d80160022013c0010335005e0de82c4802307d4346400fa4a61c4c1754009801200340bb800d000a06ec00480c9033644240dc858f02a60b0c00791390339003e88481b9194a05cc0848d6505aa0b0c0cc832d226606940b4825902fa45540c280f1035100360028009000e003401d800d000a001c0b880090376003c0cd80172472069406881b902a2163c51c877b0f021f9c406802d02fa178c83f91df004e131431d8011008212c42e9852480830664196844d01be04f4929402da78601dc25891150351005e0dc817300424a5c3bf8f85210205f488c8625033a48940d2400d801a00140dd80091b1a06947f080138cb205aa008c5af14da0ec4503400d800a001c16a80c902fe00140048007001a066c0b881b902a2163c00c9239034a00440ce82bd0bb609b438e811905121b2c170401194721e0440685d327f500360cd81710372163c0b98021252e1dfc3c08f851fca20348408d79282a05f40d484b10926066419689c2800f00140cd8007279e06a40ab80d102e2002419683e5019203f42588273001d001e00281bb001205c4003917f02fa263c0d2811505aa0664196819b0026032487d819d14721dec3c087e7101a19c40e681a9019605aa003c19b05aa052c0cc832d000e05b46c68fe114da05ac1d8858d128624f42d380a508d9001e0b982d5000e12c4006800fa2320672006c0c9033606641968a3904e61dec0d487e7014a464c0be928d0349001e0648173033613f40cc832d22f21134100819d0b9e069412c80a5000e06a2004c005001244b40498abd2472069432e81ba801300140dd809302e200240be800d0372003c0b992390cba0692007c109000601540ce400d82e2024c0428173005e46c4001819c801300140b880930336002406181b9001a0b5400780d102a2163c0849297008a1e0420a8fe50192073c0b0818107dd0036006800f841605ca006c58f02124a5c3bf87811f0a203483c9415034a12c4232844b1d4216fc57a819c801300140cd8171012606ec04281730182002416a815702e6024c3128067034a0364064825b050605544314009837a0d6c0c980090c4a0692004c02110be1e04406877f1f0a) (q (ReplayFast.packedGroup 5 0x50c9338373057234ba006c01b00060014005800f03c24014006877120ea00ac056400d8036000c82f800e8017001400d8003001e004400692970032002c00e816922160052006c01b0006418c0074005a2a601d4006801b0006003c01080051f55006e01d84bf00d6113c10040078cba001a00bc00b0019000e00b805f0692003c01780032362083a004c01b0011009e0308008804b00a40044023871a0022000c001018d007e24e8008803b0004190401980020c7200bc00105c90056000828a8027000411f40118002087a003c00103b900167ef8008800300240058041137a002405080050016010400b800108f2045a000c009000e002c23d849700010016004800b0082020c84b8009001600fc0204001800200240058005003d001e004833d0016010417c8993010600a2002c0050286003c01084ff20620614092400180120004021400580120284004800b05f2017c00e8001132600540038008800300240098005032e20bc4088000800b006406780090032142450b801705ba001417c89930106086415583a1228a004425b8948803300240058025003100760118008800b002417c8993000a099c75c800d0012357c002c009005a00d4013801d000a16b40188032804f002400e802705d900d6004803b092e00b400b8116805b002400282e7093a00ec00e86550f8e488200bc0170011009e7bf8234803b2a2c01d4019808a00241778f7f0489005e0308f7f067d004e9098008800b0024009800b0009004e91f80098012004c00580168027004c02284bf004d004e02280270026013402d80370026011401381030059004e0228027003a004c01a80c9003200e402c4019806a032408f8018806b0074009800b00ae019401e8055006a014c0228027009601640d9818522a6013c15182ab10e5012e022802700aa002c02b8065006a053c01e804b19b2058ca09810910a90076005805700ca015401a80530096007406482a11ff216d200ec045004e499c00cc00b00ae019401e8055006a014c022802700b206cc0c2814302f6218200bc05700c6005c00e803d004e0144300801d001e019c00c9153097e23ec0278f5d24ea096402e888a80cf007402a800f0212180459c809680a3018c013910b00a1012e004804a803b011403381cb0039019e0038026803b001c0138067000e013402d801c80cf001c016c02d00261984034403d8186019c05f401b85e23e9c053801b007a23cc96f81b480d7019c04240698016015a033c0830011019631b8063002f009c273802700ea005c0048bde80c7145c0204061a7ee08f2007c03b00c212fc007406180960dd41c4802880bf) (ReplayFast.packedGroup 2 0x2f8017221600ec00080050006004a002c001008e000e01182070002009c012400180be005c00d800f0006017c88580490002076c003836d003e11ec281800880070034002801b0006003c005932903fd002e0059103001d0036005801b0006003c017800d04a20a7c7b78f870192)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40663 : (runProg 6 (evenMask 217) (s40663,get4 s40663 0) p40663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h36 h38 h44 h56 h74 h85 h98 h104 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u118 (R u101 (R u98 Z1937 98) 101) 118)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s40663 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3724,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z866 65),Z5820,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1585 91),Z6824,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2647,(R Z7467 u104 104),Z2647,Z2647⟩⟩,⟨⟨Z287,(R Z4788 u8 8),Z287,Z287⟩,⟨Z1037,Z6136,Z1037,Z1037⟩,⟨(R u37 Z1960 37),Z6947,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2939 121),(R Z7666 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z558 91),Z5033,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u56 Z1208 56),Z6452,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u37 Z2296 37),Z7083,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u118 Z3201 118),Z7845,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z724,(R Z5379 u36 36),Z724,Z724⟩,⟨(R u91 Z1424 91),Z6693,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2441 44),(R Z7335 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3792,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z913,Z5976,Z913,Z913⟩,⟨Z1632,Z6855,Z1632,Z1632⟩,⟨Z2688,Z7508,Z2688,Z2688⟩⟩,⟨⟨(R Z347 u69 69),(R Z4835 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1109,(R Z6262 u104 104),Z1109,Z1109⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6981,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2978 121),Z7704,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z619,Z5099,Z619,Z619⟩,⟨(R Z1250 u120 120),Z6500,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2353 u38 38),Z7117,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3259⟩,⟨⟨Z758,Z5447,Z758,Z758⟩,⟨(R u85 Z1493 85),Z6727,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2465,Z7368,Z2465,Z2465⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z971 91),Z6042,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6885,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u56 Z2813 56),(R Z7540 u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R Z402 u104 104),(R Z4880 u8 8),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u118 Z1136 118),(R Z6318 u104 104),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u74 Z2162 74),(R Z7014 u104 104),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u44 Z3072 44),(R Z7770 u104 104),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z671,Z5173,Z671,Z671⟩,⟨Z1344,Z6530,Z1344,Z1344⟩,⟨Z2382,(R Z7150 u104 104),Z2382,Z2382⟩,(R u56 Z3279 56)⟩,⟨⟨Z780,Z5591,Z780,Z780⟩,⟨Z1515,Z6765,Z1515,Z1515⟩,⟨(R u118 Z2568 118),Z7402,(R u118 Z2568 118),(R u118 Z2568 118)⟩,Z3563⟩⟩,⟨⟨⟨Z186,(R Z4751 u8 8),Z186,Z186⟩,⟨Z1018,Z6082,Z1018,Z1018⟩,⟨(R Z1815 u97 97),Z6923,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u56 Z2868 56),(R Z7635 u104 104),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u74 Z497 74),(R Z4981 u36 36),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1180,(R Z6369 u104 104),Z1180,Z1180⟩,⟨(R u44 Z2227 44),Z7059,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z3144 121),(R Z7804 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u74 Z703 74),Z5295,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1388 91),(R Z6611 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2424,(R Z7299 u104 104),Z2424,Z2424⟩,(R Z3315 u120 120)⟩,⟨⟨Z811,Z5731,Z811,Z811⟩,⟨Z1545,Z6788,Z1545,Z1545⟩,⟨Z2597,(R Z7436 u104 104),Z2597,Z2597⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3743,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z888,Z5850,Z888,Z888⟩,⟨(R u91 Z1592 91),Z6830,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u56 Z2652 56),Z7478,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R Z4794 u8 8),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1041,(R Z6140 u104 104),Z1041,Z1041⟩,⟨(R u37 Z1970 37),Z6953,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2943 121),Z7677,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u44 Z583 44),Z5074,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u56 Z1219 56),(R Z6464 u104 104),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u101 Z2311 101),Z7089,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3211⟩,⟨⟨Z732,Z5400,Z732,Z732⟩,⟨(R u91 Z1428 91),Z6709,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2445,Z7342,Z2445,Z2445⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3805,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z927,Z5994,Z927,Z927⟩,⟨Z1646,(R Z6861 u104 104),Z1646,Z1646⟩,⟨(R (R Z2722 u21 21) u54 54),(R Z7514 u104 104),(R (R Z2722 u21 21) u54 54),(R (R Z2722 u21 21) u54 54)⟩⟩,⟨⟨(R Z352 u69 69),(R Z4851 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1124 85),Z6285,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u121 Z2102 121),Z6987,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2982 121),(R Z7710 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z643,Z5116,Z643,Z643⟩,⟨Z1254,(R Z6504 u104 104),Z1254,Z1254⟩,⟨Z2359,Z7123,Z2359,Z2359⟩,Z3264⟩,⟨⟨Z764,(R Z5468 u36 36),Z764,Z764⟩,⟨Z1502,Z6733,Z1502,Z1502⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7373 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3472⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨(R u91 Z980 91),Z6053,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),Z6890,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102)⟩,⟨Z2821,(R Z7545 u104 104),Z2821,Z2821⟩⟩,⟨⟨Z406,(R Z4887 u8 8),Z406,Z406⟩,⟨(R u118 Z1140 118),Z6333,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u44 Z2175 44),Z7025,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R Z3101 u108 108),(R Z7775 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z679,Z5180,Z679,Z679⟩,⟨Z1355,Z6580,Z1355,Z1355⟩,⟨Z2401,Z7161,Z2401,Z2401⟩,Z3291⟩,⟨⟨Z789,Z5636,Z789,Z789⟩,⟨Z1524,(R Z6771 u104 104),Z1524,Z1524⟩,⟨(R u118 Z2574 118),Z7407,(R u118 Z2574 118),(R u118 Z2574 118)⟩,Z3574⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4756 u8 8),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1025,Z6088,Z1025,Z1025⟩,⟨Z1854,Z6928,Z1854,Z1854⟩,⟨(R u56 Z2878 56),Z7641,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4988,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u85 Z1186 85),Z6380,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 Z2235 44),Z7064,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3168,(R Z7810 u104 104),Z3168,Z3168⟩⟩,⟨⟨Z707,Z5320,Z707,Z707⟩,⟨(R u91 Z1392 91),(R Z6621 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2429,Z7305,Z2429,Z2429⟩,Z3321⟩,⟨⟨Z815,Z5736,Z815,Z815⟩,⟨Z1550,Z6794,Z1550,Z1550⟩,⟨Z2616,Z7442,Z2616,Z2616⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3750,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z901,Z5946,Z901,Z901⟩,⟨Z1606,Z6835,Z1606,Z1606⟩,⟨(R u56 Z2660 56),Z7484,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4802 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6164,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1974 37),Z6958,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2950 57),Z7683,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z593 74),Z5081,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1232,Z6476,Z1232,Z1232⟩,⟨(R u101 Z2320 101),Z7094,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3240⟩,⟨⟨Z749,Z5405,Z749,Z749⟩,⟨(R Z1469 u21 21),Z6716,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2449,Z7348,Z2449,Z2449⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3830,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z934 u66 66),Z6014,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1650,Z6872,Z1650,Z1650⟩,⟨(R (R u118 (R (R Z2802 u102 102) u117 117) 118) u120 120),Z7520,(R (R u118 (R (R Z2802 u102 102) u117 117) 118) u120 120),(R (R u118 (R (R Z2802 u102 102) u117 117) 118) u120 120)⟩⟩,⟨⟨Z384,(R Z4857 u8 8),Z384,Z384⟩,⟨(R u118 (R u85 Z1128 85) 118),Z6302,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z2117,Z7003,Z2117,Z2117⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7721,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z654,Z5131,Z654,Z654⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6515,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2368,(R Z7137 u104 104),Z2368,Z2368⟩,(R u56 Z3269 56)⟩,⟨⟨Z770,Z5491,Z770,Z770⟩,⟨Z1506,Z6739,Z1506,Z1506⟩,⟨(R u57 Z2493 57),Z7384,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3495⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4023 u8 8),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1001,Z6058,Z1001,Z1001⟩,⟨(R Z1786 u36 36),Z6896,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2854 u117 117) u120 120),Z7556,(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4902 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1167,Z6341,Z1167,Z1167⟩,⟨Z2209,Z7030,Z2209,Z2209⟩,⟨(R u57 Z3110 57),Z7786,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z686,Z5211,Z686,Z686⟩,⟨(R u91 Z1379 91),Z6593,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2408,Z7166,Z2408,Z2408⟩,Z3300⟩,⟨⟨Z800,(R Z5710 u36 36),Z800,Z800⟩,⟨Z1533,Z6777,Z1533,Z1533⟩,⟨(R u118 Z2580 118),Z7425,(R u118 Z2580 118),(R u118 Z2580 118)⟩,Z3586⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4765 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1029,Z6098,Z1029,Z1029⟩,⟨(R u37 Z1879 37),Z6935,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2929 57),Z7655,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z518 27),Z5010,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1190 85),Z6386,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7071,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u118 Z3186 118),(R Z7817 u104 104),(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩,⟨⟨Z711,Z5356,Z711,Z711⟩,⟨(R u27 Z1398 27),(R Z6626 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2433,Z7311,Z2433,Z2433⟩,Z3352⟩,⟨⟨Z825,(R Z5765 u36 36),Z825,Z825⟩,⟨(R u27 Z1554 27),Z6800,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2627,Z7456,Z2627,Z2627⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,Z5960,Z908,Z908⟩,⟨Z1622,Z6850,Z1622,Z1622⟩,⟨Z2676,Z7503,Z2676,Z2676⟩⟩,⟨⟨Z332,(R Z4827 u8 8),Z332,Z332⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z6245,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u101 Z1998 101),Z6976,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2974 121),Z7699,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z605 74),Z5089,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1241,Z6488,Z1241,Z1241⟩,⟨Z2345,Z7112,Z2345,Z2345⟩,Z3247⟩,⟨⟨Z753,Z5431,Z753,Z753⟩,⟨(R u85 Z1482 85),Z6722,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u44 Z2453 44),(R Z7362 u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z954 27),Z6030,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1656,Z6877,Z1656,Z1656⟩,⟨(R u56 Z2807 56),Z7534,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z391,(R (R Z4861 u8 8) u36 36),Z391,Z391⟩,⟨Z1132,Z6313,Z1132,Z1132⟩,⟨(R u74 Z2150 74),Z7008,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7726,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z5150 u36 36),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6525,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2377 u102 102),Z7143,(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u56 Z3273 56)⟩,⟨⟨Z775,Z5559,Z775,Z775⟩,⟨Z1511,Z6744,Z1511,Z1511⟩,⟨(R u121 Z2523 121),Z7393,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3542⟩⟩,⟨⟨⟨Z174,(R Z4740 u8 8),Z174,Z174⟩,⟨Z1005,(R Z6070 u104 104),Z1005,Z1005⟩,⟨Z1811,Z6917,Z1811,Z1811⟩,⟨(R u56 Z2864 56),Z7562,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u65 Z450 65),Z4924,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1175 85),Z6355,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2221 u108 108),Z7053,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z3132 121),Z7792,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z699,Z5261,Z699,Z699⟩,⟨(R u91 Z1383 91),(R Z6606 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2415,Z7293,Z2415,Z2415⟩,(R Z3311 u120 120)⟩,⟨⟨Z805,Z5725,Z805,Z805⟩,⟨Z1537,Z6782,Z1537,Z1537⟩,⟨(R u118 Z2585 118),Z7430,(R u118 Z2585 118),(R u118 Z2585 118)⟩,Z3603⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z4777 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1033,Z6122,Z1033,Z1033⟩,⟨(R u101 Z1895 101),Z6941,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2934 121),(R Z7661 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z550 91),Z5021,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1201,Z6394,Z1201,Z1201⟩,⟨(R u37 Z2278 37),Z7077,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3196,Z7838,Z3196,Z3196⟩⟩,⟨⟨(R u74 Z715 74),Z5370,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1420,Z6668,Z1420,Z1420⟩,⟨Z2437,Z7316,Z2437,Z2437⟩,Z3359⟩,⟨⟨Z829,Z5789,Z829,Z829⟩,⟨(R u27 Z1566 27),Z6818,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2642,(R Z7462 u104 104),Z2642,Z2642⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3727,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5822,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1586 91),Z6825,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u56 Z2648 56),Z7474,(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z4789 u8 8) u36 36),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1038,(R Z6137 u104 104),Z1038,Z1038⟩,⟨(R u37 Z1961 37),Z6948,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2940 121),Z7673,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z560,Z5039,Z560,Z560⟩,⟨(R u56 Z1210 56),Z6458,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 Z2304 101),Z7084,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u118 Z3202 118),Z7848,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z726,Z5392,Z726,Z726⟩,⟨(R u91 Z1425 91),Z6694,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2442 44),Z7338,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z918,Z5982,Z918,Z918⟩,⟨Z1640,(R Z6857 u104 104),Z1640,Z1640⟩,⟨Z2693,Z7510,Z2693,Z2693⟩⟩,⟨⟨(R Z348 u69 69),(R Z4838 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1112,(R Z6264 u104 104),Z1112,Z1112⟩,⟨(R u121 Z2093 121),Z6983,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2979 121),(R Z7706 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z639,Z5101,Z639,Z639⟩,⟨(R Z1251 u120 120),(R Z6501 u104 104),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2354 u38 38),Z7119,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3260⟩,⟨⟨Z759,(R Z5454 u36 36),Z759,Z759⟩,⟨Z1496,Z6729,Z1496,Z1496⟩,⟨Z2471,Z7369,Z2471,Z2471⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z973 91),Z6044,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u98 Z1752 98),Z6886,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u56 Z2815 56),(R Z7541 u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R Z403 u104 104),(R Z4882 u8 8),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u118 Z1137 118),(R Z6320 u104 104),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u98 (R u74 Z2163 74) 98),(R Z7015 u104 104),(R u98 (R u74 Z2163 74) 98),(R u98 (R u74 Z2163 74) 98)⟩,⟨Z3074,(R Z7771 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z673,Z5175,Z673,Z673⟩,⟨(R u74 Z1345 74),Z6532,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2388,(R Z7151 u104 104),Z2388,Z2388⟩,(R u56 Z3281 56)⟩,⟨⟨Z781,(R Z5598 u36 36),Z781,Z781⟩,⟨Z1517,Z6767,Z1517,Z1517⟩,⟨(R u98 Z2570 98),(R Z7403 u104 104),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3564⟩⟩,⟨⟨⟨Z187,(R Z4752 u8 8),Z187,Z187⟩,⟨Z1019,Z6084,Z1019,Z1019⟩,⟨(R Z1817 u97 97),(R Z6924 u104 104),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u56 Z2869 56),Z7637,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u74 Z498 74),Z4982,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1182,(R Z6370 u104 104),Z1182,Z1182⟩,⟨(R u44 Z2229 44),(R Z7060 u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z3150 121),(R Z7806 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u74 Z704 74),Z5296,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1389 91),(R Z6612 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2425,Z7301,Z2425,Z2425⟩,(R Z3316 u120 120)⟩,⟨⟨Z812,Z5732,Z812,Z812⟩,⟨Z1546,Z6789,Z1546,Z1546⟩,⟨Z2600,Z7438,Z2600,Z2600⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3745,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z894,Z5851,Z894,Z894⟩,⟨(R u91 Z1596 91),(R Z6831 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u56 Z2654 56),Z7479,(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),(R Z4796 u8 8),(R (R (R Z298 u66 66) u69 69) u102 102),(R (R (R Z298 u66 66) u69 69) u102 102)⟩,⟨(R u85 Z1069 85),Z6154,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1971 37),Z6954,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2944 121),Z7678,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u44 Z584 44),Z5077,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R Z1222 u8 8),Z6470,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2313 101),Z7090,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3219⟩,⟨⟨Z733,Z5401,Z733,Z733⟩,⟨(R u91 Z1429 91),Z6712,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2446 44),Z7344,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z930 u66 66),(R Z5998 u104 104),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1647,(R Z6862 u104 104),Z1647,Z1647⟩,⟨(R u118 Z2797 118),Z7516,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z380,(R Z4852 u8 8),Z380,Z380⟩,⟨(R u118 (R u85 Z1125 85) 118),Z6287,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u121 Z2106 121),Z6988,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2999,(R Z7711 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z644,(R Z5117 u36 36),Z644,Z644⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6512,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2361,Z7124,Z2361,Z2361⟩,Z3265⟩,⟨⟨Z765,(R Z5470 u36 36),Z765,Z765⟩,⟨Z1503,Z6734,Z1503,Z1503⟩,⟨(R Z2485 u104 104),(R Z7375 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3475⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3881,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z989,Z6054,Z989,Z989⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z6892,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨Z2824,Z7552,Z2824,Z2824⟩⟩,⟨⟨(R u1 Z424 1),(R Z4888 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u118 Z1141 118),Z6334,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u44 Z2179 44),Z7026,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R Z3102 u108 108),Z7782,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z680,Z5184,Z680,Z680⟩,⟨(R u27 Z1363 27),Z6584,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2403,Z7162,Z2403,Z2403⟩,Z3293⟩,⟨⟨Z790,Z5655,Z790,Z790⟩,⟨Z1525,Z6773,Z1525,Z1525⟩,⟨(R u98 Z2577 98),Z7409,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3575⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4757 u8 8),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1026,Z6093,Z1026,Z1026⟩,⟨(R u98 Z1860 98),Z6930,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u56 Z2879 56),Z7642,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4991,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u85 Z1187 85),Z6382,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u44 Z2236 44),Z7066,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3174,(R Z7811 u104 104),Z3174,Z3174⟩⟩,⟨⟨(R u74 Z708 74),Z5322,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1393 91),(R Z6622 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2430,Z7306,Z2430,Z2430⟩,Z3326⟩,⟨⟨Z817,Z5737,Z817,Z817⟩,⟨Z1551,Z6795,Z1551,Z1551⟩,⟨Z2621,Z7443,Z2621,Z2621⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3752,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z904,Z5954,Z904,Z904⟩,⟨Z1618,Z6837,Z1618,Z1618⟩,⟨Z2662,Z7485,Z2662,Z2662⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4803 u8 8) u36 36),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z6234,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u101 Z1995 101),Z6971,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2953 57),Z7684,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z596,Z5082,Z596,Z596⟩,⟨Z1233,Z6478,Z1233,Z1233⟩,⟨(R u101 Z2322 101),Z7107,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3241⟩,⟨⟨Z750,Z5409,Z750,Z750⟩,⟨(R u85 Z1475 85),Z6717,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2450,Z7349,Z2450,Z2450⟩,Z3405⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3835,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z935 u66 66),Z6016,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z1651,Z6873,Z1651,Z1651⟩,⟨(R (R u118 (R (R Z2803 u102 102) u117 117) 118) u120 120),Z7521,(R (R u118 (R (R Z2803 u102 102) u117 117) 118) u120 120),(R (R u118 (R (R Z2803 u102 102) u117 117) 118) u120 120)⟩⟩,⟨⟨Z385,(R Z4858 u8 8),Z385,Z385⟩,⟨(R u85 Z1129 85),Z6304,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u44 Z2118 44),Z7004,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7722,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z656,Z5141,Z656,Z656⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6516,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2371,Z7139,Z2371,Z2371⟩,Z3270⟩,⟨⟨Z772,Z5493,Z772,Z772⟩,⟨Z1507,(R Z6740 u104 104),Z1507,Z1507⟩,⟨(R u57 Z2499 57),Z7386,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3508⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4343,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1002,Z6060,Z1002,Z1002⟩,⟨(R Z1787 u36 36),Z6897,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2855 u117 117) u120 120),Z7557,(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4903 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1168,Z6344,Z1168,Z1168⟩,⟨(R Z2217 u108 108),Z7032,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z3112 57),Z7787,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z687,Z5215,Z687,Z687⟩,⟨(R u91 Z1380 91),Z6594,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2411,Z7168,Z2411,Z2411⟩,Z3303⟩,⟨⟨(R Z801 u8 8),Z5717,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1534,Z6778,Z1534,Z1534⟩,⟨(R u98 Z2581 98),(R Z7426 u104 104),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3587⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4769 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1030,Z6112,Z1030,Z1030⟩,⟨(R u37 Z1880 37),Z6937,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2931 121),Z7656,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z5013 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1193,Z6387,Z1193,Z1193⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7073,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u118 Z3192 118),Z7833,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z712,Z5364,Z712,Z712⟩,⟨(R u27 Z1399 27),(R Z6628 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2434,(R Z7312 u104 104),Z2434,Z2434⟩,Z3353⟩,⟨⟨Z826,(R Z5771 u36 36),Z826,Z826⟩,⟨(R u27 Z1558 27),Z6801,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2632,Z7457,Z2632,Z2632⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3757,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,Z5966,Z909,Z909⟩,⟨Z1626,Z6851,Z1626,Z1626⟩,⟨Z2677,(R Z7504 u104 104),Z2677,Z2677⟩⟩,⟨⟨Z334,(R (R Z4828 u8 8) u36 36),Z334,Z334⟩,⟨Z1095,Z6246,Z1095,Z1095⟩,⟨(R u101 Z1999 101),Z6977,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2975 121),Z7700,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z608,Z5090,Z608,Z608⟩,⟨Z1244,Z6490,Z1244,Z1244⟩,⟨(R Z2350 u38 38),Z7113,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3251⟩,⟨⟨Z754,Z5432,Z754,Z754⟩,⟨Z1483,(R Z6723 u104 104),Z1483,Z1483⟩,⟨(R u44 Z2454 44),Z7364,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z964 91),Z6032,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1657,Z6879,Z1657,Z1657⟩,⟨(R u56 Z2808 56),Z7535,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z393,(R Z4871 u8 8),Z393,Z393⟩,⟨Z1133,Z6314,Z1133,Z1133⟩,⟨(R u98 (R u74 Z2152 74) 98),(R Z7010 u104 104),(R u98 (R u74 Z2152 74) 98),(R u98 (R u74 Z2152 74) 98)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7728,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z668 u69 69),(R Z5152 u36 36),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1307,Z6526,Z1307,Z1307⟩,⟨(R Z2379 u102 102),(R Z7146 u104 104),(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u56 Z3275 56)⟩,⟨⟨Z776,Z5561,Z776,Z776⟩,⟨Z1512,Z6746,Z1512,Z1512⟩,⟨(R u121 Z2529 121),Z7394,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3545⟩⟩,⟨⟨⟨Z176,(R (R Z4741 u8 8) u36 36),Z176,Z176⟩,⟨Z1008,(R Z6072 u104 104),Z1008,Z1008⟩,⟨(R Z1812 u97 97),Z6918,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u56 Z2865 56),Z7563,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u74 Z489 74),(R Z4942 u36 36),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u85 Z1176 85),Z6356,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2222,Z7054,Z2222,Z2222⟩,⟨(R u121 Z3137 121),Z7793,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z700,(R Z5269 u36 36),Z700,Z700⟩,⟨(R u91 Z1384 91),(R Z6608 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2416,Z7295,Z2416,Z2416⟩,(R Z3312 u120 120)⟩,⟨⟨Z806,Z5727,Z806,Z806⟩,⟨Z1541,Z6784,Z1541,Z1541⟩,⟨(R u118 (R u98 Z2586 98) 118),Z7432,(R u118 (R u98 Z2586 98) 118),(R u118 (R u98 Z2586 98) 118)⟩,Z3604⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z4783 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1034,Z6124,Z1034,Z1034⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u117 117),Z6942,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u117 117),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u117 117)⟩,⟨(R u121 Z2935 121),(R Z7662 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z554 91),Z5022,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1202,Z6395,Z1202,Z1202⟩,⟨(R u37 Z2284 37),Z7078,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u118 Z3198 118),Z7839,(R u118 Z3198 118),(R u118 Z3198 118)⟩⟩,⟨⟨(R u74 Z716 74),(R Z5375 u36 36),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1421 91),Z6676,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2438,Z7318,Z2438,Z2438⟩,Z3372⟩,⟨⟨Z830,Z5793,Z830,Z830⟩,⟨(R u27 Z1570 27),Z6820,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2644,(R Z7463 u104 104),Z2644,Z2644⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5829,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1590 91),Z6827,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2649,Z7475,Z2649,Z2649⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),(R Z4792 u8 8),(R (R (R Z295 u66 66) u69 69) u102 102),(R (R (R Z295 u66 66) u69 69) u102 102)⟩,⟨Z1039,(R Z6138 u104 104),Z1039,Z1039⟩,⟨(R u37 Z1962 37),Z6950,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2941 121),Z7674,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z565,Z5066,Z565,Z565⟩,⟨Z1212,Z6460,Z1212,Z1212⟩,⟨(R u101 Z2307 101),Z7086,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u118 Z3204 118),Z7851,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z728,Z5394,Z728,Z728⟩,⟨(R u91 Z1426 91),Z6695,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2443,Z7339,Z2443,Z2443⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z922,Z5984,Z922,Z922⟩,⟨Z1641,(R Z6858 u104 104),Z1641,Z1641⟩,⟨(R Z2696 u120 120),Z7511,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R Z349 u69 69),(R Z4842 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1122 85),Z6272,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u121 Z2096 121),(R Z6984 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2980 121),(R Z7707 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z640,Z5108,Z640,Z640⟩,⟨(R Z1252 u120 120),(R Z6502 u104 104),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z2355 u38 38),(R Z7120 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3262⟩,⟨⟨Z760,Z5457,Z760,Z760⟩,⟨Z1500,Z6730,Z1500,Z1500⟩,⟨Z2477,(R Z7371 u104 104),Z2477,Z2477⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z977 91),Z6046,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6887,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2817,(R Z7542 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R Z404 u104 104),(R Z4884 u8 8),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1138,Z6326,Z1138,Z1138⟩,⟨Z2170,Z7022,Z2170,Z2170⟩,⟨(R Z3099 u108 108),(R Z7772 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z674,Z5177,Z674,Z674⟩,⟨(R u74 Z1347 74),(R Z6570 u104 104),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2389,Z7158,Z2389,Z2389⟩,(R u56 Z3282 56)⟩,⟨⟨Z783,Z5600,Z783,Z783⟩,⟨Z1518,Z6768,Z1518,Z1518⟩,⟨Z2571,Z7405,Z2571,Z2571⟩,Z3566⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4753 u8 8),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1021,Z6085,Z1021,Z1021⟩,⟨(R u98 Z1847 98),Z6926,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u56 Z2876 56),Z7638,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R u74 Z504 74),Z4983,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1183,(R Z6371 u104 104),Z1183,Z1183⟩,⟨(R u44 Z2230 44),Z7062,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z3155 u117 117),(R Z7807 u104 104),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z705,Z5297,Z705,Z705⟩,⟨(R u91 Z1390 91),(R Z6614 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2426,Z7302,Z2426,Z2426⟩,Z3317⟩,⟨⟨Z813,Z5733,Z813,Z813⟩,⟨Z1547,Z6791,Z1547,Z1547⟩,⟨Z2604,Z7439,Z2604,Z2604⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z896,Z5852,Z896,Z896⟩,⟨(R u91 Z1597 91),Z6833,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2656,Z7481,Z2656,Z2656⟩⟩,⟨⟨Z300,(R Z4797 u8 8),Z300,Z300⟩,⟨(R u85 Z1073 85),Z6156,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1972 37),Z6955,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2945 121),Z7680,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u44 Z585 44),(R Z5078 u36 36),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1228,Z6472,Z1228,Z1228⟩,⟨(R u101 Z2316 101),Z7091,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3233⟩,⟨⟨Z739,Z5402,Z739,Z739⟩,⟨(R u91 Z1430 91),Z6713,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2447 44),(R Z7345 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z932 u66 66),(R Z6000 u104 104),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1648,Z6869,Z1648,Z1648⟩,⟨(R (R u118 (R (R Z2800 u102 102) u117 117) 118) u120 120),Z7517,(R (R u118 (R (R Z2800 u102 102) u117 117) 118) u120 120),(R (R u118 (R (R Z2800 u102 102) u117 117) 118) u120 120)⟩⟩,⟨⟨Z381,(R Z4853 u8 8),Z381,Z381⟩,⟨(R u85 Z1126 85),Z6288,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u121 Z2109 121),Z6991,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7718,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z647,Z5120,Z647,Z647⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6513,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2365,Z7126,Z2365,Z2365⟩,(R u56 Z3266 56)⟩,⟨⟨Z766,Z5481,Z766,Z766⟩,⟨Z1504,Z6736,Z1504,Z1504⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7376 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3886,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z992,Z6055,Z992,Z992⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R Z6893 u104 104),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102)⟩,⟨Z2852,Z7553,Z2852,Z2852⟩⟩,⟨⟨(R Z429 u10 10),(R Z4895 u8 8),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1148,Z6335,Z1148,Z1148⟩,⟨Z2196,Z7027,Z2196,Z2196⟩,⟨(R Z3103 u108 108),Z7783,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z681,Z5191,Z681,Z681⟩,⟨(R u27 Z1377 27),Z6586,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2404,Z7163,Z2404,Z2404⟩,Z3294⟩,⟨⟨(R Z798 u8 8),Z5656,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1526,Z6774,Z1526,Z1526⟩,⟨(R u118 Z2578 118),Z7410,(R u118 Z2578 118),(R u118 Z2578 118)⟩,Z3577⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z4758 u8 8) u36 36),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1027,Z6094,Z1027,Z1027⟩,⟨(R (R Z1869 u104 104) u108 108),Z6932,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u56 (R Z2880 u54 54) 56),(R Z7652 u104 104),(R u56 (R Z2880 u54 54) 56),(R u56 (R Z2880 u54 54) 56)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5004,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u85 Z1188 85),Z6384,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2239 44),Z7067,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3177,(R Z7813 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u74 Z709 74),Z5324,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1394,(R Z6623 u104 104),Z1394,Z1394⟩,⟨Z2431,Z7308,Z2431,Z2431⟩,Z3341⟩,⟨⟨Z823,Z5751,Z823,Z823⟩,⟨Z1552,Z6797,Z1552,Z1552⟩,⟨Z2623,(R Z7453 u104 104),Z2623,Z2623⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3753,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z905,Z5956,Z905,Z905⟩,⟨Z1620,Z6838,Z1620,Z1620⟩,⟨(R u56 Z2665 56),Z7488,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4806 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z6236,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u101 Z1996 101),Z6973,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2955 57),Z7687,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z602 74),Z5083,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1235,Z6480,Z1235,Z1235⟩,⟨Z2325,Z7109,Z2325,Z2325⟩,Z3245⟩,⟨⟨Z751,Z5415,Z751,Z751⟩,⟨Z1476,Z6719,Z1476,Z1476⟩,⟨Z2451,Z7351,Z2451,Z2451⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3837,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z941 27),Z6021,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1652,Z6874,Z1652,Z1652⟩,⟨(R u118 (R (R Z2804 u102 102) u117 117) 118),(R Z7531 u104 104),(R u118 (R (R Z2804 u102 102) u117 117) 118),(R u118 (R (R Z2804 u102 102) u117 117) 118)⟩⟩,⟨⟨Z387,(R (R Z4859 u8 8) u36 36),Z387,Z387⟩,⟨(R u118 (R u85 Z1130 85) 118),Z6306,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u44 Z2129 44),Z7005,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7723,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z660,Z5145,Z660,Z660⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6518,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2374,Z7140,Z2374,Z2374⟩,Z3271⟩,⟨⟨Z773,Z5500,Z773,Z773⟩,⟨Z1508,Z6742,Z1508,Z1508⟩,⟨Z2511,Z7388,Z2511,Z2511⟩,Z3536⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4733 u8 8),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1003,Z6066,Z1003,Z1003⟩,⟨(R Z1788 u36 36),Z6899,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2856 u117 117) u120 120),Z7559,(R (R Z2856 u117 117) u120 120),(R (R Z2856 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z443 65),Z4910,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1170 u21 21),Z6348,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2219 u108 108),Z7033,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z3118 57),Z7789,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z691,Z5219,Z691,Z691⟩,⟨(R u91 Z1381 91),Z6596,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2412,Z7169,Z2412,Z2412⟩,Z3306⟩,⟨⟨(R Z803 u8 8),Z5718,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1535,Z6779,Z1535,Z1535⟩,⟨(R u98 Z2583 98),Z7428,(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3589⟩⟩,⟨⟨⟨Z247,(R Z4773 u8 8),Z247,Z247⟩,⟨Z1031,Z6114,Z1031,Z1031⟩,⟨(R u37 Z1885 37),(R Z6938 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2932 121),Z7658,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z5014 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1194,Z6388,Z1194,Z1194⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z7074 u104 104),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u118 Z3193 118),Z7835,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z713,Z5365,Z713,Z713⟩,⟨(R u27 Z1400 27),Z6660,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2435,Z7314,Z2435,Z2435⟩,Z3355⟩,⟨⟨Z827,(R Z5774 u36 36),Z827,Z827⟩,⟨(R u27 Z1559 27),Z6802,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2639,Z7459,Z2639,Z2639⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z910,Z5968,Z910,Z910⟩,⟨Z1628,Z6852,Z1628,Z1628⟩,⟨Z2681,Z7506,Z2681,Z2681⟩⟩,⟨⟨Z335,(R Z4830 u8 8),Z335,Z335⟩,⟨Z1106,Z6247,Z1106,Z1106⟩,⟨(R u101 Z2000 101),Z6978,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2976 121),Z7701,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z616 u108 108),Z5091,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1248,Z6492,Z1248,Z1248⟩,⟨(R Z2351 u38 38),Z7114,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3257⟩,⟨⟨Z755,Z5436,Z755,Z755⟩,⟨(R u85 Z1487 85),Z6725,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2455,Z7365,Z2455,Z2455⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z967 91),Z6038,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1658,Z6880,Z1658,Z1658⟩,⟨(R u56 Z2810 56),Z7537,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z396,(R Z4876 u8 8),Z396,Z396⟩,⟨(R u118 Z1134 118),Z6315,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u98 Z2160 98),(R Z7011 u104 104),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u44 Z3066 44),Z7729,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R Z669 u69 69),(R Z5154 u36 36),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1325,Z6527,Z1325,Z1325⟩,⟨(R Z2380 u102 102),(R Z7147 u104 104),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3277⟩,⟨⟨Z777,Z5567,Z777,Z777⟩,⟨Z1513,Z6747,Z1513,Z1513⟩,⟨(R (R Z2537 u97 97) u117 117),Z7399,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3546⟩⟩,⟨⟨⟨Z177,(R Z4744 u8 8),Z177,Z177⟩,⟨Z1009,Z6078,Z1009,Z1009⟩,⟨(R Z1813 u97 97),Z6920,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u56 Z2866 56),Z7566,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u74 Z492 74),Z4959,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u85 Z1177 85),Z6358,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u44 Z2224 44),Z7056,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z3138 121),Z7796,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z701,(R Z5270 u36 36),Z701,Z701⟩,⟨(R u91 Z1385 91),(R Z6609 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2417,Z7296,Z2417,Z2417⟩,Z3313⟩,⟨⟨Z808,Z5729,Z808,Z808⟩,⟨Z1542,(R Z6785 u104 104),Z1542,Z1542⟩,⟨(R u98 Z2587 98),Z7433,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z4784 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1035,Z6126,Z1035,Z1035⟩,⟨Z1958,Z6944,Z1958,Z1958⟩,⟨(R u121 Z2936 121),(R Z7663 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z555 91),Z5026,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1203,Z6396,Z1203,Z1203⟩,⟨(R u37 Z2285 37),Z7080,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u118 Z3199 118),Z7842,(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩,⟨⟨Z717,(R Z5376 u36 36),Z717,Z717⟩,⟨(R u91 Z1422 91),Z6681,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2439,Z7332,Z2439,Z2439⟩,Z3373⟩,⟨⟨(R u65 Z859 65),Z5799,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1580 91),(R Z6821 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2645,(R Z7464 u104 104),Z2645,Z2645⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3742,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z883,Z5844,Z883,Z883⟩,⟨(R u91 Z1591 91),Z6828,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2651,Z7477,Z2651,Z2651⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),(R Z4793 u8 8),(R (R (R Z296 u66 66) u69 69) u102 102),(R (R (R Z296 u66 66) u69 69) u102 102)⟩,⟨Z1040,(R Z6139 u104 104),Z1040,Z1040⟩,⟨(R u37 Z1969 37),(R Z6951 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2942 121),Z7676,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u44 Z574 44),Z5073,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u56 Z1214 56),(R Z6462 u104 104),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u101 Z2310 101),(R Z7087 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3207⟩,⟨⟨Z729,Z5398,Z729,Z729⟩,⟨(R u91 Z1427 91),Z6696,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2444,Z7341,Z2444,Z2444⟩,Z3382⟩⟩,⟨⟨⟨Z88,Z3801,Z88,Z88⟩,⟨Z924,Z5986,Z924,Z924⟩,⟨Z1642,(R Z6859 u104 104),Z1642,Z1642⟩,⟨(R u37 Z2712 37),Z7513,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z350 u69 69),(R Z4850 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1123 85),Z6280,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u121 Z2100 121),Z6986,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2981 121),(R Z7708 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z642,Z5115,Z642,Z642⟩,⟨(R Z1253 u120 120),(R Z6503 u104 104),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2356,Z7122,Z2356,Z2356⟩,Z3263⟩,⟨⟨Z761,(R Z5466 u36 36),Z761,Z761⟩,⟨Z1501,Z6732,Z1501,Z1501⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7372 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3471⟩⟩,⟨⟨⟨Z139,Z3876,Z139,Z139⟩,⟨(R u91 Z979 91),Z6048,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),Z6889,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102)⟩,⟨Z2819,(R Z7544 u104 104),Z2819,Z2819⟩⟩,⟨⟨(R Z405 u104 104),(R Z4886 u8 8),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u118 Z1139 118),Z6328,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u44 Z2172 44),Z7023,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z3100,(R Z7774 u104 104),Z3100,Z3100⟩⟩,⟨⟨Z675,Z5178,Z675,Z675⟩,⟨(R u74 Z1350 74),(R Z6572 u104 104),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2392,Z7159,Z2392,Z2392⟩,(R u56 Z3284 56)⟩,⟨⟨Z784,Z5601,Z784,Z784⟩,⟨Z1521,Z6770,Z1521,Z1521⟩,⟨(R u118 (R u98 Z2573 98) 118),Z7406,(R u118 (R u98 Z2573 98) 118),(R u118 (R u98 Z2573 98) 118)⟩,Z3572⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4755 u8 8),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1022,Z6086,Z1022,Z1022⟩,⟨(R u98 Z1848 98),Z6927,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u56 Z2877 56),Z7639,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4984,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1184,(R Z6372 u104 104),Z1184,Z1184⟩,⟨(R u44 Z2233 44),Z7063,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3158,(R Z7808 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z706,Z5316,Z706,Z706⟩,⟨(R u91 Z1391 91),(R Z6616 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2428,Z7303,Z2428,Z2428⟩,Z3319⟩,⟨⟨Z814,Z5735,Z814,Z814⟩,⟨Z1549,Z6792,Z1549,Z1549⟩,⟨Z2606,Z7440,Z2606,Z2606⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3749,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z898,Z5854,Z898,Z898⟩,⟨(R u91 Z1598 91),Z6834,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u56 Z2658 56),Z7482,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4800 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1079 85),Z6161,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z1973 37),Z6957,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2947 57),Z7681,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z592 74),Z5080,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1230,Z6474,Z1230,Z1230⟩,⟨(R u101 Z2317 101),Z7093,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3239⟩,⟨⟨Z747,Z5403,Z747,Z747⟩,⟨Z1447,Z6715,Z1447,Z1447⟩,⟨(R u44 Z2448 44),Z7347,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z933 u66 66),Z6008,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1649,Z6870,Z1649,Z1649⟩,⟨(R (R u118 (R Z2801 u117 117) 118) u120 120),Z7518,(R (R u118 (R Z2801 u117 117) 118) u120 120),(R (R u118 (R Z2801 u117 117) 118) u120 120)⟩⟩,⟨⟨Z382,(R Z4856 u8 8),Z382,Z382⟩,⟨(R u85 Z1127 85),Z6296,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z2112 u97 97),(R Z7001 u104 104),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7719,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z648,Z5127,Z648,Z648⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6514,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2367,Z7127,Z2367,Z2367⟩,Z3268⟩,⟨⟨Z768,Z5489,Z768,Z768⟩,⟨Z1505,Z6737,Z1505,Z1505⟩,⟨(R (R Z2487 u104 104) u108 108),Z7383,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3491⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z3987 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z993,Z6056,Z993,Z993⟩,⟨Z1765,Z6895,Z1765,Z1765⟩,⟨(R (R Z2853 u117 117) u120 120),Z7555,(R (R Z2853 u117 117) u120 120),(R (R Z2853 u117 117) u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4901 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1158,Z6336,Z1158,Z1158⟩,⟨Z2207,Z7029,Z2207,Z2207⟩,⟨Z3105,Z7785,Z3105,Z3105⟩⟩,⟨⟨Z685,Z5201,Z685,Z685⟩,⟨(R u91 Z1378 91),Z6588,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2406,Z7165,Z2406,Z2406⟩,Z3296⟩,⟨⟨(R Z799 u8 8),Z5691,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1527,Z6775,Z1527,Z1527⟩,⟨(R u118 (R u98 Z2579 98) 118),Z7423,(R u118 (R u98 Z2579 98) 118),(R u118 (R u98 Z2579 98) 118)⟩,Z3579⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4761 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1028,Z6096,Z1028,Z1028⟩,⟨(R u37 Z1878 37),Z6934,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u56 (R Z2881 u54 54) 56),Z7654,(R u56 (R Z2881 u54 54) 56),(R u56 (R Z2881 u54 54) 56)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5005,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u85 Z1189 85),Z6385,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 Z2242 44),Z7070,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R Z3180 u54 54),(R Z7814 u104 104),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u74 Z710 74),Z5333,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u27 Z1395 27),(R Z6624 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2432,Z7309,Z2432,Z2432⟩,Z3351⟩,⟨⟨Z824,(R Z5761 u36 36),Z824,Z824⟩,⟨Z1553,(R Z6798 u104 104),Z1553,Z1553⟩,⟨Z2626,Z7455,Z2626,Z2626⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z906,Z5958,Z906,Z906⟩,⟨Z1621,(R Z6848 u104 104),Z1621,Z1621⟩,⟨(R Z2671 u36 36),Z7501,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z326,(R Z4810 u8 8),Z326,Z326⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z6240,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u101 Z1997 101),(R Z6974 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2973 121),(R Z7697 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z603 74),Z5085,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1239,Z6485,Z1239,Z1239⟩,⟨Z2329,(R Z7110 u104 104),Z2329,Z2329⟩,Z3246⟩,⟨⟨Z752,Z5417,Z752,Z752⟩,⟨(R u85 Z1481 85),Z6720,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u44 Z2452 44),Z7352,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z945 27),Z6022,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1653,Z6876,Z1653,Z1653⟩,⟨Z2806,Z7533,Z2806,Z2806⟩⟩,⟨⟨Z390,(R (R Z4860 u8 8) u36 36),Z390,Z390⟩,⟨(R u118 (R u85 Z1131 85) 118),Z6308,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u98 Z2148 98),Z7007,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7725,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z665 u69 69),Z5146,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6520,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2376 u102 102),Z7141,(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u56 Z3272 56)⟩,⟨⟨Z774,Z5507,Z774,Z774⟩,⟨Z1509,Z6743,Z1509,Z1509⟩,⟨(R u121 Z2516 121),Z7390,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3539⟩⟩,⟨⟨⟨Z172,(R Z4738 u8 8),Z172,Z172⟩,⟨Z1004,Z6068,Z1004,Z1004⟩,⟨Z1799,Z6900,Z1799,Z1799⟩,⟨(R Z2858 u117 117),Z7560,(R Z2858 u117 117),(R Z2858 u117 117)⟩⟩,⟨⟨(R u65 Z447 65),Z4918,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1173,Z6354,Z1173,Z1173⟩,⟨(R Z2220 u108 108),Z7036,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z3123 57),Z7790,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u74 Z698 74),(R Z5237 u36 36),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1382 91),Z6600,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2413,Z7172,Z2413,Z2413⟩,Z3309⟩,⟨⟨Z804,Z5720,Z804,Z804⟩,⟨Z1536,Z6781,Z1536,Z1536⟩,⟨(R u118 (R u98 Z2584 98) 118),Z7429,(R u118 (R u98 Z2584 98) 118),(R u118 (R u98 Z2584 98) 118)⟩,Z3596⟩⟩,⟨⟨⟨Z264,(R Z4776 u8 8),Z264,Z264⟩,⟨Z1032,Z6116,Z1032,Z1032⟩,⟨(R (R u37 Z1888 37) u38 38),Z6940,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2933 121),Z7659,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z5018 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1199,Z6393,Z1199,Z1199⟩,⟨Z2276,Z7076,Z2276,Z2276⟩,⟨(R u118 Z3195 118),Z7836,(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨(R u74 Z714 74),Z5366,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1402 27),Z6665,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2436 44),Z7315,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3357⟩,⟨⟨Z828,(R Z5780 u36 36),Z828,Z828⟩,⟨(R u27 Z1565 27),Z6804,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2641,Z7460,Z2641,Z2641⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z3773,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨Z911,Z5972,Z911,Z911⟩,⟨Z1630,Z6854,Z1630,Z1630⟩,⟨Z2687,Z7507,Z2687,Z2687⟩⟩,⟨⟨Z336,(R Z4831 u8 8),Z336,Z336⟩,⟨Z1107,Z6260,Z1107,Z1107⟩,⟨(R Z2009 u104 104),Z6980,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u121 Z2977 121),Z7703,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z618,Z5097,Z618,Z618⟩,⟨(R Z1249 u120 120),Z6498,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2352,Z7116,Z2352,Z2352⟩,Z3258⟩,⟨⟨Z757,Z5443,Z757,Z757⟩,⟨(R u85 Z1488 85),Z6726,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2464,Z7366,Z2464,Z2464⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z970 91),Z6040,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6883,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 Z2811 56),Z7538,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4878 u8 8),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1135,Z6316,Z1135,Z1135⟩,⟨(R u98 (R u74 Z2161 74) 98),(R Z7012 u104 104),(R u98 (R u74 Z2161 74) 98),(R u98 (R u74 Z2161 74) 98)⟩,⟨(R u44 Z3069 44),Z7732,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z670 u69 69),Z5165,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1330 u10 10),Z6528,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2381 u102 102),(R Z7148 u104 104),(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u56 Z3278 56)⟩,⟨⟨Z778,Z5587,Z778,Z778⟩,⟨Z1514,Z6764,Z1514,Z1514⟩,⟨Z2541,Z7400,Z2541,Z2541⟩,Z3550⟩⟩,⟨⟨⟨Z185,(R Z4748 u8 8),Z185,Z185⟩,⟨Z1011,Z6080,Z1011,Z1011⟩,⟨(R Z1814 u97 97),Z6921,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u56 Z2867 56),Z7634,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u74 Z495 74),Z4980,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u85 Z1178 85),Z6366,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u44 Z2226 44),Z7057,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z3143 121),(R Z7803 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u74 Z702 74),Z5293,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1387 91),(R Z6610 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2421,Z7298,Z2421,Z2421⟩,(R Z3314 u120 120)⟩,⟨⟨Z810,Z5730,Z810,Z810⟩,⟨Z1544,Z6787,Z1544,Z1544⟩,⟨Z2594,Z7435,Z2594,Z2594⟩,Z3614⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4787 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1036,Z6134,Z1036,Z1036⟩,⟨(R u37 Z1959 37),Z6945,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2938 121),(R Z7665 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z557 91),Z5029,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1206,Z6450,Z1206,Z1206⟩,⟨(R u37 Z2291 37),Z7081,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3200,Z7844,Z3200,Z3200⟩⟩,⟨⟨Z721,(R Z5377 u36 36),Z721,Z721⟩,⟨(R u91 Z1423 91),Z6684,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2440 44),Z7334,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3375⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5818,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1584 91),Z6823,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2646,(R Z7466 u104 104),Z2646,Z2646⟩,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40663 ok40663)
