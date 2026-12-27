import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s24273 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309861) (lf 90117) (lf 90117)) (node (lf 87421577519247) (lf 9372026965513663807564) (lf 87421577519247) (lf 87421577519247)) (node (lf 103366442483872) (lf 8560136008302017871892) (lf 103366442483872) (lf 103366442483872)) (lf 69825364418591)) (node (node (lf 9597722763) (lf 3359067) (lf 9597722763) (lf 9597722763)) (node (lf 11342766245) (lf 1130511269347491872) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 8191210135125922136086) (lf 44535388872717) (lf 44535388872717)) (lf 13282160193960348811304)) (node (node (lf 14161191059) (lf 1144013270459334708) (lf 14161191059) (lf 14161191059)) (node (lf 1369121227708629008) (lf 8191048000041778364428) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 114912791199888) (lf 7674638256163890004000) (lf 114912791199888) (lf 114912791199888)) (lf 1974385)) (node (node (lf 12550627467) (lf 9372026940224896368670) (lf 12550627467) (lf 12550627467)) (node (lf 1515701) (lf 8191075022739054264334) (lf 1515701) (lf 1515701)) (node (lf 999917878962077846) (lf 7674728336952530599984) (lf 999917878962077846) (lf 999917878962077846)) (lf 1139548160517701820))) (node (node (node (lf 1597579) (lf 3408183) (lf 1597579) (lf 1597579)) (node (lf 1318945) (lf 9372026969911710318676) (lf 1318945) (lf 1318945)) (node (lf 11953868503918561476612) (lf 8191048005539336503318) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1144036915261587614)) (node (node (lf 13758472331) (lf 3211625) (lf 13758472331) (lf 13758472331)) (node (lf 12550774955) (lf 855787289937690684) (lf 12550774955) (lf 12550774955)) (node (lf 130305886822541) (lf 6789122479731647971354) (lf 130305886822541) (lf 130305886822541)) (lf 811083)) (node (node (lf 117110136316053) (lf 1135023663390621780) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959857203) (lf 7231916387398939181068) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 8191210140623480274976) (lf 14430134419) (lf 14430134419)) (lf 8892402629997261095088)) (node (node (lf 10805747853) (lf 9298194935630231552044) (lf 10805747853) (lf 10805747853)) (node (lf 9224227824150619963546) (lf 8117423154432903200782) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610379350171) (lf 8117504242315940200504) (lf 122610379350171) (lf 122610379350171)) (lf 3260675))) (node (node (node (lf 319495) (lf 3195197) (lf 319495) (lf 319495)) (node (lf 1351717) (lf 9372081028500401651824) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 6936714444521079078934) (lf 127008023109831) (lf 127008023109831)) (lf 761889)) (node (node (lf 13892837519) (lf 3473779) (lf 13892837519) (lf 13892837519)) (node (lf 95119232770189) (lf 1130525566220091472) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609573945547) (lf 7674674281662374150170) (lf 122609573945547) (lf 122609573945547)) (lf 8389533805)) (node (node (lf 1677910037) (lf 1144046255673950320) (lf 1677910037) (lf 1677910037)) (node (lf 64325524299797) (lf 8191020979543525720078) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510330785989) (lf 8191147092427720228900) (lf 121510330785989) (lf 121510330785989)) (lf 8389566549)) (node (node (lf 1302559) (lf 9372080995515052818484) (lf 1302559) (lf 1302559)) (node (lf 1548461) (lf 6493947549655459119124) (lf 1548461) (lf 1548461)) (node (lf 6241820749) (lf 8560280146579838173246) (lf 6241820749) (lf 6241820749)) (lf 3162383))) (node (node (node (lf 335897) (lf 3457357) (lf 335897) (lf 335897)) (node (lf 10847144904496058220550) (lf 1130525562193559572) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302231115) (lf 8191147084731138834454) (lf 5302231115) (lf 5302231115)) (lf 15839297700)) (node (node (lf 14026940559) (lf 3441023) (lf 14026940559) (lf 14026940559)) (node (lf 12819243151) (lf 7674512144379207122956) (lf 12819243151) (lf 12819243151)) (node (lf 8781650092566125297806) (lf 6125057710773940551712) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7584211047)) (node (node (lf 12416458905) (lf 9371864810638310735902) (lf 12416458905) (lf 12416458905)) (node (lf 34638441930791) (lf 7010456380421731205134) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215151174) (lf 7674674288259443916838) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1040507)) (node (node (lf 52231030431771) (lf 9298086856935755857978) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325151) (lf 7674584206371291693076) (lf 17114325151) (lf 17114325151)) (lf 8523604059) (lf 3293463)))) (node (node (node (node (lf 155659) (lf 3260711) (lf 155659) (lf 155659)) (node (lf 122606218076303) (lf 9371909873022863589454) (lf 122606218076303) (lf 122606218076303)) (node (lf 13624713411) (lf 8117504222524730900500) (lf 13624713411) (lf 13624713411)) (lf 122610245099679)) (node (node (lf 10403045515) (lf 3490139) (lf 10403045515) (lf 10403045515)) (node (lf 11879653541) (lf 1130524463487221792) (lf 11879653541) (lf 11879653541)) (node (lf 100344827885064449117683724) (lf 7674737329858134196246) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16175145191)) (node (node (lf 12013756563) (lf 1080966172666970119) (lf 12013756563) (lf 12013756563)) (node (lf 1450157) (lf 6493974566855176880140) (lf 1450157) (lf 1450157)) (node (lf 1728595) (lf 6936804522011184791584) (lf 1728595) (lf 1728595)) (lf 7584161873)) (node (node (lf 120409073901723) (lf 9297969755648862617644) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638710399003) (lf 7010555459613533536270) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564384981) (lf 8560226095687728234544) (lf 14564384981) (lf 14564384981)) (lf 140203773386943))) (node (node (node (lf 7158066364012550996100) (lf 3522871) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10805829777) (lf 9371981935014948159574) (lf 10805829777) (lf 10805829777)) (node (lf 14295867589) (lf 6493974572352735019030) (lf 14295867589) (lf 14295867589)) (lf 6376103969)) (node (node (lf 13758734477) (lf 3359083) (lf 13758734477) (lf 13758734477)) (node (lf 1400971) (lf 1130517868296405052) (lf 1400971) (lf 1400971)) (node (lf 8707854107422429315212) (lf 7674566195271317061658) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1958125)) (node (node (lf 47832447049751) (lf 1080983766396960858) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170899) (lf 8560081960708442816524) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 8117459193125526880288) (lf 1744981) (lf 1744981)) (lf 958547)) (node (node (lf 14832377997) (lf 837768490630168628) (lf 14832377997) (lf 14832377997)) (node (lf 33539064504365) (lf 8560289127390813863950) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956933029675210) (lf 7674737350748855124028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3514795))) (node (node (node (lf 1368199) (lf 3195205) (lf 1368199) (lf 1368199)) (node (lf 10773132750418941878276) (lf 1130524462145044492) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1035945575865442438) (lf 6936723451720333836310) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 663585)) (node (node (lf 2214731791) (lf 3187075) (lf 2214731791) (lf 2214731791)) (node (lf 103915460010125) (lf 6493893502061884063756) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858267791) (lf 8191210137324945391642) (lf 114912858267791) (lf 114912858267791)) (lf 8389500973)) (node (node (lf 2214797333) (lf 1144052852877934716) (lf 2214797333) (lf 2214797333)) (node (lf 93091568025196665124454420) (lf 6789077437138304417806) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 121510599237781) (lf 8191201135623248773156) (lf 121510599237781) (lf 121510599237781)) (lf 8523800663)) (node (node (lf 52229017165851) (lf 1135020364117164086) (lf 52229017165851) (lf 52229017165851)) (node (lf 16980091053) (lf 6051252713483388846100) (lf 16980091053) (lf 16980091053)) (node (lf 121510733455565) (lf 8191345269503022563398) (lf 121510733455565) (lf 121510733455565)) (lf 3293455))) (node (node (node (lf 1187975) (lf 3440975) (lf 1187975) (lf 1187975)) (node (lf 15503515811) (lf 1130506870629826582) (lf 15503515811) (lf 15503515811)) (node (lf 13758980291) (lf 8117396137233185439766) (lf 13758980291) (lf 13758980291)) (lf 108203214782563847118798886)) (node (node (lf 11879587985) (lf 131950321729543) (lf 11879587985) (lf 11879587985)) (node (lf 12819193999) (lf 6493929530858903093260) (lf 12819193999) (lf 12819193999)) (node (lf 5436465229) (lf 7010501426313609642016) (lf 5436465229) (lf 5436465229)) (lf 7449927759)) (node (node (lf 1269787) (lf 9298086841542593069086) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 8117261024846317568014) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110882003) (lf 8191201136722760400934) (lf 122610110882003) (lf 122610110882003)) (lf 2089211)) (node (node (lf 52231030431759) (lf 9371981919621785370682) (lf 52231030431759) (lf 52231030431759)) (node (lf 12819308721) (lf 6789194534027151147028) (lf 12819308721) (lf 12819308721)) (lf 6376054815) (lf 3408159)))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 1138821) (lf 1138821)) (node (lf 122608365592727) (lf 9372026966613175435342) (lf 122608365592727) (lf 122608365592727)) (node (lf 945866985711370435) (lf 6051225692985136201750) (lf 945866985711370435) (lf 945866985711370435)) (lf 140202699579599)) (node (node (lf 13624369291) (lf 3473761) (lf 13624369291) (lf 13624369291)) (node (lf 15637815465) (lf 846767996055027750) (lf 15637815465) (lf 15637815465)) (node (lf 121510062301387) (lf 8191291199919214952470) (lf 121510062301387) (lf 121510062301387)) (lf 1908905)) (node (node (lf 10182836929063844724740) (lf 1135019265344110668) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1974449) (lf 7305631306099873546252) (lf 1974449) (lf 1974449)) (node (lf 5839151171) (lf 7231970441589584003104) (lf 5839151171) (lf 5839151171)) (lf 111225344864161882050265136)) (node (node (lf 12684894363) (lf 9371783753541599313964) (lf 12684894363) (lf 12684894363)) (node (lf 94905178124558541550600218) (lf 6936804512115580141582) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 7305757431078695960632) (lf 1794139) (lf 1794139)) (lf 1148555359906676926))) (node (node (node (lf 565253) (lf 3277113) (lf 565253) (lf 565253)) (node (lf 2617548835) (lf 9298194960918998990938) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 7231844335302459260950) (lf 56630687948871) (lf 56630687948871)) (lf 778321)) (node (node (lf 9961376916589078724614) (lf 3506539) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 33538393350181) (lf 1130525564877914172) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523106831) (lf 8560009910810986151962) (lf 44535523106831) (lf 44535523106831)) (lf 2056431)) (node (node (lf 84023517546408279848181766) (lf 1135033558995271782) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1482805) (lf 8191201122429109239820) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 8560226086891635212320) (lf 48933972254741) (lf 48933972254741)) (lf 974899)) (node (node (lf 14832607381) (lf 9298077846437966217268) (lf 14832607381) (lf 14832607381)) (node (lf 1423205656064114732) (lf 6789077440436839301140) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 9224371956382669815962) (lf 8191345264005464424508) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227913))) (node (node (node (lf 204807) (lf 3162439) (lf 204807) (lf 204807)) (node (lf 12148056227) (lf 1130491476929937422) (lf 12148056227) (lf 12148056227)) (node (lf 7047028807) (lf 8191102048734865047574) (lf 7047028807) (lf 7047028807)) (lf 811043)) (node (node (lf 3288473613) (lf 3416479) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488486564) (lf 5682263784414951669772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 113813078204559) (lf 8191246166121964421146) (lf 113813078204559) (lf 113813078204559)) (lf 16175177933)) (node (node (lf 5972959257) (lf 9297933719155262193694) (lf 5972959257) (lf 5972959257)) (node (lf 103915996995749) (lf 7305586271203111387150) (lf 103915996995749) (lf 103915996995749)) (node (lf 990910679573217428) (lf 8191291207615796346916) (lf 990910679573217428) (lf 990910679573217428)) (lf 7986667575)) (node (node (lf 34636831121423) (lf 1135026961187029046) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823216705567) (lf 6936696429023057936404) (lf 69823216705567) (lf 69823216705567)) (node (lf 139103053717709) (lf 8560280156475442823248) (lf 139103053717709) (lf 139103053717709)) (lf 3227925))) (node (node (node (lf 1384593) (lf 3391829) (lf 1384593) (lf 1384593)) (node (lf 3288670247) (lf 1130525562327777302) (lf 3288670247) (lf 3288670247)) (node (lf 14698537163) (lf 7305757412386998288406) (lf 14698537163) (lf 14698537163)) (lf 131407143297191)) (node (node (lf 1204243) (lf 1134993976576671774) (lf 1204243) (lf 1204243)) (node (lf 855780697633505422) (lf 7305586270103599759372) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62127843418185) (lf 6789149504627947126816) (lf 62127843418185) (lf 62127843418185)) (lf 16175194319)) (node (node (lf 10404224882845061103626) (lf 9298113863140357341214) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1515577) (lf 6493974567954688507918) (lf 1515577) (lf 1515577)) (node (lf 122610110881943) (lf 8117504232420335550502) (lf 122610110881943) (lf 122610110881943)) (lf 8389566557)) (node (node (lf 88521357615255) (lf 8043735291414593568844) (lf 88521357615255) (lf 88521357615255)) (node (lf 12685090977) (lf 8560081965106489327636) (lf 12685090977) (lf 12685090977)) (lf 52232909938767) (lf 3178785)))) (node (node (node (node (lf 1335431) (lf 3260721) (lf 1335431) (lf 1335431)) (node (lf 8191210140627843104918) (lf 9298140914424935563348) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 7231817313704694988822) (lf 46734412161093) (lf 46734412161093)) (lf 1144036915530088654)) (node (node (lf 9887797105876965343236) (lf 3424615) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959775267) (lf 1130525564072607792) (lf 3959775267) (lf 3959775267)) (node (lf 114912724033677) (lf 8560289131788860375062) (lf 114912724033677) (lf 114912724033677)) (lf 892971)) (node (node (lf 14295408787) (lf 1135020364855738446) (lf 14295408787) (lf 14295408787)) (node (lf 16174686377) (lf 8560009903114404757516) (lf 16174686377) (lf 16174686377)) (node (lf 14295916739) (lf 8191201133424225517600) (lf 14295916739) (lf 14295916739)) (lf 132507057660081)) (node (node (lf 14832328853) (lf 8043735273822407524396) (lf 14832328853) (lf 14832328853)) (node (lf 105015911276715) (lf 7969840194643703595022) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608357357895706) (lf 8560136028093227171896) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1024113))) (node (node (node (lf 1613957) (lf 3440955) (lf 1613957) (lf 1613957)) (node (lf 11476983971) (lf 9372081016405773746266) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 8191075027137100775446) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 761945)) (node (node (lf 10671497359) (lf 3482023) (lf 10671497359) (lf 10671497359)) (node (lf 90673421238059478307651620) (lf 1130525565414785092) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100949364644900102929465414) (lf 8117360110635189665818) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2056363)) (node (node (lf 963853893275631750) (lf 1135039056419192944) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 64325524332597) (lf 8191345237617185357836) (lf 64325524332597) (lf 64325524332597)) (node (lf 102762974726246480931749908) (lf 8560289137286418513952) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2056403)) (node (node (lf 990895282853200020) (lf 9371909858729212428340) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12685107373) (lf 8117243013746342936596) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 8191291221909447508030) (lf 8389369947) (lf 8389369947)) (lf 3178765))) (node (node (node (lf 598021) (lf 3293511) (lf 598021) (lf 598021)) (node (lf 6641602578041397330052) (lf 1130525561790906382) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973352521) (lf 7231916392896497319958) (lf 5973352521) (lf 5973352521)) (lf 15906414757)) (node (node (lf 5436219409) (lf 3539325) (lf 5436219409) (lf 5436219409)) (node (lf 12819243179) (lf 6493920523659648335884) (lf 12819243179) (lf 12819243179)) (node (lf 131406606491791) (lf 8560226083593100328986) (lf 131406606491791) (lf 131406606491791)) (lf 1941677)) (node (node (lf 12416393367) (lf 1134993975837900830) (lf 12416393367) (lf 12416393367)) (node (lf 846777897163571364) (lf 8559964868217642598414) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1761367) (lf 7674638259462424887334) (lf 1761367) (lf 1761367)) (lf 1769656)) (node (node (lf 34636696870935) (lf 1144046255204073526) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564831) (lf 8560009907512451268628) (lf 1564831) (lf 1564831)) (lf 1135028616763703500) (lf 3162391))) (node (node (node (lf 1006739467) (lf 3424599) (lf 1006739467) (lf 1006739467)) (node (lf 3825541157) (lf 1130524463084568602) (lf 3825541157) (lf 3825541157)) (node (lf 8043708269824413548682) (lf 8191201127926667378710) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 130857387475110)) (node (node (lf 1812127763) (lf 1080958476085460999) (lf 1812127763) (lf 1812127763)) (node (lf 1071961176731336846) (lf 8559964867118130970636) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912858316945) (lf 6789194540624220913696) (lf 114912858316945) (lf 114912858316945)) (lf 1958119)) (node (node (lf 12550660251) (lf 9298140884738121613342) (lf 12550660251) (lf 12550660251)) (node (lf 11511025036863824265240) (lf 7231844330904412749838) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122609976533143) (lf 8191183127821809025072) (lf 122609976533143) (lf 122609976533143)) (lf 139104127525053)) (node (node (lf 105014166282391) (lf 9371909871923351961676) (lf 105014166282391) (lf 105014166282391)) (node (lf 104466222612656) (lf 7305757411287486660628) (lf 104466222612656) (lf 104466222612656)) (lf 52232909873183) (lf 3178789))))) (node (node (node (node (node (lf 90119) (lf 3162407) (lf 90119) (lf 90119)) (node (lf 105014032031895) (lf 9372081008709192351820) (lf 105014032031895) (lf 105014032031895)) (node (lf 1597507) (lf 8117423157731438084116) (lf 1597507) (lf 1597507)) (lf 69825364353055)) (node (node (lf 10403029131) (lf 3391835) (lf 10403029131) (lf 10403029131)) (node (lf 11879653543) (lf 1130512368859136032) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140365) (lf 8560145016600784257046) (lf 51132727140365) (lf 51132727140365)) (lf 1621357445551554600)) (node (node (lf 10403111059) (lf 131948911968263) (lf 10403111059) (lf 10403111059)) (node (lf 1369155862660481040) (lf 8559982881516640485388) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1080978823360118928) (lf 8117360113933724549152) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 7584211049)) (node (node (lf 14698111115) (lf 9372080983420424912926) (lf 14698111115) (lf 14698111115)) (node (lf 1515689) (lf 8560009904213916385294) (lf 1515689) (lf 1515689)) (node (lf 999917328870719638) (lf 8191237171017337569328) (lf 999917328870719638) (lf 999917328870719638)) (lf 1139548160517701820))) (node (node (node (lf 1335443) (lf 3424567) (lf 1335443) (lf 1335443)) (node (lf 2214846481) (lf 9372081013107238862932) (lf 2214846481) (lf 2214846481)) (node (lf 117111747289283) (lf 8559982887014198624278) (lf 117111747289283) (lf 117111747289283)) (lf 6376104025)) (node (node (lf 112711552835723) (lf 3228009) (lf 112711552835723) (lf 112711552835723)) (node (lf 11611234443) (lf 882808887701962812) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132676) (lf 6936696432321592819738) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 811051)) (node (node (lf 14295670933) (lf 1135024762902249558) (lf 14295670933) (lf 14295670933)) (node (lf 3959873587) (lf 7305703363693911605260) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 8560145022098342395936) (lf 14698569923) (lf 14698569923)) (lf 1085498367919390896)) (node (node (lf 12684894357) (lf 9298239971626505338924) (lf 12684894357) (lf 12684894357)) (node (lf 9224218816401005428890) (lf 8191210130727875624974) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 121510733373595) (lf 8191291218610912624696) (lf 121510733373595) (lf 121510733373595)) (lf 3293443))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (node (lf 88253503491431971867082756) (lf 138001326563388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 963883583311200390) (lf 7674584207470803320854) (lf 963883583311200390) (lf 963883583311200390)) (lf 729169)) (node (node (lf 7600770206283894702214) (lf 3506547) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103915728511141) (lf 1130525566756962392) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858300559) (lf 8191183115727181119514) (lf 114912858300559) (lf 114912858300559)) (lf 7584194637)) (node (node (lf 2214797335) (lf 1144046255204073479) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025198314593337380) (lf 5682272792713718054926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330785941) (lf 6936804524210208047140) (lf 121510330785941) (lf 121510330785941)) (lf 8389566517)) (node (node (lf 18144022454295) (lf 1080966172666970166) (lf 18144022454295) (lf 18144022454295)) (node (lf 16980091053) (lf 6936669407425293664276) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 8191291225207982391364) (lf 8389369941) (lf 8389369941)) (lf 3211535))) (node (node (node (lf 598041) (lf 3490125) (lf 598041) (lf 598041)) (node (lf 88859811120682653817520134) (lf 1130491477466808342) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107537483) (lf 8560081966206000955414) (lf 6107537483) (lf 6107537483)) (lf 1892455)) (node (node (lf 10805715085) (lf 3473791) (lf 10805715085) (lf 10805715085)) (node (lf 16040583345) (lf 5682272791614206427148) (lf 16040583345) (lf 16040583345)) (node (lf 8781650092566125265038) (lf 6493992592248802672672) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8523751535)) (node (node (lf 14563942553) (lf 7896134291938117009438) (lf 14563942553) (lf 14563942553)) (node (lf 34638441930775) (lf 7231817309306648477710) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038939215151126) (lf 8117396146029278461990) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1007707)) (node (node (lf 34636696838159) (lf 9298122885732774887482) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819341497) (lf 8117306064141126238228) (lf 12819341497) (lf 12819341497)) (lf 6376087583) (lf 3326231)))) (node (node (node (node (lf 286731) (lf 3309863) (lf 286731) (lf 286731)) (node (lf 122608365592731) (lf 9371927887421373104206) (lf 122608365592731) (lf 122608365592731)) (node (lf 14161584323) (lf 8191291198819703324692) (lf 14161584323) (lf 14161584323)) (lf 140202699612367)) (node (node (lf 11476787339) (lf 3539291) (lf 11476787339) (lf 11476787339)) (node (lf 12416524453) (lf 1130525562998865952) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947084) (lf 8117459187627968741398) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15638257833)) (node (node (lf 14161240211) (lf 1135009369739460666) (lf 14161240211) (lf 14161240211)) (node (lf 16174686381) (lf 6789122472035066576908) (lf 16174686381) (lf 16174686381)) (node (lf 5839167571) (lf 7010591498306157215776) (lf 5839167571) (lf 5839167571)) (lf 7584161841)) (node (node (lf 8043618172539877081226) (lf 9371756731943835041836) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064422427) (lf 7674638246268285353998) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564384921) (lf 8191345257408394657840) (lf 14564384921) (lf 14564384921)) (lf 140204511707358))) (node (node (node (lf 106501) (lf 3178809) (lf 106501) (lf 106501)) (node (lf 1319065) (lf 9298239994716249522262) (lf 1319065) (lf 1319065)) (node (lf 954875284410613892) (lf 6789122477532624715798) (lf 954875284410613892) (lf 954875284410613892)) (lf 6376071249)) (node (node (lf 7527046280383705464964) (lf 3391851) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550758563) (lf 972880880249536572) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898083468) (lf 7969714100451206758426) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056429)) (node (node (lf 84022336846697872777953286) (lf 1135026961925505114) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824099) (lf 6936804511016068513804) (lf 12550824099) (lf 12550824099)) (node (lf 51132995624981) (lf 7969930276531855818784) (lf 51132995624981) (lf 51132995624981)) (lf 958515)) (node (node (lf 14832607393) (lf 1135006070465806388) (lf 14832607393) (lf 14832607393)) (node (lf 68723570860085) (lf 5903633724897170210836) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956933029675162) (lf 7969930291925018607676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3383707))) (node (node (node (lf 1630343) (lf 3227973) (lf 1630343) (lf 1630343)) (node (lf 95119098552483) (lf 1130525561656688652) (lf 95119098552483) (lf 95119098552483)) (node (lf 4899528773) (lf 7305658333195195957270) (lf 4899528773) (lf 4899528773)) (lf 12986931216839938277408)) (node (node (lf 3288473615) (lf 3219847) (lf 3288473615) (lf 3288473615)) (node (lf 130304812884133) (lf 7674485122781442850828) (lf 130304812884133) (lf 130304812884133)) (node (lf 131406606508239) (lf 7674728324857902694426) (lf 131406606508239) (lf 131406606508239)) (lf 7315497005)) (node (node (lf 3825410069) (lf 6641602572536254922782) (lf 3825410069) (lf 3825410069)) (node (lf 103916265447603) (lf 6936651389728249266190) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311307415701) (lf 8117423166527531106340) (lf 119311307415701) (lf 119311307415701)) (lf 8523800631)) (node (node (lf 18144022421519) (lf 1135023662652096566) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564735) (lf 6125039689778361270292) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 8117540284307098763344) (lf 14832853205) (lf 14832853205)) (lf 3326223))) (node (node (node (lf 1253511) (lf 3457359) (lf 1253511) (lf 1253511)) (node (lf 1035920284480454790) (lf 1130517865746268182) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698520779) (lf 8191183113528157863958) (lf 14698520779) (lf 14698520779)) (lf 108203214782563297027211302)) (node (node (lf 14027071633) (lf 927828393717252126) (lf 14027071633) (lf 14027071633)) (node (lf 12819161231) (lf 6789077436038792790028) (lf 12819161231) (lf 12819161231)) (node (lf 62127843434573) (lf 7674584212968361459744) (lf 62127843434573) (lf 62127843434573)) (lf 8523735119)) (node (node (lf 32437673615379) (lf 9371873817837565493278) (lf 32437673615379) (lf 32437673615379)) (node (lf 93696104730989123407855654) (lf 8191048001141289992206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 8560136018197622521894) (lf 119311441748167) (lf 119311441748167)) (lf 2056411)) (node (node (lf 86440483642843358226989070) (lf 9298239979323086733370) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12819308705) (lf 6936768486617095995412) (lf 12819308705) (lf 12819308705)) (lf 8523604047) (lf 3440927)))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (node (lf 122608365592719) (lf 9372081009808703979598) (lf 122608365592719) (lf 122608365592719)) (node (lf 1613893) (lf 6493947550754970746902) (lf 1613893) (lf 1613893)) (lf 122609976598687)) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15637881001) (lf 1130525563401519142) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082829) (lf 8560226081394077073430) (lf 114912724082829) (lf 114912724082829)) (lf 16175145129)) (node (node (lf 10182981044251920580612) (lf 1144026464598868044) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11879686313) (lf 7674566187574735667212) (lf 11879686313) (lf 11879686313)) (node (lf 5839151123) (lf 7674692299359418548256) (lf 5839151123) (lf 5839151123)) (lf 132507192074449)) (node (node (lf 14832378011) (lf 8855355984270085161004) (lf 14832378011) (lf 14832378011)) (node (lf 94905178115550791936065562) (lf 8117396132835138928654) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52233044189211) (lf 7674692312553558081592) (lf 52233044189211) (lf 52233044189211)) (lf 8523849841))) (node (node (node (lf 1155205) (lf 3309881) (lf 1155205) (lf 1155205)) (node (lf 11208532131) (lf 9371981937213971415130) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 7305631311597431685142) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 6376005665)) (node (node (lf 81605370651179753903570950) (lf 3285391) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 26941055082509) (lf 1044938474623098940) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784527) (lf 6936714446720102334490) (lf 52232238784527) (lf 52232238784527)) (lf 1958091)) (node (node (lf 118208171532435) (lf 1144040757645852677) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339638579221) (lf 8117450174931155845132) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995510293) (lf 8117540257918819696672) (lf 51132995510293) (lf 51132995510293)) (lf 811091)) (node (node (lf 14832607373) (lf 9371864822732938641460) (lf 14832607373) (lf 14832607373)) (node (lf 12685107381) (lf 6936651393026784149524) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 8560280145480326545468) (lf 1810525) (lf 1810525)) (lf 3260681))) (node (node (node (lf 335879) (lf 3211591) (lf 335879) (lf 335879)) (node (lf 11611218085) (lf 846754801915494414) (lf 11611218085) (lf 11611218085)) (node (lf 5436416069) (lf 6789194535126662774806) (lf 5436416069) (lf 5436416069)) (lf 15906709701)) (node (node (lf 5435957261) (lf 3441021) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488486540) (lf 5903624713299868942348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609439694991) (lf 7969930273233320935450) (lf 122609439694991) (lf 122609439694991)) (lf 16175177901)) (node (node (lf 5973155865) (lf 6862999530218191224862) (lf 5973155865) (lf 5973155865)) (node (lf 103915996995733) (lf 7674521152677973508110) (lf 103915996995733) (lf 103915996995733)) (node (lf 972894631594852500) (lf 8191327236412815376420) (lf 972894631594852500) (lf 972894631594852500)) (lf 15638143161)) (node (node (lf 52229017165839) (lf 1135033558256894006) (lf 52229017165839) (lf 52229017165839)) (node (lf 69823216672799) (lf 7010483405318030360596) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832804045) (lf 8560289163674697580624) (lf 14832804045) (lf 14832804045)) (lf 3277077))) (node (node (node (lf 1384601) (lf 3424597) (lf 1384601) (lf 1384601)) (node (lf 3825541159) (lf 1130491477735243802) (lf 3825541159) (lf 3825541159)) (node (lf 13893197963) (lf 7674692293861860409366) (lf 13893197963) (lf 13893197963)) (lf 130857454854342)) (node (node (lf 1543675923) (lf 1144001175697211422) (lf 1543675923) (lf 1543675923)) (node (lf 1071961176731369638) (lf 7674521151578461880332) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 7583965261) (lf 6936723457217891975200) (lf 7583965261) (lf 7583965261)) (lf 1974511)) (node (node (lf 10404368998033136959498) (lf 8043744273325080887326) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 31339772813353) (lf 6789122473134578204686) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441649815) (lf 8191291208715307974694) (lf 119311441649815) (lf 119311441649815)) (lf 8389566525)) (node (node (lf 88521357615247) (lf 8855392030659290234956) (lf 88521357615247) (lf 88521357615247)) (node (lf 12685025441) (lf 6936804515414115024916) (lf 12685025441) (lf 12685025441)) (lf 69825364451415) (lf 3211553)))) (node (node (node (node (lf 1597575) (lf 3424565) (lf 1597575) (lf 1597575)) (node (lf 8191210140627843104910) (lf 9371927890719907987540) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926090784102505085681668) (lf 7305604289999667413014) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1004422578034032798)) (node (node (lf 81000834017446539126980612) (lf 3457383) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959775243) (lf 846777891659677752) (lf 3959775243) (lf 3959775243)) (node (lf 130306960662733) (lf 6051252716781923729434) (lf 130306960662733) (lf 130306960662733)) (lf 909411)) (node (node (lf 117110136283283) (lf 1144027564110495822) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174686353) (lf 8191093036038052151308) (lf 16174686353) (lf 16174686353)) (node (lf 14295916691) (lf 7674701306558673305632) (lf 14295916691) (lf 14295916691)) (lf 132506789224625)) (node (node (lf 12684845197) (lf 9298113870836938735660) (lf 12684845197) (lf 12684845197)) (node (lf 102816351084699) (lf 8117414147233648443406) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584816600607743361050) (lf 7674701319752812838968) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3162371))) (node (node (node (lf 1105927) (lf 3473723) (lf 1105927) (lf 1105927)) (node (lf 12013854883) (lf 9298240003512342544486) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 8560009908611962896406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 6241853473)) (node (node (lf 113810124972175) (lf 3359091) (lf 113810124972175) (lf 113810124972175)) (node (lf 90673421238059478307651596) (lf 1130525565549002822) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644900102929465358) (lf 8191147086930162090010) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1663147)) (node (node (lf 963857191877664902) (lf 1135039055815114759) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 31339638464533) (lf 5534689832924518449166) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237843) (lf 6936723459416915230756) (lf 121510599237843) (lf 121510599237843)) (lf 2056371)) (node (node (lf 990895282853200012) (lf 9298194940028278063156) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 16980091067) (lf 8191029990041315360788) (lf 16980091067) (lf 16980091067)) (node (lf 51133398294605) (lf 8117540274411494113342) (lf 51133398294605) (lf 51133398294605)) (lf 3195149))) (node (node (node (lf 204817) (lf 3342663) (lf 204817) (lf 204817)) (node (lf 1368103) (lf 1130491477332590612) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 7305703369191469744150) (lf 7047094345) (lf 7047094345)) (lf 15839592644)) (node (node (lf 9731956877) (lf 3359103) (lf 9731956877) (lf 9731956877)) (node (lf 11879669903) (lf 6789068428839538032652) (lf 11879669903) (lf 11879669903)) (node (lf 8781650092566125297862) (lf 8191327230915257237530) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16980484301)) (node (node (lf 14563877015) (lf 8855274911780210950174) (lf 14563877015) (lf 14563877015)) (node (lf 846777897163571348) (lf 5903651735997144842254) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 52232775720983) (lf 8191147093527231856678) (lf 52232775720983) (lf 52232775720983)) (lf 15571026104)) (node (node (lf 52228882915351) (lf 1144052852273938486) (lf 52228882915351) (lf 52228882915351)) (node (lf 2089151) (lf 6493992585651732906004) (lf 2089151) (lf 2089151)) (lf 1826911) (lf 3211543))) (node (node (node (lf 1812045835) (lf 3473751) (lf 1812045835) (lf 1812045835)) (node (lf 3825606697) (lf 1130525562596212762) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 8560136009401529499670) (lf 1679437) (lf 1679437)) (lf 1908841)) (node (node (lf 10134659219) (lf 1135001673158066220) (lf 10134659219) (lf 10134659219)) (node (lf 1071961176328683662) (lf 6493947545257412608012) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 132505178595473) (lf 7010555469509138186272) (lf 132505178595473) (lf 132505178595473)) (lf 17114718415)) (node (node (lf 14698143899) (lf 9371927861033094037534) (lf 14698143899) (lf 14698143899)) (node (lf 1405154423445192728) (lf 7674566188674247294990) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 999917878962176198) (lf 8560118009296671146032) (lf 999917878962176198) (lf 999917878962176198)) (lf 139105000063196)) (node (node (lf 122606352326807) (lf 9298140910026889052236) (lf 122606352326807) (lf 122606352326807)) (node (lf 104466222612640) (lf 7674692292762348781588) (lf 104466222612640) (lf 104466222612640)) (lf 69825364451359) (lf 3195173))))) (node (node (node (node (node (lf 155655) (lf 3211559) (lf 155655) (lf 155655)) (node (lf 122606218076311) (lf 8043744299713359953998) (lf 122606218076311) (lf 122606218076311)) (node (lf 4765294659) (lf 8191210134026410508308) (lf 4765294659) (lf 4765294659)) (lf 122610245099727)) (node (node (lf 11476770955) (lf 3440987) (lf 11476770955) (lf 11476770955)) (node (lf 12416524455) (lf 936836690067718176) (lf 12416524455) (lf 12416524455)) (node (lf 51132458639373) (lf 7674728322658879438870) (lf 51132458639373) (lf 51132458639373)) (lf 16175145191)) (node (node (lf 12013723795) (lf 138547525812278) (lf 12013723795) (lf 12013723795)) (node (lf 1369155862660448272) (lf 6051252709085342334988) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 131955422773392) (lf 8191147090228696973344) (lf 131955422773392) (lf 131955422773392)) (lf 7584210993)) (node (node (lf 14698373275) (lf 810742494550982700) (lf 14698373275) (lf 14698373275)) (node (lf 1515673) (lf 6936714440123032567822) (lf 1515673) (lf 1515673)) (node (lf 1777753) (lf 8117504237917893689392) (lf 1777753) (lf 1777753)) (lf 2089087))) (node (node (node (lf 1597587) (lf 3473719) (lf 1597587) (lf 1597587)) (node (lf 1297054836638023696) (lf 8855419057754612645974) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 13758931139) (lf 6051252714582900473878) (lf 13758931139) (lf 13758931139)) (lf 6376104017)) (node (node (lf 11611021453) (lf 3309929) (lf 11611021453) (lf 11611021453)) (node (lf 1400995) (lf 891816086956720188) (lf 1400995) (lf 1400995)) (node (lf 8117504253868195217548) (lf 7010483408616565243930) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 614443)) (node (node (lf 7822230218758660702340) (lf 1144031962157006934) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550840499) (lf 7674638245168773726220) (lf 12550840499) (lf 12550840499)) (node (lf 14698569875) (lf 7674728328156437577760) (lf 14698569875) (lf 14698569875)) (lf 1085498367650955440)) (node (node (lf 14832378005) (lf 9372026947921477763116) (lf 14832378005) (lf 14832378005)) (node (lf 9224227823600260169882) (lf 8191345238716696985614) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066907) (lf 8191345261806441168952) (lf 122610245066907) (lf 122610245066907)) (lf 3326211))) (node (node (node (lf 1171591) (lf 3547567) (lf 1171591) (lf 1171591)) (node (lf 10773096719422698307588) (lf 1130485979237498892) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1035941177349128326) (lf 8191093041535610290198) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 5973352481)) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (node (lf 97318390243469) (lf 1130525567025397852) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609573945543) (lf 8191201130125690634266) (lf 122609573945543) (lf 122609573945543)) (lf 7584194605)) (node (node (lf 3825410071) (lf 1144046255808168048) (lf 3825410071) (lf 3825410071)) (node (lf 93091568025198314593337364) (lf 5903633721598635327502) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 8117396144929766834212) (lf 117112149942421) (lf 117112149942421)) (lf 7852433461)) (node (node (lf 18144022454287) (lf 1135009369000722486) (lf 18144022454287) (lf 18144022454287)) (node (lf 2072765) (lf 7305604288900155785236) (lf 2072765) (lf 2072765)) (node (lf 8389369933) (lf 8191345268403510935620) (lf 8389369933) (lf 8389369933)) (lf 3244303))) (node (node (node (lf 598057) (lf 3359055) (lf 598057) (lf 598057)) (node (lf 11342766243) (lf 846759199962005526) (lf 11342766243) (lf 11342766243)) (node (lf 6107553867) (lf 6936804516513626652694) (lf 6107553867) (lf 6107553867)) (lf 57731273252903)) (node (node (lf 11879456909) (lf 3506559) (lf 11879456909) (lf 11879456909)) (node (lf 16040468623) (lf 5903633720499123699724) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092016033906830) (lf 6789140497428692369440) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7584211023)) (node (node (lf 14564139161) (lf 8043708244528061857822) (lf 14564139161) (lf 14564139161)) (node (lf 31339772698647) (lf 7674539167076483022862) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215052822) (lf 8560118003799113007142) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1007675)) (node (node (lf 52228882882575) (lf 9371909862027747311674) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819341489) (lf 6789149498030877360148) (lf 12819341489) (lf 12819341489)) (lf 6376054863) (lf 3162395)))) (node (node (node (node (lf 286739) (lf 3326247) (lf 286739) (lf 286739)) (node (lf 105014031999119) (lf 9298194954321929224270) (lf 105014031999119) (lf 105014031999119)) (node (lf 13624729795) (lf 8560226080294565445652) (lf 13624729795) (lf 13624729795)) (lf 122610245034143)) (node (node (lf 13624270987) (lf 3318163) (lf 13624270987) (lf 13624270987)) (node (lf 15637749925) (lf 846766896543399972) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939107644646129676) (lf 8191246163922941165590) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1974505)) (node (node (lf 7748434236364146507923) (lf 1144016568994218042) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450153) (lf 6936696424625011425292) (lf 1450153) (lf 1450153)) (node (lf 6107603027) (lf 7674674284960909033504) (lf 6107603027) (lf 6107603027)) (lf 62129454063665)) (node (node (lf 10805797013) (lf 837764092583657516) (lf 10805797013) (lf 10805797013)) (node (lf 94905178124558541550665770) (lf 8117360104038119899150) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368537) (lf 8560280138883256778800) (lf 14564368537) (lf 14564368537)) (lf 140204511707326))) (node (node (node (lf 172037) (lf 3211577) (lf 172037) (lf 172037)) (node (lf 1319057) (lf 9372026971011221946454) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 6936696430122569564182) (lf 1630279) (lf 1630279)) (lf 778329)) (node (node (lf 1171471) (lf 3441003) (lf 1171471) (lf 1171471)) (node (lf 12550758539) (lf 990895278759051324) (lf 12550758539) (lf 12550758539)) (node (lf 1695823) (lf 8117288053041151606810) (lf 1695823) (lf 1695823)) (lf 1941707)) (node (node (lf 84023517438318590189256710) (lf 1144034161180262490) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824083) (lf 8117396131735627300876) (lf 12550824083) (lf 12550824083)) (node (lf 51133264076869) (lf 8117504229121800667168) (lf 51133264076869) (lf 51133264076869)) (lf 974947)) (node (node (lf 12684796045) (lf 8855274923874838855732) (lf 12684796045) (lf 12684796045)) (node (lf 68723570860077) (lf 6124994653782087483412) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956933029609626) (lf 8191291220809935880252) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178761))) (node (node (node (lf 57349) (lf 3293509) (lf 57349) (lf 57349)) (node (lf 11342749859) (lf 1130485979371716622) (lf 11342749859) (lf 11342749859)) (node (lf 5436416071) (lf 7674593214670058078230) (lf 5436416071) (lf 5436416071)) (lf 843875)) (node (node (lf 5435957263) (lf 3375485) (lf 5435957263) (lf 5435957263)) (node (lf 130303739076749) (lf 8190993956846249820172) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609573945487) (lf 8191237158922709663770) (lf 122609573945487) (lf 122609573945487)) (lf 1974509)) (node (node (lf 5972893717) (lf 774706000950558750) (lf 5972893717) (lf 5972893717)) (node (lf 101716973740197) (lf 7010438366023221690382) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330671253) (lf 8191210142822503530532) (lf 121510330671253) (lf 121510330671253)) (lf 7986798679)) (node (node (lf 34636831121431) (lf 1135024762163740726) (lf 34636831121431) (lf 34636831121431)) (node (lf 34638576148511) (lf 6493974571253223391252) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832853197) (lf 8191327260602071187536) (lf 14832853197) (lf 14832853197)) (lf 3178773))) (node (node (node (lf 1384583) (lf 3490127) (lf 1384583) (lf 1384583)) (node (lf 1384489) (lf 1130524462816133142) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 7010609507207108591638) (lf 13758980235) (lf 13758980235)) (lf 131407277777095)) (node (node (lf 14027202705) (lf 981871589245796382) (lf 14027202705) (lf 14027202705)) (node (lf 16040386703) (lf 6936651388628737638412) (lf 16040386703) (lf 16040386703)) (node (lf 7583965263) (lf 8191093047033168429088) (lf 7583965263) (lf 7583965263)) (lf 16175194343)) (node (node (lf 32437673615371) (lf 8043735266125826129950) (lf 32437673615371) (lf 32437673615371)) (node (lf 93696104730989123407855638) (lf 8559982882616152113166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 7674701309857208188966) (lf 119311441748119) (lf 119311441748119)) (lf 2056379)) (node (node (lf 86441664369572614550798358) (lf 9372026955618059157562) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819243169) (lf 7674638249566820237332) (lf 12819243169) (lf 12819243169)) (lf 6375989279) (lf 3490079)))) (node (node (node (node (lf 1138823) (lf 3211569) (lf 1138823) (lf 1138823)) (node (lf 7010483411371519295630) (lf 8486484175180238897236) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 46734143692867) (lf 6936669408524805292054) (lf 46734143692867) (lf 46734143692867)) (lf 140202699579551)) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 846773493613166640) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 8191345243114743496726) (lf 121510062301381) (lf 121510062301381)) (lf 893027)) (node (node (lf 10182981059645284720644) (lf 981897977524863054) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11879686289) (lf 8117288045344570212364) (lf 11879686289) (lf 11879686289)) (node (lf 14430150867) (lf 7969840204539308245024) (lf 14430150867) (lf 14430150867)) (lf 132507191877809)) (node (node (lf 10403094669) (lf 9298077842039919706156) (lf 10403094669) (lf 10403094669)) (node (lf 94905178124557991190806554) (lf 8191183109130111352846) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608357357961290) (lf 8117414170323392626744) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1040509))) (node (node (node (lf 1220741) (lf 3359035) (lf 1220741) (lf 1220741)) (node (lf 11476967587) (lf 9298239996915272777818) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 7674566193072293806102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 778273)) (node (node (lf 9961593089371192508422) (lf 3375473) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 33538393350157) (lf 1130531062436134972) (lf 33538393350157) (lf 33538393350157)) (node (lf 43435743043599) (lf 7674584209669826576410) (lf 43435743043599) (lf 43435743043599)) (lf 1958059)) (node (node (lf 711652314142883974) (lf 1144040758250029158) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 33538930286629) (lf 8191237151226128269324) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726248130400632900) (lf 8191327234213792120864) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 679987)) (node (node (lf 846764701211852940) (lf 9298086853637220974644) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1548475) (lf 7305586274501646270484) (lf 1548475) (lf 1548475)) (node (lf 6241869909) (lf 7969930293024530235454) (lf 6241869909) (lf 6241869909)) (lf 3293449))) (node (node (node (lf 598023) (lf 3227975) (lf 598023) (lf 598023)) (node (lf 12148088997) (lf 1130517865209397262) (lf 12148088997) (lf 12148088997)) (node (lf 5973286981) (lf 6936768487716607623190) (lf 5973286981) (lf 5973286981)) (lf 15906709669)) (node (node (lf 3288604689) (lf 3473789) (lf 3288604689) (lf 3288604689)) (node (lf 8707709976289488437388) (lf 6051198665889813790732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609439662223) (lf 8117504225823265783834) (lf 122609439662223) (lf 122609439662223)) (lf 2072813)) (node (node (lf 10268893333) (lf 9297969747952281223198) (lf 10268893333) (lf 10268893333)) (node (lf 99517816152213) (lf 8117243010447808053262) (lf 99517816152213) (lf 99517816152213)) (node (lf 990909030104334484) (lf 6789194543922755797030) (lf 990909030104334484) (lf 990909030104334484)) (lf 1900760)) (node (node (lf 52231030448159) (lf 1144040757645852726) (lf 52231030448159) (lf 52231030448159)) (node (lf 1564859) (lf 7674566191972782178324) (lf 1564859) (lf 1564859)) (node (lf 16980353237) (lf 8191345279398627213400) (lf 16980353237) (lf 16980353237)) (lf 3293461))) (node (node (node (lf 756688309946728580) (lf 3490133) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 7046766631) (lf 846761398985261082) (lf 7046766631) (lf 7046766631)) (node (lf 14698504387) (lf 7969840199041750106134) (lf 14698504387) (lf 14698504387)) (lf 130857454854310)) (node (node (lf 1812111379) (lf 1144001175831429150) (lf 1812111379) (lf 1812111379)) (node (lf 1071953479747289230) (lf 8117243009348296425484) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 7583965257) (lf 7010510433512864399392) (lf 7583965257) (lf 7583965257)) (lf 17114718439)) (node (node (lf 10671579283) (lf 9371909846634584522782) (lf 10671579283) (lf 10671579283)) (node (lf 31339772813337) (lf 6936696425724523053070) (lf 31339772813337) (lf 31339772813337)) (node (lf 122609976631495) (lf 6936804530807277813808) (lf 122609976631495) (lf 122609976631495)) (lf 8389369917)) (node (node (lf 122606352326811) (lf 9298113888429124780108) (lf 122606352326811) (lf 122606352326811)) (node (lf 12416589985) (lf 8117396136133673811988) (lf 12416589985) (lf 12416589985)) (lf 52232909938719) (lf 3244321)))) (node (node (node (node (lf 1204363) (lf 3473717) (lf 1204363) (lf 1204363)) (node (lf 8191210140627843072142) (lf 9298194957620464107604) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11953832472922519257092) (lf 7674539171474529533974) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1144036915530088606)) (node (node (lf 9887797121270329483268) (lf 3506535) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1417387) (lf 1130517868027969592) (lf 1417387) (lf 1417387)) (node (lf 121510062301325) (lf 6125039693076896153626) (lf 121510062301325) (lf 121510062301325)) (lf 909387)) (node (node (lf 12147957909) (lf 981901276059746388) (lf 12147957909) (lf 12147957909)) (node (lf 1466419) (lf 6936723446222775697420) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 7969849211738563002400) (lf 14698602707) (lf 14698602707)) (lf 1085498367919587536)) (node (node (lf 14832328845) (lf 9298122878036193493036) (lf 14832328845) (lf 14832328845)) (node (lf 9224227824150620029098) (lf 8191201123528620867598) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825607806998102042) (lf 8117423177522647384120) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3195139))) (node (node (node (lf 122887) (lf 3506491) (lf 122887) (lf 122887)) (node (lf 12013887651) (lf 9372026979807314968678) (lf 12013887651) (lf 12013887651)) (node (lf 118211393151171) (lf 6493992586751244533782) (lf 118211393151171) (lf 118211393151171)) (lf 761937)) (node (node (lf 13892722831) (lf 3391859) (lf 13892722831) (lf 13892722831)) (node (lf 97318390292621) (lf 1130522267685158992) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644899552838074382) (lf 8560081968405024210970) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1126030764565676202)) (node (node (lf 963857191810515078) (lf 1135039056553410672) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 64325255864341) (lf 5903624714399380570126) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307530437) (lf 6789194542823244169252) (lf 119311307530437) (lf 119311307530437)) (lf 1728691)) (node (node (lf 990895282450497676) (lf 9298239976024551850036) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12685058221) (lf 8559964871516177481748) (lf 12685058221) (lf 12685058221)) (node (lf 68725718605909) (lf 8191327250706466537534) (lf 68725718605909) (lf 68725718605909)) (lf 3244301))) (node (node (node (lf 335889) (lf 3375437) (lf 335889) (lf 335889)) (node (lf 56628540137507) (lf 846758100450377748) (lf 56628540137507) (lf 56628540137507)) (node (lf 7047159881) (lf 7674638250666331865110) (lf 7047159881) (lf 7047159881)) (lf 15839592612)) (node (node (lf 10805715087) (lf 3383707) (lf 10805715087) (lf 10805715087)) (node (lf 12819243175) (lf 6936642381429482881036) (lf 12819243175) (lf 12819243175)) (node (lf 8191291231262545068174) (lf 8191345245313766752282) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 15906480301)) (node (node (lf 12416393365) (lf 9297996769550045495326) (lf 12416393365) (lf 12416393365)) (node (lf 846777897163456660) (lf 6493947546356924235790) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 48934106488855) (lf 8560081975002093977638) (lf 48934106488855) (lf 48934106488855)) (lf 15571026104)) (node (node (lf 34636696870927) (lf 9298077849736501100602) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325087) (lf 6789140490831622602772) (lf 12819325087) (lf 12819325087)) (lf 6376087639) (lf 3227927))) (node (node (node (lf 2885787659) (lf 3490135) (lf 2885787659) (lf 2885787659)) (node (lf 7046832169) (lf 1130500274231050272) (lf 7046832169) (lf 7046832169)) (node (lf 42336231399437) (lf 7674701301061115166742) (lf 42336231399437) (lf 42336231399437)) (lf 13282160193960348811304)) (node (node (lf 10403094675) (lf 1144008871808172039) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 6789095450437302304780) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 7231916398394055458848) (lf 132505178579089) (lf 132505178579089)) (lf 2089199)) (node (node (lf 12550627475) (lf 9298194927933650157598) (lf 12550627475) (lf 12550627475)) (node (lf 1405154423310975000) (lf 7969714093854136991758) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 999917878962176150) (lf 8191201142220318539824) (lf 999917878962176150) (lf 999917878962176150)) (lf 139105000063164)) (node (node (lf 122606352326799) (lf 9371927886321861476428) (lf 122606352326799) (lf 122606352326799)) (node (lf 104466222547104) (lf 8117414150532183326740) (lf 104466222547104) (lf 104466222547104)) (lf 69825364418639) (lf 3227941))))) (node (node (node (node (node (lf 286727) (lf 3227943) (lf 286727) (lf 286727)) (node (lf 105014032031887) (lf 9298122896727891165262) (lf 105014032031887) (lf 105014032031887)) (node (lf 13356277955) (lf 8117450179329202356244) (lf 13356277955) (lf 13356277955)) (lf 140202699612375)) (node (node (lf 13624254603) (lf 3473755) (lf 13624254603) (lf 13624254603)) (node (lf 15637749927) (lf 1130517866417356832) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114947140) (lf 8117450180428713984022) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1908967)) (node (node (lf 14161207443) (lf 139647037456438) (lf 14161207443) (lf 14161207443)) (node (lf 11216124826914660876304) (lf 6125039685380314759180) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 131955422757008) (lf 8560081971703559094304) (lf 131955422757008) (lf 131955422757008)) (lf 7584194609)) (node (node (lf 102815008776339) (lf 8855247897879028072492) (lf 102815008776339) (lf 102815008776339)) (node (lf 1531963) (lf 8191093037137563779086) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 8191291214212866113584) (lf 5973401685) (lf 5973401685)) (lf 115457101795695841518534718))) (node (node (node (lf 1597603) (lf 3506487) (lf 1597603) (lf 1597603)) (node (lf 1319071) (lf 9371927891819419615318) (lf 1319071) (lf 1319071)) (node (lf 14295802051) (lf 6125039690877872898070) (lf 14295802051) (lf 14295802051)) (lf 778333)) (node (node (lf 13758505101) (lf 3342697) (lf 13758505101) (lf 13758505101)) (node (lf 1532075) (lf 936852083230507068) (lf 1532075) (lf 1532075)) (node (lf 8707854109071898132620) (lf 7231844337501482516506) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 109412288176133264657432618)) (node (node (lf 1237015) (lf 1035947767908483077) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 8191147079233580695564) (lf 12148170915) (lf 12148170915)) (node (lf 8043744303020015894674) (lf 8117450185926272122912) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1085497268139327664)) (node (node (lf 12684894349) (lf 9372080991117006307372) (lf 12684894349) (lf 12684894349)) (node (lf 1548349) (lf 8560280120191559106574) (lf 1548349) (lf 1548349)) (node (lf 122610245001371) (lf 8191237177614407335996) (lf 122610245001371) (lf 122610245001371)) (lf 3416479))) (node (node (node (lf 1237127) (lf 3178821) (lf 1237127) (lf 1237127)) (node (lf 10773132748219717271556) (lf 846753702403866636) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1035945575395639430) (lf 6789149499130388987926) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 729121)) (node (node (lf 1140973581) (lf 3449251) (lf 1140973581) (lf 1140973581)) (node (lf 130304007577741) (lf 5903597691702104670220) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967751) (lf 7969849208440028119066) (lf 131405666967751) (lf 131405666967751)) (lf 8389501005)) (node (node (lf 5972893719) (lf 1144052852743716988) (lf 5972893719) (lf 5972893719)) (node (lf 93091568007182266614972436) (lf 6493929531958414721038) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 121510599237829) (lf 8117414159328276348964) (lf 121510599237829) (lf 121510599237829)) (lf 8523800679)) (node (node (lf 34636831121435) (lf 1144026463994478646) (lf 34636831121435) (lf 34636831121435)) (node (lf 16980091061) (lf 7674539170375017906196) (lf 16980091061) (lf 16980091061)) (node (lf 68725718556749) (lf 8191291226307494019142) (lf 68725718556749) (lf 68725718556749)) (lf 3260687))) (node (node (node (lf 79791760605869320014184452) (lf 3408207) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15503532199) (lf 846759201572618262) (lf 15503532199) (lf 15503532199)) (node (lf 13893214411) (lf 7674674279463350894614) (lf 13893214411) (lf 13893214411)) (lf 108203214782563847118798918)) (node (node (lf 14026940557) (lf 3539327) (lf 14026940557) (lf 14026940557)) (node (lf 11476983951) (lf 6051207673089068548108) (lf 11476983951) (lf 11476983951)) (node (lf 1712209) (lf 6936714450018637217824) (lf 1712209) (lf 1712209)) (lf 8523735143)) (node (node (lf 7969822190145161576596) (lf 8855364983772758523934) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 65424767508519) (lf 7969687072256372719630) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038389123694614) (lf 7305757421183091310630) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2072827)) (node (node (lf 52231030431767) (lf 9298194943326812946490) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819341473) (lf 6936723450620822208532) (lf 12819341473) (lf 12819341473)) (lf 8523604055) (lf 3244315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 122606218043535) (lf 9298239990318203011150) (lf 122606218043535) (lf 122606218043535)) (node (lf 14161600707) (lf 5903651740395191353366) (lf 14161600707) (lf 14161600707)) (lf 140202699612319)) (node (node (lf 11476885643) (lf 3440993) (lf 11476885643) (lf 11476885643)) (node (lf 12416589993) (lf 1130517866685792292) (lf 12416589993) (lf 12416589993)) (node (lf 114912724082885) (lf 8117504223624242528278) (lf 114912724082885) (lf 114912724082885)) (lf 16175145129)) (node (node (lf 1220629) (lf 1035940071326973957) (lf 1220629) (lf 1220629)) (node (lf 1450129) (lf 7231844329804901122060) (lf 1450129) (lf 1450129)) (node (lf 6107619411) (lf 8191183119025716002848) (lf 6107619411) (lf 6107619411)) (lf 7583965233)) (node (node (lf 10805797005) (lf 1135001672419295276) (lf 10805797005) (lf 10805797005)) (node (lf 94905178124558541550665754) (lf 8191147080333092323342) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311374647448) (lf 8560289146082511536176) (lf 119311374647448) (lf 119311374647448)) (lf 140204511576254))) (node (node (node (lf 303109) (lf 3227961) (lf 303109) (lf 303109)) (node (lf 1335331) (lf 9372081014206750490710) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 7010483406417541988374) (lf 56630687899719) (lf 56630687899719)) (lf 6376071201)) (node (node (lf 43432789811215) (lf 3457387) (lf 43432789811215) (lf 43432789811215)) (node (lf 1417261) (lf 999902478013808700) (lf 1417261) (lf 1417261)) (node (lf 52232238784583) (lf 8191075029336124031002) (lf 52232238784583) (lf 52232238784583)) (lf 1941675)) (node (node (lf 84023517546404981246148614) (lf 1135033558256893957) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 837768498751226002) (lf 8191183108030599725068) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 51133264076821) (lf 8191291205416773091360) (lf 51133264076821) (lf 51133264076821)) (lf 974931)) (node (node (lf 14832279693) (lf 9371783757939645825076) (lf 14832279693) (lf 14832279693)) (node (lf 68723570810925) (lf 6493929535256949604372) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224362949183415074970) (lf 8117540273311982485564) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211529))) (node (node (node (lf 139271) (lf 3342661) (lf 139271) (lf 139271)) (node (lf 11611185315) (lf 1130488178395004942) (lf 11611185315) (lf 11611185315)) (node (lf 5973286983) (lf 8117315072439892623382) (lf 5973286983) (lf 5973286983)) (lf 811075)) (node (node (lf 2214731789) (lf 3391869) (lf 2214731789) (lf 2214731789)) (node (lf 6936768500368374268044) (lf 5534689831825006821388) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967695) (lf 7674737332057157451802) (lf 131405666967695) (lf 131405666967695)) (lf 16980517101)) (node (node (lf 3825475609) (lf 6862963501421172195358) (lf 3825475609) (lf 3825475609)) (node (lf 101716973740181) (lf 7231799294908138962958) (lf 101716973740181) (lf 101716973740181)) (node (lf 990910679573217476) (lf 8117504231320823922724) (lf 990910679573217476) (lf 990910679573217476)) (lf 7986798647)) (node (node (lf 52229017165847) (lf 1144031961552699446) (lf 52229017165847) (lf 52229017165847)) (node (lf 69823216705591) (lf 6789122476433113088020) (lf 69823216705591) (lf 69823216705591)) (node (lf 16980353243) (lf 8191345275000580702288) (lf 16980353243) (lf 16980353243)) (lf 3195157))) (node (node (node (lf 1253521) (lf 3375445) (lf 1253521) (lf 1253521)) (node (lf 2751782949) (lf 999881587292880918) (lf 2751782949) (lf 2751782949)) (node (lf 13893198019) (lf 7231970436092025864214) (lf 13893198019) (lf 13893198019)) (lf 128108608413863)) (node (node (lf 7674638256168252850316) (lf 1080950779503951879) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16040583311) (lf 7231799293808627335180) (lf 16040583311) (lf 16040583311)) (node (lf 5436448841) (lf 6494001599448057430048) (lf 5436448841) (lf 5436448841)) (lf 17114734831)) (node (node (lf 50031738740763) (lf 8855392005370522796062) (lf 50031738740763) (lf 50031738740763)) (node (lf 93696104730988573316399126) (lf 6051252710184853962766) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110881991) (lf 8117423167627042734118) (lf 122610110881991) (lf 122610110881991)) (lf 2072701)) (node (node (lf 86441664369572064459407374) (lf 9372080998813587701818) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685090993) (lf 8191147083631627206676) (lf 12685090993) (lf 12685090993)) (lf 8523603999) (lf 3522847)))) (node (node (node (node (lf 1204359) (lf 3244337) (lf 1204359) (lf 1204359)) (node (lf 8191075032088930599054) (lf 8855419056655101018196) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 46734412128323) (lf 7010456384819777716246) (lf 46734412128323) (lf 46734412128323)) (lf 140202699514015)) (node (node (lf 9887652990688889487364) (lf 3408231) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959791659) (lf 1130524464560963632) (lf 3959791659) (lf 3959791659)) (node (lf 130306155323589) (lf 8560280124589605617686) (lf 130306155323589) (lf 130306155323589)) (lf 893003)) (node (node (lf 12147925139) (lf 1135020364721520718) (lf 12147925139) (lf 12147925139)) (node (lf 16174686381) (lf 8191075021639542636556) (lf 16174686381) (lf 16174686381)) (node (lf 14698586323) (lf 8117414157129253093408) (lf 14698586323) (lf 14698586323)) (lf 132507057856721)) (node (node (lf 12684845205) (lf 9371864818334892130348) (lf 12684845205) (lf 12684845205)) (node (lf 103916399648923) (lf 7674692289463813898254) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357961242) (lf 8191201146618365050936) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1040497))) (node (node (node (lf 1351813) (lf 3391803) (lf 1351813) (lf 1351813)) (node (lf 12013838499) (lf 9372026973210245202010) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821732469624815622) (lf 8117288050842128351254) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 6241853521)) (node (node (lf 9961593097067841052678) (lf 3408241) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 33538124849165) (lf 1130525565012131902) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232104501263) (lf 7674638252865355120666) (lf 52232104501263) (lf 52232104501263)) (lf 2056395)) (node (node (lf 7895918115861830975622) (lf 1135039055815114757) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538930286613) (lf 8191291194421656813580) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974726248130400632852) (lf 8191345248612301635616) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 111830139851395718072385586)) (node (node (lf 990879889287708812) (lf 9298122882434240004148) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12685107381) (lf 7674521155976508391444) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 8117504245614475083838) (lf 6241869901) (lf 6241869901)) (lf 3326217))) (node (node (node (lf 204805) (lf 3260743) (lf 204805) (lf 204805)) (node (lf 12148121765) (lf 1130524462279262222) (lf 12148121765) (lf 12148121765)) (node (lf 7047028805) (lf 7010555464011580047382) (lf 7047028805) (lf 7047028805)) (lf 15637979301)) (node (node (lf 5436088337) (lf 3506557) (lf 5436088337) (lf 5436088337)) (node (lf 11879669927) (lf 6124985642184786214924) (lf 11879669927) (lf 11879669927)) (node (lf 131405532684431) (lf 8191291202118238208026) (lf 131405532684431) (lf 131405532684431)) (lf 1941709)) (node (node (lf 10805780631) (lf 837756396002263070) (lf 10805780631) (lf 10805780631)) (node (lf 101716973625493) (lf 8191029986742780477454) (lf 101716973625493) (lf 101716973625493)) (node (lf 990910679573102740) (lf 6936768496512700645414) (lf 990910679573102740) (lf 990910679573102740)) (lf 1900728)) (node (node (lf 17044242358287) (lf 1135039055815114806) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325087) (lf 8191075026037589147668) (lf 12819325087) (lf 12819325087)) (lf 16980353229) (lf 3326229))) (node (node (node (lf 1138699) (lf 3408215) (lf 1138699) (lf 1138699)) (node (lf 3288670245) (lf 1130517866014703642) (lf 3288670245) (lf 3288670245)) (node (lf 14698504331) (lf 8117414151631694954518) (lf 14698504331) (lf 14698504331)) (lf 127558852591782)) (node (node (lf 5570207763) (lf 1035922479140667397) (lf 5570207763) (lf 5570207763)) (node (lf 1071961176731369614) (lf 8191029985643268849676) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 132505178595533) (lf 7674593220167616217120) (lf 132505178595533) (lf 132505178595533)) (lf 16040911055)) (node (node (lf 10671579275) (lf 8855419026968287068190) (lf 10671579275) (lf 10671579275)) (node (lf 11511025036863824265240) (lf 7010483402019495477262) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 118211661586583) (lf 7674674293757002055728) (lf 118211661586583) (lf 118211661586583)) (lf 114852565098911132447113276)) (node (node (lf 88521357582479) (lf 9371900864724097204300) (lf 88521357582479) (lf 88521357582479)) (node (lf 855787295642878112) (lf 8191183112428646236180) (lf 855787295642878112) (lf 855787295642878112)) (lf 69825364451407) (lf 3277089)))) (node (node (node (node (lf 1335435) (lf 3506485) (lf 1335435) (lf 1335435)) (node (lf 8191210140077751713934) (lf 9298239993616737894484) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953868501719538221060) (lf 8117261029244364079126) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1144036915530023070)) (node (node (lf 11610988683) (lf 3178857) (lf 11610988683) (lf 11610988683)) (node (lf 11611234467) (lf 1130525564609478712) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323533) (lf 6493974574551758274586) (lf 130306155323533) (lf 130306155323533)) (lf 909355)) (node (node (lf 14295441557) (lf 1035944469373550597) (lf 14295441557) (lf 14295441557)) (node (lf 3691421747) (lf 8191102043237306908684) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 8117423164328507850784) (lf 14430134467) (lf 14430134467)) (lf 1085498367919587504)) (node (node (lf 14832607387) (lf 9298140892434703007788) (lf 14832607387) (lf 14832607387)) (node (lf 9224227824150620029082) (lf 7969849201842958352398) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610379350227) (lf 8191210153817619808312) (lf 122610379350227) (lf 122610379350227)) (lf 3227907))) (node (node (node (lf 188423) (lf 3522875) (lf 188423) (lf 188423)) (node (lf 801734203301724323) (lf 9372081023002843512934) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 127008023044291) (lf 6789140491931134230550) (lf 127008023044291) (lf 127008023044291)) (lf 6241787937)) (node (node (lf 113810124955787) (lf 3424627) (lf 113810124955787) (lf 113810124955787)) (node (lf 103915460059301) (lf 1130524466708447312) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858300615) (lf 6936804518712649908250) (lf 114912858300615) (lf 114912858300615)) (lf 1941613)) (node (node (lf 1253401) (lf 1144046255204073477) (lf 1253401) (lf 1253401)) (node (lf 33538661720085) (lf 6936642382528994508814) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311307530389) (lf 6936768495413189017636) (lf 119311307530389) (lf 119311307530389)) (lf 16778936498)) (node (node (lf 990895282853150860) (lf 9372026952319524274228) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1548469) (lf 5903651739295679725588) (lf 1548469) (lf 1548469)) (node (lf 68725718605901) (lf 8191345265104976052286) (lf 68725718605901) (lf 68725718605901)) (lf 3260685))) (node (node (node (lf 598033) (lf 3440973) (lf 598033) (lf 598033)) (node (lf 10846928731713944436742) (lf 1130517865612050452) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1663051) (lf 8117360108436166410262) (lf 1663051) (lf 1663051)) (lf 15570862244)) (node (node (lf 11879456911) (lf 3408255) (lf 11879456911) (lf 11879456911)) (node (lf 11879637135) (lf 7231790286609372577804) (lf 11879637135) (lf 11879637135)) (node (lf 8781587041621250719886) (lf 8560289133987883630618) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1957999)) (node (node (lf 14563877013) (lf 9298077834343338311710) (lf 14563877013) (lf 14563877013)) (node (lf 31339772796967) (lf 6936669404126758780942) (lf 31339772796967) (lf 31339772796967)) (node (lf 52232641372183) (lf 6936804525309719674918) (lf 52232641372183) (lf 52232641372183)) (lf 1024123)) (node (node (lf 52228882915343) (lf 9371864826031473524794) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325179) (lf 6936714443421567451156) (lf 17114325179) (lf 17114325179)) (lf 6376087631) (lf 3277079))) (node (node (node (lf 1812062219) (lf 3539287) (lf 1812062219) (lf 1812062219)) (node (lf 7046897705) (lf 846764697520144416) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140421) (lf 8117423158830949711894) (lf 51132727140421) (lf 51132727140421)) (lf 1621353597059530792)) (node (node (lf 12013707411) (lf 1035926877187244037) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672337) (lf 7674539165976971395084) (lf 62125695672337) (lf 62125695672337)) (node (lf 131955422773452) (lf 7305703374689027883040) (lf 131955422773452) (lf 131955422773452)) (lf 1958095)) (node (node (lf 14698111123) (lf 9298239963929923944478) (lf 14698111123) (lf 14698111123)) (node (lf 12416622761) (lf 8117288046444081840142) (lf 12416622761) (lf 12416622761)) (node (lf 972895731106496662) (lf 8117423173124600873008) (lf 972895731106496662) (lf 972895731106496662)) (lf 139104999932092)) (node (node (lf 122608365609119) (lf 9298239989218691383372) (lf 122608365609119) (lf 122608365609119)) (node (lf 104465954111648) (lf 8191201126827155750932) (lf 104465954111648) (lf 104465954111648)) (lf 52232641437727) (lf 3260709))))))
set_option maxRecDepth 524288 in
private def p24273 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dac2d445af8ed616ba09bc047026d04e60238138827b011c09e413b808e04ea061c045018502ae01980aa824b00d40924135808e04d212cc03704b110ae01c842a873b1db41ce439f8eda0e7a1d0c76d07410e8e3b683a28f031d9c3c0477d8ece1df23bdc7670ef53bee0228efa9de71d7c7794e658ed63992767c6cd1d9d37961d6816f106a37923cdc79b001d023604686bc9e030ab4155873f1b57147c29080289a2736ac68986431a2936ae32486471b553bfe6ab8d7506ca315277ec1bf0372020c0554efb81c2130c77a4ef9897e3bde20684449deb02340614ef38ec61d8451c4ef18de21a2474a44bb88c213a425d4eef8b1a1d62776c5890eb116062c485809dd714542a94ee988e602fc0494ee782b605643ac4ee58a821cfa771c5170e7d329e6768bd70676343a5bccb791862075c6534cad995a30dc0eb8b7e9dc31bc427b87229047208c41c4edf8ea204a4411c8c710460db269dcd4318820d9469d481191722042768c6891da13b7634486ed0e3d21ae45c886a9db700e47674ed9865e1cfa76bcd1b0c86347270cce190e6d3b2e76580669dab019c765809c9da71bbc3c64ed18dda19d275bc6f31d6d226644c88c710d13b3e346865a9d9b16242bd47b1918a1ec40334eb982b201d2715c56f0ae608723ecc8c90fb126460b08eb8917b234445e87368f9f232c3e747bb8f7638ac183498b93160eac4c84ecb9d7a1eba49ac79512693b263ca89069d8f03cc0964a1980ce1ec44628817060927d650c85b50b6e27d250cc9fb0b822862762c15b02693b0e1128e459c8a1eea760c04500920bd275fc8c7104522fe46388bf0e6d1f0646487c09cc31d1c373857f0afa176c21687871cc2199a75ec8cb0f753aee0b18eb981d201d275bc3110e3d3ace3588eb30d1a1c7c38e865b0eae197414780ed007201d400c828f07020c5c12c4eb581d601d2759c68d0eaa05943ab4eb18e361002757c7bb11961f6a756c03f0fb604b23fec8c50ff93aae07080749d53059403a4ea786360c6403a4ea5852e0eb41c847838ece17543c14ea3872220fc2ce4ea18b5e1af4292852305460a7c0144ded82f20ee46f64e9f8322067c68f4e9d8ec60c8c0b78dfb0b2e20fe41f884511153a263a88e8891571d9c2ea877a90f3231c43c44eb8dca13ac35388ab097121b644a886c9d3703b403a4e99908a20fa44dc8b9113539663b283cf1cb13a5e3b28323079a0e3274ac4410ce53a4e70888cc9d23143c2ee85949d1f1d940b785e30b313a361da81851ced219646e88648cd719343354e8b81be030a744c12906dd3a1e21886669d0b1b3c3be4e8389ee137a740c4670945399623585170b9216ba6eec76d1bb60e8c6ee832b065a39923f2c8c90fc939fe3fb87b38f66019a6edc76d0d760aac1568dda905f231441748ab915623444334833911a20ca73ec50f0ac539ee368871c9cf31bcc39148af915e1a9a731c76d0e7a0cac1968e630b61233e3b685ab0e7a0e923d3c7a7119d39de3b682a707aa0e8273ac2a70d7939ce06084e09ce310a425148a9915221e21efc76d07be1bf43c848938dba224a737c2a10772224e05482d291032374440477f8baa1dfa3d4c7a9112539b6081813c9cd7161c2b145198a32146c0144e698de21af2454c8c711c111be239846f00511eae3d588a90d4d377e18883fc911322246ef8e1a9ccf1ea4444488391a2220a732c4771cc711d4014446988da11a40144e0f9c1e220a730ce5d11c1397e28e86090b61218645c88608b7714342dd85949cbb231c44c4deb9bd61a9a335c4310cd5396e3538887117222ba72cc3230719395e28585609cab1654245888111ba21726c7c70f0e12363a729c88111ba2332728c6f904d5393e07d81249c9b1be45954987930e262c3c989889c970dec03388310f6722cc3d94e49880e1112723c7cf1c8b232c3f94e438a3a16aa720c0cf044903fe08080ff0e7d38fe192839c9c7b1cf42bd4e3b8ad21cfa29ec10b0a7a16942934e39806a057403a4e298cde38a2338c6710d7938de025840d08ce110a71ac1651c6138ce23386bc9c5301247144e3180920a1403a4e2f84f60dda716c5a70d7938ae46588149c5309ac01384469c4f012c03a4d318e161c3c6984e258ed21cfa711c8150ff7232c3fd4b2b85020124119826a95fb2bf465f818f16552bf60d3819115f9214646488509c3f1da470f4837872a07bc41b88d10fd138863af88350b320e3c440872b0f5623343bb48358ebe20d441e87ab0f52233444485970b321ca434b87769c3f1bf41ed878c9bff1d9c6ff4e1d87060e1403a4e1b8ec21d2c1e987868d2b1a543bb88cd0f5620d445d838d0d461cda34ac6950d321cdc1c68e19917e231c41c4e1780de163a70ac50b0b0e1582709c6ff09c9384646e88349c1f1e9c46f4e0d89d211842454dd99bb216c2705c43d005138167028e099476381e3b383c51bfd38163ca8a3c9c071dac23585ae9c031d9c3bf4dff8daa1df26fec38106b537ee0b783949bf304a40f64df78ed6147430284710b5137d63b5851d0c0a11c42d84df3885219826f8c8df1bdf234441b4ded85420e826f5c8d1115537a619183929bcf0f6410d4de58ec605bc1c848db91ba236a6f1c3811bc3048c1ad4ddf8f5223926eec5af0e7a0e8a6edc5af1bb3148c29280289baf179423084310971) (q (ReplayFast.packedGroup 6 0x165c34f8888913b14343a5831f0e8a3e1444e85949edb387c7b68f898f2a28da7c3c2570cb93c7678e8ea29e4319344c885791e41227634e86a1113a386a7c2c74b110a399c45f88e50d36386a7c0c6c913253db67c08e1f0c3a187c77985b31d463db42ec87951eff3bb41c085891d4625044a289bf1c3a08b47bf83c1076a26944f683cd118d3dfe1fe831501da26941d78d129edb1e5478ec5d30b6628842868f1d13da0f3446388c5134a0a541e08f6c9e3b174c510850d0b660ed47bf8f1d0b2d3e0670f861d0c3e3bcc2d98f810bb21e547768381079628044df86c708c60f544f6816f075638827c0c7951f0205bc1ea89ec9f070ebc3bb4f818ba6288428683cb0b663a8c2cb888b1d323dfc4f68323118e23141c789a5052a0e9c7b6c0a90dba3db27bfc8850ba628843a0894512823de44df831f1efa3dec51e4f7d8c9a1d3c45f4f7b88823cc27bcc3b50eda0e041928f0106b606641d14f77879a27b27bac1230aa53dce34f84ba9c7f0a9c71f4f71852e0eb474b4f6382de0c8c7b14f6f81521b7414e8f6d86120b4a7b5c13d1cda04141cf4e7f9cfe08927b4c3231d113d9e34386749ecb04a43a88e6b8a1639aa4d6c31f13593d8e46285970d461cda7b0c6bb05a53d7e09487510b0e39f27aec1290ea239f27adc323071d20d641a838e9eb3056c09d4f578dfa1e327aac08f047a00a27a9c1230aa13d46211854e9e9f01bc28343b9864a0d6a150c3b905410b2e16586bc9e9b055c09a4f4b84ae1b643304e6f861239ba7a4c29706420e4a7a3c46b0b9a16ba7a2c2a707453d0e15685189e831a2c03a4e3f876638fa79fc6871d493cf639f840b881610aa79dc3d51e293ce63a288be915322a42b14f37876a39da79ac01f065d3cce22085151dda16247904f318d0e3caa797ce670b2d3cb628b854e9e571be43394f29846e09626eec185076a377233bc6870eaa1d5c2c283830ac210b433986770d52393c119865c9e4f101c2214f258a2a153a791c84908393c8639f857f020a225a78fc41b1086019a78ec1691ced227645e88de8e6f399c39b489782b204d2150c2a10745159e232850f112e2274441886d10fa167425e81d70acd3c6e405825e9e330bdc17c82a504d53c5e2b0887911093c56153839c9e27387c30f4f118a2a10a42e9854e9ca7394c3bb4f0f8d921dda2e4c5170b9210a42a74f0d8f3a1f0a785ce1f0c413c262c587589ce31b5c7384f078112030a465c29711953c16187830d00e93c0e2db846311453b8e2e485170b513a462db8e909dab1bf43c545cf8daa173a763c3c51c01173e2e7877a9d47387c75189d89d4b1b5c214865a9d471e5445cce0713ad1b6e27488b88ba31b6c2e8877a9d431b6c2eb877a9d3b143c2df8e9188c61652725c27b1c953a1e2868e6188ca1652189c315062601d272ac103026937ee23185989bd314742d44de58df61e2a434c86910f2158226ec6b309b9376620384469baf1e6c3d245bb88c616ea4c8c7611cc123760158ed491a31dac75048cb8eca3a8a275c46109d523263b18e54906f1d9441b46958ebe1a52463c2971bc923161e68e9c91871dac6ec48c18e9a3a1a45dc7651bf522e63748dd691671dac77148b1807e3b1a457c28f1321229e3b28ea491471d8c74845bb8ec616ea29ec5690a790e463b28390822300b408846678c9a199a122c02f0489091e0178246848700bc12144218062108220ec0310839106e018841a883f00c420f409b8056026a04bc02b012d02660158098813b00ac04e412f807e04ba096c03f025904c601f8130825700fc09540b1807a02c205ac03d016902ce01e80b2816f00f405b426180820982131c04104c5097e020825e822b00b408a4249805e0922089c02d022522563b28de8886b010c21a4437808610da219c043086510ee021843a8873010c21c46698c9a19a2438c8d110e11ede46e87b68f4322cc3d04809916620223ffc8b30ffd1efe45987be903322cc40c47c791661f1a42bc8b310ad1e7e462879e90ab2314451484b918a212a403c8c5100d1f7646287dc8fa323143e84845918a2152414c84510511fbe42287ee90fb225443e4875912a21d2431c89510c51fb644a87ec90e722e4457481b918e206a427c8c710e5210e421884e914b210c453485b9086216a446c88d1149202e446880a90032234400479d91961e72424c8cb1091210646588408f3723243cd48039192200a39bc8c30e6d22b646087368f6f22ec39b46a791621a9a3dac8ad0d4d019e3db80668f5f1ed403347ad8f5e019a3d2c7ad00cd003e3d2800e8f431e8400747a38f46003a3cfc79f001d1e763ce800e9df3239c3c3438d8eca0e321cac76507290e3e3b2838e87271d941c947778ebe1dda3c3c7610f0d16663b185988b3b1d8c2ce45958ec616522cbc7630b2d166e3b1859a9def012c77b4ef580963be2770c0451de93b160238ec49da71da47694e8b808a3a2a742c6d11dc139be36e8e6e9bdb1db46f64e518ece3a12727c0491ca11dfe3b3877e806b00d47274e4980963922736c0471cd9397e3b58e5e9c871dac7214e3f8eda38fa714c2871c5109ae024826a888f012c223444580961112221c04b0885112602584488f1f1da43c7478d8ed21e323c5c7690f151e463b487908b5b1dac2d645ab8ed616aa1d2c76d074916c63b585b08b53) (ReplayFast.packedGroup 6 0xcec088507180de14143688500a0df19bc77b506d82063b12835c26f0462091a834c5150b12154a7e5c14101e6076c7e550678a0a140436884a8a0cb12542a6842aa0c701fc0584fad81923eb2830c3370296044282fc14120bb03cc095505b8fa6044a82cc0cf20af01ec04b505583fa0bea829c87310760e4a828c1430259413e352859aa09b039c24c85069fe7039c7f9504b81ce1402824c88b1d320e3a823c71b208b03b42825043830605fc014504184760cba81fc6d90cb53f660ad8fd8a07b11c427045778aee1cfa81dc66f0ea900d60aa8034846708cc12c503986560aac1ce50378cc20a3432d50358dae1094330503381d603b41fe5031966235241598d7c8e2b1c6438a86bc843f011c022821ea05f06247318189055a0e92731c73d1cc50ab635d82ab055a230a7c2c46b0b513a9e37686890e393a7674e85bf1f091c9e75387258e4e1aa439248c18c9a23022cfc73d0b3e16946ed83a4a05b1c2425c502b825230e2731c5b108ee398a814c51d0af5409e36c82d2a04b118425c47bb8f76025a811c0d10602025c810cebd1029407e343875aa03b21ac25c501b8b0a1d62804c29707193d0e39e90091e860e8a6fcc3d31bf1095e12b86d905a1045e194811706b5406636b84a30952196c073869100e93d4e28b85cb1ea5405e21485549f0f14747a3499f8db23e1a4cdc1071d8926664cf89990b72266a4cfc5b50b86267a76dc6931db601d280ac5050d121122809c0c9038a0892808c33b0485403e0ac900d8272041e08381050e7d402e21987cb90b61f2a255c2a504d21be417944a589561ab4252500986560aac1d1437782220ddc803c8330fa9401612790038db21972800c66504c210e442d880c9c6710ac36b8e329fff00ac06987a49f8f3f1c3d64ffd8a0e1c5c38986bc9ff70d5c09244e390b61f8a26ec4dd09c53fe6021803f19193fde37a87908ff33f8c3fc4ff581da141a7f9c49d0a0d3fc60738504801b04ac006825e9fd33fa40894ee388d63b8a7f7c3e10f213fb635486b3094d3fae2e985509e3b1b7478e4fe990861f5a7f3c0710a093f96249849f0d7922b644d88ac9fc7200c1304fe181b63ea27efc1df1f46044c3e887c49fbb042439f4fdb81e6044a7eac05f00ca3f527e8c06300be002c0068fd09fb315cc09c4fd78ab2163a7eac42b08f609143fe87bd01393f4e0e0818a9fa3025c7bf81129f9f03d40894fcd898a15e42214fcb91623f263ed8fc78f9e044a281c4450d0a140a7e2c00901313f0e40187f89f8320043ea4fbf86ca08c41314fbd8d1a141a7ddc6871bb11f9e03c87e69f733af43e14fb781561b647dac6bd058219727d9c1111c4204b2711c05f00ca092471183068fcf02cc7d987c282e703e40b9812d0fba1f9a7d9cebd01313ec604080db01853ebe238860d0b61382e6d58fa10af604cc7054fad8396050c7d180f90f8a1f740964fab807201d27d4c081015528562e185b914293e9e28e857c9f4b03e40954fa380fe02ca341c7af111a1a0a50dc50f0a16286a7d0cdab0af93e7e118824287bf0f7c2d08f369f3b142c29b4f9b82ae04ea7ccc1111c431f3c3ed43df87be0ed46ff81c11c4228d27c8c1d716ed3e2e40d83449f130cec5854f818e823e2a787c7411e1d3dfe3df87d29e033c041ce4e95820604da3bec241082619821efce0707bd0f0e1e1877c8def1bdc74a4f798d4a0e527b1c7310f0d0f7e0e0859107bd3d1634c87769e830a741694f33853a0bda78ec29d0d7939f60b7839291af1b1c7c0489d8a1a165a41ac3b7064a3d121efc5b31d4620d44bf8a3507be27ac1e6832302de39f4520889d0b321a9434e88bb1be2386a44ec323079a3cca444c4631d1d0f7e41a8889146a0ed475183df14821d2c3b1893d127225fc2d98e3f137a227450f85d311ae27fc5158f030a1e2214733887911ca386c3738677147520d641a8f891cfb222476a4e21906a22241ef8f889bc721e42b148d78eda145477685890afa0e1409a8103065a3c041d148c7876a0c946f148358f2a222441a8ed5130120d62d98ea31c3e235c4f683cd064605bc46389a51c42288441a83a7075626fc2e98a0108c63a3c44587ef06120e047768401145a08846fc4e21879a231c4d2816f128a25043af87410a1a3d8c462874f0ea21a643528a3d145a38841d383ab061226fc1c08f6d08021d5c2c5822d1e81235e46b8e1f1ef23a8c3af85b30ba6280473e8a2d0ea2143c74e888510f219dc7c84e7d87aa3dfa46bce1f14423de44df87431d460c7c3af85b30bb239f45168f1d14223a1c73388d71f0639bc4d24e7d8a1a04a43a885871cfa21dc44188bd1f2f1a842ca4f838e861b247c14f79864a0ecc1c0835b1c3e3a8c7bc85491ed93de619283b307020d6c0878945128216cc51087410a1a3de451681290ea2161c73e853710e321c443b4f958dce3df44708e1a9c7f0f5471f4f9386120ff27c8c9bf147a0c7c3a18f7c9f1f1bac70d4f8d84ae0d727c5c6c70eed26b619189ac9f0b1b1c7294f6d87021d62444ce1f111225fc3ca89809e43055409a48899c3e187c779861d1eda28d47518a4107a616cc4448a1f0ba627fc2318f2113d60c8c7478f339116399c74c88e511761a7c70d4f2194821db42c485151dda1d54799867b1e4228ea444c93d127216cc286889d137a3de44f5816f118a))) (q (ReplayFast.packedGroup 6 0x24c22c84790a5210ac24a848f092e31dc2818c15210e2ecc2978c750ad63d5432e4fbb82c606fa7aac407009600e487886bd0e7e3f747aa456b8ad63eec32e450380be116420384790a5210ac24c8aed00f611ec04c87b90f8241947248093080e10ac24b86870cb911e622c84070a0631ec22e8c75211231e423c8495218f189c63b447988f2305404984590a0631ec22e8c75218e2bb403d806300be42bc874854b20ca2ecc3e287d11f9d431e07384992191168e2a581b88a07140c20384590ca643c453485a31fbf0a9435e454581ce431a281c40708b2194c8788479182a012c01c806300be29a42a28aed01ce126404290af0052140c0788119095a13142648bb318f23f7c5a5454588b211e460a80931882017c032807b0a8a11ec04c87bd0f72201c3e090651c92198c3378c4904620982832c4ad098a132463c90eb1695151623c8c1500f61164203806300be42bc2a284ad098a132463c8b4b03be02cc3e287d11f9e2ecc832854b18ee188c63a48af85223a6a2a2c4590a8a39222d1c459091e12fc77a85458d0a13fa23cc4590126101c025803914d2168c5d980fd115e31d422e8c7b21e2194c84390af0a8a11e401490e18122023c35e4479880e116463a845d18f6194c8788a69003e1cfc11e86bd097e3c9c23c85a70af9421e203845914d2024c4578c7508ba31ec32990f101fa012c01c848f21ed22be07e8407009600e42a5815f0856163c092848f092e15ac32e873f21e20c9c87086bc8b4711642d18c7b08ba31d44578c771fa312542a390ae915f43b457685a318f6117463a8fd108b2024c620804b0072018c02f90e7185a432423d90ef0f7a1f4408a833b18ca22bc84350efa18a02645a58077099207cc06150c9a192141a873c5a318f6117463a840708b242248734fd1880e11648448c790126310407680eb18aa30b41598fd11faa151c3148c768b4743b408785a308b2101c025803914d243c4877865321ef1af404790f5854a00a2879c0eb0a0d168e22c8407091e12fc04890af1e4e43a423c85150b461542878c66d098e1112877ca691fb9421e8438c54a1db116404984070106039c24c80ab033a063c36c8c77185a197428184c521cf18a463c50e385d21af286fc05f00ca01fc13080b50cc612b4222445998e6116c63d8fbb08b231d42b7863118f13ede19380288127024c8738c7281273edc203804b007229a432c90df092a123c32b8c7b08ba31d48718f271c9215ac39f8237012600a407f8fdd0379024e53480931696038404586bd0dda1412049ca69015a024c04786f90d79024e1548092a1c7101c871865718f6117463a908918f2437c23d8fb715da012c01c805f14d212b426384c91c662d2c11a90ef0052023c87650ef94d23f74876cc1503be1f9a871c42921bf195c86f84071f6e2bb401c90af0a52152c32c8bb321c643a2875c1df016543a6857854b0a8e140407581bea1c7012c031805f14d212b426384c9097e1af45a5823500f2438c3e687c101693ede53490e718e6039c24c86570cb2140426384bf010a3eda873c45b21cb195c63d50e39f9e044c60a80f121c3023c01450df98ea117463d50dd81da140286dc40720c9436626690d781c2140286ac037092a03ac6378457089631ec84a8c70a1a71bc423390d18da21af22dfc6c708c616fc2434eb582ae3ad21f0c6fd07c21e32505c327065211ba2ffc461090d0be617c897512d617c44bd42f985f228242fc8a2685f317fc2fa8a0a85e30be435a82f09bf316b42d7851d0c411fbe6fc87ef11ce386a867c6d7094d433606e8f06a12f147430385a89bd318246f44fc981e63f22257c453080a12bc84b4fdb82823f6a865cebd214d4326366865ca18f12640555001818612b480050c580f243126f9c6d71be5431606380989e373c6c3f050c38dae1972860c2c10d79429625790a4a17f1f4c088508183ba420285ec4d503fa3ec285dc85b00cd42a638084fe9d9701ec0698ecb2151401e803837ca1730cec1be42d5892a10aa167c2cf0d5e0b527eec10b1fb942de03c90b580be3af43e780990832044a019c163006542ce21b89f5083d09ae337826aa16304447238224a15f101c21550ad89321402855c1630b1d42a606984810131429e03d8098a14b113421950a3852601d2850c5cb213f145c2d7509d87b6188282ec8330fc13f260a08fc920b9426e0f88e94a1331a34366871ea12f157c2195095851a389a849c0fb027123d628b85aa91e723d447980748027004c00b8074a12308dc19740118022005403a5085840a4212717c14b066e38bc8038114a11f121404c508d807e070c73f508b81d61402844c4c50ade110a78fc043080a3c7a843c06505663f4412287fd0ffe1ef43e980970012044a1a7c125069e1cfa828c1cf20a13ff605582c11ff9245e48c89171d75021e0a48fce810b021404386bca10b15c483c50838966074c0594233850208ca3fac7f50449420625880b2a0ff01c40558021085541f60eb8fa2a0f701cc09d4fc7805a3f1a04dc0790902026a83cc15b1d2900ce01980e300e93ea624f8fa88837112c2028433083627d642488528c2318446f249f1a0f227d42e185c513e141e62dc89f4a0ef18342d444d78bb2067c6ff44d189a2135c35e42e585b60b9435e50758aba04b2249c0e70926021c055507381ea) (q (ReplayFast.packedGroup 6 0x38f671e8ec50b053fee01085269fab030410d4fd38cc240dc12c4e738dfe39ca7dec0fb026d3eee7dd90430b5616b4292847700513eee29184750b513ede36e84a89f531cf42d44f9f8eca414a7cac29d0da61af27c7c321075240227b7c1432119382e3098e0a9e031db478049918c9a2642048c6b701213d560a490b69e83084c84e4f1f88963c7a1a7c15d069d0dde0a583768acf17e42b34eb58ec23e52275c6c309d5232623188c89d67033484047ef8c021fba754c14f202519b6191866c9c67011c75a4e23829641ca63dc0cd210531c60a390748137033404d4c6f8292044a636c27920210f7e2ed83de972b036c7d4426b850e09aa534c47120ed235e1378f9e918305747fd48b18dd2230240cc6c111ad20261e08f6e8fcf180c7c7471b828222c238bc6ab1d651a3e37f80c105f519b614b83cf071902467ee80910315168e0e581cf172915ae1948fb68a930c2c7a0450388d617342d644d7851e3aa223cc28904b11056861842a880708c4122408d85520bb404643078cde1112104c0e1099a082478340938dfe137a047c6b50d76139202cc093011e31bc22b8c7b08aa31d402c8c15089631c41838193185a11e42b785a10892186c30c866d04161e32183c08f18de115c63d845518ea114c6398093089631c463b8307080603ac2814403a08e141483387171dba3bd2183c04b01ce412c2829015093e162c76d4093811e31bc2258c7108a631cc2628c79012618d46164093811e31bc2298c73089631c42628c7900b23054313819318ed01660478c6f08aa31d42258c7108ae31ec2298c7300b22ecc04980b518f20c1c0d290c687370f641784307985a023c637845318e6115c63d844b18e2115463a809308f202d6262856f2029024e02c8bb302d2023c637845518ea112c638845318e603ac07380930ade385c2a481ba8127023c637845318e603ac23c8c2c80b3016407a808f18de114c639806300be03ac07380e1185a2bb45a581c5216e1fcc1124059811e31bc2298c7300be024c61680590f9a1f4c3e087bf016a140423d90a70c822bb424e8c76816b023c637844b18e2114c639805f0992419403f8b4a80b3024c616808f18de112c638845718f6114c6398a69010e14cc63b8403188201645768ff3093a1c4c38b8501010a12fc7fe4059811e31bc22b8c7b012630b42018c41051a03d403181110662021c20a8419089631c42298c7300be016402a806500f6429c85a87bd0f8620543cf9065045e411c282825918aa1c0415783068127023c637845518ea112c638845318e6058c0498c7707362d2c26480b50a021f4c86a840318810e6e0478c6f08aa31d40b1844b18e2012c2298c7300be01fc1cd8075006600dc5768c4108061f343e987c10f7e419404c847b0a01100e0478c6f08aa31d422b8c7b00c641cc3a98c64873703d40478c6f089631c422b8c7b00c60a34149828718823194624833b046242fc03f805900aa20243e387a10806437a049c08f18de03d42258c7108ae31ec2298c7300c6017c032853302261f343e987c1103202d45a5807f20ca024a05ac819011e31bc2258c7108ae31ec2298c7300be01942648093a08e141462a87010609023e031805f012631c4227844d18ea31cc0478c1509ae14a42a58547176631dc07a81130fa61efc2d180b5169643641cd40b5812631c42268c730ad603ac02f808f182a113c63a84d70a962ecc031852901ea044c3e987bf0b46140425687cd0f8201fc05a45a388f612648538aec8ad7023c26b809318e2113c63a85470b45135e0498c71089a31cc2288c7b011e30542278c7500c6017c0328a6909ae30b40b180eb0ea63194346904d0a0e2bb423d849500f602643de882f037a03fc092833106f9135e0498c71089a31cc2288c7b0ca6023c60a806314d2135c2b58aed1c8207040e481c5038e31e45a58c6d01c23bec26685050de6438a2b5c09318e2114463d844d18e6195c0738499188210ac00d80210a8a0abc2b58c550e36141a2b5c09318e211346398507012631c42288c7b089e31d401c87010d1e01d40b2815f1c46319419d8bb289af024c638845118f6113463984d715da1a3482644d789ae1fcc75e808f182a024c638845118f61134639805f00f6416404c847b0a0e195c38d8c410566315226bc7f10f82023c60a809318e21134639805f01c22d2c0e29062811f023c294809318e2113c63a854b1766135c620845118f6018c032875318ca0cec29ed0070229140e3208c2c89af024c638845121c9023e0498c7108a231ec32b808e88b3058c0758faa811f024c638845118f61134639844f18ea023c26b8c771c0211644f844d7832630b426b85a108f318d463c44599f7a385c6fb868d09fd023e0498c71089a31cc24a8c77089e31d4212808f0a7a0e6e3138c78811f024c638844d18e6125424c844f18ea29a47ee873f08b210940498c71089a31cc24a845118f6113c63a803914d20e6c23c9047099638cc6fb808f047a163c035802888f310940498c71089a31cc24c8aed188200e462a82b31faa08bc1188c490092410a1cdc425012631c42268c73092a380463b849915da31042288c7b0736411c62a82cf056626621cdc09318e21134639849915da11ec02f8a69095a132c2668e331696023c1cd8fd30fcd11662c1858f02be3eea049ca69080e) (ReplayFast.packedGroup 6 0x45f61b282629e4303ec790439f864a0e7a8bdc6431b6d20de1918836a2f3080c836511584b644527b4c3cd1ed145ae28b85cb22d544b637d84e49ef317cc287912d1ef20e5446f91778d3e1e1a86fc3210e86448a335c74d0cd53ce63b5847721bd11ce3a387868657143479c40bf88e602fc27242ab86560aac1d24b91838a2e428bacbb303962cfa85fcb9103963192816c4270aa93a4e44088db0b32165c34e872f0f0d19ae374866a9cbb05e479b4ded87ae37b26f5c76b217d1ed637484310c9a1ed46f58e5d10ce40b445842439d260e4a003c2770602205c3fe87b1000e090a39ac16f1cfa1cd42cb459d8a1e05bc2ce50dd877e10022a4c6d30a911c76248871ca19b1c7486e871e83e707cc8664dbf9b7e07445d2514d87b245327cec5871f3945ce14b88949bd311ac2e68de89ec71d2c3c345358a16161c29a48738ec21bac23088731076238c7b1838ca2e31ffc4184f5f8bc63d7a41bc129106d159e3a68566a1630524858439f87660e7a73ac6d11ce9279e70389e6a2df1a34392516d8b9a37da8b5c4710c1616a2884c4cb0d7927a618b910893cf279c3ca8e1f13d143868709064a2d3040c8b3c0890315459608f85569bcb11c48a046178c2e37928b1c5171f5f05ec7d7516182f639928afc2a51d65457618f87451179456e28a85890af900363ee88070019456603c80b0a2af14542c4854e9b7b191c6de47378ec63c0c287873687430a9c0bc83a0877306146fa43b7876e048c1dc4e618a1e17c47304a698a2e29a28aace470229454e0798fc6a2a3118c43950b790c216fa3fcc26f0ff139d63b68e74a16b1b5c85b4eb38ed642d21dec07f1d65095e1de8256a24f1d2489350e587ae4392800c2752001451e1bf9146a29f0f0418484009bbf089c6ef514d844e0fda245c4630b6e122a7c9c3c11f25452e13682609bbf0f646ef51498d521abc17d5147851a0d727b8c6c91ee145161d489a689eb13d473f5143879a0e52873c6d521cd45060608e12a27f13a42ff513d8b82280a083c107026944ee12d836ea09f0f348274fb381e63eca82ac5e114693de66f788831ef107fe0ff90549fab089c1ec86131fa926563618994a2730ad48115021a0420c0289bc4ed13fd4096274902491eb172c47a4f799ef2167289ac22702f606e2899c6b3095144c63b282970d8a21ca707d1290bee383a897c12913393cce06083d906121bfc7994e438b96390a896ce9911ce20f4733850f0be61e1c34e859c8ff308c43fc82468d9f1b3c4554e7b8de239ea895c6cf1d6d44a637585f70f0d449e37585fd0f0d3ef607e90068143028423684a689471ae417b44258dae11a4014842509451e2e7de878aa24b11c42d4508d86460e52827c3230ec605bc351908d209d448e890838c9ee30eb47b891219d261dda88fc6b305e943d62e690f4887b10f42084f8b9f16234a12bc30904ad3e5e46988cd117e22047cb4e7b89ee39ea88ec10702793d161888ff48f4f37bc3d38f45071916b60bd85ac84af0a7412b504fa09e0e5288dcebd0139398e3b2829708c2398a88cc6a50d42386445d46a3879a0c8c0b786a29d0b0c447424e79862239e288bc3c70f01445605682fa914f0eb44538f0e8c371e343c786fb0c35444e1e0831707f944466fb81931be9443e35a82d2a21b17347c2510b8d9a196a884c6d305a51eae32687aaa1cb0ed4872509788d6425a883ce111cf9441606e80c29c8705ec72151038f1605ec7dec6b31f7916b623885aca20309041a145ad8c1a16b2721c6091c85229e74988a6a1ff3df441c50fd86a21cfa87dc5a9033e16c27dec51d0c0e16c267dd0970d661e2a62bc1551f792e2667d8c5703962e2287cc0c105e143de73385ba85530aa42d74e0f9c1e398273ac6f31ce93e563798f94a1eb02a40dd50ef8c0e1e3a3c5c6070f1543b60bd8502a1d711ac7a382a98a46149415486bca1d320fc44e4fef974231fc0e58d1e86170c2c7ccc29d11253ab607981411f313a1e2da8e868dfb1e740a08eac8c2b1bf430a8feea1cf00e401b8660a1cb05e41cf4e878bbe3a1a871c46b094d20d60c288348aef1934374846510e504360258dab0aee043286fc56b0e7d43663a0875f21ab142c76c4ffd8f361ee215dc1b5012a0aea1eec5bd1ff90e861ee83a08a6f161429b50878092012c33c4f999f3204aa29cc02d006214e276cc64d210d21d601280271db1207e43a881e85530aa487a4537821e14da864c0b901dd431e32686e910e542fe28e873e8f571ba43d550b7804e10947e950b58dfe11c435e509d9fc206da846c8390b361a8445f50878e9a22fa841c0fd02491a8e3b28885111622fc74c86a30729420601a81b68acf10c42b388b0a0ef027c0dd50759a722e0c0f28c3a9ff73fec0c54f4b88563d2a833c025031541967ee818aa0a7039405550479a0a327c0ed8c289cc71b2c4394d1996ea30b40f28d189a1f2dfc61b81e51a6d2e765ce8c7903a62d2a5cec1cf03962e722d1c5a31a1e30ac0f28b728b47168c63581d316912f5e5d58bd703ca2cf21d1c1d3168d0ab61568e63074540560df80e51df92e6e5cd8d17039631da809c42b1fa51026204842aa023070c68150098d0e3cc432e865f080e1b5c215500782be049221fc04b087e00a27fec50d0b35233e46786bb0b590e5e39e83970b5d3a2e1798e8b05f5)))) (q (q (ReplayFast.packedGroup 6 0x1dee488890b0ef6006c2158ec70f2a3b3c7eb491d838a2d52488c007009601142338092921714547c84905920a16e42da8920920b24742e1892a906b14548cc477b906a001c378894511f601140258007002a1dea47dc799129120d6022804b000e005426e84df08ce11c430e877b129220d43cc87550d1a251241ac01b0b1210ac3cc8ecf1289005635486ad09bd001e0248015000e20d44a4877b1c021aa435788fb07ca3a2a47dc049008a1aa435782f4906b001c3cc89450fcf1bcc73c83110d5e3b0212bcb151a5a120469340078f2a001c7d088351f423fdc48c85eb0dd623c4003804b0036242c1e889050fce0c8c47188df1e6237bc498864d1ff214747c8825702d2380c4888f4b1cc623ea12bc395052e095c47d4ff991e2246402580470c42248c094843119193fde36a91169f433e847008797127a1b3473c4fa19d8e3e847ebc79712793e8600c806d0d1a24e439282c304b13e4602580470b1215fa6e4caef090632126e3c1d1039a2d5a2c0c6371a5d001e30f8007125a246c2ef8dc90b6e16e44898ea11291001e30f80070096012402387950f2e3b1c48c892b127a372476885b50c7a24c44908dc70b0210c44914dc9809601146e44231846246da78fc5711eb13c5637585eb0a1e119470785610c6e12e271bc6d105ce3b4438b8edd1d4e0b5c71b87149def0ad48ce4e1d80723872045cefb01861414280808b0de64342766c5eb0bbe25ea75cc03921453a3e0e1812c8c071014225841e8a3f1324061443d8a96057c2c7875301fe0d3c460851f08290e7601c82a720720e7421e8029080e38f2220c5151d9902fe01c86ff088219e48a080bf04d211bc6d581330b0517f62fe860312e5394e06790a69a8300b40158ad2826309cc1b2837b20ba04c264dc6d11d6d10f601c90391e2a0cb423780390e7a460421e8028972b056408349dd828e04b24a3c03900ea135c1488756928300e407688af234124e6366868d0cb9245601c80471d71242606684b1016d240e1b1905e91fb1d042de8e5307b923a60e881e318511c7619d8ce28ddb119472d8e868ce71c7486642e78dda19ca01cc2e711d2439c01c48f987021d5a477c50d1c1d23b636b866091d70f541da83fc85cf1e5417348e98f2e0b9a01cc0391d9e24e2409c6870cbd1f9601f909a8f771a2489547918676326a39ac2b51a811c8674786a50e691c7e0ef81d718711c365c081db16891a0624090c48cc7339419f8d088aa71cf42a94597994a3e4461742e79c3e0b9a219c5e9205510360cf8df4860b05bc176d0490b2d0b9e873894700723b3c3cc8940830f16d446241718862395a046c6c92245015603c80c713ba4562029c17b1cbd013e2228582809b0c843a285c70d8e0eac890838e8077012402286bb0d660bea003c0070bf6180c48a400791d617dc4764005880a019c78f885b0a523f5c2194003807a2d5c0208c5105d6320416f8c61009a0014001804f00a20154029808d1656311401d82af030e31e41678301000e204c19f87e5177606540d08c211872071c1c48170830f0f0401dc04118a202345958c45007a2d5c16f8c610076061c15982b115ee31e45ca81b3034e324464a863f1871061e0c3803d16ae010462882eb00761aa447c87970f2223f20c3c04118a202345958c45007a2d5c16f8c6100761ab4001804f00a629c43808f950da23f8457b82b30f7502367fc804118a219bc64c803d16ae198c16f8c610e16013c02a8053060a205c42a8680807700f45ab804118a23fe4538803b01be038464882e705d60bb405c80bd19021af48378ef719321c847fb808d1d46250c1e988ee811b46e43868c60807700f45ab804118a23fe453882e705be0bac176808d09a2318464086bd018641bc64c870b0e3e3fe4474840d00763bdc221826704d23fdc03a8fa1087e240c4a18163079e08640c38908a37300f45ab804105be31428dbcc6d1f833f0471151b583ba418a8d9c05f00ba223433f51ad80b6017c8d651b18e960c8c7bc51ada35a04b28d7c40508653c6e78d812aa35b1f7c42b8432a357033c0438f7f214d46a622687b2a34f03d47e34e459c8a02728d2c2931f554086810809ca3470a4c71c51a189ae1d5a89cc27122713ece0a08fb286ef03cc1b28376a33316242a8515387d61d5a0f8c157020607c409a509b8282454a2c9c80b0f9105ce2c9855f02e528c61d68776943b055c84d49fb9e4215fa4eecfb9012d257e4fd89dd02de257a50aca15143a16d4518509382aa424a415c14506ca20ac8cc519f841e15fa8cec07b01a2025a85cc14b04f242e28cdc483013920ae401882b06f54666139836504bd465e3cc89daa32b1e644ec5123852e448a8c9c0c9232302c48a2c7c1135f1fc4112498b931627bc8a289c09317262c1d783ad135d27de2e185c513ed463e3a68736a31b16dc51c51718b7217144fe434386420eac1a148d786f245c446b4d47866e0cec6a3518ba31619243238dcaa31734cc3218d2c8d6b1abc35a871ea313033c8c3c14904493e2e7c58776a30b16243aa51838db6226445846938d2601d26e4cdcf174a12c46e44f858a3a3e12896c4712259425637d846709c93a0e378804b008a119c74146f58dea421a339c6890ce500de01b9094944b179c2f08a24a303011c02585829e473c8c3d64f0d9e1a02ca8bfc79513d5) (q (ReplayFast.packedGroup 6 0x40dc75282290eb10dae18f837106d6096c1c18385127a387471a80bd1e320bd41ec83d5052a25fc45d89ea87431d2c05f887d0bc219c41b88381137a0bec50f85610dd60e82153c2a707aa0bda1d0c6f90742143c33b4561863e1be43a5878711c23afc1b5825b1ecd0bee3a580bf1cce17843b085b50a1a165434e86a10f0e457446f40bf8bc21e1441e882711ca0e543cb8795061638142b0878722521a7c36f80bf141e19cc4f582a707aa38fc4de89d7063e19c41b8838507060dac12d867905f60bcc06f89228ce719cc1d389d7064622ec4bf8f3308e6268c1c08f8f137919ce72c89d6817f02fc76346718d0e1d5a2b0c74b0f2e1e5418580bf1d8e275a29bc4c921ad0c2e379839c85af05944a040bf9c0e02fc3cb830b05ae14dc3ca85610d12272c8c289cc8ac31e544eb453785ae0c2c2d985e111ca1e5c3a4850f0f0e1a743ca88a3110a21e429b89d685af0c2c05f85b30bc223943cb83950b221d2c3c391290d3a1b7c16b850f1146221443c8676845316143a9858d1e9638d403a897f07b208a41ff453785ce1a2421687550b0a158216bc79507420b5c50f43a1a10e0e845078f7b14550e863448311230a1c943ab8a0709f63872185c5e111ca1e5c1ca87851c0a0c2c3a587870dbe0e76188909886171e542f088e5072a274a16bc5d90da20e7439840bf817e1e541d0830b0a52178447283950b2214dc2ec86d10ce205bc38b82d71bbe25f2338c5e111ca0e541d080bf0a6e164429485d90da20c2c0b487171cee0b5c4f34537817e0e84728447387b2089c1fd40bf91ca0c2c1d087951bfe16cc2f08797072a1e1470281691cee27ac0b7897f044e11cc49e850d0bc21a743758595141e221405f80c107b221e451582150e92049c73543a18f2a14dc1da85e10a5216441e28797107a0e841df83c1137a3e3c4d145378f2a14a42f088e5072a20f42c883b5078a0efc1e085d907421b441ce89a11f1e26ea1cec71705ad0c2e2f0859106160e741da85290f2a0f141d042d78df20b9c34482d71da10e86472839513ce17643cb83a113d511ce3c3874b13ad0b5e76e8e7b0ce60b5c338439d88e61e5c3ca850d0a5216cc2c8839d1c1e1d2c3bf85d913ae0e863448c9a873b0c2c2f084730f2e1e542d9889d110a14a42c88537073a37fc2ec89eb13c23bc471b439d90f237fc3cb87950a5216442ec83a10e5624f4507897f1cee3cec1ea8f5f07be06040be873d073a28aa395c6d11cea124475345378f2e1e54294872b0efe14dc2ec477f8f2e3944751472b938a1eec4e145378eda0a9c4e490d313ad11ce2f088e5072a0c2c4f3876d0a5216443c284730dc61bac7028e510bb21e5450682a721a511ce2f083950f0a1e1c3ca874b0f2e381472889d2872b1b9c239430b8bc216cc749886f0a1a14a4472883d0b221e143bf83a706161a7c37186e70dd60e54395831d06421e5429b8e051ca21cc62ec8e85141914de28685290b6616446ff85d90e621a2429b8e7b13691cc64de85379eda14dc6fe430b8b6614342f088e5107a1dfc1d385290b221e1c3ca87310e961e5c1ca82971bfe17644eb830b131d1dfe17683910e6245da042c08501551b560bb8ee88d7f1d8c8a845cf8046096229cc22d04561a4a295c11f00e90f0e300812911520f0a246c0ff200d0f0e3008e1a86930d24493852b0b9e24ba1a4c3490b6614ac763892e869314ac49783c3121e175c75689e7126623fc190802f005a38041d3848d0852247c28687450a72207c1a4448d805600c40168b33035a301a1e1cead13ce24cc47f83210a5624bc015803108c60f0c246885f109e206c35f86d50efe1d14455891e8eff14ac497802f005a14e41a4891f074e1e0a35fc02b0062118c1e1848d10be206c75689e7126623fc190852b125e00bc01687290a1a0d2448f83a70efd0f0e295892f0d7e1b2c1e188f6926714ac49783c712653ab6295892f077624ce2958dff125d14ae3ca8e1f126503de07b852b02253aae1b28eac8be31d3421886e90be211942878869097100e601c8eaa8d2700e43494f3980723ce2393c0390e4d109601c84249fef00e481742ad80720ab2154c0390551043601c810c9faf00e4875443f807210fa7ddc03920293d0e01c8fba9c6700e47194a0b8072282a2b5c0390ad5135e01c84d69bbb00e46ee4f058072410a457c039115d167e01c859e9e0300e47a14efd80724062705c0391c153aee01c8f009b5700e46d54e3580723c12718c0391df90c4e01c83129c4f00e475d4ddb8072376a468c03911a111be01c846e88d300e4234451980721462461c03911852bd601c8e30926300e471a49238072389a014c039005101d601c80749233120457a45679256248c48c856712613e86138827b1ac1001622580049f2f1ce488e4e9b80723a6a7c8c49904a641fa41bc3cd106d2446021891086571d8c195482b84e620aa7bcc3ab21bd3d763a48f789c7b1cf471e40bf8c2602fa1a1c743068528c63648a308acf1ba42b34f4b8bea3d72088c14102213b0607a90608a3f038428f4e79889646ba6f2c60d1bc9182e305912c9cc7031c8ac4003807e000a693c45120012c563b18f96924300e41488eba822303cc088491181ae46a243dc3092299028e01c84290a36146423480a309511dee435887a800f0114025800709ba1dec30e84710125) (ReplayFast.packedGroup 6 0x1d9c1ad898b044e1eec5258a99153e29843ca82b5066e26222bec7390afa25ac8c080e9128d2a3e23d8529215d29de1458a5f94aa06ac3188ab094ab18f45ae44db92d61adc73984da92d71ce40ab81630af9136e26d86b70d62138406e8739230201d41f587278d221d5a26dc28b0c621c9c35b86b109b60a2c55b896b0c8618f45618ac50ae629c40c981d914f525ae3b4876713061e6438b89808e4f1adc35884e101ba1ce48c0828b0d561d9c3188ab712d60f4432187950f2e2b0c4bf81631db61c9a4b5c76d0ece1e543cb871713d50a2e1138ac10ed61da439c86b70d6223148c08abd0afa29ac0b1828b09c229543dd81e512d50a2e06e8075051629dc0c98627157d0a2e3b58769118a15640ed8627157e06940d58a5f15523ecc19b833f153a0a2c5474abd95821dac3b488c50d6e1ac40ab8135003a040c53b8b6101ba030c26d85730c5a2af25b0cac10ed61da435b86b109c229543dd81df12d73b344b54a87950e19245b04a87958218d45434b6b88a63b2a5b4c7690ed618725b0c63115152d763188ac496af0b148294b3d96662cf413e82711ac92cf65998d5504ea35ea599c27304fe09ec6ae44398aba31c427184388e9310148d643c38e920f0a34ec50d0d392c6e3858c2295b71c2c5b64ad796ea328c0eb8c2c95a7305c65281cb16c128ce51981dd038e07645a24a338b2e07140e18b4c8e3f1c3438f81c303922d5a098c13115b51c36519871f0e1928ce5ad8c0f03ca32ba098c14f159e04c456b48d7960e2b4c5728b0b160a05041b282730676235a514cb5b16e62dbc7118b3c944f2f3c5e58a0d828a04c2504c27104f6311a503c73f1dca102a4bac5b512e922262db88888847108c01449fd8eae27e6348807493cb143c78b8e6093c305bc8d8416182c203ac75c49d5853a1b6435e4039808a00e211ac23504b10ef625883bd0f9610d24e9c0e72159273e0799050939b145c23889cb8b9616a24e4c6f91ecd1c7e0e2871e938f2d7464f81cb1825270e6a58d9d0676300a455c6ff115522f6326874d0b0e142c21888bd10ee395a4dcc127195a070c0e58b68936b34942428b12932f1c3c50c499198ba32246428bb701aa010c22591a68cdb37c4336497d99a61924655497b9aa2190c6a9482386461d2c4118f5a92eb178c0b790e91cf925ce024828700e922ae0608f18903f207c809842b1155082e30e820b07f5258679a818a9283082c30e4933852e423239ac04501be01d2158d0310e6a0ac415b8b268e6b1cd458d492f8c92191c6e649278ea21cda48fc91f0e1e1c2c66c491f996e1c2465e490f8e16361a47fd0330a0d231646285ef0bd2178c51348c5918a25ec2ee897491ef08b470e48c58bce17844b948bb89e627b2455c2370cc122a631a862d1a39222e2f685e9141121b6436896b0bca25d2436c5ef0bd6179c4b1485f9a1633a419d8bd2909f3b5c32386491b69207e0128027065d1eee2f585e10bde25923c3cc2103962daa3c1c0730b1d1b5635f88871e051a561748efb0d79166623185b70b311a2623a8f388d0b2ffc19d8d488b3736b4605833f1aa1150e48984f31289150670e8eec8683027c15186d484530d04344859b0f0608a42a1873d0a12174c2e585b30a8227f44e389df0bba1a141d089b28d0b0c8c3a183ab209e2c5434a89611f060f2c1138f93132d15061a086890452150434287991d9e27b2342c5cb0452166c1a087870e861b1c2ea8ef30a8214242d9832107561ddc46988cd1db222047818a330d0a1e6451b4787868215042a1873d1d9e0e841148799137d0d0611485430e7a17541a083a113810d0611485d50f06166c2e58a390ba6280c781868913de0cc44458e99110e21ac2ee89490a82145428d85430b66276c1a082270f0e0f6440f87bb0c3203047998215134e05a48b9481f9dce04e23ddc219043a05a405680c1112a3dcc5094787874e262c36c8661049e146404f817703690d064ed8a390bba14244c1861d1f2e413c1e6816f02523d6c1a08bba8d131cf41da8f3a8b3708a428a89cf0b9608a428a8a270ba627e42ea8a2f1de614ec2a185b30b3626e439e83a08b37118c3638515124a14243a1831f0d1228a47be888511a6166c3bb8169074e0eac78089e48f0708a429d85150baa1e0c51789cf0e9e28a4344c7990eaa1a2451647838ea208a42ea89db045214ec3aa874d0ea22754344919484531e5411443a1877e37f2114c7970a8217542e58ecf146a08a41d089d68d0b1a14885477f85664162080d09f0b5e04040924731851e0a2c167472b893210aa392c0c720ad1bce01580d10f651a86326843109d51a7605f85e11e5d19e605f85e121ed19ce016814901aa1e92006c271001a1f14058800900163c6a2cac15f0a96163a2b0c57103f6315a259c0f90ab63a3a05bc4b3016d0e861e983cf12fe39744f5422993ae02fc73385e10f0a0e84702839511be37bc1148a1f0b6a143417d8595137a1a941c08e3f13d6231472c897f074e11ca114c229137a0e0471f8eed13d628ac1918f5d02de25fc1df8472845317843c28e05072a238475f874b063e1584515836b141e1bfc11445618e9616247768515230a0dc433d836d024e26421b5c0bf10fa21b42188f14845317843c28e05072a237c6f788e11d7e1d2c49e80bf10fa399c1b58eed14563c0c4ff86d70852))) (q (q (ReplayFast.packedGroup 6 0x1c765e6871d19f1265636086c513292ac6686833b19d51f563ea8bd485870a241618f290e7d2a1e00f8ab0946700b4018802b15bd25ee5ad8b429223010c543477f94662b543f987f71d7a1f3c4bd8b6d178a2b843bf8be089eb155456a82250fee13d4488827b04ee30fa488c55515aa24442798c1b176a46ac57844f58aaa08943f987cf007e3f6c27a8b6d84f609dc5ee4b63980e2eac0a28bce96c326245d34b5b81aa2dca5a1cb7301b203445894ad5805a00bc0158ad4967b00848334b339666070c0e48c989667308c0e78cde965332a469781db18692c965c18c3b03c6348a582cb051b3631f41b28d6c960b2c14633836118992c161b183691ac12b4e1b183691ac52ade1b1836919e1165e56985969563008c0c54a7790ea1112519c143029e319a059c07f0165282e13d827117c925ee0438fdb1839198e33181c303923242497d03f046520ce5b181cb18311f5667b8d0d195208c467547bb83a62d0a331ccd7039e3072268c03f09a1175664481c3199d165e2cb8a3316b6078c607457d86c2309a2b5cc13039231822b3c1c3039a073c664455582922db22a1c27704f6339229dc07903964642278c0c50a0e2dca1adc27906760d6a26dc33706b513460218041189511ce024828300e90ede1db8c3f067e31921fbcf8916090fb633183370676339a1dbc337067631021bcc50f209d0b065e68bc103862eba101cd01196e070c62e411598b2120462e40db877e2f4a049c635125d00ee1c0875907021c042aa85d30126141c0348071077e00ec55440938076155455b80930582036c1c08b25024601141df85470b960edc08b835d040608ac11683ed0a52048c5f683311aee052c08a87d5106615f43dd8b3306f225ea160c38101b6024c022803b077e15542e58123076e045c1ae8203045608b416083ed851a01d2160c1230aaa172c1df803b0126036c1db8117040615f40c982270ba6175455b87bb167a2ca45a8891f01a61e6416084f112bd0b0601d8ab70a521f9426d8c52840706d41fb8089040e062a06dc093007615542a3853b0ba63f841c0808101b601141df81231bc20d742b582cd0582080c8a680c284071cec02284d0812700ec2aa8ab701260e045c5812317da0efc2a383310a52045c6bb814b022a1f3c3f983ed164a2eec101822b045a064c2be8cb712f631744b981d71795080e5f683f71a0206d45b08203039631721f6c1a9033a2ffc6804093870200ec09183bf0aaa174c380835d012608ac1168757051a01d41fc879707b6150a049d0dd007715542e987011fea0e0401d804514ee0efc17083fa80770efc0918bb10aaa172c2ea84730456089c11683ed1246282c490867b156200ec04985890f32159a505c47307da15542a387bb2292196a239c3bf1bc21cec2aa85cb076e048c1ae85d307f6282c0da84730ead303603c8c7a88e70efc1ae847305c619548704a0b87f60b1407282e3010a19543ab44d1941613442084c07829605240a08c2a9807114c20f497b97da36246c08d7712f631725ffcea9196d25ee13f897a95a728cc56981d1039a2d0a5e2cbc712222f125f8cc0f193a3aac65045558aaa23e25e9c38108010de602d80d31aee31746ac836506f12f2e7558d5882e7076c0b94bbb818e034c5c54bb78e12318a5d8c289051e0d72594cb290e122c925b9cb73019e035c5924b739612034c680446f88de384a561cac316e2031c5844acb95962dcc06980cd158d2dce58980c716f52b2e06780d701922b2a5b7c1cb039e2e3a5b6c14f02862ec25b2c04501b601d25b0c14922aa08925aecd010e12341a5a8cbf10e122fb2564cb71185207946824ac3819e032456445678ace23c2560c47b2189155609183bf070237f41ae873d0cae155255bc381156d2af62038abb8d0e111255bcab70e7a0efc6f046ab8d561adc2534ab7877e2ada55cc0bd01dd2ade77681170eb2163409c870111f2048c1ae828d05fa14a42008e1f229a2aa402486570aaa172c2e9861d118a43cc3878da31b5a35cc6058c9106ca38ba558c6f9210d2aa62008163045a01d254fcc1d233a2bca54ecb6503963072549caf318861dfc60e409d85660272543c03d16a1298606580d1158d297e079812e881f103c2aa4a5583a6072c64c4a4b83a6072c5dd499383962bda059d145016526260e581d11905080e1018ec492f7115c3f2496b820604e226dc33109b5251e0738506922f080c73648f78af204f23ddc04902460efc116822b06ba0a0403a47238e1e30322bec157077e089c29ec1170269136e294835b829614f2145c28b150d0ade38d8e211fb50a2e15b828b06b618c432190ab15850d6e145863106b603a414586431586058c3b486b70d621d9c4a3806d008a012c2708a59157612c448d8795122d0d6e1458a550c862b0c2a38ab90d721ac4355872315321c3c0d481ab0ba60b4c5258ab1056a12044c942b78516297c14582b70326295215bc28b14aa069439c918111ee15f41138a9d0ae60a2c52a81a9074e136c4b5873923021dac3b4873b0eda1d9c1ad898901d20c4c03a898b05120a0c3dd897b14962a7c53d8a6115260adc1184a9d851629540d484db0e7246042bd88f7131229de49087568afb0a2c52a8a7709b625ac0d281a90afa262435c86b1045a0fac57a82f293130e9c35c86ab05a61dac3b4873b0eda) (ReplayFast.packedGroup 6 0x2e92388ca6114ae29b4544853b14911c1e17b891c8dbf162470381331bee162c48289f109f219a670e89fc896b2b1454481c914f10e5e4bc8d0f03aa073c63f413389ce1c0427f8bf51fe23f9c5b781330ed6147484b8c1f08d6380c0b48197072e0efc1e0817f0ae2176c703808f074e38ec79484b50ea60f8c59a89890e7112d670383ff0eae19ec59a84b5079625845f886df11d21b1438888b7116a37bc46d89331c36199e3cc89ee896b19ec82083cb0aaa0c74530847b065e2fc411786f912c212d4237866717c619a41b28ce105662c1a334cce505662c2a333c30111ae446c40a44b58e0a1c1c3208b2d11d21e5c3cc8a3f142627bc326874f071e2db441d889b0cd2199c41584b516a925863cb919691d31e643cb89a6872f1dac1cb8e3a8e732e244748b47039a2dc2099ce1f0265160e0e781d316a90bde71d8fdd12c104ce38084ff17ea3fc45b7808f0c3e2c943b686b10d721ce41df83c105ea04cc1f182f6826716243ab8133036e00d45fe858282672cf48368132964b023c30f870117ea2dbc7038b610ea610545924b618b1230943808b6f17ea3fc47f3808f0c3e381c1da83c1036e2a1c1df825913362d845d28b350c6a343a5b0c70116de187c70386270f3219043cb8ca713812c9652a8b3492f336fc69b4971979225c438588e9171925c65b08b2492db25e44b685b912e1013e30f804e8def3bf400c8fd2882b162c083408f811e0fc46044133860e160a047cc09011e01143a98e1d01c22de2047c58918120fc40478c0903360f8c628408f811e03bc604816515ea317c178408f8e0210547f8819b0c26314410b856d0ae604cc272808e882b1c04604875318be38ac1c1841509fe1bdc4554c5f87c6302260fcdf71f0a13fa604cc09034e307a55fc82f06f5023e023820d011e1cfa54bca97157d30961df848c89cb1ac435b84e4981330240d18c1e86a71cfc1a9848c9813309411381b68eff1dfc6048fb3191d314610a8571043530960c88c1e952f1c3c54b4c1f87b20ffa5fec687216a11125fac0e10a092f8e57282b318492e4e5c9871a882b0bc47958f191c9e393460f802708292f6e6468c990cca31425c9c7df0f8e398a1b1c36306c2313a596cc69172614ec5964bc99b821c2c6bf48fb8f2e23ea487cd8f121e374a59ac7990f2e260a2a1c61d0c4211c484f44838906373c59c84811b8911be2a18ce304f233e212bc46f04ad1e463c88bbe8907120c59a847f166d120e24184851b8526d635486af05e511be5e489b484772f3407a8c9e811f1bfc047846f04760bd25d2ca61174a2ce46d28d37192a053c29d423da1220cbc11e82d0866b2ff45fa833517c5094e1299002979735fc5698c5e96df03ac2824ac78a8e2b1a52ac3a30e16295483a4b3396662f2a58dcb1b18252b260b2858e958712540df43a387462b22530ca6115852b1e205887508550e8e5b783a318c100365858ac715ca00345834adf95be2f6a631c70f17992b7e3878cef19f22c2456f8cfc98bb15ac8234bc9890611fc5874b97972e072c6394b5b97922d6a626c2350d792e9e36b90e321c12dee5bd8c5c92ab1e644aa49898e162c944c48641174d25861df8960989716947fd4b4f8c7a19245a748f18f3223c2621c71d0e1e2ac2611c59707ca2a724a9c71d1845252e4aa894b075a254a61fc5cd184f1b5c8714c23985233e46778eab17992fa67618e5297b71c3c64f4bc997922fa419a8bda94c303545304c1f8d5244ca1acc38106b1306e1398d6a98332e0c65881d718752fc6820832f047a0bd2595cb5d123e070c5958bb78e1e2eda595cb5d04061c2c5954b7b8e16324a5a8c4d305c92d3e5a78d2c8e472d443858722857f0afc7944b7992a22d4e3208b5c932309ec73f4951932225425a7c70f1a0520ce5bc8833038a070c5a74a9d938e2fc45bd8b5315392646387899096572cac48f4bf18e1e271a5b5c3f10ead2b7e1398b6a940f207c50349918e1236324a8cd850e1637423bfcd4f15be302227ac55512f613d43878fa10efe2f1c660835b19691dfe0e1899089eb13d411245cf92a20a342e744f589ea1dfa5a9c1c503861c3c5a94b7b8e1e2dea3c8c79117e1271e4e38c19038a070c5a34c1996e2075c6144bb598be404465c47d58faa2c4a5bdcc3516f6075c6544b2b8386324a182c50f060926e63388b2a923b2ed44dc891d1959301e345807496bb34c45ae4bff86a23ca24bcc5c30b6a25e25bfcc3703c62dfa5f6ccd50386323a3eac7d517cb0acc6754ba989062bb252aca5517522d625f0ccd1039e306a055c1450019020e04180aa88db11b48674bdd8b4217625e7c97305d603ba3c8c79119412d0e234842316852f2e61d8d3903b632c25e4cb5b067e0cdc69e4bc580d6163a006c3650019244601f89109753073c5d44bbb808600fc6194bb59372307a5d8c15b12d508c611880d111ad15ae2b581cf038632ea5d5c2910e692e2e7228e40858f119c7db42bd857a0b1c35e4b738d5a3d825b1c6a9221d004e28c80128aab15545b142cb952630d215fc2bf05952db614b8f9e802740b40144011802600440c54b5b9a7e35d419d8bea92a3424439f42cd859a43024a7c94f075625425a1c0290a3210421f6c3ed17922f3c19a8bd095c3461c723808695bf0cec6d04ab195622f52118cc9f179a33e4671823119dd)) (q (ReplayFast.packedGroup 6 0x1924101423b8e1e1f542ea8fa10e0a134456a86c312f6155411d84f5082e10643d887b30f4a1ef43ef88510f2e1e6416585fd086e27bc4d381c308fa19345b6453b8ca6281a17bc03503be0bda1a8c03503be16240388351153a381c29d424995aa155456f82488a7717646f58df50186007c00e83bf076a0cba1a8c03505ef162470385d90f162cd2160c851086d0afe38f870d0f0e073c3dd428b8e1e30d46868a0d19ed09263ea82028477332c0e18c84801b1554530800d1726289a11bc8db0ad5077e09986910b1600d40cf85d7046e15c443d8b3513360a2c01c823b151629cc0ef8a50847708ec53d81d3149d08ee0e281c914b108de01a85cd0bae067c0d981b10dae04cc348858b046e124424a80390cc228cc530823b138e165c4198249057e0b0438642bf8ad2187c3c48769057e3892160c7530aaa11ec38f85a304f60b041df83c117f90b064888be10896101479142498c2213e447d8074847700d42eb888a846f00d42eb819f036604cc348858b046e03bc54e88f100e908de01a81b312f606c409987530aaa17342eb819f08f61564445853b06a235042b585690ade187c7128bbb046e080c160823b1852327c5848cf919fe429c22687bd0fa21f743d8811106e604ba11bc97b08f61d4c3878b1319523434853823704f61ef46218ceb05ee1ff4124456b98ba1c3c59443518a7600d42eb888b033e236c2e68f12846f1b5c32b823706a20f047e9453b826600d40d9858b0d22011455c807489e31dac6f590fd1e510afe87e82be826700d40d58589006a1c040998b5d0ad613c45ae41338b1200d438081330a7615ae27f8e07081914ee01a813309e3126c24a865a800b010c002440d881a1762267c7f3231104ce09985710c6a243a0d6c143044a1fc44d787d90e362b62099c035033e00d40d887010ab206b45ae84cf09e214ec38589c70266317229dcb3302663062278c70116ba3fcc29d8b09193e2f3438d87db0fbe3af43e388570ad6031453084f10a0a125425684c919fa39e467f456ba14e11ec28384ff01c212b483e8b708a7714ec3858cb08a7715ac068853a8ad71c2c58c453b8e021c2c58c8bd90e361f6c3ef8ebd0f8e429c23d85071cc603845c144cf98761c2c61441ad806a06c43808723035a07042b5853b0386073c0e58adb17ea038409984cf0a0e159c53d849b0d2914ee380856b16360714385853a8ad7271c099856a8a772ccc0998b58835b1c0401a81b10e463fcc2ac81ad018a033c06a8a610a0a141c29d8afb095a132424a80f916461d2459041ad806a06c438087231fe615640d688e908f622da474c8e9120a050c11289af8fe21fcc3ec8ebd1f8a04b245bc50709fe038430982168e4700d439188b7036625ea45bc9510ab222dc38d87d912e31fc40a18224835b15640d688e8920b2c6c4b88be891d314ec0a188e9120a2bea474c91f0e162c0a29dcae90e162be20d6c0350ab226bc0a181ad123e2f04474871a835b050c3808559123e14ec4d881ad15b526c648f81430e0214ec56d80e10a0e175c59a49af8b1200d43808b1b12e22fa423d898989fe37d44bcce070bb125c60a48baf0e162ef24a8cbb716f5247e0a1890581f204b4474c7d9135d235e58988b58e363abc853482b8fe21fcc3ec8ebd0bfa394c60e871b178d17f657f8af30b0703e42fe43e39c5613720d6c61117e904ce2668bf4811f147470140358b1604cc0d6875307fe00d4023822d13f100d609981ad0ea60ffc70380350b16162404781a7045a25cc1f1858313e220ac70f896090572c143878bca8b0743bc00389fc87c73fb43c6800713f108be3cb8799140506b601a89510eae0fc45a941339c0e00d42c4808f07c60f9c1df83c1076a22d446b81330ed6147467d8deb133630940d6819b02fe41042c185cf065e21d4117842b11d219045a78c8f1b4220ac6b848e99886095c4d887931365160e3b58fed174d0bde5898be51a0106b61e08e03213a308a099c8b5076a0f9c1f18e07006a162404781ad033604cc4f88a9713363f748b382f70b0506b60478589006a381c1f388d7035a22d447485710516266a474c3e707c600d404788e9184506b61df81ad091a04cc4f88a9691d3381c2c581b71f622d94308828712c223a43208bb50e1e2fb2474cb4f1a1a33dc1b28c3491b73174387866291af0f9c01a8b78916f2d7448f8b2b039215c448748b5811e381c445ce1f166921ee3b4899a8e732e7468c472181a6466a04ec0d101391a762da869c8e3f05a438f4711879e27822bbc7630aed1c1e2f7888a816f033405b44b382a212ca36fc3c110f517f60a18e8e8bef17dc2fe426f84de3efa355c14114bd100e1378402821b008c08644e58bc61c8225ac7431f150aa63b582a888371dac7eb4133876a1aac2368c2520ca06da01ace070b12023c38081331bee184436f80470ae215cc27280e10a0e38741df83b5006a45a459a841b07ce011c0708e1d0b16133c3ab897305e61ae4083441b88f6133c25685590e0e06dc82684b50c822a0452d8a830a66106a272c6df0ae615c4099858b011e139408346df8b161b7c02280e100723874393470787fe06dc24f86948dbf1b7c1f880eb07ce162c3ab897305e11b7e0478e070266184459a83b50dbe24740cd87070ea60f8c4b84707923a065c6fb85550e221c1c2c1cd0f0b06) (ReplayFast.packedGroup 6 0x1eac2098a371c0a14743388687070613c432f41a7806a08dc3ca8e07000a24f42c58669046e0ed41df8589000a029c61f81a6846f0ed41e083bf1c0e162400283a7137e29044f689451442269410687430642170c7878169011a23341e588811f0e28dc1018e87044e314450880bb87fe02ec70e42258dd61b2c14b8f8f10e63a643968ef8806b00d41128589046d08ee2068df6846f08dc28086f1213108de1e0871700e224e47678bff1e7908961da83c1077e381c2c4800509fe43cc4a3840d1bee08943ca81a79c0e08c40d3422589fe10346fb8005074e08341018169210222da01ac0350da2013e3468eb6806b00d45b5804e840728dc4f6898102de0832027c035076a0f041df8e070b1200141d3804f0a3a37a41018f470bb615bc0b4820d0f2a27ac4d18225052e0e4474c88e7072a3cac702420d937e29044f68a21134a0a5c19085c304863c3a027c3b507820efc7038589000a013c1068795046327ac1e789d6841b00142c483bf07820ed40278795034f381c4de8a1f146a0bec4eb404f9c0e28dc4df8a4113da251451089a50b723e0c14b86c91ef223341e5888107fe3a1c70e84f9142100d61da83c1077e381c2c58589000a0e9c3a9804f006a0a3432b8bff04b21b5c6f5801900461bdc03a90070d6e117c24980eb036e1cfc1ff81690a120f2c106879513d641544d188cb146900d602787531c0e162c0028035045a069c1f38b6f12e6119c4da84a90e4e06b422c422593d60f444bf4035809e1d4c1da83c11c0e162c2c48005074e0ffc1e588ed0e4e1a1c70280350a3a307c7a385db02d23a8c106839511be37bc7ad917e841b29044f68a21134a170c4534035806a13e47d581ad928a1e5449e40359de6193401a8a37148227b451089a51422119474386c9052e1ba472d4035879600d43ca8a1f026716d451a41318b72285a027c753076a0f041df858b000a16cc24d8495033e06ac2e683ff0e4e1a1c3308fd30072381411a801900ea13e411983cb05ea0f643588ea3082a187c2e7874f057e14244bb89811c1e259a01ac7470f2a283c50f88ef1469005677082e4800f43147dc8e62800b0f14003804f0009001e2c48131035a00141f983e5000e0ed41e083bf0c22103409985710ade00546fb8035166a165c59e8a87202504ce01a861109ba15cc0998b34836737d42ec41338b2e067c6fb89f1072d04c60028007035a119c1f983e5006a184409885710ade137c0d98c23166904c60028007035a119c1f983e5006a184426e84e10ae606cc15f8b34806b184c1f14007800a013c01a81ad1c3e04cc0988571000a0f941f98b350b12165c5ee80068267001430a8132826300141f2878f026500d60028035009f01140984035800a0f94027878d035a00d40d9c6b30d52066c0cf84a6806b001401a8569009e1da41df83e5035a0b0c87786150ae211ec1f985590b2e25542c4896d044a0d4c1f283f30b2e0fbc10681b309da1dfa112c79912d108365658555041a13b4558420d844a19244154007800e04c2027c133000900d600283e50f1e06b401a804f0407147423590fa809f00141f983e5043a0ed400283f307de23ec59a8c230336067c5438b3d08da36ac338804e806b00d400241df85b20b8c35e41ad9c0e001438090450c2204ce47d81318b1638d201ac04702b638d2002c0350356001208ac44d0779001601a819f0009041e0708506800b041c00283d918a10036202844b086d00160998107000a08343a983fe800b00d40cf8107038204cc3a9858b006a1c042ac81b10366155400288b7035a003408a8d0118522c245e684811f6633f432b8c42822b07043a9828b219225ca006c5590ea615540d6897b044a1fc43f987d90f9e00340988c13175e314c08a8e230cae30f2098c71b025a03e45e04115822a2ba2006c97b0ea6155411287f31d7a1fc43ec85590e1e04c45358a93153e0a341578bff1c760032098c71b123e2f1a006c70f0c6a3242002c753006a06c42aa81b30382162c2ac847b035a12540028a61042e15a42b783bf07820ed4098800d14fa30a45e685cf0e3a3eca006c91114c228cc2aa81df001a11bc10187db0fbe3af43e787b314524314588844b161d080e38d812d01f22efa006c2330b9e003452841df94c630cc5728c2b1862173c225827b17c62372098c2250fe63af43e782030262077c2e78c3d18262ebc7118c5284071fc43ec871b025a26bc07c8ad083bf04c42e781df159e2b9c571907315d504c652690c5148900162aa81ad0e022fd40708039099212b44b9826d051a04c43c88953000a0bfc1184005946615540028a270e363ecc3ed90cb07ed00166198005186104c610180cf01aa04c457d8b2116462ba407a8748840728cc11287f31d7a08dc1018c59000a316a11bc7f10fb21c6c4d781308407077c577800515e1077e729809d182106b64bd81df044a1fcc75e882b0e1e06b46098e5315d1077e4bd81df186a32a446b8bd483bf1c3c6318c29193e22d45844107806a067c101803503be162c2c482370bb21d9c08342378ed6041a101c1df0b1200d43808989006a077c2c482f7046e080c3b3877907760f241e3881f1c75080e17b82370ade15a40998351006a06cc0d881df0ea6162c2c483a70ab217643b58deb0c0e0c7411783bf07820ed41ff84f1179e134429d82490476))))) (q (q (q (ReplayFast.packedGroup 6 0x39844f288870c86407226ec50f0bba2c52268c797097b1e5451544a78f2a26f20c4c3d7031111f6218886b113612f488a866a84d30a94134426784ce1a2c33a421f8d0e11f479840a38dba028a0c4c189043e3fda249c50b115911f6793903e873f0f5c1cf446f8ea20c8c45f446d88523bf222cc6851b2d111e2c68e348157032c055440f8e862c547c141d9888e376420741c783b2071c690442383c232940f38c0e826701e489c41318262170c09944198b3e16ba085c10b18950f8e016802b15b9094e129892280df01bc28241318262287a049c09307c5105e6c38cd71b5a2cdc60584171b450fde32383f6881b09ec8114093812610321f1c0931a6a18c469541dd87c634741f18cab03ba2df220bcec11efe3bda1a9c35312950896119822483b3071c0ec44158c7245ea208ccdb0c7633720e3c1c70ace30840ea8c16881b190c3168d2e83c3076c0f08c2e87ef190c654401f96ae0b1400f8478838f071c0e18c808167071405943f3838a070c5a542bd81ca0af404243e387c6331c0e28b9e87c7071c0e88b6686a7253c1d483af12b90c5e5258b40858714647a8802884632c5c4c98acc842b2e8c64081cb1a4106e61188b7f1fdd04de24b9108810704dc0419093037104de09b82d883b332bc0ec8c38826f020c09b861d0c320b0c10a84cd05c90b0e09b83d90c39020e04182d884172e1c62281cb19d9020e09b820b01050a8e11982350d1d082e172861912820b0c1fd408385b20a8c09b82e51282020c0df83fd01da082c1478e3885470b9409b82a307e60c5c07680a9037e0d4c1054319819e2e2a18bc0a9041606fc07e831885470b941f18317037e03f408f83f306260a8a1f9c3e3026e0b644a088fe85471b745b9889309520a8c14f84228417082c16c43e3826e0b644a0911286a706543988e38858713e470e428b85860a2a11ec23d0e7d0c6e18d8352879311ac23884fe872f1bfc4ea437f8a2e154209bc13705c90d4e7518f7713010c6e75183cf06fd0bfe897898e85ef0f2417f86370c76346a112c23505e904de09b846b044a427c70181b90a4a0bdc0ae83e285ef06ec24f846b0ed60e5c2004225844a082416c422582f604dc17b876b044a03b41a9828f05b218842658e39037e41347f282a506350d4e16c817b026e1884265835308d61dac36b8fde86a704dc0bd8621044a11ac3b58353092e0e5e0ef83fa86ff0f4c4ad431b82f63d0c1a98620844b05ec1cb82d9026e13e418d81bf08d6132c1bf84a906a61abc20082251c710dfe26284cb026e13e418d81bf030605fc235876b092e1af4200815d1c720a941bf8b4302490c6e16c813705ee41340bd876b0c42132c1a982a51fc904de17b84ff0b5a0bdc09b8947037504de17b813706350f8e1c0812486a711c47a18f050b4a0d4a18cc1bf11820b3a09bc2f7026e05fc18c8f4f17a622bc1f4875c878b27dc89e8a228107039c04143199e9e04944a381be826f0bdc6ee8f4f02fe04dc7a984ff139a082418c83c50ede1e643ca8a011302262c2e28b9a878b0bdc18d831905ee13fc4e682091ea63d3c0bf813702d237741e58e071fea0f1420083710f2e27ac4bf8a2b137a3a8c4d181290752208a1e2c983145e262c4ed812917360f14616431985ee13fc4e684cb06310c6e7fa83fc86331dac27f847113a90c5e82681950aad0bde17282f709fa0c6217bc2f706360b6417283171bbe18821e4c2ff1b6a18fc68e43178376039c3b584710de216bc29283c9010a1c6418b840087931bc423886d311a10c6e0bd82d905ca188427d83199c3a3ac43ae426984d20bd218bc4fb1c62057471c837f024903be05280ee85ef0bdc8b08ee30c4213dc17242f785ee0c6416c82e5062e427c24981ba862f10040bd8209062e188218cc31906360bdc2958fba872f188416c431789f61bc4718811f23462bd435a82f485ff36ec6db86451a3d0bde18b82ff0a2e16a42d582f7139a2dcc0ca89d30aad0bfe17283970c4205ec0dd89d31e590bde17b82fe877b30dc694855d1a650d462d785ab08e21882172c35123150b6616c82e485ff0bfc1de862f0c66372a17fcd331a6e18ac69642f785fe0bda1e3c27d0d050f1631d8c7503962e62172c2e50c5a18d469943978ed60e5a1decdcf0c8a37521ddc5170a8616aa1cbc4711f290e4632086391a390d4e262841086a318f432086391a550b6631382d885ef0bdc2c08d3485ff188c31486251a550bde31d863f1b9902ce06480b285cb37543238d3685b318e43208d3485973c0c73380be858718e43208d14851736bc3238d1684cb30146cf833b1a99078e5c081e3187109263698e688487090c2e185c513e5090e4ff85c1143d08ee50084e91421022e070808a846f08c45bf8e9e846308c40e681cb174108c663f81d116a9089613282f4841b17bc11241a7808a012c26e40359c3e069c1888034834f381c01a858b000a06b471a40bb8d0e40fa01ace1f006a45bc0d380bb0b1200143ca820c844b17844bb420d876a0f041df8e07074e27ac4de8a1f134627fc1018679146a08ec50785eb0449080e70382308177069c1da83c1077e381c2c48005074e26fc52089ed128a28844d2820d14021d0c19088190b860a5c0b48f83011a235446683cb10c208dc508823b0406089c05d8c50846f22047038a410b861d7c230913f1d0e) (q (ReplayFast.packedGroup 6 0x2a8a349c2271e411a360d08a468d13063453a46838ca21934130466581ba24c2330c6e30dca284a31cc51d205215fc3048b948c5b14bc7ed460b8ec61bb22f9ce07138116f62de86948be326043cc89828bc31e8482d45d99c0e288a2cec5f50b39175e7038a028ba3226436d447d8dd2431c14a847c8b6f289451b85dd1459095634882550cb916b60ad841a884f109c014438d86460e32008c0110e611506008870c8a7300442f9452b80221c5a161c0110585072600881c88a4f00442a0451980221a0a16bc01105ad0586008816089ef00442eb44d78022301a24bc0110a55111e008844688db004423641e180220782041c0110105004e008801288d300445544465802214e2212c0112349028e00880a28837004474d43bd802224821ccc0111d710dfe00891a2869f0044349434d80221a221a5c01108490ab600882ac8553004415443138022106a173c0111e850b5600884d680670044019423d802237720dec0111e0906b600888ae834f00447d541378022382a080c0111d7501d60088e3480db0044189406b8022389a034c0111bb5013e00884688097004428c4049802238e2014c0110051011e0088074808b004470e401b80362adc2d6401b847a30ba00cc1cf16ed004618580110f0a1d9a008c77900d6012c02380110032161470f86390c5a191c00d86cf008a252448582e7126a2494326874d120e01247418913009e1cdc49685cb1ea60dfc23883bd031a0402027c323063e24344638900809324943a6891b034e10c437484651259006e03485070ba206b200cce1f003600443bc80490b6e0062024c011009e24b43678949121617140d38e831225006e008806b00d2012c036801b009e1b3c09b8949125a242c17389350b9624940d38a6911e606f40258049008e313c64586650d1a325a0dec1291d91069e3bc80690a0245843108ee2826f1bd4027c77900d2141c28285d1035a45ac3c3892a808b1b3c4a4874312021a3447c401b80221de42738e1f003211ec23185e10d9e25244858ecf124a104c36588a28033139c02589130ba206b44a484f712160b9c49a891b0be22492008c01100321bec3bc401980223a8470f85d8802f06dc1f381bc80230b543bc806b00d2012c00b801900360114036872b085619a424b804f0ed20d3428281a70c2e184430581370c362f1429387590e7e0d3c1cc832f00220d2c0de434d8ed21bbc76981df2131013e00d842b1d421de424b804f03590b563bc801b05aa0d343bf866112911dfe3bc8ea10df73b3c2f04661869a1dbc2eccecf03590d363bc8e070efe16442ec8491093601a433085910ed2005c00d86fb0c221af45e2852706991dfe02580450efe182c2ec892b1d061e1e3cc89288eff1de403486618dea14121a6c769002e006439f878d07321d64330834d065d1de670f87e70ecf381c0d646f58dde1bd4022806d06220f6c78c475b83763ef40df41a7808a012c0d390950bc113762dc84dc8e9327ac4de83a913451d1e3a290d48e63020c0c6837e858f183487640a98152174c21482c686f326141d689aa85db05bc2878323079a0de43b982ec8e5b05bc444883f12650a9e37f82a68e532e5477642c38ba60b0a0bac0fb02ea04e2391d04d0de2412a1abc357046515b68058fa28a7f138c2c144ab8a7e1cfa21fc36502863e920b9c07b02e5081e266808a82eb15b41a7408981121324724851f1e4e081c0ba84ab087d1c7e2628f268d9b1b34042471d8dba39b2150c32d02fa0a8238bc5cb1bb9171e2e38f80825703e41b4812a83a307448c9470da28e01d2382cc73175231da37ccc911b460d946b945f78bb227c448e43798ea20de22eac5d5150d17ce29c91528b9f03cc2998112873f140c2e685ce85470a8c119828921f105e60bc839e8b3f0a5c19083a912e9124e326874d092622c22c9c5931cc5108e5388a8b038629ea0e4ce3511d5071e0e3859f03910be617c842305f217dc2f985fb12c51bde1e08b628d2b05bc3a0832107561ddc47e88cd0d4a441a336c66d0729108e2fb842285df0bbc34a46dd8206395444b8f08883303847834293a30a3bb414984188d9742dc44346b78e521dda357c76d1dda2e548ad468f880a10da345c6e30dce28ea342c3df12fd1a0e010802708ea230a2b3cabd0afd108e502860112c90c5e08784b481bf0c5c5eb401581be00520e4c1c70392108c2b38c168b3f075421144198b3e3bb20f0c419119d07260e481e08cf30c8c8a146758bd23d92134c6f904d1099e37c82668cd3123c204463f81b2265a21cc44f08710dae3a6836a85830b043d2463782ca00e2318c4cd1e8102361d6808c836706cc28046279c3e18722fec57902750fc61f887588bc301a428345d78a3215422eac76b1c59173e30f808f0c4116b62d68d0a87ef0fdc4be45ad86ca33d22d5d0bf1a1116a660a81cb16bd169624e904a85a71ae4169459f922a456a220d069157a11022c0c499215d06b647d81ac8afb00d43ac45758aea29da2bdc27f18350d8e569836318d115be28a857e8ad7052c0a28bb28ad3467c2bd424d849a430a29dc0e10a75155615982448a771324282452b8b1601d227ec6870cb508f62be8c2a81ff03fc11e44fb851a096227ac6570eb513c614684ed8dae31320b8c74d02e1138614b87650f550b9627f82e489bf13a489b446588ca) (ReplayFast.packedGroup 6 0x211c13a8aab00c614a485580011546193c018805b03e229d407a804303ee294c01e865100fe1e6c42382751556003c42d864d0ab215cc0068aa48087016c0f88a7501ea000455180510c9a3e6c2ac804310a600345528573155614c47f482748087016c0f88a7501ea000455180310ca2193c4248275155615cc0318aa50a66010c556879d00f606a4523406b80b6055c0008aa30c9a07ec2fe8f211f363c7c5528a5d0ab22aac227868f13ea054202dc001154600c4328864f14fe016c0e0808714ba01ac557820f040a294c53a803d019201fc07a879d0f86418a043c05b038229fc0008aa30c9a424c2ac806b155e15c410782050af22aac5298a75154a1154064868f108a1f14831406b8c6a29fa02dca7f1e4229740008aa30c9a016c55584550c5e14c40a88aaf108e210c42887d7010e31bc53a80f11cda23dc2ac868f1549016e78f801c80030004553805b00d629fc322863315563c7c557406b80b63e6c7a681051486148439f405b80b62aac0008aa700d62abc0fd814c80d70004553805b0c562aaa02dc06b00b629d2035c1c100022a9c327908502062ec41008aaf1fb215645298aa5214a1f2c484405b80d629fc0008aa7016201fc02d40b180d629fc0008aa70162016e529820f00b502c60008aa700a218cc0e88aaf04222a82035c1c100022a9c328864f0c9a07c40fc81fb03ee29d45508aaf14a6045401e807f154a02dc7ec87c301e203ec3ce802d14b900060358a9514860004555810d14fe38cc0f8826d14ea266c0e081f714a6032c03f80b10f8a21143fe88070d062a441428281050e2a6c5468ab3048e05048498a5c821b00045558a43133601ac54a80d500022aac0ad81c1021a424c4b5858f14ba29d42948ae0821b00045558571003b18d4557400180d62a54028814914fe007409a80011e42297409d81591536043413d80d50086113c0a987b30ab21f4c2c3813d01e231ba0a9c64f0c9a113c160413b9e42011c72a80e7036904d6016802b14ba291c0aa80e7008d00060008ab308ba01ac54a827d029229fc0d3810c8003052453f806b152a290c09d8001152204d45528153034e09dc0a541a78086070406a80510c9e19343d987a50fee214421b85592126461c52e4153805e052e32b8a8c826b101c87886530269000613880008277052409d8a7e826b09ac33782391dea1af200ec06b152a052453f807100e609b400e8135156625cc54880010277113c086caa5080e3f340864135838209b406a805108ba000454882851536054c42a87f48003070406a80510002294c107810d8c5e2aba000c0410ca219341308803100e1e943e2800101610076136807300e2052453f806b152a19443278e55026a04ec7908a75003a03c4082855914ba04340168a9b084a2bd45598a9108ba01040a5867314a6053e03f879a829301ac54a80510ca2193c0ab8e3303e203ac1368a7502923e6c7a68f210ab20074078810514ba00b40868a9b084a2bd45598a9108ba01040a58a53019601fc6eb414b8ca2147c6938aa4821b2974326810d15660a344b98a8d096e2a42086c01d0ab2290c327864d08ba054c44f8851086e0434552414983e229d4136815700d62a54328864d03f207dc5508a53019646d43e2880710aa0984548828512e62a6c0a98ab280d71944326806b01da052454d814b14fe055c71981ad08e609b41448ab315222a340a78aab02a6227c45088030ff6098c123836114ba2a840fc8f20829f38cc1448a8d029e424c8558a5d0a520d6a0a5c06b02922a6c0d3909314ba191c55585ad176209b41448a7502962a320d3c06b029e191c555414f82b616b40d6826d05122acc21e8a8c82930a3c141406b80d629fc55381490c8a2aaa0a4c06b14fe053c54d8aa71486056c0a48ab305222eac0d38a5301ca291c806864f0ab215c42b98aaf154a30343e590a48293056c06b80510ca2193c13f845b08422a3414480470e6a03945298a47007a00ac7ff807902921e6c0788138884309fc01781491762424c53a8a5d02973f04123406b829e2a6c326842115560ef4035814b156615ec1448a91151a10f48498a5d096f0cec3fc443d805e19340a0814923662162210c0e902ae053c54d86510c9a11cc0238a9104da0a4455981531fc6227a0a7c28f122a2a9c0748a7f0842053c5554421948618cc5578571201d0a0e076891484eb11540a842478ca20cec12341758c7629fa0a9c64d04fe117433f41518c9e14c420f414f954e03a40a6c64514fd052e141806a829315cc552804300a2050422890ba828f035c06a8aa7152a0a0c20d41438c922a9a0a0c64f0c9a15642b98aa508a210da09fc27104ea2a541de8ab280c7056c327841f0842300c22b847b154e2acc030c0eb069e43ca02dc633155d01460288a7f028629940a48a5d01f6053c54d81511556018c09f8a430c9e193484981751fb21564294854b154a42cc551405180a207c45328141031a2972028c05b00c6193c53a80511536054c0a581451556297453285611e42424c55781c103ee15642b98a53154a015e25b856c80a329d40a38a5d029a2aac07a805700a20184328864f087a227c401879b00fe294c3328683152110f63a98ab300c60184326867e828f016c02b80511486194432781a503422ab4523807b0d2629940a380f915561e6c3dc908f087a))) (q (ReplayFast.packedGroup 6 0x156479340378ca2193c78640318c9e19342ae8436801b193c02b80371556115413a841d14ba02ac01b8aab0c9e015c22a841f0a5a2ab413a8a5d00022994326819914ea03e40d28a7f004e00340188aa4801b31c4271800c806300f402b8037155609d452e864f08aa107423d841f0a5a2ab40d28a7f004e0004532819914ea03e4018803f0ca214dc2d28a53148e01fc3ce87c31cc500f602b8037155609d452e864f08aa107423d841f0a5a2ab40d28a7f004e0004532819914ea03e432684ad08722a9429b84c514a62abc2ad8fac806f015c327803d14ba0174553806114fe058c0758037083a107c23d85290a6643cc2c78aad1ca2064c0d9403780ba2a9c0308a7f02c603ac023826d007a297422b844b00d62acc552880502c200dc3fd8a9b048e2a32030c05d154e0184013c001004e2992030c05d154e00c40008a65007e01440308a9b05ae2a543a980d515661c2c22b83c680c300f452e8057000229943278061155a14cc20f86031f920adc22b8aa506ca15645598e2915210186327805700c2291c033847b083a112c5528457156601745538491019e00f452e800114ca03cc0288a43231242c418c87f306620cec1578f55151a13c452987130a75019e067805d154e0004532803d14ba03cc018806708962a9429b8a531eaa133a030c05d154e00c4028819d1fe612742d28a75095a0184033844b154a14dc0598a5280cf0004532803f00a226447a28a9480c31bc452180d501922a54529871909860af202ec03d14ba015c3278453180610742998481155a291c0d4864914fd00f602b80310c9e01745598457083a00f453f8061153602ac0008a65007e014432682d7152a09f406a8067114a021e385867c80c300f453f864f00ae01745598457083a107c0af803100022994326827f016e2a540438aa701da106c239828915222a34137867f114a203201ec64f00ae01745598457083a06845238485007901760af80570062193c02e841d083e11ec0588aa7035a2a543a98a9b016e018453f40b784f6000453280d50b823dbc55680b5833229d2058c64f00ae0174043841c81572a9c043c48108fe291c0d78aac80bb057c328806508a6112c5538aa5035a2a5400e8a7f00d603ac40280370ff62a3412282b30d1900760008a65003a009e0e181cb039e29d45298209155d00760138a5301c202d400e402782be06b454a800114ca009c1bf8973153602ac54840278ca219340738a47004e2a442c98260804f009c262801c804f0c1c013826a80af00c40008a65109a211c424880b0f821fcc02b8a7f00ba019402f845508a6115c2258aab154e2acc552808714ba018c07080e714a6291c0e58e62810f0004532803f0ca2193c07991870f3607040e580770a3e294a031c00114ca1944326815f06fe25cc54d917d1521017602b8a7f108e1f644218031000229940318aab016e017452e815f010e035406b814701622a545538a9114ea0b5c21f8a9a810f00c4421806315560004532803f00a2019c04380cb1529021e0008a65007e0144421803100ce09b40318aab00ba29740af841b154e021c39a8a52810f018c555805d14ba057c42587bd108e214401880d9154a021c0728681148d0366327864d01d10176018884300ae29fc05b80631556211c3ec800114ca00fc02886510c9e03cc3cd805d00ce03640658a53152a01e452380e501c60b5454d40e9896210d2071c00114ca09cc4818a9105ba2a8202ec05714fe210c3eb884d10020004532805100ba035406780d7152a291c55382d70222173c54d8331155a091c24e801f151903660008a65016e00fc028806701962a5406c82e1154103660008a6520be0da416f8a90819709ec13e8a9b0ea62aca05bc00114ca00fc02881cb039a294c55082e1152a0354033827105d62a42031c05714fe210c3eb800114ca018c52e80f30a6231ba006c55d001902c60678195148d018e01888471086015c53f806314ea015c53f8199013718ec55640638fb20004532803f00a219443278583038603e425985590aba1e6c5578aa500fe01ec5298a4709aa3ec41098aa102562a4416f8e29152a2acc06a827d00cd015e423803100ae018c555853100862972031c84d101601ac42587bd1086211c018800114ca00fc02886510c9e018c55380b1018a03a406e80e300ce2a545298a47027e09ec13b809b00f22a4454d8a8d055e1e6c1ab80f314b902c60318aa702c62134405806b108e2144018800114ca193c3268087154a12bc0068435155e1564256800f1e15021e421884d0002299401f80510c9a248c1368067019a03645298a95175646cc559406382c62134405806b00ae14a44238851111a0004532864d01d6011c855826d0ab219fc0068ab300c62a92035c00114ca193422a845308ae112c5558aa715662a940b180eb00c725cc0b0803700b72a4454d826f1519015e42187d70002299402b8fdb14b9015e423803100870004532803f0ca2193c0d0818d148e29d403d80f90f35003e0008a65007e194432781f503fa29d452980f9029d000602d806b155e003c52e80fb00022a947ec8aab0c4600f60d28aac8003016c0078a5d1e4207dc52990930ab207040358aaf03e229d40008aa30c9e112c02b80c70d19003e02d81f114ea000455180310ca2193c07a804303ee294c01e807f0f36) (q (ReplayFast.packedGroup 6 0x34551802f004e29fc24a80eb0a0212b40108aab005a0004532801d14ba03cc015803f0ca2193c32681a9148e0094552843b10a61e7403d819314e9009600784c5004a2aba018c1c1005f193c328800114ca007452e80f3005600fc0108aab005a27743ed879d00ee0034551800f1486193401784ad08722a9426284c9097e2abc529802500fe291c53a84990a8a251c2c0819d0aa2092414f804a805f193c328800114ca007452e80f3005600fc3ce87cf00422aac0068aa3001e274c523862d00f22ab4529849521ad008600e800f005e00dc0188a53004200345518ac321ad00be01b803114a600bc5528021148e0034551800f000229940288a43211607cc045849514ea07f45568173155d00de007803114a603840178aa50002299400e8a5d0ca2193c32684ad099a2abc2af843b10b2216c40587e30e36273c0f38a7f1542058c175804722962a42018c02f154a0084523800114ca007452e80f30056003c01f86510c9e193406380790f461e744058853006212b401b843b007a10d401381291566019453f826302c603ac4b98a908063193c328800114ca007452e80f3005600fc0108a4700f21e743e18e63001e0004532802b003a29740798021148e00fc327865100f21e7c3de802714fe2b04845402f8042291c0008a65003a2974079802b001e0034551803f0ca2193c2039089155e00942218559005e294c03c81e50df900be018800d1546101c0108a47001e42245578025088615647e88aad00022994070850108f600bc0e081db083229d2018c021148e003c0068aa3080e422455780251486031406780d1018e140453f8a9514a6123c5b782db0e2900be00e8a5d0002299438d87db0c523af453f90a703e629d2012c00114ca007452e80f30056003c01f84ad0992294c063807903ca00da010c00114ca007452e80f3001a2a8c00780511486126407380210a5200c42ac89d3128e1c8c25686cd013e1b4c08980250f9a2acc428803d154a00bc32e403d8c9e1934228843480630084294800f01ce003455184990002299400e8a5d01e60144521864f0c9a274c4a38723095a1b3404f8113056e00943e6802710a229fc21d816304a62a92010c00f001a2a8c3958021004a12642a286d90cd2290c3918fb4804b003c0068aa30a8a0abc073801d14ba00045328657151a00943ff87d302220cec54d81650731009600e8a5d0ca2100c6368a9112622a6a00ec00d1546003c328803102be152c024801d148e126407380570e56011c546802520fe401c157899f048a3f0c031401d801a2a8c018854b02be003c0008a6500a2007454a82d701da106c239828900b62a6c5488a8d100a202c1b287fb0fc241ac2c783310ab20494078812e803b007402f800d154600c42a5802b001e0bf401e8ab308a22a947e88407215e2ab4844847b155e01743dc80430c5229fa02ec00f001a2a8c04c90c500f6294c0448a74807b0124018815f0ca200f43e4805d008e018c1468805151a1fec2aa403d803a017c0248031001e0004532880b00c603ac53f8027007a25c202ec00f01d629fc01380e11cc6294a01ec00f009200c4405806301c2294c0758a7f004e1f04731401d809200c4015800d1546003c0008a65007e0144327864d00ba2144401805b152a03443d7888d00c22acc03180eb14fe0074552803d086d0186024864d010d016e018815f001e0004532864d05ae03b420d84730512016a02ec049006200ac0008a65007e0144326889f0f4a033c0688a7f152a0ef433f8ab280930034551803102be003c136841b152a09f413b814b156500c6007800d154600045328aab005a0124523805d155a436c552844f0062069442d8a7f0fc6160c05a4049809200b4007800d154600045328581034206545528a7f14ea113c29f803080bb18ec02e8a7e80930034551854d155a05d40248a4700bb1a24016802b001e0004532803f1486194432780f900f61e743ed89dd0382076c0eb8aaf040e294a024c00d15461534556863b034229fa016c559005900be07384991e4e196426384bf059a0212016c00f001a2a8c000805d14c900ae007800d154600b4017802b14ba2a3452381a114fe015c55580490a9a026a02ec55b0aba2abc38f8aa480930034551800f005a29740178a8d0056291c02b80e70c9a0d247c88049203d015e073815f0a963e44023403d8ab21652007c00f028629fa007c00d1546015c5558aa70002299401f80510ca2193c0b1805d14ea03e40078a470056034c03d879d0f361f343dc803d14a60374023826d00c21eb452e844d214e3f3c5478aa4807b000453280f903ae00f2030c64f0ca20004532805d14ea03e40078a47005600fc03d879d100a2a9c069805715560144038826d0f5a018c22d8ab2801f003c0d08a5c801f06a4556800114ca017453a80f9154e014401680670a52044c3e6808f0ab201840d4800f1c3e150a047c00114ca00fc028865101f200b432785e100fe294c08987cd10a201dc32682b71f9607045579105217a01ae256843b1549019e0068aa303522ab402e80670812102c70085af13e1019e0068aa300ae2aac0d48aad0066017432684a12156023c3c08267142901863128aae80bb064c553863d1559015e3218aa6807b03340068aa30002299401f80510ca2193c3ce80370fb612b4258812d154a) (ReplayFast.packedGroup 6 0x1c11682af0562089c0b1818f02d20f541f380370442002c70f82bb069e3b4435a89e900ad01f6702839502a9002e1588a1d0326089c0c7803704fe002c6348c4718a62bac3ba82710266034415a81b316920f6c180812d102a31ac75e82090e42319a005c007056228740c98227031e05a41e5803704fe088409f8baf175a2b3c5058bb90266034415a8775036607ac3f48301081a37bc40b8815001601f4403884104be19e41d8413f845a42ac294806304da136a03dc29f00f5015e02b820f03ee1e5409f86e70fde07340a083a9029104fe4f38147075204fa158c22d02c625cc13f8756822b0ac41678114816735e45f78c611afa356c059833706ed0aee018805f042304a404f82110f3205d215bc1fb11710abe13f816307ce15043ab42ab8e0e21b2154c61d118a243a13fc163070609fa153c61b0f1a1acc85041138f2e1e640898950853f3724242847f15e50a765ad826e851f1aec88f4287861600f2142c30f017a0a9a0d9ce1f03661e5c185802e8023172c2a88351032e0042141c54f0e7e154c0d886d901fd08ae115827f845a011a13ecad707e616a213bc5cb077509d64bc875a84df0184135c7990f2e17ca075c4150c8e03ac68f42638ef63852130c74d09b9081e26b8756830f14342f18186804f006c320802683eb01d41ff41db859206da0e8d083037d06968498bb10aa1068e2e8866a83431cfc81f8f290cbd06361ec88aa814302841a5412b8062178c51b4007845a001a089c11302e901ee6478919190d001e0d1800700b7011403540078346063479b83db044e06340d280070492150c8554007844e06340d281a107d600dc462861d000e016c6cb8b2f1986369415a807b0256408c1368062800f1874462818d034a068462b85951afa32ec54c8d8b1b062c9c6308775090a07d40038f99094a2e3c85582ef02461b44024405b8c3a231462b859504f6016c5988cc518f2098403d8365081a35a44dc82b080b709ec462861d0b2a016c5808cdd199a034415a84852041016e30e88c518ae098c57b8b390eea081c15782b113722c7c1b2805b03b605bc0e842078eea315c462861d15ee1654095812300c609ac2a48207041d09ae02f804906ca0b3c58f828d125d098e15a807b081909865988cc51b62365c6be8da718f2034424290a7028a2afc3de425394021e540a1424991ea42aa0f2c38100d500660f28018848f1654064402b819e0bc4015873e848b054419188b88487183c30480828087381c021409f9c0e027a024ce07009108e67038660805b381c01640619c0e018202ece0700b9017e703805e80af381c02b405b9c0e016a018ce07006108de70385f6845f381c34542299c0e1a12109ce0709bd084670384d0841f381c1a941319c0e04c2103ce0705fd081670382428403381c1e241fd9c0e08ba0fdce0712c1026e703809a83f3381c4ca41f79c0e262a0face0712bd07ce703905483e3381c4c341e19c0e24da0edce071389074670389d0839b381c4f141c39c0e26f20d9ce071305069e70389da82ef381c4ae41759c0e28ba0b9ce0713dd05967038a3e82c3381c51541599c0e283a0abce07142505567038a4082a7381c4d341519c0e27aa0a7ce07147105367038a348297381c49d41499c0e26da0a3ce071375050e70389fe8283381c4ce413f9c0e268209dce07134504d67038a1e80d301a415581e1074a11d423b832d005104be3b5852310e902d605a8334825b381c2f785e9145d04ae70389f11f322662092c58b008e011439341159c0e012422c89868227381c4c1812913b5044645d89de821b18843838d2e820b18147d34103915236f469040fb88e21bfc15440f98d8e021c50040f58bca22f2079c2fd07de0aea078c64d231d035e3b180d681db3a5462b81b681c7038c75140e99c3239f2043c5cb010d038e2fa87510ebe0bb43b880d681bf01b482940dd82463dd4114855681b305dc83b40d786460f3428791190b3a143c35140d5808a0ffa064c1970191034e1d480012261033e35884a2819b022400ec01d1ce1032e14389228193066404140c58a161b6c218858710d102de14e9026816b351c6a2833f1b2900ce1468032816709ec1398d5a816312ac80340ab97ae292c59d81cf01bd027e25e8a2c813745c48c68a02811f0c441ff408b879e19b2044c4290dae39c47f884a8810f11ac236858d0b9102160cf82d880ff1dac31c40778eca11ba038c3cd0e5901ae1fc803707f5019e11b859680cb3424616836519e5018e2c6804680bb06d45ee81be80af015c02e4061894e26fa02fc9611d45015e3b78057075e0eac4c6405d931e27141d489aa80b725644ab83ad1299015e1bc89a880a3381c1888031806217c2024c98b0f2a1e5c3a440438f2e1e6451f403d8062381c70f85f0806f0fd43ac83bd0ead00c63ca8797005f381c4bf402d8f2e199a015c1052081009e1b18d6f06c631fc1b28d9c804b00d47b6400783ae001a010c5292155007627c8046801f1b5c214903708ce174c2548e8101ce011c2c69164801b1c047a74001801e007452e8021155600b4017802714fe0034556852f0002291c0c7808f14e900060108aab003a29740068aad0a5e003c017802714fe03ac018802d00022994079802b007e0144328864f0c9a18b42f087cd00ee01e44288a530a3e01ac061400d801e)))) (q (q (ReplayFast.packedGroup 6 0x176200dc0b30035007e032801f07ca00dc03c81b5122e0142032c037003e0f9403c81b50dba014600f83e5006e01e40da82e1037e0454188805107b60fa439c85a104de187409f85591dda0a2416e805d08f63c2420d80650c922e5a032cbd1161a2dd46168065218a3abc3554079822a01441f280371e42039401b83db02660b8408a805107ca3c8439c8079025602c407880c881630a2407e8f2901922da40584079806e045402883e51e420b840cc8b9b0c8200dc1f4811500a20f9479082e10b5609e40cc8b9b0266007c18883db161a2dd4616814500f21ef4417821106f501e603c80c7211e091c68841339e42045402883e507d200dc77680e5210606640af828a8257339c5c281cb18810396170827c803f045402883e5006e0b8400f81951e4209f200fc13306220f6c13782e101ca045402883e5006e04ac14482c508f208d400f849707aa0b8c36b8f5904fa175439c412b85c20f941f4803707da04fc8bc812b02820cec59f81c5178505065c281c5196504fe1f685ab22ea0cec1db81cb170904ce1f4875882572e4465f411586120c441ed83d5009103de11e818507be0ab2028c3db00a1008e0ad8ec50a7a008c23c40f182be01b2068c7990f2e05d2019c03300d502d62e98088811f00940f24085888a15fa02dc3b500b501be13380451dde011a033ce1f007e0ed40358067045a0112033c3b500d60e140e4405789360bba019c3ff002b00dc1f283ef1c3e02140e083b5011e00fc00a401b805a27b200ac30d1c3e00dc1f283ef011e0efc13783c1006602140e080b5002a01d4033806f099613047fa84ed00360e4402b8f2110be270c323819f03b9015e02b85968037056c0af801b10bd019e42780d102b6165c0cf806681a3190431e8d1a8037165c0cf86410371005604281c100660fbc00d80b50029006e1da80850382387c01983ef07ca00dc04782df007e006c01a875d0522213c20d84cd20e1006e0e0808f00be00fc31084cd01a22c14324801a81a33c7c42740b58afa2da2059c7970f2a054200acb51002902761df81c280fb19c403e40998f2e04ea042c311010a1e5c70f83c10f2a04ec01985db07de0e9c1da8151056e022c3388e04810b00f404283ef0ce102161df80851c3e0f044d281550ebe3814019803704de1d0c1da89ed052e0c8404c8a370c1218340bd8a2d142203d40108e650b96111c172409982aa1d0c36485b91f0623542bb8a110c26098451640859c3e00cc1f782fd074e021402187990782054c1da83bf02e609bc3b28297064202640a7857d06421e640a982970eca1b843268175013a176402086d503f90276287874d0c9a16d43a2874701e21edc40785d710de0ae436b877d0a6902663cc85db0c1218340bd817502ae1ed422f90a10bb21d1407a40858d821b141e081528083021c007861880670f943c783110066010404283e5006e3d6408183b5007d0216019804107ca00dc01881c700b300c402f82bb00b230e4219812d0f32027a02cc6410c6a067c64a403387de0f9401b8059043a086418882df0066017a02cc041006e01645d8808480b30f9401b821b00b2056c0498311018201ba02cc03707ca0fbc0fa4057832e059a020c3ef0af900ce0cf8026801739548368f4f0125002601a8002800f0834095400382c609fc1168003069e1d5a001c1630b1e002c1168003044e00240c88277118a06ac003827f0a860efc1da80470eae0a34019803f863600c402f83cd005900ce132826e801300240c8800b84fe000c0354009a156000c11382a680070f6c00482270016000c12488c480170024113861d04ee42aa001c22d02c6011c001827f0012330c01b8d79000e2fdc1f38d97044e1e0c2948f5918d63f6c3e987bf1dee2cbc0d485390065000e18582270012058c2c78277118a1874116804704da001c15783d507ce00dc13f826f006606a42a385d31466141c20b811505020a3400582531f36017c277800301660dd431f4033800e00240b1858f002e00cc4a3800f1fe100ce13f8163045a163c103800703b2002400b82af04de089c13b88c50c3a011c1f3803f1c0a41ec020828100660aec5ed4041816a18f42cd403f800e08b4157826f044e231430e83e7006e09fc1548033053a1c3c2cd402194421e5409a400b9c3e0aa42e58e1f07760aa2004c2b1143a064c113818f02d20f541f383cb045a001c01b827f0442002c00083e3004231546328c7718922ecc5768a6700b228242b5804101a21eb43798e4b0f9e20c41af836701ee0df419e88bf0fd620e41c7803f001201e47e381eb0b8605da01fcaed01a2010402c87b10f7a026423d87050a0e1c0450c402180160ac40c9816302d20f9c1168007006e09fc01f8d7517e62bf46af80d104e200847ed87e50fa61efc2c78047040e07646c8844d08a2364c6cc8465051a141c02b8d42807f09fc01b800707ce0ac40058a1d0ad600fc6ab8eff17d609cc1bd882d0f9e027201fc00707ce2874005856b02c609fc0c78193056208b413d803f06f60d945f38b1d2172034469d80210fca163c023828d040e35ac0ec84511acd00fe00383e7031e064c005882d0f9e00fc56e809d80423f6a01fc82d0f9e3af4418803f07ce08b4003827f02c61bcc2c780470a523f6c10381d917f211342288bfb18021194146850717be015e23d809c8017) (q (ReplayFast.packedGroup 6 0x23a034c04d145a00f41eb832507660402026c03d009a05e44f6404d803e26942e18741075a28c4469801f0e82142c1df800100ee276201ec01d1c3e029c026803d00d2007c2e1874113b23dc403e89a5145a0e048a78f6d045a0492053c04d003a00f40348e1f003e170c3a0810f13b23dc44d2804f877e0e047c6404d803a387c03489bf070e0c6c00e8e1f003e170c034803d009e28dc19083ab128624fc3a087a7011a219c43b89a51012280436385c7009a3de446a816902d605b434f829910c2029c5168df5142208ec2f69025097638342ff84051ffa1c92053c03d0cea3a8a051c023080101a6034805b876a025c1c283d500b608b40e4409780d61d64393802308d102260118bd280fb19d44388f9c80d3387c00d404f82de16f41d583210d321a5c1c9883f07b9011e1da80f680630efc0f2401d8f2a007a007c01d001e174c6f9824f0146405a007cea5001e013c6f9828d003a10a401886b30ba6155c03180a7094a411407082248063003c05a401d8062119c6f98ea5051a174c08f801c8063011c08c8df3049e00c2023cdf31d4a0a3402782330852174c08f8089008e029c25281ad01c20a3a027c5d31be60944752828d08521b5c03490170aae146c0278e710952039c03140699be60944752828d0236048402780cc8063013c2e980a90111007e018801f016600be2c48f10803f007c0a6807d02a202bc017816f00d204d40988097113902ce057802f003e053403e81510286222404bc0970796007c0a68e67017e0f6c0aa40b18b1214548348f2501fe06bc16940af87b2025e03e8151003e05340188f5702aa025c017816f07a21a7405f81351cce162444481430a4e174c11682d905ee13e430f40978062023c0e18f5702aa01f400f814d044e22e410182fb026a1624081884f0722184c27f85050ba603ac6dd407d9c3e0ed472e802f00d2007c0a6803102aa01f405f8e6711720f5471f8f372072070c0b4817d03020bec2cc813502861624161407d87a622e2034c01f029a01a401781f30bbe055430b815880d3007c0a680310bf217ec0598154803f007c0588154803f007c03e85ef005d007e00f80690b4e16840b480b102aa00c430281590dd601f4017851d0ed63a8c1e98e1b11c6237c430886b1bde025c0a889330cf204ec34c88090286409421680af106a16244fd40af82860c241028e0d012a1bdc4ea4097830a01a600f807d012e08a41ea8068812f02c40aa8031003e18140ac86eb00fa00bc7518e1b11be37bc471886102a20f4406389330cf204ec34c86a505360c2406480af01ca050c27f8213196e0c0c40a8ebd012e383424485b3040a104c8ab40e58c0a0e7a064c8e310d602c40aa8031003e18140ac86eb00fa12ec1cf8142818f02c40aa8031003e18140ac86eb00fa00bc7518e1b11ca1ea44708ebf11c621ac3a5824502a20f4428e8f47028612ec05681c503ae0dbc1b6825b06e2031c35d86b308ee0a3c0118e8a818f00c400f860502b214747a38213016201f46fc85b32036192a00fc0b102aa01f401780310a3a031c0ac86eb1d461d2c1e98e1b11c623844358ebf019216c435d86b308d60f240a1821319ae12ec6dc80ad03ae007c1ea82f5048a44ea064c0b102aa031c0ac86eb00fa00bc7518e1b11c621ac018851d221a05fc0a19025085a38f46f540c7816205540188f7b1c1201f401780c702a20f441ca88df1bde37d40b484710ed63a8c49983970275031e1dc8030816718440ac40b1806202763038ed480fb00c40bd878b0062182403e851d1f5e05646f4814309d213fc0aa818904060f646dc407d8062440c018851d02aa17ac7d78158806300c445c406f8eca143c0744031806201bc72e802e8063058403e815502a20f3c0188143059605342f3806f005e02c447188e110d602cc0ac86eb0426118404e40b390f2179c3a89163026a38542168de4816305ec0aa8151079e449c0ac860d0182089c6f3409d8db602c425c403180fa05540a8806f005e05842f380b3026a161c018814d013a0b1c0ac409d8a160f3c3a8912711c221e40b886771c1100c60a88155079e0bec11381c3013a0e040188bd2816705540a883cf22c2053479f8e0906d6003c0ac40918d0e3cc47b3821f1e4e08cc32f407d80de0f84017406f80de387c0aa406f80de0f4c0b086010f0a0704059809111c20e0403e409190f20242059c0b300de1e140e080798702145c2e58123077e0d441d0811703060c9c009406f87a605843008785025207043a881e10296070c18f80c7026a01bc704822f072a238446f8ebf10f237bc1b68e8906ea0dcc12e80b30a2e3a340a88079002205a42c286790fde0f0c2b2829b04461444289842f1bad01be0b080b31392070c063813511660c7c1e9825b1d123afc470912702b211c403782852082042485040c7863e0f4c30087610ea2142c3a28eb51c12272412d8e8910423afc8ae88e10d363d8a059c161029a1c440a883d30c021e1409481c107aa0ed47b5861d190102c62168f311c1102460178ea3026a19d40b0407982c200bc33a8277026901964e5818a806301ac011c311003f0f641ed80310612007c1f283e9006e0c3c18683d505c2019403c835d1bfa3db4011865504a21cec39e832900c6077c1a6804f012208da03cc01f023a01d2032c8f9003f0f6400f40518f2e) (ReplayFast.packedGroup 6 0x5d4006812d034e05cc1e681c10ea20c8c057803b0be600442c2807d029e026c44480d7060a221419c8ede8023387c01d85f302ea003409681a7025205cc1e68751064602bc0258f6906da096c1b8803102ea04b40d3817303821dac13b85cb0a2e004488e816902fe060c0018027229e017c011815300b2065c14b8621106e1bfc05682f5054a004a025c03b0be604b40ba81a702520f340e087511042209c4418def10fa22247c78563029e054c28482770b9600441e081a50b1a000c02f806d0ea601144a880e7016d00c60a7809b01ae0ce4182400d80960a1c70f8175006205ec0b98765015e01542ec800d034e1d440ab82390bca1a840b28f31085a098c81240559c3e012c1438175006205ec05781730eca00ec2e588f514d242842ed81570d661a8404881648097387c0ba8031050e05ec0578173052e054c0068055214211dc35986ad11ea172c8548157052a13cc10f81650892068c8c1843104b619ec667900503fe400c32d838b0096152c0ed8da880ab055c0d381750ea21764034821f02c900c614380af09e6387c0b986c3029e026c2ee8f030a1e2324443886b00621a7c14b815300aa12ec799815680631b0c23184f31e06221c43084870826221443c85dd034e1d4401886bf0c9a059479880bb0d0e13f4216865f0d5238547b385d9007608ca018c6c308c613cc781888710c2121c20986e10472059479983d900620a8c40940af9c3e07f400340a9921e461431040a78d721ac406782f30ad202e4065407980f21e640a940a383f604a406840a189e208fa03cc79300f1027e6ad8d7918c20d940fd409d84ae120c0e7807a811b0a9411f828f1f51006600c808c813307ec38786f8811f198c08640778bb6231489282aa803301dc00c8b4d03a630ba046c2151b8e078a044c1c704320a1a02bc0e100ae006a03bc01903aa07a45a2400d81821bfc306903d1f5e11c472f8077001a149409c821680fb145c008404b89ee012c08c84270a9d002e380800a80f31c0404c40598e02016201fc701007d019e3808066800f0c2c00340778e0243ca030c7010791013e3808106808f1c047f8403d873a001a010cecf000d007e38081f0803b1bc4003401b8e02141a003ce1f003e006c00e85b9000d007601e8021003e011c00e83ad075601e40308123009d011e00f8773007a008402381c1003601dc0448061075e01e41508e6f1d46094c18f808d00fa1abc09e809f057629bc493408d803e022403083af00f20a843ba8077007a008402381c100361644046861d027a0aec64a408d8eda14542c488350d5e3bb4394857f02ba011430f84c500da08b426a80ee811300f4463802080d317940624025804a01a200cc1e7003101f61ef8046803b00744f64079803a2692007c5750891001e00e800f007a2884023801b003e001c28a809d1dda1624751826f06e2149c3a1831f096a01e41168777021e104c46a88cd1fd621844408e11140216fc27284e702220ed46894007808e070400d8591000e0074007803d1442007c516861d00fa1ddc74e88cd04a6220470885d309ca36c41da89ec80fb0074023801b003e01f407189ec801f007400f86c7001d01f601e801d1442007c3a188c7137d01de02385e3003501ae21681270add012636b82510141011e023804900ed018e1df805f814601aa024c03d003e089c30a802107b2145404e8589230a3bb402f826f06e20e0c1c2831f1cba3e4c024806300f2109403a802b01720bc481d818d1c9100ae2b4802b0afd01e67928eeb0b660c5a023c04700ef007c3ca8e1f1301018e03e801e808f0f8400f801b0b7216442db809f0f2a143c0238ded21ca05e44d2805f063a26fc3a8840e808f089c01e8021003e1e5400d83d91f26011c4df80490e863a74007c03d1442003c500404787020efc091835d229a111c27a80dc8037023c03180470035018e047801b00c600f4295896e80c7397400d404d830a09da00dce1f003601dc751804d0636023c044801f003a09dc0b480631eb60eac03c89be80c73a8c044804d011e01dc00f831b003a28b44c0827702d217a4094875101f20c8c41c883d1d323afc43c87ed11b20db40f6837104421904323914f00f2158c0fb86b6809b00f41f0802100c601340474063811e05ec75189ad07c2018c03b916322c223d485085db08be1acc00d801f103202243af801d145a26fc5008a11134a17143a1808d14620f2c46a847d012228f2031c22707c2023c01e83c1004205ec87a85cb11ea428412191350376036435686bb08ea163408c80a501be0b44014824b00c5023e00f87951c3e28da044ce1f0112007451b40898112390c047409d87023bb2047c09d00ed022604e803d00420224302851d0b121d542e585511e5a3c842b34089811237d436e915a811316248ad8f2108821d5203ec00f103101de01e8020809b0efc2e58123226900f601e83e1003e1e5401e804d1cba27b2026c077119a3844469881b11aa204402689bf0642007c1d5803d044e1d0429483d91f2600cc4d2837107061b2414b8343068a276444a8241021e05a480480f31c0a0634326874f21b228441958a2d09c228dc22f805280ef007c02689bf0756170c3a08a310b8e26944048a00809b0e0402686df007901a6044808e809b007c2e18741134a013451689d900d227b4191808d0796))) (q (q (ReplayFast.packedGroup 6 0x7600685cd08d606f407d801c804f104465740259c3e0102010ce1f0259007e70f81f6803b387c6fc401b9c3e176200cce1f034d005e70f8174802b387c0b940139c3e0592008ce1f02ad003e70f8152801b387c0a7400b9c3e17ca004ce1f0006020a002c3bf04a20c9c1ac40039eb2000c0068ac900be0efc00580051c3e0a1c0078089057e008c0048c5d05f23ec43878423091a06dc02b808e801f000c0068ac900be0efc1da914f0016001470f8287032e066c54380330046002417c800f074608c42d18a55015613ec10582b30676007a007ce171e0d0026006800500060022006c00d0016001470f82870ea623147ac8e1f01463264385870918c20b5c648400d807614a400580050006387c143914f00be0ed47ac800d00320afc2d18023032e2a1c52a80ab09f60d6c462820a801b3d6400580051c3e0a1c2c688c5000600cc02f80151c3e0bac04f80a30e16026464c86910071002e31380058006387c14380111592385c006800500be00cc00a800b0c423d6454e84cb00360c4c2c785cd093e057c00b400b8006003400282871eb20afa002c0111eb200345648003229e003c28c8503085602bc7f0804f001616cc0088ac90006453c006850303f2017c00a8e1f050e31743878005011d003e0018011159200cc02f8015077e453c006876b1c3e0a1c31084d309b218c47ac8b2b091a003c2d985cd03f200160018ac900660f2c02f83bf076a453c70f807904d600b414b8f79000a0142007c76b06a2005c39e85250a4602047f0802905d60ba4050400d8022385c56480031c3e0a1c83c8183001e030c238805f006600540cd819f05d20bac75980130c62003470f8c270ca602bc051807a802743ec173873d0eae195411f400f80222b2400180631c3e06140088ac90006017c0cf817f002a003c1d3914f200e41e40b4876b050e1cfc0978509021606f42d180ab04d201e4135802d03f6010c199833d1e921d9487f40118ed6000c70f803b009a145c2e5827702fe00443a9873f00be005400780ad0a2e172c70f827700221d4c001805f0ed600cc1e583a7009a1cfc18e816900ee0a1c05181ef0fd237bc1c7802c8023387c13b817f0ed6172c28b8077009a00ec22380110706011439f800f0c6e02f40544011888e000c1ff84471c3e09dc0c1817f0a2e013401d801100c2019431084cb0c622fc44594011888e3d6470f8112801f2fc48209091065e1bfc310808c801b028c4a8400980122b2402f83b5074e453c70f82870b0a231433881fb01a200b403c80a300861d4414b8e97011620e450d8de280170a1c04e815b01d900160018ac9000a0ed402f4005800a002600e803c800b2b240028e1f050e0f2c238876b00061bfc3cb800102ea05cc0d38f1d0cea054c43b82971bde0e341d3805e800b18348768faf07ae148c21580210f2e000600680af1c3e003c0058009102205cc3618005004a162402f820107061d4c013815303ee0a5c00080110e061c2c35f82b9029e0904097842b0cbd00462c48db3156a004c4bc4009801209fc04b400b801608b41f88045012d002e00788611c3e02bc27981730d8600347b6800b029e026c231848b090e0254209801100be0e14015897903a206ea015c3850be605cc8c2802b02a61b6403680b08057034c370868702c9004604d814f015e069c1e0815300e20a1c0188979036241a2005cf6d0eb21d54097807f157614747d78df50c0a002c082400f9c3e05cc4128887001e0e9c0068011004a017c0fb8027005614548c2804b0ed600fc2e5807f050637dc55e404b874e017c0d380250be60c841b880af029e026c444828700960a4c04980a5062a42a41678341049e04da025c889050e1d942ed86131d2237ec0ab872f0e660e2c1c4836d00d613aa018d18b05b2184c854402b9c3e003c1d3800d0022009402f81f7004e221c05785d90056053c4bc85bb0bb60b62015ce1f001a004401285f30bb21d14100800f074e017c0fb802702e60c841b8881d007e00ac0188df72152462a01fce1f001e00340088025061207da018c0af09e61d943618095033a37d40ab823921521184706809307ee217443185db0c120e2c43282870d4e12ec0e28a8480570b3c5b9824100a60d1c08781b500ba002c7d340278706162424b8753014a1d6c13a876b0027147456381a08023003444888871c3e02bc27981730442089c1438889029e44440ab85ed002216142c482010c9500460578e1f001a05cc4438227050e22240a79111215200dc00783a709e63db40fb809707d600fc6da8415035202da007ce1f02e602bc00885d9001e003444385891dda46141c28013050e2224293814f045a172c1454013844e0f6468981ad07f9003e70f81730022176401d85f310760f0400a81531f1e3d241e5816900ce089c019800d070a00147ea8515230a42a4053802b01261a1c0074011910e20ec70f817300220efc1e085f302a63e3c7a483cb02d2019c113800d000a3f540ab90a91d0e024c304814e8023004404b8287070a089c1ec807507f9004641d881d1c3e05cc0d383231d2e025c14a829706e20e040a983090be61b643a2910105a1003670f8173034e0c8c05784f302ea1d4400683cd025204b400882010bb2161c33a887710fe21e46f78829111e0db432583710442453c02f8153074e0a5c74b40119c3e) (ReplayFast.packedGroup 4 0x5c6f4860b001900663cc879700b6000400486d7000619743488df320120632004c7970f32016c00080031be6006c002800b0e8a00541908809003e4024009864d0dae197433d800f052e1d941438009002e1d343a3849300de20e4008800d1e921bfc0b4831280130a1c02d87990f2e0004404800500161b5c001865d0d2237cc804801b206a003c00a859f001a14747c3916d0e3a02143a9803508d100163cc879700b6000436b80030cba1a4411580da80071e643cb805b002a0004404800f052e1b5c001800b00760e041df8117000a095400d914d04560a1c00c8187001a17341738049001218146f5804706aa06fa001c7990f2e016c0008809066208cc4e48013003a3ca412c802b050e1e643cb805b000220240078015000637ac006859f005e006a001c28700521e643cb805b0002005400b8003004200b400d80870ba600940068a8702de009a016c7990f2e016c00a80011012003c1d48321052e1d9436b874512ea03d4006915f002100ae3cc879700b600044048331005208cc1ec839b0172035200ec02900e60e0c00e83d903e9007614387970f32016c00086911d4a006c1268809066242d400a800f07520c8414b86d712ea0072014c7990f2e016c0008809066242d400786d7002a089c11582870d220934752801b0b3e)) (q (ReplayFast.packedGroup 1 0xcc1c2807480031e643cb805b002a1d9400086d71012003c3628297000637cc32e801b201219ec009864d0dc2001400583210e8a002400c80110926) (ReplayFast.packedGroup 0 0x1c00080370046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24273 : (runProg 6 (evenMask 217) (s24273,get4 s24273 0) p24273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 29] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h91 h96 h100 h112 h114 h122 h123 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s24273 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z742,Z5704,Z742,Z742⟩,⟨(R (R u96 Z1658 96) u128 128),Z7135,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,Z2420⟩,⟨⟨(R u65 Z202 65),Z3733,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z999 68),Z6320,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1937,Z7262,Z1937,Z1937⟩,(R Z2691 u60 60)⟩,⟨⟨(R u65 Z422 65),Z4312,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1203 u23 23) u32 32),Z6776,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R (R Z2078 u100 100) u112 112),Z7428,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z2859⟩,⟨⟨(R u78 Z633 78),Z5053,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u124 (R u96 Z1433 96) 124),Z6943,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨(R Z2240 u123 123),Z7661,(R Z2240 u123 123),(R Z2240 u123 123)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3574,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z758,Z5785,Z758,Z758⟩,⟨(R Z1737 u50 50),Z7185,(R Z1737 u50 50),(R Z1737 u50 50)⟩,(R Z2452 u112 112)⟩,⟨⟨(R u78 Z263 78),Z3794,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u117 Z1058 117),Z6533,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1969,Z7296,Z1969,Z1969⟩,(R u53 Z2731 53)⟩,⟨⟨Z482,Z4584,Z482,Z482⟩,⟨(R u57 Z1242 57),Z6821,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z7458,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2908⟩,⟨⟨(R u78 Z689 78),Z5185,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1497,Z7005,Z1497,Z1497⟩,⟨Z2325,Z7719,Z2325,Z2325⟩,Z3323⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3599,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z864,Z5871,Z864,Z864⟩,⟨Z1808,Z7205,Z1808,Z1808⟩,(R u64 (R u48 Z2470 48) 64)⟩,⟨⟨(R u87 Z327 87),Z3839,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨Z1108,Z6664,Z1108,Z1108⟩,⟨Z2005,Z7347,Z2005,Z2005⟩,(R u53 Z2755 53)⟩,⟨⟨(R u4 Z548 4),Z4718,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1307,Z6898,Z1307,Z1307⟩,⟨Z2167,Z7509,Z2167,Z2167⟩,(R u57 Z2952 57)⟩,⟨⟨Z705,Z5417,Z705,Z705⟩,⟨(R u96 (R u78 Z1540 78) 96),Z7056,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u48 Z2359 48),Z7792,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3382⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3675,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z940 u23 23),Z6160,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u53 Z1874 53),Z7235,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩,⟨⟨(R u68 Z367 68),Z3883,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u87 Z1163 87),Z6742,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2027,Z7398,Z2027,Z2027⟩,(R u53 Z2807 53)⟩,⟨⟨(R u68 Z589 68),Z5001,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1346,Z6923,Z1346,Z1346⟩,⟨Z2210,Z7582,Z2210,Z2210⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z721,Z5540,Z721,Z721⟩,⟨(R u87 Z1599 87),Z7089,(R u87 Z1599 87),(R u87 Z1599 87)⟩,(R u48 Z2404 48),Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3503,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z746,Z5724,Z746,Z746⟩,⟨(R u65 Z1692 65),Z7159,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2440⟩,⟨⟨(R u65 Z212 65),Z3739,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u68 Z1008 68),Z6336,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1947,Z7272,Z1947,Z1947⟩,(R u124 Z2697 124)⟩,⟨⟨(R u65 Z430 65),Z4407,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u87 Z1210 87) 96),Z6781,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2083,Z7434,Z2083,Z2083⟩,(R u64 Z2876 64)⟩,⟨⟨Z641,Z5086,Z641,Z641⟩,⟨Z1450,Z6973,Z1450,Z1450⟩,⟨(R u124 Z2271 124),Z7676,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3257⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3579,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u96 Z792 96),Z5810,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u114 Z1755 114),Z7190,(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u48 Z2458 48)⟩,⟨⟨(R u78 Z274 78),Z3801,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z6548,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1975,Z7301,Z1975,Z1975⟩,(R u117 Z2737 117)⟩,⟨⟨Z512,Z4636,Z512,Z512⟩,⟨(R u121 Z1271 121),Z6827,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2136,Z7470,Z2136,Z2136⟩,(R u57 Z2917 57)⟩,⟨⟨(R u78 Z693 78),(R Z5313 u91 91),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1505,Z7034,Z1505,Z1505⟩,⟨Z2342,Z7748,Z2342,Z2342⟩,Z3337⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3633,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z890 u50 50),Z6016,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R Z1816 u100 100),Z7217,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u64 (R u48 Z2474 48) 64)⟩,⟨⟨(R u4 Z339 4),Z3866,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1119,Z6719,Z1119,Z1119⟩,⟨Z2010,Z7367,Z2010,Z2010⟩,(R u53 Z2762 53)⟩,⟨⟨(R u4 Z557 4),Z4732,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1313,Z6906,Z1313,Z1313⟩,⟨Z2175,Z7528,Z2175,Z2175⟩,(R u57 Z3011 57)⟩,⟨⟨Z709,(R Z5462 u91 91),Z709,Z709⟩,⟨(R u78 Z1546 78),Z7068,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2379,Z7827,Z2379,Z2379⟩,Z3388⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3683,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z956 87),Z6196,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u117 Z1903 117),Z7244,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2635⟩,⟨⟨(R u68 Z377 68),Z3959,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u87 Z1169 87),Z6752,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u48 Z2032 48),Z7402,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u53 Z2818 53)⟩,⟨⟨Z599,Z5010,Z599,Z599⟩,⟨Z1358,Z6928,Z1358,Z1358⟩,⟨Z2216,Z7594,Z2216,Z2216⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z725,Z5580,Z725,Z725⟩,⟨(R u96 Z1637 96),Z7107,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u48 Z2408 48),Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z750,Z5749,Z750,Z750⟩,⟨(R Z1706 u113 113),Z7174,(R Z1706 u113 113),(R Z1706 u113 113)⟩,Z2444⟩,⟨⟨(R u65 Z219 65),Z3761,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u68 Z1015 68),Z6409,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1952,Z7280,Z1952,Z1952⟩,(R u124 (R u114 Z2707 114) 124)⟩,⟨⟨(R Z461 u14 14),Z4508,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u96 (R u87 Z1217 87) 96),Z6786,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨(R u57 Z2097 57),Z7445,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z2882⟩,⟨⟨(R u78 Z681 78),Z5114,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1471,Z6982,Z1471,Z1471⟩,⟨Z2295,Z7690,Z2295,Z2295⟩,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3585,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u1 Z814 1),Z5830,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,Z7194,Z1782,Z1782⟩,(R u64 (R u48 Z2462 48) 64)⟩,⟨⟨(R Z302 u23 23),Z3808,(R Z302 u23 23),(R Z302 u23 23)⟩,⟨Z1087,Z6560,Z1087,Z1087⟩,⟨Z1984,Z7305,Z1984,Z1984⟩,(R u117 Z2743 117)⟩,⟨⟨Z518,Z4704,Z518,Z518⟩,⟨Z1288,Z6845,Z1288,Z1288⟩,⟨Z2151,Z7477,Z2151,Z2151⟩,(R u57 Z2922 57)⟩,⟨⟨(R u78 Z697 78),Z5361,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R (R Z1524 u14 14) u32 32),Z7042,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2347,Z7763,Z2347,Z2347⟩,Z3353⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3642,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u114 Z899 114),Z6044,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u4 Z1828 4),Z7224,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 (R u53 Z2525 53) 57)⟩,⟨⟨(R u4 Z346 4),Z3875,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1124,Z6732,Z1124,Z1124⟩,⟨Z2016,Z7380,Z2016,Z2016⟩,(R u117 Z2782 117)⟩,⟨⟨(R u4 Z564 4),Z4919,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1319,Z6910,Z1319,Z1319⟩,⟨(R Z2185 u122 122),Z7554,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u57 Z3015 57)⟩,⟨⟨Z713,(R Z5486 u91 91),Z713,Z713⟩,⟨Z1569,Z7072,Z1569,Z1569⟩,⟨Z2391,Z7838,Z2391,Z2391⟩,Z3415⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3708,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z976 4),Z6224,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1911 117),Z7250,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2658⟩,⟨⟨Z387,Z4116,Z387,Z387⟩,⟨(R u87 Z1176 87),Z6757,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2042,Z7412,Z2042,Z2042⟩,(R u117 Z2835 117)⟩,⟨⟨(R Z620 u14 14),Z5019,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1394,Z6934,Z1394,Z1394⟩,⟨Z2222,Z7619,Z2222,Z2222⟩,(R u64 Z3170 64)⟩,⟨⟨Z732,Z5664,Z732,Z732⟩,⟨(R u96 Z1644 96),Z7116,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2412,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3548,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z754,Z5766,Z754,Z754⟩,⟨Z1723,Z7180,Z1723,Z1723⟩,(R Z2448 u112 112)⟩,⟨⟨(R Z250 u14 14),Z3787,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u53 Z1041 53),Z6484,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1963,Z7290,Z1963,Z1963⟩,(R u53 Z2725 53)⟩,⟨⟨(R u78 Z473 78),Z4548,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u96 Z1226 96),Z6791,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2117 121),Z7450,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2901⟩,⟨⟨(R u78 Z685 78),Z5149,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1484,Z6996,Z1484,Z1484⟩,⟨Z2319,Z7695,Z2319,Z2319⟩,(R u64 (R u48 Z3278 48) 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3593,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u65 Z849 65),Z5837,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,Z7199,Z1790,Z1790⟩,(R u64 (R u48 Z2466 48) 64)⟩,⟨⟨(R u87 Z315 87),Z3830,(R u87 Z315 87),(R u87 Z315 87)⟩,⟨Z1098,Z6620,Z1098,Z1098⟩,⟨Z1998,Z7339,Z1998,Z1998⟩,(R u117 Z2750 117)⟩,⟨⟨(R Z543 u91 91),Z4714,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1301,Z6878,Z1301,Z1301⟩,⟨Z2161,Z7486,Z2161,Z2161⟩,(R u121 Z2940 121)⟩,⟨⟨(R u78 Z701 78),Z5389,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u78 Z1534 78),Z7049,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u48 Z2351 48),Z7784,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3372⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3649,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z911,Z6092,Z911,Z911⟩,⟨(R u4 Z1836 4),Z7230,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u114 Z2605 114)⟩,⟨⟨(R u4 Z353 4),Z3879,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u87 Z1157 87),Z6736,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2023,Z7386,Z2023,Z2023⟩,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨(R u68 Z580 68),(R Z4964 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1336 u122 122),Z6915,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2189,Z7572,Z2189,Z2189⟩,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z717,(R Z5505 u91 91),Z717,Z717⟩,⟨(R u96 (R u87 Z1587 87) 96),Z7080,(R u96 (R u87 Z1587 87) 96),(R u96 (R u87 Z1587 87) 96)⟩,(R Z2395 u112 112),Z3422⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3719,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u4 Z984 4),Z6280,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1919,Z7254,Z1919,Z1919⟩,(R (R Z2665 u113 113) u123 123)⟩,⟨⟨(R u1 Z398 1),Z4175,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u87 Z1180 87),Z6762,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2060,Z7423,Z2060,Z2060⟩,(R u117 (R u87 Z2845 87) 117)⟩,⟨⟨(R u78 Z628 78),Z5034,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1418 u60 60),Z6938,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2233,Z7640,Z2233,Z2233⟩,Z3204⟩,⟨⟨Z737,Z5679,Z737,Z737⟩,⟨(R (R u96 Z1654 96) u128 128),Z7130,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,Z2416,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3498,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z743,Z5707,Z743,Z743⟩,⟨Z1659,Z7141,Z1659,Z1659⟩,Z2421⟩,⟨⟨(R u65 Z206 65),Z3735,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z1002 68),Z6324,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1939,Z7263,Z1939,Z1939⟩,(R (R Z2692 u50 50) u60 60)⟩,⟨⟨(R u65 Z424 65),(R Z4355 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1206 u23 23) u32 32),Z6777,(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨(R Z2079 u100 100),Z7430,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u64 Z2864 64)⟩,⟨⟨(R u78 Z634 78),Z5056,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u124 (R u96 Z1438 96) 124),Z6944,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R Z2241 u123 123),Z7664,(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u48 Z767 48),Z5788,(R u48 Z767 48),(R u48 Z767 48)⟩,⟨Z1743,Z7186,Z1743,Z1743⟩,(R u48 Z2455 48)⟩,⟨⟨Z264,Z3795,Z264,Z264⟩,⟨(R u117 Z1059 117),Z6537,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1971,Z7297,Z1971,Z1971⟩,(R u53 Z2732 53)⟩,⟨⟨(R u78 Z485 78),Z4616,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u57 Z1248 57),Z6822,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z7459,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z2909 u128 128)⟩,⟨⟨(R u78 Z690 78),Z5188,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1498,Z7006,Z1498,Z1498⟩,⟨Z2330,Z7720,Z2330,Z2330⟩,Z3325⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3613,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z885,Z5914,Z885,Z885⟩,⟨(R Z1813 u100 100),Z7209,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u64 (R u48 Z2471 48) 64)⟩,⟨⟨Z329,Z3840,Z329,Z329⟩,⟨Z1113,Z6680,Z1113,Z1113⟩,⟨Z2007,Z7350,Z2007,Z2007⟩,(R u53 Z2756 53)⟩,⟨⟨(R u4 Z551 4),Z4719,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1310,Z6901,Z1310,Z1310⟩,⟨Z2169,Z7512,Z2169,Z2169⟩,(R u57 Z2953 57)⟩,⟨⟨Z706,(R Z5427 u91 91),Z706,Z706⟩,⟨(R u96 Z1541 96),Z7058,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u48 Z2360 48),Z7805,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3384⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3677,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z941,Z6176,Z941,Z941⟩,⟨(R u53 Z1879 53),Z7236,(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2613⟩,⟨⟨(R u68 Z371 68),Z3884,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u87 Z1164 87),Z6748,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2028,Z7399,Z2028,Z2028⟩,(R u53 Z2808 53)⟩,⟨⟨(R u68 Z590 68),Z5003,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1347,Z6924,Z1347,Z1347⟩,⟨Z2212,Z7584,Z2212,Z2212⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z722,Z5557,Z722,Z722⟩,⟨(R u96 Z1633 96),Z7091,(R u96 Z1633 96),(R u96 Z1633 96)⟩,(R u48 Z2405 48),Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3505,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z747,Z5731,Z747,Z747⟩,⟨(R u65 Z1694 65),Z7160,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2441⟩,⟨⟨(R u65 Z213 65),Z3741,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u68 Z1010 68),Z6340,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1948,Z7274,Z1948,Z1948⟩,(R u124 Z2701 124)⟩,⟨⟨(R u65 Z431 65),Z4416,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u87 Z1212 87),Z6782,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u57 Z2086 57),Z7435,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 Z2877 64)⟩,⟨⟨Z651,Z5087,Z651,Z651⟩,⟨Z1455,Z6976,Z1455,Z1455⟩,⟨(R u124 Z2278 124),Z7682,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3581,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u96 (R u78 Z796 78) 96),Z5812,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R Z1760 u100 100),Z7191,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u48 Z2459 48)⟩,⟨⟨Z277,Z3803,Z277,Z277⟩,⟨(R u117 Z1067 117),Z6549,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1976,Z7302,Z1976,Z1976⟩,(R u117 Z2739 117)⟩,⟨⟨Z514,Z4644,Z514,Z514⟩,⟨(R u121 Z1279 121),Z6829,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2143,Z7474,Z2143,Z2143⟩,(R u57 Z2918 57)⟩,⟨⟨(R u78 Z694 78),(R Z5325 u91 91),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1507,Z7038,Z1507,Z1507⟩,⟨Z2344,Z7754,Z2344,Z2344⟩,Z3341⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3635,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z891,Z6020,Z891,Z891⟩,⟨(R u4 Z1822 4),Z7220,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u48 Z2476 48)⟩,⟨⟨(R u4 Z340 4),Z3868,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1120,Z6725,Z1120,Z1120⟩,⟨Z2011,Z7371,Z2011,Z2011⟩,(R u53 Z2763 53)⟩,⟨⟨(R u4 Z560 4),Z4905,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1315,Z6907,Z1315,Z1315⟩,⟨Z2177,Z7535,Z2177,Z2177⟩,(R u57 Z3012 57)⟩,⟨⟨Z710,(R Z5471 u91 91),Z710,Z710⟩,⟨Z1553,Z7069,Z1553,Z1553⟩,⟨(R u78 Z2381 78),Z7833,(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3390⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3684,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z967 u91 91),Z6212,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1905 117),Z7245,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2639⟩,⟨⟨(R u68 Z378 68),Z4080,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u87 Z1172 87),Z6753,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2033,Z7405,Z2033,Z2033⟩,(R u53 Z2820 53)⟩,⟨⟨Z611,Z5011,Z611,Z611⟩,⟨Z1363,Z6929,Z1363,Z1363⟩,⟨Z2217,Z7595,Z2217,Z2217⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z726,Z5582,Z726,Z726⟩,⟨(R u96 Z1638 96),Z7108,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u48 Z2409 48),Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z751,Z5752,Z751,Z751⟩,⟨Z1712,Z7176,Z1712,Z1712⟩,Z2445⟩,⟨⟨Z225,Z3762,Z225,Z225⟩,⟨(R u68 Z1016 68),Z6440,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1954,Z7281,Z1954,Z1954⟩,(R u124 Z2710 124)⟩,⟨⟨(R Z462 u14 14),Z4512,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u96 Z1219 96),Z6787,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 Z2099 57),Z7447,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z2891⟩,⟨⟨(R u78 Z682 78),Z5134,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1472,Z6988,Z1472,Z1472⟩,⟨Z2299,Z7691,Z2299,Z2299⟩,(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3586,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z840 65),Z5831,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,Z7195,Z1787,Z1787⟩,(R u48 Z2463 48)⟩,⟨⟨Z303,Z3823,Z303,Z303⟩,⟨Z1088,Z6561,Z1088,Z1088⟩,⟨Z1986,Z7310,Z1986,Z1986⟩,(R u117 Z2744 117)⟩,⟨⟨Z532,Z4705,Z532,Z532⟩,⟨Z1291,Z6859,Z1291,Z1291⟩,⟨Z2154,Z7479,Z2154,Z2154⟩,(R u57 Z2926 57)⟩,⟨⟨(R u78 Z698 78),Z5362,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 Z1527 96),Z7043,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2348,Z7764,Z2348,Z2348⟩,Z3355⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3644,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u114 Z903 114),Z6061,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u4 Z1831 4),Z7227,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u114 Z2598 114)⟩,⟨⟨(R u4 Z347 4),Z3876,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1126,Z6733,Z1126,Z1126⟩,⟨Z2018,Z7383,Z2018,Z2018⟩,(R u117 Z2783 117)⟩,⟨⟨(R u4 Z566 4),Z4938,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1320,Z6911,Z1320,Z1320⟩,⟨(R Z2186 u122 122),Z7558,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u124 Z3098 124)⟩,⟨⟨Z714,(R Z5501 u91 91),Z714,Z714⟩,⟨Z1572,Z7073,Z1572,Z1572⟩,⟨(R u78 Z2392 78),Z7840,(R u78 Z2392 78),(R u78 Z2392 78)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3710,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u4 Z978 4),Z6236,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1913 117),Z7251,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R (R Z2660 u113 113) u123 123)⟩,⟨⟨(R u1 Z389 1),Z4118,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u87 Z1177 87),Z6758,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u48 Z2044 48),Z7413,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u117 (R u87 Z2836 87) 117)⟩,⟨⟨(R Z621 u14 14),Z5021,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1396,Z6935,Z1396,Z1396⟩,⟨Z2224,Z7620,Z2224,Z2224⟩,(R u64 Z3171 64)⟩,⟨⟨Z733,Z5668,Z733,Z733⟩,⟨(R u96 Z1646 96),Z7118,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2413,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3566,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z755,Z5767,Z755,Z755⟩,⟨Z1734,Z7181,Z1734,Z1734⟩,(R Z2449 u112 112)⟩,⟨⟨Z251,Z3789,Z251,Z251⟩,⟨(R u53 Z1043 53),Z6493,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1964,Z7293,Z1964,Z1964⟩,(R u53 Z2726 53)⟩,⟨⟨Z476,Z4552,Z476,Z476⟩,⟨(R u96 Z1228 96),Z6803,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2119 121),Z7455,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2904⟩,⟨⟨(R u78 Z686 78),Z5155,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1490,Z6997,Z1490,Z1490⟩,⟨Z2320,Z7699,Z2320,Z2320⟩,Z3317⟩⟩,⟨⟨⟨Z88,Z3594,Z88,Z88⟩,⟨(R u65 Z851 65),Z5864,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,Z7200,Z1791,Z1791⟩,(R u48 Z2467 48)⟩,⟨⟨Z316,Z3833,Z316,Z316⟩,⟨Z1100,Z6644,Z1100,Z1100⟩,⟨Z2001,Z7340,Z2001,Z2001⟩,(R u117 Z2751 117)⟩,⟨⟨(R Z544 u91 91),Z4715,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1302,Z6884,Z1302,Z1302⟩,⟨Z2163,Z7491,Z2163,Z2163⟩,(R u121 Z2941 121)⟩,⟨⟨(R u78 Z702 78),Z5410,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u78 Z1536 78),Z7050,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2353,Z7787,Z2353,Z2353⟩,Z3373⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3651,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z917,Z6112,Z917,Z917⟩,⟨(R u4 Z1837 4),Z7231,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,⟨⟨(R u68 Z361 68),Z3880,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u87 Z1158 87),Z6737,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2024,Z7389,Z2024,Z2024⟩,(R u117 Z2787 117)⟩,⟨⟨(R u68 Z581 68),Z4975,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1337 u122 122),Z6917,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2196,Z7575,Z2196,Z2196⟩,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z718,(R Z5508 u91 91),Z718,Z718⟩,⟨(R u96 (R u87 Z1588 87) 96),Z7083,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,Z2401,Z3424⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3721,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u4 Z987 4),Z6284,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,Z7255,Z1924,Z1924⟩,Z2666⟩,⟨⟨(R u65 Z415 65),Z4184,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u87 Z1181 87),Z6767,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2066,Z7425,Z2066,Z2066⟩,(R u117 Z2846 117)⟩,⟨⟨(R u78 Z629 78),Z5035,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1419 u32 32) u60 60),Z6940,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R Z2236 u123 123),Z7641,(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z738,Z5685,Z738,Z738⟩,⟨(R (R u96 Z1655 96) u128 128),Z7131,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,Z2417,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3500,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z744,Z5717,Z744,Z744⟩,⟨(R u1 Z1663 1),Z7142,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2438⟩,⟨⟨(R u65 Z207 65),Z3737,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u68 Z1004 68),Z6325,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1942,Z7266,Z1942,Z1942⟩,(R u114 Z2693 114)⟩,⟨⟨(R u65 Z427 65),(R Z4364 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1207 u23 23) u32 32),Z6779,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R (R Z2081 u100 100) u112 112),Z7431,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,(R u64 Z2868 64)⟩,⟨⟨(R u78 Z635 78),(R Z5073 u91 91),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u124 (R u96 Z1439 96) 124),Z6949,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2242,Z7674,Z2242,Z2242⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3577,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z779 u14 14) u32 32),Z5792,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u114 Z1744 114),Z7188,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u48 Z2456 48)⟩,⟨⟨(R u78 Z268 78),Z3799,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z6541,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1972,Z7298,Z1972,Z1972⟩,(R u53 Z2735 53)⟩,⟨⟨Z490,Z4620,Z490,Z490⟩,⟨(R u121 Z1268 121),Z6823,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2128 121),Z7462,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z2910 u128 128)⟩,⟨⟨(R u78 Z691 78),Z5189,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1499,Z7031,Z1499,Z1499⟩,⟨Z2334,Z7727,Z2334,Z2334⟩,Z3327⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3620,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z887 u50 50),Z5964,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1814 u100 100),Z7212,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u48 Z2472 48)⟩,⟨⟨Z334,Z3854,Z334,Z334⟩,⟨Z1114,Z6692,Z1114,Z1114⟩,⟨Z2008,Z7359,Z2008,Z2008⟩,(R u53 Z2757 53)⟩,⟨⟨(R u4 Z554 4),Z4720,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1311,Z6902,Z1311,Z1311⟩,⟨Z2171,Z7518,Z2171,Z2171⟩,(R u57 Z2956 57)⟩,⟨⟨Z707,(R Z5429 u91 91),Z707,Z707⟩,⟨(R u96 (R u78 Z1542 78) 96),Z7061,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u48 Z2362 48),Z7812,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3385⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3680,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 Z944 87),Z6193,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u53 Z1885 53),Z7238,(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2623⟩,⟨⟨(R u68 Z372 68),Z3885,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u87 Z1165 87),Z6749,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2029,Z7400,Z2029,Z2029⟩,(R u53 Z2809 53)⟩,⟨⟨(R u68 Z592 68),Z5004,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1349,Z6926,Z1349,Z1349⟩,⟨Z2214,Z7586,Z2214,Z2214⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z723,Z5558,Z723,Z723⟩,⟨(R u96 Z1634 96),Z7096,(R u96 Z1634 96),(R u96 Z1634 96)⟩,(R u48 Z2406 48),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3506,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z748,Z5745,Z748,Z748⟩,⟨(R u65 Z1698 65),Z7161,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2442⟩,⟨⟨(R u65 Z214 65),Z3756,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u68 Z1012 68),Z6361,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1949,Z7275,Z1949,Z1949⟩,(R u124 (R u114 Z2703 114) 124)⟩,⟨⟨Z436,Z4420,Z436,Z436⟩,⟨(R u96 (R u87 Z1213 87) 96),Z6783,(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨(R u57 Z2089 57),Z7438,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2878⟩,⟨⟨(R u78 Z679 78),(R Z5088 u91 91),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1469,Z6978,Z1469,Z1469⟩,⟨(R u124 Z2284 124),Z7683,(R u124 Z2284 124),(R u124 Z2284 124)⟩,(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3582,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u96 (R u78 Z798 78) 96),Z5813,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1765,Z7192,Z1765,Z1765⟩,(R u64 (R u48 Z2460 48) 64)⟩,⟨⟨Z281,Z3805,Z281,Z281⟩,⟨(R u117 Z1069 117),Z6553,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1977,Z7303,Z1977,Z1977⟩,(R u117 Z2740 117)⟩,⟨⟨Z515,Z4648,Z515,Z515⟩,⟨(R u121 Z1280 121),Z6835,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2147,Z7475,Z2147,Z2147⟩,(R u57 Z2920 57)⟩,⟨⟨(R u78 Z695 78),Z5336,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1509,Z7040,Z1509,Z1509⟩,⟨Z2345,Z7756,Z2345,Z2345⟩,Z3351⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3639,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u114 Z894 114),Z6036,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u4 Z1825 4),Z7221,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 (R u53 Z2518 53) 57)⟩,⟨⟨(R u4 Z341 4),Z3873,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1121,Z6728,Z1121,Z1121⟩,⟨Z2012,Z7374,Z2012,Z2012⟩,(R u117 (R u114 Z2780 114) 117)⟩,⟨⟨(R u4 Z561 4),(R Z4906 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1316,Z6908,Z1316,Z1316⟩,⟨Z2180,Z7536,Z2180,Z2180⟩,(R u57 Z3013 57)⟩,⟨⟨Z711,(R Z5479 u91 91),Z711,Z711⟩,⟨Z1565,Z7070,Z1565,Z1565⟩,⟨(R u78 Z2383 78),Z7834,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3412⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3686,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z970,Z6220,Z970,Z970⟩,⟨(R u117 Z1907 117),Z7248,(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2645⟩,⟨⟨(R u68 Z379 68),Z4092,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u87 Z1174 87),Z6754,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u48 Z2038 48),Z7408,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u117 Z2833 117)⟩,⟨⟨Z613,Z5013,Z613,Z613⟩,⟨Z1364,Z6930,Z1364,Z1364⟩,⟨Z2219,Z7599,Z2219,Z2219⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z728,Z5583,Z728,Z728⟩,⟨(R u96 Z1640 96),Z7112,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u48 Z2410 48),Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3546,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z752,Z5763,Z752,Z752⟩,⟨Z1714,Z7178,Z1714,Z1714⟩,Z2446⟩,⟨⟨Z228,Z3763,Z228,Z228⟩,⟨Z1023,Z6453,Z1023,Z1023⟩,⟨Z1961,Z7287,Z1961,Z1961⟩,(R u53 Z2722 53)⟩,⟨⟨(R Z466 u14 14),Z4524,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u96 Z1222 96),Z6789,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2112 121),Z7448,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2895⟩,⟨⟨(R u78 Z683 78),Z5136,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1473,Z6989,Z1473,Z1473⟩,⟨Z2316,Z7693,Z2316,Z2316⟩,(R u64 (R u48 Z3267 48) 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3589,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u65 Z843 65),Z5833,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,Z7196,Z1788,Z1788⟩,(R u64 (R u48 Z2464 48) 64)⟩,⟨⟨(R Z304 u23 23),Z3826,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1090,Z6564,Z1090,Z1090⟩,⟨Z1990,Z7314,Z1990,Z1990⟩,(R u117 Z2745 117)⟩,⟨⟨(R Z540 u91 91),Z4708,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1299,Z6860,Z1299,Z1299⟩,⟨Z2157,Z7480,Z2157,Z2157⟩,(R u57 Z2928 57)⟩,⟨⟨(R u78 Z699 78),Z5371,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z7046,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u48 Z2349 48),Z7782,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3357⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3645,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u114 Z905 114),Z6080,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u4 Z1833 4),Z7228,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u114 Z2599 114)⟩,⟨⟨(R u4 Z351 4),Z3877,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1128,Z6734,Z1128,Z1128⟩,⟨Z2021,Z7384,Z2021,Z2021⟩,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨(R u68 Z574 68),Z4950,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1322,Z6913,Z1322,Z1322⟩,⟨(R Z2187 u122 122),Z7567,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z715,(R Z5502 u91 91),Z715,Z715⟩,⟨(R u96 (R u87 Z1581 87) 96),Z7076,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R u78 Z2393 78),Z7843,(R u78 Z2393 78),(R u78 Z2393 78)⟩,Z3418⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3713,(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨(R u4 Z980 4),Z6253,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1914 117),Z7252,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R Z2661 u113 113) u123 123)⟩,⟨⟨(R u1 Z392 1),Z4120,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u87 Z1178 87),Z6760,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u48 Z2047 48),Z7414,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u78 Z626 78),Z5028,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1397,Z6936,Z1397,Z1397⟩,⟨Z2226,Z7633,Z2226,Z2226⟩,(R u64 Z3174 64)⟩,⟨⟨Z735,Z5670,Z735,Z735⟩,⟨(R u96 Z1649 96),Z7124,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2414,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3568,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z756,Z5781,Z756,Z756⟩,⟨(R Z1735 u50 50),Z7182,(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R Z2450 u112 112)⟩,⟨⟨(R Z254 u14 14),Z3791,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z6512,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1965,Z7294,Z1965,Z1965⟩,(R u53 Z2728 53)⟩,⟨⟨(R u78 Z478 78),Z4560,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1235,Z6808,Z1235,Z1235⟩,⟨(R u121 Z2121 121),Z7456,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z2906 u128 128)⟩,⟨⟨(R u78 Z687 78),Z5163,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1495,Z6998,Z1495,Z1495⟩,⟨Z2321,Z7701,Z2321,Z2321⟩,Z3319⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3595,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u65 Z854 65),Z5865,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1802,Z7203,Z1802,Z1802⟩,(R u64 (R u48 Z2468 48) 64)⟩,⟨⟨(R u87 Z317 87),Z3835,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1105,Z6656,Z1105,Z1105⟩,⟨Z2003,Z7341,Z2003,Z2003⟩,(R u117 (R Z2752 u113 113) 117)⟩,⟨⟨(R Z545 u91 91),Z4716,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1304,Z6886,Z1304,Z1304⟩,⟨Z2164,Z7501,Z2164,Z2164⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z703 78),Z5413,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u96 Z1537 96),Z7051,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2354,Z7788,Z2354,Z2354⟩,Z3375⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3671,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z932,Z6129,Z932,Z932⟩,⟨(R u4 Z1838 4),Z7232,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,⟨⟨(R u68 Z365 68),Z3881,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u87 Z1160 87),Z6738,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2025,Z7392,Z2025,Z2025⟩,(R u117 Z2789 117)⟩,⟨⟨(R u68 Z586 68),Z4977,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1340 u122 122),Z6920,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2198,Z7576,Z2198,Z2198⟩,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨Z719,Z5530,Z719,Z719⟩,⟨(R u87 Z1593 87),Z7084,(R u87 Z1593 87),(R u87 Z1593 87)⟩,(R u48 Z2402 48),Z3425⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3722,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u4 Z989 4),Z6304,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1931,Z7259,Z1931,Z1931⟩,(R Z2689 u50 50)⟩,⟨⟨(R u65 Z418 65),Z4187,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,Z6768,Z1182,Z1182⟩,⟨Z2072,Z7426,Z2072,Z2072⟩,(R u117 (R u87 Z2847 87) 117)⟩,⟨⟨(R u78 Z631 78),Z5049,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1420 u32 32) u60 60),Z6941,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R Z2238 u123 123),Z7649,(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z740,Z5686,Z740,Z740⟩,⟨(R (R u96 Z1656 96) u128 128),Z7133,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,Z2418,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3501,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z745,Z5723,Z745,Z745⟩,⟨(R u65 Z1689 65),Z7148,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2439⟩,⟨⟨(R u65 Z208 65),Z3738,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u68 Z1006 68),Z6328,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1945,Z7268,Z1945,Z1945⟩,(R u124 (R u114 Z2694 114) 124)⟩,⟨⟨(R u65 Z428 65),(R Z4368 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1208 u32 32),Z6780,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2082 u100 100) u112 112),Z7432,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,(R u64 Z2874 64)⟩,⟨⟨Z637,Z5084,Z637,Z637⟩,⟨Z1447,Z6956,Z1447,Z1447⟩,⟨(R u48 Z2243 48),Z7675,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3578,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 (R u78 Z787 78) 96),Z5795,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u114 Z1746 114),Z7189,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u64 (R u48 Z2457 48) 64)⟩,⟨⟨(R u78 Z269 78),Z3800,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z6545,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1974,Z7299,Z1974,Z1974⟩,(R u53 Z2736 53)⟩,⟨⟨Z493,Z4629,Z493,Z493⟩,⟨(R u121 Z1270 121),Z6826,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2131,Z7464,Z2131,Z2131⟩,(R Z2911 u128 128)⟩,⟨⟨(R u78 Z692 78),Z5192,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1500,Z7032,Z1500,Z1500⟩,⟨Z2336,Z7745,Z2336,Z2336⟩,Z3331⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3632,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z888 u50 50),Z5989,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R Z1815 u100 100),Z7216,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u64 (R u48 Z2473 48) 64)⟩,⟨⟨(R u4 Z335 4),Z3861,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1118,Z6716,Z1118,Z1118⟩,⟨Z2009,Z7365,Z2009,Z2009⟩,(R u53 Z2761 53)⟩,⟨⟨(R u4 Z555 4),Z4730,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1312,Z6905,Z1312,Z1312⟩,⟨Z2173,Z7527,Z2173,Z2173⟩,(R u57 Z3010 57)⟩,⟨⟨Z708,(R Z5453 u91 91),Z708,Z708⟩,⟨(R u78 Z1545 78),Z7062,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2365,Z7820,Z2365,Z2365⟩,Z3386⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3682,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z950 87),Z6195,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u117 Z1900 117),Z7242,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2634⟩,⟨⟨(R u68 Z373 68),Z3886,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u87 Z1167 87),Z6750,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2030,Z7401,Z2030,Z2030⟩,(R u53 Z2817 53)⟩,⟨⟨Z595,Z5008,Z595,Z595⟩,⟨Z1350,Z6927,Z1350,Z1350⟩,⟨Z2215,Z7590,Z2215,Z2215⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z724,Z5579,Z724,Z724⟩,⟨(R u96 Z1635 96),Z7097,(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R u48 Z2407 48),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z749,Z5748,Z749,Z749⟩,⟨(R u65 Z1700 65),Z7173,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2443⟩,⟨⟨(R u65 Z218 65),Z3760,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u68 Z1013 68),Z6380,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1951,Z7279,Z1951,Z1951⟩,(R u114 Z2705 114)⟩,⟨⟨Z440,Z4493,Z440,Z440⟩,⟨(R u96 (R u87 Z1216 87) 96),Z6785,(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨(R u57 Z2095 57),Z7441,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u64 Z2879 64)⟩,⟨⟨(R u78 Z680 78),(R Z5100 u91 91),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1470,Z6979,Z1470,Z1470⟩,⟨(R (R Z2290 u100 100) u112 112),Z7685,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3583,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z811,Z5816,Z811,Z811⟩,⟨Z1773,Z7193,Z1773,Z1773⟩,(R u48 Z2461 48)⟩,⟨⟨Z290,Z3806,Z290,Z290⟩,⟨Z1076,Z6557,Z1076,Z1076⟩,⟨Z1982,Z7304,Z1982,Z1982⟩,(R u117 Z2741 117)⟩,⟨⟨Z517,Z4701,Z517,Z517⟩,⟨(R Z1282 u91 91),Z6836,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2149,Z7476,Z2149,Z2149⟩,(R u57 Z2921 57)⟩,⟨⟨(R u78 Z696 78),Z5339,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1518,Z7041,Z1518,Z1518⟩,⟨Z2346,Z7759,Z2346,Z2346⟩,Z3352⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3641,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u114 Z897 114),Z6040,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u4 Z1827 4),Z7223,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 (R u53 Z2524 53) 57)⟩,⟨⟨(R u4 Z345 4),Z3874,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1123,Z6731,Z1123,Z1123⟩,⟨Z2013,Z7377,Z2013,Z2013⟩,(R u117 Z2781 117)⟩,⟨⟨(R u4 Z563 4),Z4907,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1317,Z6909,Z1317,Z1317⟩,⟨(R Z2183 u122 122),Z7553,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u57 Z3014 57)⟩,⟨⟨Z712,(R Z5480 u91 91),Z712,Z712⟩,⟨Z1566,Z7071,Z1566,Z1566⟩,⟨(R u78 Z2384 78),Z7837,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3413⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3707,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z973 4),Z6221,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1909 117),Z7249,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2649⟩,⟨⟨Z384,Z4107,Z384,Z384⟩,⟨(R u87 Z1175 87),Z6756,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u48 Z2041 48),Z7411,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u117 Z2834 117)⟩,⟨⟨Z615,Z5017,Z615,Z615⟩,⟨Z1367,Z6932,Z1367,Z1367⟩,⟨Z2220,Z7601,Z2220,Z2220⟩,Z3158⟩,⟨⟨Z731,Z5586,Z731,Z731⟩,⟨(R u96 Z1643 96),Z7115,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 Z2411 48),Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3547,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z753,Z5764,Z753,Z753⟩,⟨Z1717,Z7179,Z1717,Z1717⟩,Z2447⟩,⟨⟨(R Z249 u14 14),Z3786,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u53 Z1032 53),Z6480,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1962,Z7288,Z1962,Z1962⟩,(R u53 Z2724 53)⟩,⟨⟨(R u78 Z472 78),Z4546,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u96 Z1223 96),Z6790,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2115 121),Z7449,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2897⟩,⟨⟨(R u78 Z684 78),Z5137,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1479,Z6995,Z1479,Z1479⟩,⟨Z2318,Z7694,Z2318,Z2318⟩,(R u64 (R u48 Z3272 48) 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3591,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u65 Z845 65),Z5834,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1789,Z7198,Z1789,Z1789⟩,(R u48 Z2465 48)⟩,⟨⟨(R Z306 u23 23),Z3827,(R Z306 u23 23),(R Z306 u23 23)⟩,⟨Z1093,Z6592,Z1093,Z1093⟩,⟨Z1995,Z7337,Z1995,Z1995⟩,(R u117 Z2749 117)⟩,⟨⟨Z541,Z4713,Z541,Z541⟩,⟨Z1300,Z6871,Z1300,Z1300⟩,⟨Z2159,Z7483,Z2159,Z2159⟩,(R u57 Z2929 57)⟩,⟨⟨(R u78 Z700 78),Z5388,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u78 Z1532 78),Z7047,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u48 Z2350 48),Z7783,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3359⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3647,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u114 Z908 114),Z6088,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u4 Z1834 4),Z7229,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u114 Z2602 114)⟩,⟨⟨(R u4 Z352 4),Z3878,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u87 Z1156 87),Z6735,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2022,Z7385,Z2022,Z2022⟩,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨(R u68 Z577 68),(R Z4952 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1328,Z6914,Z1328,Z1328⟩,⟨(R Z2188 u122 122),Z7568,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z716,(R Z5504 u91 91),Z716,Z716⟩,⟨(R u96 Z1582 96),Z7079,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R u78 Z2394 78),Z3420⟩⟩,⟨⟨⟨Z175,Z3718,Z175,Z175⟩,⟨(R u4 Z982 4),Z6272,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1917 117),Z7253,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R (R Z2663 u113 113) u123 123)⟩,⟨⟨(R u1 Z396 1),Z4169,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u87 Z1179 87),Z6761,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2059,Z7417,Z2059,Z2059⟩,(R u117 Z2844 117)⟩,⟨⟨(R u78 Z627 78),Z5032,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R Z1415 u32 32),Z6937,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2230,Z7637,Z2230,Z2230⟩,Z3183⟩,⟨⟨Z736,Z5671,Z736,Z736⟩,⟨(R u96 Z1653 96),Z7125,(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2415,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3569,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z757,Z5784,Z757,Z757⟩,⟨(R Z1736 u50 50),Z7184,(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R Z2451 u112 112)⟩,⟨⟨(R u78 Z262 78),Z3793,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u117 Z1056 117),Z6524,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1966,Z7295,Z1966,Z1966⟩,(R u53 Z2729 53)⟩,⟨⟨(R u78 Z479 78),Z4569,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u57 Z1239 57),Z6815,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),Z7457,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z2907 u128 128)⟩,⟨⟨(R u78 Z688 78),Z5170,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1496,Z7004,Z1496,Z1496⟩,⟨Z2322,Z7702,Z2322,Z2322⟩,Z3321⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3596,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z859 u113 113),Z5868,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1805,Z7204,Z1805,Z1805⟩,(R u48 Z2469 48)⟩,⟨⟨Z322,Z3837,Z322,Z322⟩,⟨Z1107,Z6660,Z1107,Z1107⟩,⟨Z2004,Z7343,Z2004,Z2004⟩,Z2753⟩,⟨⟨Z546,Z4717,Z546,Z546⟩,⟨Z1305,Z6891,Z1305,Z1305⟩,⟨Z2166,Z7502,Z2166,Z2166⟩,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩,⟨⟨(R u78 Z704 78),Z5414,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z7053,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2356,Z7791,Z2356,Z2356⟩,Z3376⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3674,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z938 u23 23),Z6148,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1871,Z7234,Z1871,Z1871⟩,(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨⟨(R u68 Z366 68),Z3882,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u87 Z1161 87),Z6740,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2026,Z7395,Z2026,Z2026⟩,Z2806⟩,⟨⟨(R u68 Z587 68),Z5000,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1343,Z6922,Z1343,Z1343⟩,⟨Z2207,Z7578,Z2207,Z2207⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z720,Z5531,Z720,Z720⟩,⟨(R u87 Z1594 87),Z7085,(R u87 Z1594 87),(R u87 Z1594 87)⟩,(R u48 Z2403 48),Z3427⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3724,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u4 Z990 4),Z6309,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1935,Z7261,Z1935,Z1935⟩,(R (R Z2690 u50 50) u60 60)⟩,⟨⟨(R u65 Z421 65),Z4293,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1198,Z6773,Z1198,Z1198⟩,⟨(R (R Z2077 u100 100) u112 112),Z7427,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,(R u117 (R u87 Z2848 87) 117)⟩,⟨⟨(R u78 Z632 78),Z5052,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1431 96),Z6942,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2239 u123 123),Z7656,(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z741,Z5703,Z741,Z741⟩,⟨(R (R u96 Z1657 96) u128 128),Z7134,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,Z2419,Z3493⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24273 ok24273)
