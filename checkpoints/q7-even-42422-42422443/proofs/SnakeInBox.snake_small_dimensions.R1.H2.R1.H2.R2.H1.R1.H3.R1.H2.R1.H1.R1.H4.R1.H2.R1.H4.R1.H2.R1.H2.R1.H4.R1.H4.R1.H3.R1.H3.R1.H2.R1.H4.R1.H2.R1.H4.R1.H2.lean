import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1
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
private def s32468 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260753) (lf 127554355527716) (lf 90117)) (node (lf 127004935774371) (lf 95663149137964) (lf 127004935774371) (lf 127004935774371)) (node (lf 130306960629957) (lf 9150611993433217990732) (lf 130306960629957) (lf 130306960629957)) (node (lf 108807751456828358694338600) (lf 8117396131735627300876) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1646761) (lf 3383707) (lf 127556503011396) (lf 1646761)) (node (lf 105015105872015) (lf 1117018059967332396) (lf 105015105872015) (lf 105015105872015)) (node (lf 51132995625029) (lf 1022438071088152588) (lf 51132995625029) (lf 51132995625029)) (node (lf 7584210991) (lf 8191147080333092323342) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161240211) (lf 125353251864628) (lf 14161240211) (lf 14161240211)) (node (lf 11511025036863824265240) (lf 963882476215304244) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1794139) (lf 1022407286104293408) (lf 1794139) (lf 1794139)) (node (lf 7852564565) (lf 7010456384819777716246) (lf 7852564565) (lf 7852564565))) (node (node (lf 990879889287708812) (lf 1080976069681348684) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12027736542807803314182) (lf 8486529194683838267446) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 12986944728738600452128) (lf 16845881406) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244301) (lf 101165404979226) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3473755) (lf 7305793455477668479024) (lf 1335431)) (node (lf 3825541159) (lf 100059450884140) (lf 3825541159) (lf 3825541159)) (node (lf 14966939847) (lf 1035951066443415636) (lf 14966939847) (lf 14966939847)) (node (lf 9150666052579048063144) (lf 5682263785514463297550) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9887797105876965343236) (lf 112159112134700) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 132503030849705) (lf 918829986595946542) (lf 132503030849705) (lf 132503030849705)) (node (lf 103367511432038389123694614) (lf 1022425976594284558) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13577312605488510795824) (lf 120955809267726) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 963870386017198214) (lf 1008906381015384118) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1414162721943142426) (lf 1117010363385823284) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224371956933029609626) (lf 1022421580024102948) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130791) (lf 87970996813846) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375858203) (lf 126452897726548) (lf 6375858203) (lf 6375858203)) (node (lf 5973286981) (lf 123151745450042) (lf 5973286981) (lf 5973286981)) (node (lf 1013431976446263456) (lf 15235416144) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211553) (lf 6789194540624220913696) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1351813) (lf 3424615) (lf 8117423177522647384120) (lf 1351813)) (node (lf 15637815465) (lf 126450682773548) (lf 15637815465) (lf 15637815465)) (node (lf 12396716465226405969936) (lf 8486529212276024311894) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1958125) (lf 8191029986742780477454) (lf 1958125) (lf 1958125))) (node (node (lf 3288473615) (lf 95666437570606) (lf 3288473615) (lf 3288473615)) (node (lf 64325255864341) (lf 1008901980485746734) (lf 64325255864341) (lf 64325255864341)) (node (lf 8191327264458147414166) (lf 1022439171136667668) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958515) (lf 8117288049742616723476) (lf 958515) (lf 958515))) (node (node (lf 14563877015) (lf 117656804573242) (lf 14563877015) (lf 14563877015)) (node (lf 1564833) (lf 981884780365168694) (lf 1564833) (lf 1564833)) (node (lf 14832853197) (lf 1022438072832983078) (lf 14832853197) (lf 14832853197)) (node (lf 136904835801273) (lf 8191210135125922136086) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15100813465) (lf 1117010364258517078) (lf 15100813465) (lf 15100813465)) (node (lf 6107537483) (lf 1026943867054456890) (lf 6107537483) (lf 6107537483)) (node (lf 134705812644037) (lf 16846225512) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260721) (lf 107762877497376) (lf 3260721) (lf 3260721)))) (node (node (node (lf 598041) (lf 3539315) (lf 8117450202418946539582) (lf 598041)) (node (lf 26941189349415) (lf 136347495596076) (lf 26941189349415) (lf 26941189349415)) (node (lf 132505178579089) (lf 8855473106447699329120) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584194661) (lf 7010483402019495477262) (lf 7584194661) (lf 7584194661))) (node (node (lf 14027202705) (lf 1116988374025961518) (lf 14027202705) (lf 14027202705)) (node (lf 135802102669463) (lf 100059450884148) (lf 135802102669463) (lf 135802102669463)) (node (lf 103972048106303450790821912) (lf 15234940950) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2023603) (lf 7231979442191768993812) (lf 2023603) (lf 2023603))) (node (node (lf 10403094669) (lf 131950455947322) (lf 10403094669) (lf 10403094669)) (node (lf 1613893) (lf 1116992771199762486) (lf 1613893) (lf 1613893)) (node (lf 15101321431) (lf 882806688678707256) (lf 15101321431) (lf 15101321431)) (node (lf 210014640652382) (lf 127553416003606) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 88255274414891845003001860) (lf 1080987064797626464) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 51132458688525) (lf 1117004865827668044) (lf 51132458688525) (lf 51132458688525)) (node (lf 135805189808295) (lf 7231817308207136849932) (lf 135805189808295) (lf 135805189808295)) (node (lf 3350935) (lf 8560081973902582349860) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548871) (lf 3473749) (lf 8117396146029278461990) (lf 548871)) (node (lf 100617059360931) (lf 1035923578652311596) (lf 100617059360931) (lf 100617059360931)) (node (lf 8117504253868195217548) (lf 981902372551442516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789404873) (lf 7674728317161321299980) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9597722763) (lf 3506559) (lf 120959567364166) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 963865983540690990) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972254741) (lf 15234859020) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194343) (lf 8191210130727875624974) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182981059645284720644) (lf 136348368306228) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11511308765289616048152) (lf 1080976068271767604) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 50033349713947) (lf 1022424878290599968) (lf 50033349713947) (lf 50033349713947)) (node (lf 16645005540) (lf 8191048005539336503318) (lf 16645005540) (lf 16645005540))) (node (node (lf 6375612443) (lf 117656670355540) (lf 6375612443) (lf 6375612443)) (node (lf 127008023060679) (lf 9150620988537844842550) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025212065) (lf 1022431477910601798) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162383) (lf 108861986488346) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3375457) (lf 107763951239216) (lf 1597579)) (node (lf 7046766629) (lf 981884780365135916) (lf 7046766629) (lf 7046766629)) (node (lf 1071978771065159878) (lf 1080989262411497556) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9150666052578913616040) (lf 8191020979543525720078) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 918813498284261508) (lf 119855693643820) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174686377) (lf 1008901980485533742) (lf 16174686377) (lf 16174686377)) (node (lf 122610110881991) (lf 15234875406) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507057856721) (lf 5682272796012252938260) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2214797335) (lf 1035927978779656246) (lf 2214797335) (lf 2214797335)) (node (lf 4228341815) (lf 1117012562409111604) (lf 4228341815) (lf 4228341815)) (node (lf 53332555817045) (lf 1022435873675477028) (lf 53332555817045) (lf 53332555817045)) (node (lf 16577781943) (lf 7305658333195195957270) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375858191) (lf 136347495596039) (lf 6375858191) (lf 6375858191)) (node (lf 7047159881) (lf 136347495596090) (lf 7047159881) (lf 7047159881)) (node (lf 843875) (lf 1044959922616074328) (lf 843875) (lf 843875)) (node (lf 3227941) (lf 8191147090228696973344) (lf 3227941) (lf 3227941)))) (node (node (node (lf 188423) (lf 3391851) (lf 7969876246530466807864) (lf 188423)) (node (lf 3154485291) (lf 963882476215304236) (lf 3154485291) (lf 3154485291)) (node (lf 15101206733) (lf 9150666042126304673878) (lf 15101206733) (lf 15101206733)) (node (lf 1941675) (lf 6493947546356924235790) (lf 1941675) (lf 1941675))) (node (node (lf 5435957261) (lf 95666572001326) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 8855401021365870575662) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1022405086409916438) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 811091) (lf 8117306064141126238228) (lf 811091) (lf 811091))) (node (node (lf 14563942553) (lf 119855827861562) (lf 14563942553) (lf 14563942553)) (node (lf 1515681) (lf 1080963973643714614) (lf 1515681) (lf 1515681)) (node (lf 53332690034775) (lf 1022418282294476848) (lf 53332690034775) (lf 53332690034775)) (node (lf 9187586568371679461560) (lf 8117450180428713984022) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11208532131) (lf 1026940570734198874) (lf 11208532131) (lf 11208532131)) (node (lf 13758980291) (lf 1035953265466703930) (lf 13758980291) (lf 13758980291)) (node (lf 9003074085041039229124) (lf 7231763265011608305676) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3473717) (lf 8117504229121800667168) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1253511) (lf 3424633) (lf 8117540274411494113342) (lf 1253511)) (node (lf 91277957943850287122169894) (lf 1035945568885194796) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728595) (lf 9150666050922397696102) (lf 1728595) (lf 1728595)) (node (lf 893029) (lf 8117288046444081840142) (lf 893029) (lf 893029))) (node (node (lf 1812111379) (lf 8925954100) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 981884780365135924) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930391) (lf 1022408385213284378) (lf 136904298930391) (lf 136904298930391)) (node (lf 1859795) (lf 104463537258516) (lf 1859795) (lf 1859795))) (node (node (lf 14832328845) (lf 112159112200268) (lf 14832328845) (lf 14832328845)) (node (lf 97926681079912863791333380) (lf 8486466144289054965814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690051161) (lf 1022435875017654328) (lf 53332690051161) (lf 53332690051161)) (node (lf 1720439936224313406) (lf 7231844337501482516506) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1026913085091496068) (lf 1080989263820882020) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 51132458639373) (lf 8855401037858544992332) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076843046387410583718) (lf 7674566187574735667212) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260741) (lf 7969849213937586257956) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286739) (lf 3424599) (lf 108862791794726) (lf 286739)) (node (lf 6715398561535624495238) (lf 112155286732844) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8707854109071898083468) (lf 1080981565829988436) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905372803301) (lf 8117459182130410602508) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10403045515) (lf 100064484048903) (lf 120960238452816) (lf 10403045515)) (node (lf 1450033) (lf 1035923578652360750) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1022401787338113038) (lf 1761367) (lf 1761367)) (node (lf 16040911023) (lf 107761669537806) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546404981246148614) (lf 100064618299446) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136901614297257) (lf 123151745450036) (lf 136901614297257) (lf 136901614297257)) (node (lf 12765561280206010400794) (lf 1022438072430329888) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 8121147479) (lf 6789122477532624715798) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228128783) (lf 119855827861588) (lf 4228128783) (lf 4228128783)) (node (lf 15503909063) (lf 981896874993221690) (lf 15503909063) (lf 15503909063)) (node (lf 123709890961617) (lf 1044959921408114758) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277077) (lf 118757591285786) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 8117504237917893689392) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 1080963973643681836) (lf 11342766245) (lf 11342766245)) (node (lf 1071978771065127054) (lf 1117024657037197396) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 892971) (lf 6124994650483552600078) (lf 892971) (lf 892971))) (node (node (lf 9961448974183116652550) (lf 125353386082348) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3691421747) (lf 1116988373153038382) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 1022418280415428628) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919587536) (lf 82473304375316) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3825410069) (lf 1080963973643681799) (lf 3825410069) (lf 3825410069)) (node (lf 516155) (lf 1080989262411497524) (lf 516155) (lf 516155)) (node (lf 6241869909) (lf 15235055652) (lf 6241869909) (lf 6241869909)) (node (lf 13872496543863466164312) (lf 6789194535126662774806) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6509830169) (lf 1008923973201428566) (lf 6509830169) (lf 6509830169)) (node (lf 15638012103) (lf 1035945568885194810) (lf 15638012103) (lf 15638012103)) (node (lf 1859747) (lf 1044959922884509788) (lf 1859747) (lf 1859747)) (node (lf 3309863) (lf 101165807632416) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1237127) (lf 3375473) (lf 8117504242315940200504) (lf 1237127)) (node (lf 11745452171) (lf 1080976068271767596) (lf 11745452171) (lf 11745452171)) (node (lf 16174948553) (lf 8855464095949909688410) (lf 16174948553) (lf 16174948553)) (node (lf 1958059) (lf 7305604285601620901902) (lf 1958059) (lf 1958059))) (node (node (lf 9731956877) (lf 981880385338818606) (lf 9731956877) (lf 9731956877)) (node (lf 30239992635415) (lf 8855419035764380090414) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348809) (lf 1022418280549646358) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023669) (lf 8191147083631627206676) (lf 2023669) (lf 2023669))) (node (node (lf 6107389979) (lf 123154362794042) (lf 6107389979) (lf 6107389979)) (node (lf 1597507) (lf 8265060179407863906358) (lf 1597507) (lf 1597507)) (node (lf 6510338135) (lf 1022438073504071728) (lf 6510338135) (lf 6510338135)) (node (lf 7852630109) (lf 8117504223624242528278) (lf 7852630109) (lf 7852630109))) (node (node (lf 12013854883) (lf 1080983766262743130) (lf 12013854883) (lf 12013854883)) (node (lf 1794251) (lf 1117019159478976570) (lf 1794251) (lf 1794251)) (node (lf 9003074083391570215076) (lf 5903624713299868942348) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277113) (lf 8191345248612301635616) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1253509) (lf 3375485) (lf 122058542137406) (lf 1253509)) (node (lf 97318524510351) (lf 1026940568519524396) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698602707) (lf 1022405085738827788) (lf 14698602707) (lf 14698602707)) (node (lf 892973) (lf 6493992582353198022670) (lf 892973) (lf 892973))) (node (node (lf 10134659219) (lf 112155286732807) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 5637619764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930377) (lf 1022431474957811738) (lf 136904298930377) (lf 136904298930377)) (node (lf 2007157) (lf 118757188632596) (lf 2007157) (lf 2007157))) (node (node (lf 14832378005) (lf 963882479503720524) (lf 14832378005) (lf 14832378005)) (node (lf 918844288368394372) (lf 8412697182392592056374) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332690018337) (lf 16845832248) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178761) (lf 8117288053041151606810) (lf 3178761) (lf 3178761))) (node (node (lf 1368103) (lf 1080990363332509798) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 8486484170782192386124) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500755045) (lf 7231871351402665394188) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227975) (lf 8117450188125295378468) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 8191183127821809025072) (lf 1204357)) (node (lf 8486322024707295297670) (lf 123151745187884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027382927) (lf 1035947767908483156) (lf 14027382927) (lf 14027382927)) (node (lf 136904835899561) (lf 120955675049996) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624369291) (lf 100059182366725) (lf 122060286967896) (lf 13624369291)) (node (lf 11215841098488869093392) (lf 819750795330633774) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232641372183) (lf 1022408384407977998) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129454063665) (lf 8117540248023215046670) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118209782145171) (lf 100064618512438) (lf 118209782145171) (lf 118209782145171)) (node (lf 1116994424628641944) (lf 136347495596084) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 122610245066907) (lf 16845635616) (lf 122610245066907) (lf 122610245066907)) (node (lf 974903) (lf 7674566193072293806102) (lf 974903) (lf 974903))) (node (node (lf 4228079639) (lf 125353251864660) (lf 4228079639) (lf 4228079639)) (node (lf 5436416071) (lf 1080976068271767610) (lf 5436416071) (lf 5436416071)) (node (lf 1013431976714764496) (lf 1022438075651555408) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211543) (lf 127553684439066) (lf 3211543) (lf 3211543)))) (node (node (node (lf 303109) (lf 3506533) (lf 120958090969136) (lf 303109)) (node (lf 11879653541) (lf 117653516009516) (lf 11879653541) (lf 11879653541)) (node (lf 53331750395921) (lf 9150566962934502342742) (lf 53331750395921) (lf 53331750395921)) (node (lf 811083) (lf 7231799294908138962958) (lf 811083) (lf 811083))) (node (node (lf 783705509597364358) (lf 136348368306220) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12282388627) (lf 8486421103894734667822) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 1022425976996937748) (lf 122609976533143) (lf 122609976533143)) (node (lf 1085498367650955440) (lf 8191048004439824875540) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5973155865) (lf 112159246352442) (lf 5973155865) (lf 5973155865)) (node (lf 12819292335) (lf 1117024657037197364) (lf 12819292335) (lf 12819292335)) (node (lf 6510321741) (lf 1022421580158320678) (lf 6510321741) (lf 6510321741)) (node (lf 136905775325369) (lf 8117396137233185439766) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15100813465) (lf 1026938371845161046) (lf 15100813465) (lf 15100813465)) (node (lf 14564335817) (lf 1026940568519524410) (lf 14564335817) (lf 14564335817)) (node (lf 107598678076773038304280612) (lf 1044959923018727518) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522861) (lf 7305793446681575456800) (lf 3522861) (lf 3522861)))) (node (node (node (lf 598023) (lf 3359091) (lf 8191345261806441168952) (lf 598023)) (node (lf 11068532859376786292772) (lf 123151745450028) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123709085556937) (lf 9150666044325327929434) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056363) (lf 8191048001141289992206) (lf 2056363) (lf 2056363))) (node (node (lf 11879456909) (lf 1035923580733145134) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957911) (lf 8855446057362144362542) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332377) (lf 1022438071759241238) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007219) (lf 7969822183543728963604) (lf 2007219) (lf 2007219))) (node (node (lf 10805797013) (lf 126452897726522) (lf 10805797013) (lf 10805797013)) (node (lf 14161584323) (lf 981884780365381686) (lf 14161584323) (lf 14161584323)) (node (lf 778331) (lf 15235153968) (lf 778331) (lf 778331)) (node (lf 25502253148) (lf 8191345243114743496726) (lf 25502253148) (lf 25502253148))) (node (node (lf 29140078370853) (lf 1026943869269082208) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 1008918473160163404) (lf 1679437) (lf 1679437)) (node (lf 108203214782563847118798886) (lf 7231799293808627335180) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440955) (lf 127554087092256) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384593) (lf 3473789) (lf 114362363281476) (lf 1384593)) (node (lf 131403519221903) (lf 1035951066443415596) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569875) (lf 1022418279878557708) (lf 14698569875) (lf 14698569875)) (node (lf 131957302001868) (lf 91268994875406) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 10403111059) (lf 117656670355508) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 126450682773556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570648) (lf 1130525562596212762) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8121131061) (lf 127553281785876) (lf 8121131061) (lf 8121131061))) (node (node (lf 1220749) (lf 1008918475777507404) (lf 1220749) (lf 1220749)) (node (lf 1026932878649892996) (lf 8412724203990356328502) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332555735073) (lf 1022439173955239998) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293449) (lf 91269800181786) (lf 3293449) (lf 3293449))) (node (node (lf 88859811120682653817520134) (lf 95661001654316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724033677) (lf 8486511192379956658252) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642341) (lf 96766418878476) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457357) (lf 118758262374436) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 90119) (lf 3342673) (lf 6789194543922755797030) (lf 90119)) (node (lf 100617059377319) (lf 981880382318559276) (lf 100617059377319) (lf 100617059377319)) (node (lf 121509793800333) (lf 8855473095452583051340) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789404901) (lf 101164465455116) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7379454317793767374980) (lf 3408255) (lf 8117504250012521594950) (lf 7379454317793767374980)) (node (lf 131404458745999) (lf 95661404356654) (lf 131404458745999) (lf 131404458745999)) (node (lf 46734814781461) (lf 1022439170599796748) (lf 46734814781461) (lf 46734814781461)) (node (lf 909415) (lf 96766553096206) (lf 909415) (lf 909415))) (node (node (lf 7748434236364146507923) (lf 125351036878855) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308765289750364184) (lf 981896874993221684) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 52233044189211) (lf 1022408385615937568) (lf 52233044189211) (lf 52233044189211)) (node (lf 7852564533) (lf 7231817313704694988822) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214813719) (lf 1080976069815566412) (lf 2214813719) (lf 2214813719)) (node (lf 98531217821732469624815622) (lf 8855464076158700388406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12986944728738332016672) (lf 1130525565414785092) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3260685) (lf 8191210137324945391642) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3490139) (lf 7674728336952530599984) (lf 1597575)) (node (lf 7046766631) (lf 918834384642424876) (lf 7046766631) (lf 7046766631)) (node (lf 14966939791) (lf 1080987063388209236) (lf 14966939791) (lf 14966939791)) (node (lf 8855486620552901755048) (lf 5903624714399380570126) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9887797121270329483268) (lf 8926167084) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879702673) (lf 95663149236270) (lf 11879702673) (lf 11879702673)) (node (lf 122610110882003) (lf 1022431474152505358) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507192074449) (lf 8560289127390813863950) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 963870385950048390) (lf 1008906378532012039) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11584834533905444192282) (lf 1008926169741606964) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9224362949183415074970) (lf 1130507971080994852) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16712130775) (lf 6125057705276382412822) (lf 16712130775) (lf 16712130775))) (node (node (lf 4228046863) (lf 131950321729620) (lf 4228046863) (lf 4228046863)) (node (lf 7047028805) (lf 125351037141050) (lf 7047028805) (lf 7047028805)) (node (lf 1013430876934635680) (lf 16846028880) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244321) (lf 7231916398394055458848) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1613957) (lf 3457383) (lf 8560145035292481929272) (lf 1613957)) (node (lf 15637881001) (lf 131948912001068) (lf 15637881001) (lf 15637881001)) (node (lf 12396716473473078722576) (lf 9150611998930776129622) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1941731) (lf 8559964868217642598414) (lf 1941731) (lf 1941731))) (node (node (lf 5435957263) (lf 95661404307463) (lf 5435957263) (lf 5435957263)) (node (lf 11363716797751741530148) (lf 1035923578652622894) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9076798002144061571222) (lf 15234924564) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974947) (lf 8191075026037589147668) (lf 974947) (lf 974947))) (node (node (lf 12416393365) (lf 119852807700485) (lf 12416393365) (lf 12416393365)) (node (lf 12819308721) (lf 1008906378532044854) (lf 12819308721) (lf 12819308721)) (node (lf 15101305037) (lf 1044959919260631078) (lf 15101305037) (lf 15101305037)) (node (lf 1121531563521933528) (lf 104463671476246) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15100813457) (lf 1117010364392734806) (lf 15100813457) (lf 15100813457)) (node (lf 6107521091) (lf 1035951066443415610) (lf 6107521091) (lf 6107521091)) (node (lf 134705812644005) (lf 5682236762817187397644) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309873) (lf 7674737335355692335136) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760605869320014184452) (lf 3252619) (lf 107764890763326) (lf 79791760605869320014184452)) (node (lf 26941189349391) (lf 981902372551442476) (lf 26941189349391) (lf 26941189349391)) (node (lf 132506252353737) (lf 9150621011627589025888) (lf 132506252353737) (lf 132506252353737)) (node (lf 925805) (lf 7231844330904412749838) (lf 925805) (lf 925805))) (node (node (lf 7674638256168252850316) (lf 1116988373152940039) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015642841255) (lf 918834384642424884) (lf 105015642841255) (lf 105015642841255)) (node (lf 103972048137830297584074776) (lf 16845553686) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056419) (lf 7969849205141493235732) (lf 2056419) (lf 2056419))) (node (node (lf 1269909) (lf 136348368306234) (lf 1269909) (lf 1269909)) (node (lf 55531042054213) (lf 8043744286519220420662) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967070935) (lf 1022424879901212728) (lf 14967070935) (lf 14967070935)) (node (lf 210014640652350) (lf 6493974574551758274586) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 88255274414894044026257412) (lf 1080987064931844192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 51132727140421) (lf 8043744298613848326220) (lf 51132727140421) (lf 51132727140421)) (node (lf 9076870068535266394310) (lf 84671790792716) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3547567) (lf 96768029491236) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3490133) (lf 8560118003799113007142) (lf 155659)) (node (lf 127005338427555) (lf 1116988373152940076) (lf 127005338427555) (lf 127005338427555)) (node (lf 8707800064226900869260) (lf 1008923970718318676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789404841) (lf 7969876222341210996748) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403029131) (lf 3539327) (lf 122059079008326) (lf 10403029131)) (node (lf 8781505959783715651726) (lf 981880382318608430) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 51132995510293) (lf 16845471756) (lf 51132995510293) (lf 51132995510293)) (node (lf 1974511) (lf 104463134605326) (lf 1974511) (lf 1974511))) (node (node (lf 83572884127876) (lf 136347495333895) (lf 83572884127876) (lf 83572884127876)) (node (lf 12416639145) (lf 1117004865827602484) (lf 12416639145) (lf 12416639145)) (node (lf 12765570287955625001034) (lf 1022425977802244128) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2023543) (lf 84672461881366) (lf 2023543) (lf 2023543))) (node (node (lf 2214780943) (lf 117656804573268) (lf 2214780943) (lf 2214780943)) (node (lf 14430036163) (lf 9150666024534118629430) (lf 14430036163) (lf 14430036163)) (node (lf 123710025179345) (lf 1022435875957178438) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178773) (lf 114359544709146) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335443) (lf 3408225) (lf 8117459201921619902512) (lf 1335443)) (node (lf 3825606697) (lf 1008906378532012076) (lf 3825606697) (lf 3825606697)) (node (lf 999913480043151502) (lf 1117018059967332436) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 909421) (lf 81373390077966) (lf 909421) (lf 909421))) (node (node (lf 1171471) (lf 123154228576300) (lf 1171471) (lf 1171471)) (node (lf 16174686353) (lf 1026916379263451182) (lf 16174686353) (lf 16174686353)) (node (lf 135804653084887) (lf 16845488142) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507057856689) (lf 5903633724897170210836) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3825410071) (lf 1035927978913873974) (lf 3825410071) (lf 3825410071)) (node (lf 4228341815) (lf 1026943867054456884) (lf 4228341815) (lf 4228341815)) (node (lf 53332555817037) (lf 1022438072698765348) (lf 53332555817037) (lf 53332555817037)) (node (lf 16577650871) (lf 7969741119849947774998) (lf 16577650871) (lf 16577650871))) (node (node (lf 10551960982613844508694) (lf 136348502523988) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 13490512069) (lf 981902372551442490) (lf 13490512069) (lf 13490512069)) (node (lf 1876195) (lf 15235481688) (lf 1876195) (lf 1876195)) (node (lf 3260709) (lf 96767761055776) (lf 3260709) (lf 3260709)))) (node (node (node (lf 319495) (lf 3457387) (lf 8117450199120411656248) (lf 319495)) (node (lf 3959791659) (lf 981896874993221676) (lf 3959791659) (lf 3959791659)) (node (lf 16174948557) (lf 8412724223781565628506) (lf 16174948557) (lf 16174948557)) (node (lf 1958115) (lf 6789095451536813932558) (lf 1958115) (lf 1958115))) (node (node (lf 3288604689) (lf 963865986695086126) (lf 3288604689) (lf 3288604689)) (node (lf 34638441930791) (lf 9150548926545760272430) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 1022407285433204758) (lf 1777753) (lf 1777753)) (node (lf 811059) (lf 90169885884436) (lf 811059) (lf 811059))) (node (node (lf 14564139161) (lf 123151745236997) (lf 14564139161) (lf 14564139161)) (node (lf 1450145) (lf 1116992771199549494) (lf 1450145) (lf 1450145)) (node (lf 6510338139) (lf 1022425978875985968) (lf 6510338139) (lf 6510338139)) (node (lf 1121531562716496056) (lf 8191237156723686408214) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11476967587) (lf 1026940570868416602) (lf 11476967587) (lf 11476967587)) (node (lf 14698520779) (lf 1080989262411497530) (lf 14698520779) (lf 14698520779)) (node (lf 9003074085041039229092) (lf 7305550241306580729868) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424567) (lf 114359947362336) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1384583) (lf 3449251) (lf 118760007204926) (lf 1384583)) (node (lf 91277957943850287122169870) (lf 1080981565829988396) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839167571) (lf 1022395190134030348) (lf 5839167571) (lf 5839167571)) (node (lf 7315693645) (lf 8191075022739054264334) (lf 7315693645) (lf 7315693645))) (node (node (lf 3422724115) (lf 3892740103) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322647) (lf 1008906378532012084) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622509721) (lf 1022413882771505178) (lf 123709622509721) (lf 123709622509721)) (node (lf 1859763) (lf 107762072190996) (lf 1859763) (lf 1859763))) (node (node (lf 1810587) (lf 112155823800327) (lf 1810587) (lf 1810587)) (node (lf 97926681115941660810297348) (lf 8855401025763917086774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690051153) (lf 1022438074040942648) (lf 53332690051153) (lf 53332690051153)) (node (lf 3416479) (lf 7305631313796454940698) (lf 3416479) (lf 3416479))) (node (node (lf 1026913085091496068) (lf 1080989263955099748) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100344827939109294114947140) (lf 9150548943038434689100) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870067985174806694) (lf 8117288045344570212364) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342661) (lf 104464611000356) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548883) (lf 3178841) (lf 120957419880486) (lf 548883)) (node (lf 8486285992611741450374) (lf 5637570604) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966989003) (lf 1117010363385823316) (lf 14966989003) (lf 14966989003)) (node (lf 132506789388489) (lf 108861046964236) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476787339) (lf 8926167047) (lf 122059750096976) (lf 11476787339)) (node (lf 62125695688749) (lf 1116988373152989230) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775721031) (lf 1022405085873045518) (lf 52232775721031) (lf 52232775721031)) (node (lf 1958063) (lf 108861181181966) (lf 1958063) (lf 1958063))) (node (node (lf 100615582834835) (lf 918834388467810358) (lf 100615582834835) (lf 100615582834835)) (node (lf 136901614297241) (lf 125351037141044) (lf 136901614297241) (lf 136901614297241)) (node (lf 12765570287405265141786) (lf 1022439171941974048) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 8121147447) (lf 7010483406417541988374) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375612431) (lf 123154228576340) (lf 6375612431) (lf 6375612431)) (node (lf 8486466154191170060422) (lf 1008918473160097850) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709890961569) (lf 15235334214) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293461) (lf 8191345245313766752282) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1089541) (lf 3375461) (lf 114361021104176) (lf 1089541)) (node (lf 11879653543) (lf 1116992771199516716) (lf 11879653543) (lf 11879653543)) (node (lf 1071978770662473870) (lf 8265123247394833252438) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 909411) (lf 6493929531958414721038) (lf 909411) (lf 909411))) (node (node (lf 9731956875) (lf 126452763508780) (lf 9731956875) (lf 9731956875)) (node (lf 3959857203) (lf 918829987132964910) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415255) (lf 1130504671472320532) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367919587504) (lf 5903651739295679725588) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5972893717) (lf 1080963975187660854) (lf 5972893717) (lf 5972893717)) (node (lf 4228309039) (lf 1117018059967332404) (lf 4228309039) (lf 4228309039)) (node (lf 6241869901) (lf 16845668388) (lf 6241869901) (lf 6241869901)) (node (lf 13872496543863466164280) (lf 8191147084731138834454) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6509830161) (lf 1008923973335646294) (lf 6509830161) (lf 6509830161)) (node (lf 14027399365) (lf 1080981565829988410) (lf 14027399365) (lf 14027399365)) (node (lf 1876069) (lf 14764761180) (lf 1876069) (lf 1876069)) (node (lf 3375405) (lf 8117423164328507850784) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1368199) (lf 3408241) (lf 114361557975096) (lf 1368199)) (node (lf 95668988559498) (lf 1117004865827602476) (lf 95668988559498) (lf 95668988559498)) (node (lf 16175079633) (lf 9150612001129799385178) (lf 16175079633) (lf 16175079633)) (node (lf 1859787) (lf 7674539167076483022862) (lf 1859787) (lf 1859787))) (node (node (lf 10805715087) (lf 1008901983103090734) (lf 10805715087) (lf 10805715087)) (node (lf 34638307581975) (lf 9150566940944269787182) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 1022425977131155478) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056437) (lf 96766955749396) (lf 2056437) (lf 2056437))) (node (node (lf 14698111123) (lf 125353251864634) (lf 14698111123) (lf 14698111123)) (node (lf 4765294659) (lf 8412634131997808754742) (lf 4765294659) (lf 4765294659)) (node (lf 794719) (lf 1022439173015715888) (lf 794719) (lf 794719)) (node (lf 208914994790492) (lf 114359276273686) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 12013887651) (lf 1080983766396960858) (lf 12013887651) (lf 12013887651)) (node (lf 1663115) (lf 1117024657037197370) (lf 1663115) (lf 1663115)) (node (lf 1892455) (lf 6051198665889813790732) (lf 1892455) (lf 1892455)) (node (lf 3309881) (lf 120957017227296) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1384581) (lf 3391869) (lf 127556100358206) (lf 1384581)) (node (lf 105015240155303) (lf 1080983764853276716) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134467) (lf 1022407284762116108) (lf 14430134467) (lf 14430134467)) (node (lf 16175177957) (lf 7305649321597894688782) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403094675) (lf 8926167092) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 117653516009524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930329) (lf 1022435873004388378) (lf 136904298930329) (lf 136904298930329)) (node (lf 991349) (lf 8191345242015231868948) (lf 991349) (lf 991349))) (node (node (lf 1319053) (lf 981896877879017548) (lf 1319053) (lf 1319053)) (node (lf 8412634141899923931268) (lf 8486484158687564480566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332689952801) (lf 972881979761164350) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211529) (lf 8191075029336124031002) (lf 3211529) (lf 3211529))) (node (node (lf 56628540203047) (lf 1080990363466727526) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713566560397) (lf 8855419052257054507084) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642343) (lf 7231916387398939181068) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293511) (lf 107763145932836) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 8560118009296671146032) (lf 1335429)) (node (lf 1384489) (lf 125351036878892) (lf 1384489) (lf 1384489)) (node (lf 16040845521) (lf 1080983764853276756) (lf 16040845521) (lf 16040845521)) (node (lf 136905372803273) (lf 122055186694156) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7453250302387237781643) (lf 100064484048940) (lf 122060555403356) (lf 7453250302387237781643)) (node (lf 11216124826914795094032) (lf 8043600166933097791534) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038939215151174) (lf 1022413881966198798) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312605488510992464) (lf 8191327224318187470862) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 819738705199775878) (lf 963870384741597238) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1414164371814629418) (lf 981902372551442484) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245001371) (lf 1022408385884373028) (lf 122610245001371) (lf 122610245001371)) (node (lf 7986798679) (lf 8117288050842128351254) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375563287) (lf 125351037140999) (lf 6375563287) (lf 6375563287)) (node (lf 5973286983) (lf 1117004865827602490) (lf 5973286983) (lf 5973286983)) (node (lf 8302034753247350751392) (lf 1022439175163199568) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3293463) (lf 7231862355198526914592) (lf 3293463) (lf 3293463)))) (node (node (node (lf 565253) (lf 3539301) (lf 122057602613296) (lf 565253)) (node (lf 12416524453) (lf 119852807700524) (lf 12416524453) (lf 12416524453)) (node (lf 62128917192777) (lf 8412724221582542372950) (lf 62128917192777) (lf 62128917192777)) (node (lf 811051) (lf 7305586271203111387150) (lf 811051) (lf 811051))) (node (node (lf 1187857) (lf 95666437521454) (lf 1187857) (lf 1187857)) (node (lf 100067571941522) (lf 8855355985369596788782) (lf 100067571941522) (lf 100067571941522)) (node (lf 135804653068439) (lf 1022431474555158548) (lf 135804653068439) (lf 135804653068439)) (node (lf 1085497268139327664) (lf 6493974571253223391252) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10268893333) (lf 8926167098) (lf 10268893333) (lf 10268893333)) (node (lf 12819284142) (lf 918834384642457654) (lf 12819284142) (lf 12819284142)) (node (lf 6241820749) (lf 1022425978204897318) (lf 6241820749) (lf 6241820749)) (node (lf 136905641238745) (lf 8560117995003019984918) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1319057) (lf 1035945571099918422) (lf 1319057) (lf 1319057)) (node (lf 15638077641) (lf 1035947767908483130) (lf 15638077641) (lf 15638077641)) (node (lf 107598678076771388835266596) (lf 15235530846) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359023) (lf 7674728328156437577760) (lf 3359023) (lf 3359023)))) (node (node (node (lf 204817) (lf 3391859) (lf 120958627840056) (lf 204817)) (node (lf 11068532859376786292748) (lf 125351037141036) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 132505178579145) (lf 8486529217773582450784) (lf 132505178579145) (lf 132505178579145)) (node (lf 1663147) (lf 84671925010446) (lf 1663147) (lf 1663147))) (node (node (lf 14026940557) (lf 1035923580867362862) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091751) (lf 9150593962542034059310) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865689) (lf 1022439171270885398) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056439) (lf 8117396136133673811988) (lf 2056439) (lf 2056439))) (node (node (lf 10805797005) (lf 131948912001029) (lf 10805797005) (lf 10805797005)) (node (lf 13624729795) (lf 1008906378532257846) (lf 13624729795) (lf 13624729795)) (node (lf 778327) (lf 16845766704) (lf 778327) (lf 778327)) (node (lf 208914994790492) (lf 120956346138646) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 55528357437477) (lf 1026943869403299936) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921869) (lf 1026932871938080844) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407277777063) (lf 7674521151578461880332) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473723) (lf 91270471270436) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646737) (lf 3506557) (lf 118760409858116) (lf 1646737)) (node (lf 105015105904807) (lf 1080987063388209196) (lf 105015105904807) (lf 105015105904807)) (node (lf 981902380672499858) (lf 1022425976460066828) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1957999) (lf 6789194530728616263694) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 119855693643828) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 131948912001076) (lf 1515577) (lf 1515577)) (node (lf 1117012018962432152) (lf 1044959918455324698) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 958565) (lf 5903651740395191353366) (lf 958565) (lf 958565))) (node (node (lf 14832279693) (lf 1026932874152804428) (lf 14832279693) (lf 14832279693)) (node (lf 1630279) (lf 8486511180285328752694) (lf 1630279) (lf 1630279)) (node (lf 53332287299617) (lf 1044959920871243838) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326217) (lf 6789194537325686030362) (lf 3326217) (lf 3326217))) (node (node (lf 88859811120685952419553286) (lf 819750793317302316) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130306960662733) (lf 8855446073854818779212) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129454227529) (lf 7231952416195958210572) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490125) (lf 8191345250811324891172) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155655) (lf 3375445) (lf 8560081975002093977638) (lf 155655)) (node (lf 127005338443943) (lf 1008901980485435436) (lf 127005338443943) (lf 127005338443943)) (node (lf 130305886822541) (lf 9150621000632472748108) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835916005) (lf 104463000387596) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1006739467) (lf 3441023) (lf 114362497499206) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 918829986595897390) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 51133264076869) (lf 1130525561656688652) (lf 51133264076869) (lf 51133264076869)) (node (lf 7449927727) (lf 101164599672846) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182836929063844724740) (lf 126452763508788) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94300641405253634983526424) (lf 1008918473160097844) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 51133398278171) (lf 1022413883174158368) (lf 51133398278171) (lf 51133398278171)) (node (lf 7852433461) (lf 7674539171474529533974) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214813711) (lf 1117004866700378188) (lf 2214813711) (lf 2214813711)) (node (lf 14430052551) (lf 9150611981338590085174) (lf 14430052551) (lf 14430052551)) (node (lf 123710025212121) (lf 15235317828) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293453) (lf 104463939911706) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3539291) (lf 8117450194722365145136) (lf 1204363)) (node (lf 3288670245) (lf 100061195714604) (lf 3288670245) (lf 3288670245)) (node (lf 14966907023) (lf 1117015860944044116) (lf 14966907023) (lf 14966907023)) (node (lf 9150634525732254580904) (lf 6493920524759159963662) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13758472331) (lf 9060384812) (lf 13758472331) (lf 13758472331)) (node (lf 16174686383) (lf 963865983540740142) (lf 16174686383) (lf 16174686383)) (node (lf 119311441748167) (lf 1022435872199081998) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192074417) (lf 122055320911886) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1253401) (lf 1008906381149601846) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 1035947767908483124) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 1022424878559035428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130743) (lf 90170020102166) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375530511) (lf 131950455947348) (lf 6375530511) (lf 6375530511)) (node (lf 5973352521) (lf 126450682986554) (lf 5973352521) (lf 5973352521)) (node (lf 1859683) (lf 1022438076188426328) (lf 1859683) (lf 1859683)) (node (lf 3277089) (lf 7305703374689027883040) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1105927) (lf 3211625) (lf 104465953177656) (lf 1105927)) (node (lf 8560118009301034123428) (lf 136347495383084) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 101553901350691461164236816) (lf 8855473100950141190230) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056429) (lf 82472901722126) (lf 2056429) (lf 2056429))) (node (node (lf 2214731789) (lf 918829990421299246) (lf 2214731789) (lf 2214731789)) (node (lf 11363716797751741530132) (lf 1080959575597416494) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9076770979996205891734) (lf 16845537300) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974931) (lf 87970862596116) (lf 974931) (lf 974931))) (node (node (lf 14563877013) (lf 119855693643834) (lf 14563877013) (lf 14563877013)) (node (lf 12819243169) (lf 1026920777309962294) (lf 12819243169) (lf 12819243169)) (node (lf 123160135155916) (lf 15235072038) (lf 123160135155916) (lf 123160135155916)) (node (lf 1121531563521933496) (lf 7305793441184017317910) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2617548835) (lf 1008926172224684122) (lf 2617548835) (lf 2617548835)) (node (lf 12175256454401242972170) (lf 1080987063388209210) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 128108474179749) (lf 5903597691702104670220) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375413) (lf 8560181050895361425440) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1106053) (lf 3375481) (lf 108864402407486) (lf 1106053)) (node (lf 34637904994343) (lf 1008923970718318636) (lf 34637904994343) (lf 34637904994343)) (node (lf 132506252353681) (lf 9150666047623862812768) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584194637) (lf 7674566188674247294990) (lf 7584194637) (lf 7584194637))) (node (node (lf 1204243) (lf 100064484048948) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 100061195714612) (lf 105015642841239) (lf 105015642841239)) (node (lf 103972048137830297449857048) (lf 1022405086678351898) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2056403) (lf 8117423157731438084116) (lf 2056403) (lf 2056403))) (node (node (lf 14832328853) (lf 136348502523962) (lf 14832328853) (lf 14832328853)) (node (lf 55531042086981) (lf 8265105215404137693238) (lf 55531042086981) (lf 55531042086981)) (node (lf 123160269373654) (lf 1022425979412856888) (lf 123160269373654) (lf 123160269373654)) (node (lf 210014640521278) (lf 6789122479731647971354) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 88255274414894044227608580) (lf 1035953267547095140) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 44535388872717) (lf 8265105227498765598796) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266394278) (lf 6493974566855176880140) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195205) (lf 8117396144929766834212) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286731) (lf 3359063) (lf 101166210285606) (lf 286731)) (node (lf 127005875298467) (lf 100059182432300) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854109071898132620) (lf 1026938369496236116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835915977) (lf 8117450174931155845132) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476770955) (lf 9060122629) (lf 127556637229126) (lf 11476770955)) (node (lf 8781505959783715618958) (lf 1008901980485484590) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726248130400632900) (lf 1130484879860072462) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194287) (lf 7674728318260832927758) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237015) (lf 136348502523956) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 117653516222516) (lf 12416639129) (lf 12416639129)) (node (lf 12765570287955625000986) (lf 1022431475360464928) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 991351) (lf 6125039690877872898070) (lf 991351) (lf 991351))) (node (node (lf 4228128791) (lf 119855693643860) (lf 4228128791) (lf 4228128791)) (node (lf 15503777987) (lf 112155823800378) (lf 15503777987) (lf 15503777987)) (node (lf 123710025179297) (lf 1022438074980466758) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195157) (lf 8117540254620284813338) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3473761) (lf 8560181059691454447664) (lf 1597587)) (node (lf 7046832169) (lf 1026920777309929516) (lf 7046832169) (lf 7046832169)) (node (lf 1071971074081079438) (lf 1080990361923141716) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 893027) (lf 5682272792713718054926) (lf 893027) (lf 893027))) (node (node (lf 3154255887) (lf 123154362794028) (lf 3154255887) (lf 3154255887)) (node (lf 1080961229026295952) (lf 1035923578652409902) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122610110881943) (lf 1022405086275698708) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507057660081) (lf 6124994653782087483412) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5972893719) (lf 1080963973643681797) (lf 5972893719) (lf 5972893719)) (node (lf 4228341807) (lf 1080987063388209204) (lf 4228341807) (lf 4228341807)) (node (lf 6510321755) (lf 1022439172210409508) (lf 6510321755) (lf 6510321755)) (node (lf 2039929) (lf 8117315072439892623382) (lf 2039929) (lf 2039929))) (node (node (lf 10551960982613844508686) (lf 981902375437156438) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 14027399367) (lf 1008923970718318650) (lf 14027399367) (lf 14027399367)) (node (lf 1892579) (lf 16846094424) (lf 1892579) (lf 1892579)) (node (lf 3309861) (lf 7969822190140798730272) (lf 3309861) (lf 3309861)))) (node (node (node (lf 581639) (lf 3539307) (lf 107764488110136) (lf 581639)) (node (lf 3959808043) (lf 1008918473160097836) (lf 3959808043) (lf 3959808043)) (node (lf 14027432081) (lf 8486511200076538052698) (lf 14027432081) (lf 14027432081)) (node (lf 2056431) (lf 7010456380421731205134) (lf 2056431) (lf 2056431))) (node (node (lf 5436088337) (lf 963865986829303854) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930775) (lf 8265123225404600696878) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348821) (lf 1022408384944848918) (lf 53332287348821) (lf 53332287348821)) (node (lf 679987) (lf 91269397528596) (lf 679987) (lf 679987))) (node (node (lf 7969822190145161576596) (lf 123154228576314) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416589985) (lf 918834385179476022) (lf 12416589985) (lf 12416589985)) (node (lf 6510338139) (lf 1022431476434206768) (lf 6510338139) (lf 6510338139)) (node (lf 1121530463204868280) (lf 107762206408726) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12013838499) (lf 1035947769988956250) (lf 12013838499) (lf 12013838499)) (node (lf 13758980235) (lf 1117018059967332410) (lf 13758980235) (lf 13758980235)) (node (lf 8707908163813707907236) (lf 7674485122781442850828) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211577) (lf 8191327234213792120864) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1646727) (lf 3187075) (lf 8191345265104976052286) (lf 1646727)) (node (lf 91277957943849737030778894) (lf 1117010363385823276) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6107603027) (lf 1022399588180606988) (lf 6107603027) (lf 6107603027)) (node (lf 7315693613) (lf 8560009904213916385294) (lf 7315693613) (lf 7315693613))) (node (node (lf 5570207763) (lf 112155286732805) (lf 5570207763) (lf 5570207763)) (node (lf 135801968320663) (lf 1080963973643681844) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762043081) (lf 1022421579353014298) (lf 136903762043081) (lf 136903762043081)) (node (lf 1728691) (lf 108861583835156) (lf 1728691) (lf 1728691))) (node (node (lf 10805747853) (lf 112159246417996) (lf 10805747853) (lf 10805747853)) (node (lf 125907840311491) (lf 9150548930943806783542) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690051105) (lf 1044959920468590648) (lf 53332690051105) (lf 53332690051105)) (node (lf 3514795) (lf 7674566195271317061658) (lf 3514795) (lf 3514795))) (node (node (lf 125355399856260) (lf 1117018060839911524) (lf 125355399856260) (lf 125355399856260)) (node (lf 100344827939107644646129676) (lf 8265123241897275113548) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908841) (lf 87970325725196) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 7674728330355460833316) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548899) (lf 3211609) (lf 122056931524646) (lf 548899)) (node (lf 8486322021408760414342) (lf 117653515960364) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027415695) (lf 1008926169741606996) (lf 14027415695) (lf 14027415695)) (node (lf 132506789388457) (lf 114358605185036) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624270987) (lf 95666437472300) (lf 127557308317776) (lf 13624270987)) (node (lf 62125695672361) (lf 819750793585803310) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775720983) (lf 1022407284896333838) (lf 52232775720983) (lf 52232775720983)) (node (lf 1974385) (lf 8117504219226196017166) (lf 1974385) (lf 1974385))) (node (node (lf 118207768879251) (lf 918834388602028086) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622825) (lf 126450682986548) (lf 16711622825) (lf 16711622825)) (node (lf 122610379350227) (lf 1044959918857977888) (lf 122610379350227) (lf 122610379350227)) (node (lf 974951) (lf 7231844335302459260950) (lf 974951) (lf 974951))) (node (node (lf 6375858209) (lf 123151745449991) (lf 6375858209) (lf 6375858209)) (node (lf 1646665) (lf 1026932871938015290) (lf 1646665) (lf 1646665)) (node (lf 123709890896033) (lf 16845946950) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326229) (lf 120956614574106) (lf 3326229) (lf 3326229)))) (node (node (node (lf 106501) (lf 3424613) (lf 118759067680816) (lf 106501)) (node (lf 12416524455) (lf 112155286781996) (lf 12416524455) (lf 12416524455)) (node (lf 1712209) (lf 8412697199984778100822) (lf 1712209) (lf 1712209)) (node (lf 909387) (lf 6789077437138304417806) (lf 909387) (lf 909387))) (node (node (lf 11745239183) (lf 131950321729580) (lf 11745239183) (lf 11745239183)) (node (lf 3959873587) (lf 8043699246124900122670) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631447) (lf 1022421578950361108) (lf 122609976631447) (lf 122609976631447)) (node (lf 8892402629997261095088) (lf 6493947549655459119124) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825475609) (lf 1116992772072472630) (lf 3825475609) (lf 3825475609)) (node (lf 516151) (lf 1080990361923141684) (lf 516151) (lf 516151)) (node (lf 53332555767885) (lf 1022413883576811558) (lf 53332555767885) (lf 53332555767885)) (node (lf 13872496543863466033208) (lf 96767089967126) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1297089471455625232) (lf 1026938371710943318) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14564270277) (lf 1117010363385823290) (lf 14564270277) (lf 14564270277)) (node (lf 57731139018789) (lf 15235514460) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391789) (lf 8191210140623480274976) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1630343) (lf 3457393) (lf 8117540271112959230008) (lf 1630343)) (node (lf 26941055131661) (lf 117653516222508) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206673) (lf 8855473103149164445786) (lf 15101206673) (lf 15101206673)) (node (lf 1859755) (lf 7969687072256372719630) (lf 1859755) (lf 1859755))) (node (node (lf 11879456911) (lf 1026916381478387758) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730989123407855654) (lf 8412724199592309817390) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348761) (lf 1022431474689376278) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007267) (lf 7231952420594004721684) (lf 2007267) (lf 2007267))) (node (node (lf 14698111115) (lf 125353386082362) (lf 14698111115) (lf 14698111115)) (node (lf 13356277955) (lf 8855355989767643299894) (lf 13356277955) (lf 13356277955)) (node (lf 6376087639) (lf 1044959919931719728) (lf 6376087639) (lf 6376087639)) (node (lf 25502318700) (lf 8117540252421261557782) (lf 25502318700) (lf 25502318700))) (node (node (lf 8338730055520019054755) (lf 1117012563281772634) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698504387) (lf 963882476215369804) (lf 14698504387) (lf 14698504387)) (node (lf 57731273252903) (lf 7231790286609372577804) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359035) (lf 8560289137286418513952) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646725) (lf 3416479) (lf 8117459212916736180292) (lf 1646725)) (node (lf 97318524477583) (lf 1117012562409111596) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134419) (lf 1022408384273760268) (lf 14430134419) (lf 14430134419)) (node (lf 16175177933) (lf 90169483231246) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013707411) (lf 5637570567) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 119852807700532) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117015867454570696) (lf 1022438072027676698) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121131109) (lf 120956211920916) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832377997) (lf 981896878013235276) (lf 14832377997) (lf 14832377997)) (node (lf 1026930679425286276) (lf 8855419040162426601526) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332555800657) (lf 1022435875420307518) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227913) (lf 87971265249306) (lf 3227913) (lf 3227913))) (node (node (lf 88858040197222780681601030) (lf 1117019160351539302) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121510062301381) (lf 9150566957436944203852) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454243913) (lf 7674638245168773726220) (lf 62129454243913) (lf 62129454243913)) (node (lf 3342663) (lf 108862657576996) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 101166881374256) (lf 1138823)) (node (lf 2751782949) (lf 131948911951916) (lf 2751782949) (lf 2751782949)) (node (lf 14966988943) (lf 1117012562409111636) (lf 14966988943) (lf 14966988943)) (node (lf 136905372803241) (lf 127552744914956) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1155085) (lf 100059182366727) (lf 127558113624156) (lf 1155085)) (node (lf 11216124826914660876304) (lf 8264961095818015064110) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103367511432038939215151126) (lf 1022418280012775438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312605488510992432) (lf 118756785979406) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 963853893275631750) (lf 981884783251111990) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1414164371814629402) (lf 1008923970718318644) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224371956933029675210) (lf 1022413883442593828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 7986798647) (lf 8191075027137100775446) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228079631) (lf 125353386082388) (lf 4228079631) (lf 4228079631)) (node (lf 7047028807) (lf 117653516222522) (lf 7047028807) (lf 7047028807)) (node (lf 1013431976714764448) (lf 1130525566220091472) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326231) (lf 90170691190816) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1155205) (lf 3359079) (lf 127555160834096) (lf 1155205)) (node (lf 15637749925) (lf 123151745237036) (lf 15637749925) (lf 15637749925)) (node (lf 62128917192721) (lf 8486511197877514797142) (lf 62128917192721) (lf 62128917192721)) (node (lf 614443) (lf 7674521152677973508110) (lf 614443) (lf 614443))) (node (node (lf 1140973581) (lf 819750798753185838) (lf 1140973581) (lf 1140973581)) (node (lf 31339638579237) (lf 9150503890549486485550) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116066455) (lf 1022435872601735188) (lf 135804116066455) (lf 135804116066455)) (node (lf 974965) (lf 6789122476433113088020) (lf 974965) (lf 974965))) (node (node (lf 10805780631) (lf 9060384826) (lf 10805780631) (lf 10805780631)) (node (lf 1564857) (lf 100061195747382) (lf 1564857) (lf 1564857)) (node (lf 123709890977997) (lf 1022431475763118118) (lf 123709890977997) (lf 123709890977997)) (node (lf 136905641238713) (lf 101165136543766) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15100813457) (lf 1080981567239487574) (lf 15100813457) (lf 15100813457)) (node (lf 15638143177) (lf 1080983764853276730) (lf 15638143177) (lf 15638143177)) (node (lf 130307766132933) (lf 16846143582) (lf 130307766132933) (lf 130307766132933)) (node (lf 3457327) (lf 8117450185926272122912) (lf 3457327) (lf 3457327)))) (node (node (node (lf 335889) (lf 3424627) (lf 122058139484216) (lf 335889)) (node (lf 11068532857727317475340) (lf 126450682986540) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 132506252353741) (lf 8855464099248444571744) (lf 132506252353741) (lf 132506252353741)) (node (lf 9224444023323630321834) (lf 6493974567954688507918) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879587985) (lf 1080959577006932014) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091735) (lf 8486529190285791756334) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769417) (lf 1044959918186889238) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023651) (lf 8560117993903508357140) (lf 2023651) (lf 2023651))) (node (node (lf 1319067) (lf 131950321729594) (lf 1319067) (lf 1319067)) (node (lf 14161600707) (lf 1026920777310175286) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195735) (lf 1022421581366280248) (lf 123710025195735) (lf 123710025195735)) (node (lf 208914994790492) (lf 8560289131788860375062) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 55528894341157) (lf 1035951068523839584) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132458688581) (lf 1035940071327039564) (lf 51132458688581) (lf 51132458688581)) (node (lf 128108608413863) (lf 8117243009348296425484) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506491) (lf 6789194542823244169252) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384601) (lf 3539325) (lf 120959433146436) (lf 1384601)) (node (lf 96218744414351) (lf 1117015860944044076) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972369477) (lf 1022431474018287628) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584211047) (lf 7305703364793423233038) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161207443) (lf 123154228576308) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136309) (lf 136347495383092) (lf 66524279136309) (lf 66524279136309)) (node (lf 9150593986187843141784) (lf 15234973722) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 958549) (lf 6493947550754970746902) (lf 958549) (lf 958549))) (node (node (lf 1810581) (lf 1035940073407561804) (lf 1810581) (lf 1810581)) (node (lf 56630687899719) (lf 8855446061760190873654) (lf 56630687899719) (lf 56630687899719)) (node (lf 12986944728738600517712) (lf 12751495230) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178765) (lf 7010555466210603302938) (lf 3178765) (lf 3178765))) (node (node (lf 96218610196643) (lf 95661404307500) (lf 96218610196643) (lf 96218610196643)) (node (lf 121510062301325) (lf 8486529206778466173004) (lf 121510062301325) (lf 121510062301325)) (node (lf 66527500738633) (lf 7305739392490930634764) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211601) (lf 120957285662756) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 286727) (lf 3424597) (lf 96768163708966) (lf 286727)) (node (lf 127005875314855) (lf 1026916379263352876) (lf 127005875314855) (lf 127005875314855)) (node (lf 8707854109071898132676) (lf 9150666036628746534988) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803303) (lf 7305793435686459179020) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1812045835) (lf 3473791) (lf 118760544075846) (lf 1812045835)) (node (lf 8781505959783715651750) (lf 95663149187118) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51133264076821) (lf 1044959917515800588) (lf 51133264076821) (lf 51133264076821)) (node (lf 909359) (lf 8117423154432903200782) (lf 909359) (lf 909359))) (node (node (lf 10182981044251920580612) (lf 131950321729588) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11511308765289750265880) (lf 1035940071326974004) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 52232909840411) (lf 1022418281220735008) (lf 52232909840411) (lf 52232909840411)) (node (lf 16712114405) (lf 8117261029244364079126) (lf 16712114405) (lf 16712114405))) (node (node (lf 4228128795) (lf 1117004866834595916) (lf 4228128795) (lf 4228128795)) (node (lf 15503794375) (lf 8855473083357955145782) (lf 15503794375) (lf 15503794375)) (node (lf 123710025212113) (lf 16845930564) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326221) (lf 107762474844186) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3318163) (lf 8560172052492199690288) (lf 1335435)) (node (lf 3825541157) (lf 963870381587218476) (lf 3825541157) (lf 3825541157)) (node (lf 16040845455) (lf 1035953265466703956) (lf 16040845455) (lf 16040845455)) (node (lf 9150666052579047833768) (lf 6789068429939049660430) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13758505101) (lf 117656670355500) (lf 13758505101) (lf 13758505101)) (node (lf 132503030849681) (lf 981880382318657582) (lf 132503030849681) (lf 132503030849681)) (node (lf 119311441748119) (lf 1044959917650018318) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507191877809) (lf 127552879132686) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1677910037) (lf 1026920779524898870) (lf 1677910037) (lf 1677910037)) (node (lf 34638576148527) (lf 1080983764853276724) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810525) (lf 1022431475628900388) (lf 1810525) (lf 1810525)) (node (lf 16577781975) (lf 6789149499130388987926) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375858199) (lf 136348368306260) (lf 6375858199) (lf 6375858199)) (node (lf 7047094345) (lf 131948912214074) (lf 7047094345) (lf 7047094345)) (node (lf 827491) (lf 1022439175700070488) (lf 827491) (lf 827491)) (node (lf 3195173) (lf 7674638256163890004000) (lf 3195173) (lf 3195173)))) (node (node (node (lf 122887) (lf 3359083) (lf 7674728341350577111096) (lf 122887)) (node (lf 1400875) (lf 112155823800364) (lf 1400875) (lf 1400875)) (node (lf 14027432137) (lf 9150621006130030886998) (lf 14027432137) (lf 14027432137)) (node (lf 1941707) (lf 5903651735997144842254) (lf 1941707) (lf 1941707))) (node (node (lf 3288473613) (lf 95666437783598) (lf 3288473613) (lf 3288473613)) (node (lf 11363716796102272647188) (lf 8265105211006091182126) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9076798002144061472918) (lf 1022401787874983958) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974899) (lf 7231862348601457147924) (lf 974899) (lf 974899))) (node (node (lf 12416458905) (lf 119852807700487) (lf 12416458905) (lf 12416458905)) (node (lf 1515697) (lf 1035927976698921014) (lf 1515697) (lf 1515697)) (node (lf 1826911) (lf 16845684774) (lf 1826911) (lf 1826911)) (node (lf 1121531563521802424) (lf 7674728322658879438870) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2886000675) (lf 1008926172358901850) (lf 2886000675) (lf 2886000675)) (node (lf 1679563) (lf 1117015860944044090) (lf 1679563) (lf 1679563)) (node (lf 134705543946405) (lf 6493893502061884063756) (lf 134705543946405) (lf 134705543946405)) (node (lf 3424565) (lf 108862389141536) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1187975) (lf 3408249) (lf 114361960628286) (lf 1187975)) (node (lf 26941189316623) (lf 1026938369496236076) (lf 26941189316623) (lf 26941189316623)) (node (lf 8855446076609772716176) (lf 8855473108646722584676) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584194605) (lf 7969714093854136991758) (lf 7584194605) (lf 7584194605))) (node (node (lf 1543675923) (lf 3892740101) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 963870381587218484) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509769) (lf 1022407285701640218) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056371) (lf 8560145015501272629268) (lf 2056371) (lf 2056371))) (node (node (lf 1269901) (lf 112155823800325) (lf 1269901) (lf 1269901)) (node (lf 97926090784102505085681668) (lf 8412679167994082541622) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843297) (lf 1022431476971077688) (lf 1843297) (lf 1843297)) (node (lf 210014103650366) (lf 7010483408616565243930) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 92370051022980) (lf 1035953267681312868) (lf 92370051022980) (lf 92370051022980)) (node (lf 51132727140365) (lf 8486466156383682871372) (lf 51132727140365) (lf 51132727140365)) (node (lf 8781695141208057757862) (lf 7231844329804901122060) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227973) (lf 8560118002699601379364) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548875) (lf 3408215) (lf 8117423167627042734118) (lf 548875)) (node (lf 127005875364007) (lf 3892740140) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854107422429315212) (lf 1035945568885194836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136904835915945) (lf 107761535320076) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624254603) (lf 100064618266629) (lf 118761215164496) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 1026916379263402030) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726246480931749908) (lf 1022399588314824718) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1958119) (lf 8117450176030667472910) (lf 1958119) (lf 1958119))) (node (node (lf 5838921751) (lf 100064484081718) (lf 5838921751) (lf 5838921751)) (node (lf 16711622839) (lf 119852807913524) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287955624935450) (lf 1022435873407041568) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 8121147495) (lf 6493974572352735019030) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375612439) (lf 119852807913479) (lf 6375612439) (lf 6375612439)) (node (lf 127008023044291) (lf 963882476215304250) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025113761) (lf 1022439174492110918) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227925) (lf 8191327230915257237530) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597603) (lf 3490145) (lf 108863462883376) (lf 1597603)) (node (lf 7046897705) (lf 1035927976698888236) (lf 7046897705) (lf 7046897705)) (node (lf 1071978771065159822) (lf 1117019159478976596) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 893003) (lf 5903633721598635327502) (lf 893003) (lf 893003))) (node (node (lf 3154239499) (lf 125353251864620) (lf 3154239499) (lf 3154239499)) (node (lf 1466419) (lf 1080959575597203502) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 1022413882368851988) (lf 135804250415303) (lf 135804250415303)) (node (lf 132506789224625) (lf 6789077440436839301140) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214797333) (lf 1080963975053443126) (lf 2214797333) (lf 2214797333)) (node (lf 4228341807) (lf 1035953265466703924) (lf 4228341807) (lf 4228341807)) (node (lf 51133398294605) (lf 1044959919126413348) (lf 51133398294605) (lf 51133398294605)) (node (lf 66527500640313) (lf 91269531746326) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1318945) (lf 981902375571374166) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 1026938369496236090) (lf 14564270279) (lf 14564270279)) (node (lf 1859779) (lf 1022439175968505948) (lf 1859779) (lf 1859779)) (node (lf 3162407) (lf 8117396142730743578656) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1171591) (lf 3285391) (lf 108863999754296) (lf 1171591)) (node (lf 11745452195) (lf 1026932871938015276) (lf 11745452195) (lf 11745452195)) (node (lf 15101206729) (lf 8855446081551400173658) (lf 15101206729) (lf 15101206729)) (node (lf 1958091) (lf 7231817309306648477710) (lf 1958091) (lf 1958091))) (node (node (lf 5436219409) (lf 981880385204600878) (lf 5436219409) (lf 5436219409)) (node (lf 31339772698647) (lf 8412697177994545545262) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882133) (lf 1022413882503069718) (lf 66526426882133) (lf 66526426882133)) (node (lf 13651122103079349665842) (lf 6789194534027151147028) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1269787) (lf 123151745236999) (lf 1269787) (lf 1269787)) (node (lf 104465954111648) (lf 8043699250522946633782) (lf 104465954111648) (lf 104465954111648)) (node (lf 6510338135) (lf 1022435874480783408) (lf 6510338135) (lf 6510338135)) (node (lf 2056411) (lf 108861718052886) (lf 2056411) (lf 2056411))) (node (node (lf 11476983971) (lf 1035947770123173978) (lf 11476983971) (lf 11476983971)) (node (lf 1663171) (lf 1080990361923141690) (lf 1663171) (lf 1663171)) (node (lf 9003056068993060733092) (lf 78074720927756) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227961) (lf 118757993938976) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1187973) (lf 3219847) (lf 120959030493246) (lf 1187973)) (node (lf 97318524510375) (lf 1008926169741606956) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107619411) (lf 1022401787203895308) (lf 6107619411) (lf 6107619411)) (node (lf 893005) (lf 87970459942926) (lf 893005) (lf 893005))) (node (node (lf 1812127763) (lf 112159112134708) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 112155286782004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762043033) (lf 1022425977399590938) (lf 136903762043033) (lf 136903762043033)) (node (lf 9224480056518695862450) (lf 114359142055956) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1319061) (lf 963882479369502796) (lf 1319061) (lf 1319061)) (node (lf 125907840344261) (lf 8265123229802647207990) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332690018385) (lf 15235219512) (lf 53332690018385) (lf 53332690018385)) (node (lf 3383707) (lf 7969714100451206758426) (lf 3383707) (lf 3383707))) (node (node (lf 125355601207428) (lf 1117018059967332359) (lf 125355601207428) (lf 125355601207428)) (node (lf 121510062301387) (lf 8412697194487219961932) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129454243941) (lf 7231862344203410636812) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211591) (lf 7969876235535350530084) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 8117396151526836600880) (lf 1138821)) (node (lf 8486322024707362447494) (lf 119852807651372) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14966988999) (lf 1026940568519524436) (lf 14966988999) (lf 14966988999)) (node (lf 136904835899593) (lf 118756651761676) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476885643) (lf 8925904940) (lf 120960775323736) (lf 11476885643)) (node (lf 62125695672337) (lf 7527091332868290822190) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106488855) (lf 1130493675953225742) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856913457) (lf 114358739402766) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118209782161559) (lf 100064484294710) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622809) (lf 131948912214068) (lf 16711622809) (lf 16711622809)) (node (lf 122610379350171) (lf 15235022880) (lf 122610379350171) (lf 122610379350171)) (node (lf 974935) (lf 7305631311597431685142) (lf 974935) (lf 974935))) (node (node (lf 1812127759) (lf 123154362794068) (lf 1812127759) (lf 1812127759)) (node (lf 4899528773) (lf 1035940071326974010) (lf 4899528773) (lf 4899528773)) (node (lf 123709622460577) (lf 1022435876628267088) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162391) (lf 122056126218266) (lf 3162391) (lf 3162391)))) (node (node (node (lf 172037) (lf 3457381) (lf 8191345257408394657840) (lf 172037)) (node (lf 15637749927) (lf 5637619756) (lf 15637749927) (lf 15637749927)) (node (lf 62128917192781) (lf 8855419057754612645974) (lf 62128917192781) (lf 62128917192781)) (node (lf 909355) (lf 7010438366023221690382) (lf 909355) (lf 909355))) (node (node (lf 11745222795) (lf 131950455947308) (lf 11745222795) (lf 11745222795)) (node (lf 12282388643) (lf 8265060175009817395246) (lf 12282388643) (lf 12282388643)) (node (lf 118211661586583) (lf 1130507970007253012) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367919390896) (lf 6789095454835348815892) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5972959257) (lf 112159112134714) (lf 5972959257) (lf 5972959257)) (node (lf 516143) (lf 1117019159478976564) (lf 516143) (lf 516143)) (node (lf 6510321749) (lf 1022418281623388198) (lf 6510321749) (lf 6510321749)) (node (lf 136905775456473) (lf 7674674279463350894614) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1319065) (lf 1026938369496236039) (lf 1319065) (lf 1319065)) (node (lf 15638012101) (lf 1008926169741606970) (lf 15638012101) (lf 15638012101)) (node (lf 107598678076773038304280644) (lf 16846127196) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457325) (lf 104464342564896) (lf 3457325) (lf 3457325)))) (node (node (node (lf 204807) (lf 3482023) (lf 118759604551736) (lf 204807)) (node (lf 26941055082509) (lf 119852807913516) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948497) (lf 9150621008329054142554) (lf 16174948497) (lf 16174948497)) (node (lf 2056395) (lf 8117261024846317568014) (lf 2056395) (lf 2056395))) (node (node (lf 14026940559) (lf 1026916381612605486) (lf 14026940559) (lf 14026940559)) (node (lf 93696104703966975552176150) (lf 8486511175887282241582) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526963769429) (lf 1022435872735952918) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007251) (lf 7674674278363839266836) (lf 2007251) (lf 2007251))) (node (node (lf 119857170497674) (lf 126452763508794) (lf 119857170497674) (lf 119857170497674)) (node (lf 13624713411) (lf 963870381587464246) (lf 13624713411) (lf 13624713411)) (node (lf 6376087639) (lf 11811971120) (lf 6376087639) (lf 6376087639)) (node (lf 25502318684) (lf 118757322850326) (lf 25502318684) (lf 25502318684))) (node (node (lf 1351717) (lf 1117012563415990362) (lf 1351717) (lf 1351717)) (node (lf 14698504331) (lf 981896874993287244) (lf 14698504331) (lf 14698504331)) (node (lf 108203214782563847118798918) (lf 81373255860236) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391803) (lf 122056528871456) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1253521) (lf 3441021) (lf 108864805060676) (lf 1253521)) (node (lf 105015240155279) (lf 1026943867054456876) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569923) (lf 1022413881831981068) (lf 14698569923) (lf 14698569923)) (node (lf 15906676941) (lf 7305658328797149446158) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161191059) (lf 9060384820) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 123151745237044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008925627905540248) (lf 1022439171539320858) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121131093) (lf 122055723565076) (lf 8121131093) (lf 8121131093))) (node (node (lf 1810593) (lf 1008918475643289676) (lf 1810593) (lf 1810593)) (node (lf 1026932878448541828) (lf 9150566945342316298294) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 53332555800609) (lf 1022438074443595838) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260681) (lf 90170288537626) (lf 3260681) (lf 3260681))) (node (node (lf 88859811084653856798556166) (lf 1117019160485757030) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323589) (lf 8412724216084984234060) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500755017) (lf 8117360102938608271372) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162443) (lf 114360215797796) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 104465416306736) (lf 1204359)) (node (lf 3288670247) (lf 136347495333932) (lf 3288670247) (lf 3288670247)) (node (lf 16040730767) (lf 1026943867054456916) (lf 16040730767) (lf 16040730767)) (node (lf 9150666052579048063176) (lf 5534689832924518449166) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9887652990688889487364) (lf 8925954092) (lf 127558247841886) (lf 9887652990688889487364)) (node (lf 11879702697) (lf 8855256906177794457646) (lf 11879702697) (lf 11879702697)) (node (lf 103367511432038939215052822) (lf 1130504671069667342) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 111225344864161882050265136) (lf 8191345238716696985614) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 7896026202252887867526) (lf 981884783385329718) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1414164371814563866) (lf 1080981565829988404) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224371956933029675162) (lf 1022418281489170468) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7986667575) (lf 8560009908611962896406) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375563279) (lf 126452763508820) (lf 6375563279) (lf 6375563279)) (node (lf 5436416069) (lf 119852807913530) (lf 5436416069) (lf 5436416069)) (node (lf 1013431976714698912) (lf 1044959922079203408) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490079) (lf 91270202834976) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1220741) (lf 3408231) (lf 7231979461982978293816) (lf 1220741)) (node (lf 12416589993) (lf 125351036928044) (lf 12416589993) (lf 12416589993)) (node (lf 12396644407632368042000) (lf 9150593984532266614870) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13355938164704931299370) (lf 8117243010447808053262) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 2214731791) (lf 95661404307461) (lf 2214731791) (lf 2214731791)) (node (lf 31339638464533) (lf 981880382318870574) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 1022438071625023508) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958547) (lf 7969714097152671875092) (lf 958547) (lf 958547))) (node (node (lf 12416393367) (lf 117656670355514) (lf 12416393367) (lf 12416393367)) (node (lf 1564849) (lf 963870381587251254) (lf 1564849) (lf 1564849)) (node (lf 15101305051) (lf 1022435873809694758) (lf 15101305051) (lf 15101305051)) (node (lf 136905641107641) (lf 8117423158830949711894) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1843361) (lf 1080981567373705302) (lf 1843361) (lf 1843361)) (node (lf 1663051) (lf 1117012562409111610) (lf 1663051) (lf 1663051)) (node (lf 130307766132901) (lf 15571116136) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244337) (lf 8560172043696106668064) (lf 3244337) (lf 3244337)))) (node (node (node (lf 598033) (lf 3473779) (lf 7969876249829001691198) (lf 598033)) (node (lf 1433647) (lf 131948912214060) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 9150612004428334268512) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941613) (lf 6789122473134578204686) (lf 1941613) (lf 1941613))) (node (node (lf 14027071633) (lf 1080959577141149742) (lf 14027071633) (lf 14027071633)) (node (lf 101717107859607) (lf 9150666020136072118318) (lf 101717107859607) (lf 101717107859607)) (node (lf 103971162662587912732344344) (lf 10067140630) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023635) (lf 101165002326036) (lf 2023635) (lf 2023635))) (node (node (lf 14832378011) (lf 131948912001031) (lf 14832378011) (lf 14832378011)) (node (lf 8338874188302428700867) (lf 1080963973643927606) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321435) (lf 1130507972423172152) (lf 15101321435) (lf 15101321435)) (node (lf 7986733119) (lf 122055857782806) (lf 7986733119) (lf 7986733119))) (node (node (lf 88253503491431971867082756) (lf 1035951068658057312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 42336231399437) (lf 1080976068271833164) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407143297191) (lf 82472767504396) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522875) (lf 8117360116132747804708) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646745) (lf 3359103) (lf 122058944790596) (lf 1646745)) (node (lf 105015105904783) (lf 1080989262411497516) (lf 105015105904783) (lf 105015105904783)) (node (lf 48933972369429) (lf 1022435872064864268) (lf 48933972369429) (lf 48933972369429)) (node (lf 925807) (lf 7674638246268285353998) (lf 925807) (lf 925807))) (node (node (lf 12013756563) (lf 123154362794036) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119897) (lf 112155823800372) (lf 66524279119897) (lf 66524279119897)) (node (lf 1117015867454455960) (lf 16845586458) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 958517) (lf 6789095455934860443670) (lf 958517) (lf 958517))) (node (node (lf 1810573) (lf 1035940073541779532) (lf 1810573) (lf 1810573)) (node (lf 12027664485213765386246) (lf 9150593966940080570422) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 12986944728738600517664) (lf 15235268670) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195149) (lf 96767358402586) (lf 3195149) (lf 3195149))) (node (node (lf 100616656707747) (lf 918829986595848236) (lf 100616656707747) (lf 100616656707747)) (node (lf 130306155323533) (lf 8855464088253328293964) (lf 130306155323533) (lf 130306155323533)) (node (lf 66527500738601) (lf 7674674273965792755724) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244369) (lf 122056797306916) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p32468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x195c32682ab23ab020c88a804f0859473630d861d0e9e27246db8591089615124e4c74f239a1d3c29884571391472636986db11ae1d1430d8747238e1d3c34a807109e6051466280372392112c2a283791b6e361c24591cda3aa14b460b51c98e9e368c06691cd239236da8e6c579189614c460f51c99b461d3c32b854502d60f640bf8cff1916102c043837501420d543bf8d9510de0e643fe8440a21f115c35b49c99396272404148d7a39a181c30d8243238e1964326833d068e0c5c1878d810d6e356c22b910f11ae351c143826511a9235e18b90fd2392255419788d68eef1ddc083884f0f2144c603191311031475660b8c1f0a6611745ed51d1a3a21dd28e9c81723a3218c3ff51cf9b46195c021803d0816361c64583e512f5473632691cb868e1aca8e4c6590c9a4474041804f051d1ea643187a8a38f1b6c32686d30c221acc8e2c3470e89470e06b8082a383052c04151bf854a0d3a8dec2ab0552020a8ddc24b063d46e685390ff8dfa43fa8dbc31f2366144a8dac2f905e203e409f811ca27f0f4489f4fb382ba05ac7d951b38fbe1f8c41251b186564402590cb2115f920464358810a35f038404151ad8fc61f7a590cb21143d210e42b88429643197c590888110e245e43aa4b21849619143ea887f06620c7c18d814f0d8e2c843b251ab899a42628d4c2b506520c6a8d3c3910bc5469643f87d523471d8c363831aa33f1c5c8cf51a190e2220443f919f8ab61d82585c53916154676415857ea3370c748ccd0eb10e1465e34e8291050d15360a8854d0a1d465643a882aa3271c543418760a323194c3748522a31f0f4432e5157905e455a8c6c44b0859462e1e38406a3130edc0415187886a17b43585185a262018a3e7c8630f9d1f4e41387d2a307177431251818cea1ac240dc67f103545fe33f8760a2e31a3435b484b909618fa8b7c3d122e11dae3b58872a2930f0433791488edf1dbc4388754903720bc40d9156a20b45bc408481b90361d843b786bd220945f6440881aa2af143c286863522ad45ee1c88620a2f31bf458c51018e321d92417c87f11061dbc3b58871103a44023b6c76d105d45de07c8122a2eb19fc87d44f9899a127227ac67122ca1d82263c4f500fe13e20fec1fd051d130626386df098145ce343871906661d8a8b8c68b0cb945be4358884a2db0f4c1e780308ea71d4c8b5d145215545a61c887270bd610cc214828101ae02e2855c7150d061d8a590c5470ab2156c59490ab1641459e2d6868f07221c9c2f5475d8dfa1d728b2d1450eb1458e11b82310b9545862d685b10425211e3b788470c7d457e3ad863f10e2220442348238eda208a8aec8751039456e1e683c9006145663b090e3a1c62072420c8411109455e3628760a2ab16bc2d880308ff3215c3fc51538d3a4546439887510a5453e8508850a29b0f048a4514b88da14bc285514991061dac40e887f0ede21c429987530d7e142a8a3c67f0ec5451689d887e908321ac420514384920a4c1344849909218fa8a0c46b093544fe238851ca27b206c89dc88110e11ef642b87bc84db0934197826d0ed21ef442b8886a27308443488214a26f03c408551358e4a0c3c3a45133860e018c3e89131909e1dda897c2b90dde03f4179512d8086023c1f980a883d3010411881e8a25711c428f512981ee03d4377512782361cac08e46218e521882892c4a309561bba7e2c03f0286020a7e1c5dd0762445a0f4c1c903d13ee67dc8399072e3eea7dccfc3073e3ee27dfd1251f8a0e5c7df5125873a0e8c7dc512384f6073c12944218842448c1c9841706aa101a891c3ab075a101a890c68f223f0f1c32e4001801e00042448366a22f014c88b511d80a608d4041511b84560c0228dc51b0cb944661e5865ca22f08540178392a22b01541d88082a2273f6434c8fca8f4f21bc3d3510d80a64432888c23100a6072410a510f80a608d4886c2150036020a885c0530466085a884c00f00060004031837f0ee21fb643687ec88b311640415107a206143c18e881b0d821dbc882c8710eb5440e3ea87dd0ede1db443888232203143428786bf21ff18bc3ad50fd862a0c5c04150fb8e320cd43b450f98776020a87bd0f50eb621c43b787d510b20c6c31d86cea1eb18b431886cf063643ce42e886b0fb1433e3a7855f219d43c603b84f6a1df11ac266849aa1db1a4c21950eb91021f52874c2b50e320c8c873d0c10ec54396869857ca1c71dac44150b78b4e1c0c33690b6a1c313342be50df8b56172286ec72b0ddd436e3a783cb0a4543663a790aaa1af0ed43a150d582a20c8a869d0a1105143463a784710ac6433e1e8851ca19b1d3c238856307a21492865c6ff219319c43aa50b5a16a0cc45e750b5979e154c85a88710ede1f5443f90c78eca1d9c36390bd8c6e0c6a85ad0b50dfe2cd285ad0b50ead1f5e85e876f10e242cc3eb876b218b220c861c7650ece1af43158754a1670c7436090b2a183220c85fc8750fad42f63ea887f21770c743638764a1730acc18d50b783ba16ea85ac537185942ce18f86310ea942c640d881d0ede1dac4388883215f1d4c3158760a15b0544126850d0d9a0c8a855c3d108e21492424c875109142a6379866f0ea9429e23685310a1542961aa83ab0e0e0dd2851c151063d4286440887e8c4316b4348820f0bd5187e30f80810c41) (ReplayFast.packedGroup 6 0x9628d3c7230d1616b430391a6a45b015426050d78d0a3da638a876886270c4c7b445c98e0e435c2e4522b822e443a8f1c72309861b5c3a3474d80520f4c8f1474b8e961b443a65229a3ee168a913c3af076a0d7a8fbc4f123ed48760a0813f0e8d484e27985a0a2d71a2c1e3842ea21f13bc2604f698622020a78ac05100a60be2731ce631e2a065c7b44fdb9ee23c6c0cb8e688fab1a2c22586b68a0b1a2c887424781ba3f6c46b860700861ff48b58671245a091c4a98901124e279412586ff065648a2123c06f00e601c446b860700ea4434152868d0d6e17b49158287048e196c918850511ca0cac90e45058df6169c33881dd0566489c2dc9213065620d4440892910d61f5442c871510ee0c84367875b029e141423485270a462472915c6fb0ce2235c30385ed054a1a3435b8325245648c62299230a45b45ac7ed82a50d1a235c30385ed00861ff41878339069e06fc91692330662254a919c33124631bec2d3867111d2255c4a681dd0aa616e48c9922fa14220ca916c671243a254c48089e504961bfc914521d8ce21bec90e922b8496489c48292298d0644ea913c24b03ba0acc8e49212a43b010490e88e8a2d73f6c46b860700861ff445988af0cd2225c37f889f0eaa0cc48b5521f8b521a1438e921e9fb7010c3fe8fdb117624044748669244b1bec8cac24d24313f6e02187fd0dfe46543388fdb11aa254c1249219865e48927edcfdb232a077491388c106624862913c337008248760ee8feaa32b487444a4873a32a21ca90ed21d065a227a90fc1f30bb13f6e19280430ffa487c3388fdb1176240447482490df64896343913aa44704c48994fdb864a010c3fe8fdb11aa254c85c87d5110221c48654fdb864a07747ed88c10566092c18d87d511021f144635221926e14ec49d4fdb83ba005c03780650172006c0398fdb04260cfc9054fdb808239d419f8fdb04ce3f8a90fc897064a487637f80430ffa225444f88af217219a43b7521b8dae129c3a3521980823faa3e2c6fb0cd2169c41987c510e216ec163848b0eb5485e37d86690ea948562d6920ea427169c41987b30b7209642f682910d651ede42b87b6a4231a2c2298430a173093485c520f8c0e1c847e2520d8d16114c35b520b8c0e482634486b2a34b11bc2aa850ca2771d5489d91a4a40f15543b052058a2e055a3b7c76f0fa947d624491f4894b1294377520385761bba900c24d064e0c6a8ffc177081d20de12591a88f930b0c41b88570f9147f632886b6a3f71ef43ed503f9dc20afc81f50f3a1e61b3a8f7c5610b411eee44087baa3b708746a151d1a3de018a8e6c06323de028a8e4c8810faa0c6a8afc68b08a61ac27e2c6890bc9361e39184e90e85235e34682a50d6522f618787250e891ff62d587070c22172206ec0dd239a235c3fe844b0c0e1d3c6c3866b0bda169c3a786fb0efe22f26d6c857106d322e6ad8d3304ae322a6c3c97d114225cc38a86831b0e114c4bb4d878a5a361a3fec0dd007a010c8e686070bda235c2d3874f0cae193435b840b0cd21bec15287fd1179361e2a584f4917b24ec4518969133e26341258683078214cc8af47fd8df61d3c3bf897d126e25cc46287150a6211b419790f7056623ba3bfc6fb0cd2169c1b2853b0b6e20d443588770eb51dd634185d68db7218c3ba80628887110c272d1d100c5037636986db2392473430e864d117a1adc46b91db01ba181c2d986e70dc6196434a872d1b46346406684e50e8235c409a82ab010613bc0a0814519c6331402480370ffa36541cc82a503de1dfc69981d5044e442c1649132902f20d443588768ffb331401b80cd072600bc1aa8d87073e0a943bfcce3009235c409a82131a8e0b3c110913289cb368c36986db01ba3464066872d0e8e36b41d281370af6110c3ff87fd10c621bc40b877f09ca138c24891fb07260d546c3803b06ca12242428cc51b6e3f140bd80d5191632ac04280a0a3f7195c3268d95092e338c09f808301aa10b28fcc13f010509ce139821281bb475406e87468f2f21b43cb51f789e6020a06ec14701b9216e43a885b0d9d22f646b91cd2392115c36d86d3117a1d1c35791f721f91dde3bb8062a3ef36b46ad86e50db619643268051009e014c02a8ce31956351c1448d95098a099c24b88cca3eb47c408391f3902a1e36437878ca3e30e8427251efa3ae1dca8f6c7a3036922f622b88bca3cf14b48f348bd8e821abc30e8453117947ae299852d12f122f62d9874f0e5a112c1bc85451ae2356c6c388bd1b6e08ac01d8083024a05040a28ce3198a039c24581070f1a21bc3e6830706120b3c15f8d4703d234ca8f4cc150a762fb28f3c5330a622f6245ec64d009e1964029828900a21b6c37382f51ae2356c6718cab1a8e0b3c13388bca3cb050408d47bf8f9e1efa8f1c3930865478627991df88ca020a3e5c86b0f954776381885d90d62174367478990da1e228edc6570c9a473a8ecc7fd23af21bc3bf51d58292037606e8082a39f013c02a842ca39b193435986d30db647128e4c6db0c9a1b4c30d86b1238f0ee43a149c981be020a46bc6db0da6235c3a391c91392052468c49c9a3921b4c36d88d70e8a186c30e91c71a3247344e481771b6d473632b864d0d6e473c06e91d4a3931b4c36d88d70e8a1d1c8e3864d2392473435b91cf0da61b6c3a2861b0c3a)) (q (ReplayFast.packedGroup 6 0x6cc1becb8b09a6131c84c41b38aa62e1c496893116be1c6c82e9193110e210c947872d024a13342359099250a05241be8fd7036644ca947c22f0442213293dc79716d62df42b283d10aa62e1c8c988890eda2214408871b16be1334235853724f64a3624e818d0afd49ee8c988890eda220c3b58885100e133423590e10a6e1bf421a8753091a49c432f836116aa498e2a08406a37345743b591b8a2d300a405c479796fa154c41f812500fa2e1c4968931092221fc5c5862724f6417484f8875045e17dc0a4814502823f5c77b8f5f0366039c08887970ee121fe391807d09de1d2c8b48746907f2e1c499892f10fe49d494b883f16d6156c93591930d264a345ba83d116be11ac942837b0852498c22a8082a51b464c441915d08de4a141bd8b5f10d64a3241fd275252e20fc947855925332dd429f913ea51f2e2c5c3919311061dac379928f16ea44fc923c5270a7a491c3ad528f910642fc40e8b48907f4a5c93a883f251d4a5e93a92958abe151c949cb75170e464c440c8830ed64574440528fa51e2dd2948c1bf069d4a3e27491e3023603e486c528d96aa4a2e22483c7085120fe93a8b870e4613a45af874b23c21d1c38a85ed06f61bc43838775170620fc298866925131dac3ad52858e36221c9428884a50f0a8c14f8082a50b210c4088775093617b4265874aa4eb2df493a8b86a5071bf45af52758aa6464c441876b24e94a06295925ea4ff19bc3ac527d96d62df45af84f7099a14dc2a09096a4f72df42a98b870ac62dd48c992798a5a20bc93bc151169149d68da8b5ea4e716dc246880b107149c629c926f8cde1d6a8dac6fd236949b689e8756a4b70f4492d526b96d62e2c5af84fb099e4262934c66f0a664984933d13d0eb5498e2248b5507a2498c5af837917060d9483f52658eda15f2870c53721c1498e38386190e8a1d2c36f85910a394986237853324bf0f04285525d8a7a147292dc53f0a394966737818d1c89495e1159132a4ab08e40f752538482188a928c4710a4a1bbc26480ff2321493e8be90a6a49b466485c524b81f2046a91cc6f709ae1cc2913c7790f860a7290dc66f0a721d4a8f0c4c1097e11d408d51cd8aba11c428e51b58a6e1d5a8b4c7070c454536380914b86ca16da8a1c55b16d543a62698730a15b08e40f34a9f9022126a440cb5f0a6246e21adc35b0857193c2154875a0ba1cbc84c486f86aa0e4a436c4cf0e6121ae1e0914a90d31a3c8b44443809a110a431c0352399218619690ac90bf092c54f4095809e02523a6c01d0e99216623191e090af3c548da45c98b56172242ac663229909b6343826c88430154210484f865643a2426c5a9247120f636f921a8eeb16a43ba427380a609ca418c681228507f612781fc80030e8400045b78b4e16da082c0370209175e2d485d683c700e40f141e1807207820efc03903bd0da601d836886cf00ec1b3436b80760daa04fc035013d028601a80a0814700d4051411180920442058c047016107de02581f683f3012c0fc41f5809607d2084c0370211079601c81e483f7012c0fd4107806e041a1c0c04d07010e0e026838286ff01341bf45d98b5217623dac8750f691dee440877a901b220441e4801910220323f4c84f0fd11eae42787aa8f07213c3c147c1909e1f023f8c84f10011f9e43187e68f1f218c3c747e390c61fc23dcc7e30f71202e418880a8ff720c43fd479f90621e7a425c857109520d642b8854904f21ac43447c790d61f1a403c86b100d1fae43588348fc31f843f548038fc2200a3fac7e10fe91f0e41387c28f63209c3d847ad904e1eb23f2c86f0fc90f1643683c48f5f21b43d746cf90c21b3a3fbc85f0d9d1dee42c86ce8c7f213431f43c58fee0f12031c77b00c51de63bc80628ee71dcc03147718ee2018a3efc7df0fc6222c3b4481d8ab20cc40a8831d0d9a0c7c31e86c70c6e1da44418875103a144a2dcc5a70b7116ee2d385baa3cb16bc913519180a247927e2c5ad1f8945ae225916a8fab19d43ea513f8e9e44fa893c051224d44e60299138a2c716ac8b15137807e44da8bbc05122ed44ae3a7912aa247025c8914fc3846e3f0a108c0530421084e0298212842b014c10a421980a608621c9c0550725085e02982168a431d3c290451f8e9e147a292c74f0a4914763a7851c8a471d3c29141d58b6207521afc5af06bd17ae2d685ea823b014408e411f80a2047a091c0510245048602881208173013c05c40a9807a02a2085c03f0215046e028811a8b9716ac2e545cf8b56173a2f4c5ad0bd1179e2d685e68bcb16b42f245e38b5a178a0f3c04103cd07be02081ee83d701040f541ed808207b21b9c04306e50dc6021837086ef010c1bb437580860dd21bcc04306f117362d585cc8ba316ac2e847fd8ce61ff28b0c74f2321440e0299160a14b010c8524a9f82a2440c851487f970e2a7c19b90ab10fe22044388a3121962bb2924c3370ab6435a923c66f16a949168a490d688870e6422140958172024c04a865c9ef33de47cf81851cf1490e75381851f31490681e90350e5e40721adc431085e0d6c1c9523f872616bc1ae86eea4771bbc081923aa47b11cc23a8030a477195491d51f5826600ec8fa523b8ca6026c8aa52398d06176291bc6d50dba1d0a91ac04f00a60a22907c5ad041e483a919c7070c221d0a918c66d03ba) (ReplayFast.packedGroup 6 0x10a40dc838709f5219e1e892470b2221dc4338428a4bb0e1487fcb8b0e1a2d7c43fc46d24f10e160a3872106fa4a5c2e98933125e0e12407c3cb24b917262ac855b16ea2dac3a79250870b21fc0a3868f125e24cc2e9837d0e4217245ba8b5f0b5a0e145b584cb21fe45345aa853b0cde11ac38b872125862e0c2f4837b101d4536224853d0b3d43fe39092970386484c8fb860f0e8917a639090fe870b1d3c23884e90dde130c1c287468b93051c1be85d30bd22dac2e48b5e90ff4a7c3a345c98e2e1a3c390929708da14c443f8b830cd245345aa886b258620842658dad0b914536499892f08920f1c214837b101e132c3a392130b41203e24d880f0ed61d722f4c72109d20e443a3831723c117263909297126624bc3a18747229a484c87e8b5508be16821bec5d3028e2df41be85c916ea1bc436b855307a2147429385e917161c349628b8b0d1e2df45af84d7213215f42638435153f0e4421445e986fa1b5c2e9814716fa17245ba855307a2147429385250de21c1c5c18b5f0cd21d6c43890a10bd22dac8bb8717256e3d7c0c687648bd31a3c36b86d10722178c39d84be8b93154c93e8b8b0aa62a7a1bec1470ba62df42a98dbd0bd249445b585c906f9494639392508b93174c5be85530bd2051c3478dbd0e4249442e452b78dfa1c5c2669277a58a15fa2f4cb7516fa154c2f48a9f171517a65be855316be14a42f48146a29b18148a6866b170517a6390846d24f249dc38b8b8316d618141c885e8a4a30f442d684710722494425f528d86b20dc22e9c547256e174a93ec70716be2e0c29892768ba72df42e986f10a8e4a345c58a9f16ea158c5b58b5f098e49f2946c6f10a8e1c1c5af8b830a6e19a43ad887710e221ec40890a10eda49dc5ba856316d61c5c23584cd251a1d922e9c5470ba64ade2af856116ea2dac95b8b5ea58f42c4285862f0c6a4b063ad91450ec14ade237871724f14a96382885ca4f31bf429891b92162142c44192c6953f1c3493c92b70ec9219e1bd8a9e8ba72df40a3868f16be219c2b18b6b0ba62e2c26386f724fb133423587170a8e14dc96290970afe145c7c8818703061d94882d1050939174e2a385c98e422dac38b8b5f16fa1bf429b92c50b9219bc93892a510f20dec6d6914d0bc517265be8b5f16d6133429b857f21c2033439085d316aa150484b85c9170619a495292c107320d4c22083810fc61ffa2e4c7210c0a19dc3a285c9029649f2962c82b10521dac85090ae90cf2df40a3868f0a8e2dd4294846d0aca0e4439385e30bda4b145c5870d09ae1bdc398886710ca4574964d0a10a164b1e31a8760a58b051c3478b7d16ea159439383910bc614a42a38605170649de380846d0cd21d6c438917d24ee14328a6c5ed0c0a45345c152c386ca19ac960c70108d6123440488051b5a20042db849b257f17b41bd85e2a1ff18142f4487f8a621c8423786050bd244e43a1837b101e21fc3b590fea56f0cc45a445e98bc617a4320869122c64adc10852bda28a1d5295dc1cd03cd202e405887aa573035c14551398e4218143a1874509960c5424d837b0bc617a43209139256f07242e55265a4ca21ea959c1830939466e8cd8754a54f08dc314529789e218343a1529383063d0a93ac16901c5450e11b8210a1b321ec3ad4b8783a208421c2c0fb2541051e0a3929724ea4a4c5c3914300fe11c486c838509ce12fc26080f9224d2e1e93a929316be0f440a3844f252e02045c392a716d64acc5c584cf21320ebc1de908b0852427c34985d5042e4052959d2752526051c227929709e24aca95ac4891ded4ace29f8598a5272dd42ac9292a5630dec21452af837e1682956c3670fc2018a955c4cf09354aa67e78fc7092e3c82952c4cd0a6e1bf4235849b0eb64a663b5880ea507185c2e4526b837e168a440c33105661da41adc85b110506ce04880b8828f4a5c93a81470ab6156494c8b6a835b1dac4334147970e06b493a929703664a0c5b5926b028e04fc0a58fd71ebe42642d0818b092e3a9420c908a835b49d494b92a525522e1c8c988890f3e220c3b5888516d61c6c6de85a9126622045ba83d116be11ac37e924710ba426c28e8521055e14ec36b86df029e48fc5aa84490b3e0d6c5a481af01560cc40d652a9a54a4a9e93a9297170e4a0e8c988830ed622045ba913f2506491a952d14324ea4a5c0d9872309d215645ba847121b2130c951c0f9254304fc08d529fa1fa484c94ec4550b414a160a584fea427070c87e519d8486188a498c6f50be21cca496c52d099a46e48ce487f88de132c24d8b5f101e4574853487585160a341278214907f1f0c3bc47dfa4ce143a2fbc3310fbe20720d9c83f03664a142fb914300fa2e1c43f84eb1716189c2ac8b75227e149c29e8b5f16aa1bdc3378753032a07047ec8fcf0e5e3ec22fbd285107e049403b807d170e24b4498905d24262e2c313909f10ea08bc2fb814902823f5c7af8183031606347cb8ea520e2024405c827704be40ec065928f8ef21f0c14d5213970e20fc0d99285251e2dac38d84f30e9642642f686832326221c42185d7092e3d7c09e92130b3a11245aa91490a7e2dd2947c07d251d4a6e2f8914b8cd6452a94ac88322ba21aa947c87f09d62e2c3138875213d4a1694a81b2a4f719c43ad47978a86168a0d9c83f16fa154c3cb8b6b24f6))) (q (q (ReplayFast.packedGroup 6 0x39e40268e93195632a44378e912816445c8888fc31cea173c75385b5133626dc26789eea22f445c17482ed05be44bc08e511780fe01f41c9911706ba0bb49b3540ba81a3f0ca05813f0e95503617682df0e8d502e08f8fc300561d2ca04c2350429501e2ee85e10e8550168939367023544de09d9136a80707240f3540183d607a411e85e4a28717ac8a185e2a7ff174411e90dea7671bd49d953fd81a606ca9fdc6ad0d4e19729fcc3cb0a7a1482955d2ab11094fde2d081c103864fcc30d93f58d720d343a553f3a1fa020c30e874aa7e31c643b153ef878e112c54f53ed879614729f5c23b03dd4fa634486070d614f9e95e8760a7cb4f943a584f109e61aee8de86b98d76190435c53e588ca162c23190fd0e954f8e33a845d0d614f8609e811ca7bf1d6c0d68730a7bb175c398837b099612fa9edc391260e4f4c26485eb232208dc0158210a7b30dec21a8428a7af04fc090480d901a21c29eac879106a1a6a9e9c3910e4e12fa903c717240d47b636d91eca7a317e439852b5a0fe4ad484c53cfa142464a9e6c21305e14f2e1e88428a793157440750bda17a1d8a23fc7c7104e2174162847f0e694f1e30186890d614f1627585a08fef212c3fb53c389d21d1a9e0d28d06e20d5425f48399b5a20823fdc5b707d61fec41c53bf847a07ba9dec3b706f13fc67f884871fdd4eee33f8665086e1a6a9dcc24b06354ede2f682910d394ed60e48210a31711248c553ada75a221a9d9c5f90b6d4ec68508762a75f19dc203840f21be036c30c861701054eb641a869ca7571bfc3aa514fa29e1d829d4c47109c94e9e29b875ca74b42d46304b878c1e2e1c2f5539da73a050408e9191094e0b949cd53a1a74214dc2968a56a74718741238082a74329642988a6ea73f119c06b8432a73b03ec07e939b8e761cdc3775399857e077a890d12107254e5e08f939581fa03ec37753938056009c069813d0172082408d536b82824daa9c8c6410c9e102a9c7c62325b618a2208c4110c8e10229c6c10506024e2e3e98792a7130e5c1a981070f2a0d9a0fbc5d503ed4e1e09f823505be0c6288fc37506e219dc88f52d7898e13fc03e92d70c4d4e16324865b0819000600080a0a7070eec23386a90d4619729c0c6730c491e762c886b688631fd43ce442b885610c29bfc57b21311f861b387e10f0d4df6070846687fb0ff4233537b8c82193c20647958fc21e528ffc64f0c8205cc8ff53798d32427a1b4c5ef06d14dde3a08626a2a7198c8a95375873a1b6a17bc7290d22083c2f242ef85ee1b841775373878e10329a9c0d126a54dc62e2837481ff03fc377536f81ce041a9b6c59109ed4dae258811ca6d3124427b42e185c20b64377536785ce1bba9b2c0e9020d4d8e3c681068f5b1eb43c940b1810a02c28d1d0a121d6468a9b0c6eb0dba0bd29afc6c30d964d763b1935ba1820c6a9acc23903d5454e8a9875aa6af08ec0f553558e4a0bc2963c52d0a964b1a8c4c04323114d4e04480a8a6a34d44610852d18314d4629b853118994d3e23884c2a69b209c399534b8aaa17229a4c62b0ec54d1e87990b8a68b1dec4325343902e16da9a0c0c1017e3e9a99fc0cd0186397299ec037007600e4763533b874a367a69fcd8b1a7e17546d45339890e041a99bc5410ac94cd616e8120a66719c437e8754a6631bb4261486f875621ba997c6fb0ea54cb68698580a65717b43a544a186f61282994c6710eb14c9e09e8120a64b1a3c10685ea8f3304143c68798a6471a1c3b45321832e398298fc2b125954c761c8862115a14c6e3798756a5ab11ac96a53198dfa49ea977c66b25dd4c5e3c1879087db0f041f65315965a31740ee8a7aa6271c343b242f9841e0be2988c0f902394c3e36286350a154c363b387650c561af43ad530b8e1a4baa85dc825104646b444490baa6134c040a353078d1e1c9c1c885e2a60b0ef4314530383ba1c0c2dc5301866a440297fc883217e435297ec3370ec942ee19890baa5f70cdc3438766a5f30adc10952f782a20c8297ac1dd05854b3e33792cea5e719a43388a7ea5e311b428652ef86ca16ea968c2b506524b42976d16d0cb94bae3ad91450ec94ba639386eea5cf1124972c3c7153f1a3c54f45e98e0e17a2971c6390a154b8637f927aa5bf022401852dda35a21f43ad52db8e4217aa96cc6832596221487d51398e0e44e296bc7270bd54b5608792d3899e1272622c66f24cd1c7638e871f18894b464128823235a222486a863721f54b3e3388a509083210490f52cd8e3221fa965c5a90e3a2172963c82f0ec94b0e31e850ea557209c39a529f8ef621c294bc08100fa13fa944c10f0e3e13e623584f8a4fb1bcc93852798282048292ec6330ec11efe31e8512853b1efc14e525180ee119a923c3310fad44fe23592aaa27b05ac29250ff80ee13fa5b5c67706e92d5637e9271227a21aa433c24b05660c822e9c46b091913961e585410a4511061d3822f09ca11022e4c70d0de64b1a1c2d28911050df633486fb0eb5051e0a385d306fa0e1436886d70b9215642ad8b7516d61a3c1e8913f072212fc2c884288b930e141be85d30b922dd45af86d7101e2d5429d853f213517261c2927d21fd0e160a385d30b922d7c1c28b8b0de649745ba81470ba61c346de837d0d1e0f449288b6b099e11ac84c8867213614ec5aa8449229a) (ReplayFast.packedGroup 6 0x4622a64c723099143e612090f88133026404b865ca98f038412086af0559531606f8466a98719bc1e0853307d5272609e89c8a98319d41e3916b297f5124a5ec0d50129174e29d85d2907b1b5c36f8746851b1304391883d097d0a161468651050952ee340826aa973181417b54b791161d9aa5ac6070e9552ce09e94b3023a11e428e4b6b96d61032204c409081a19dc3f454b3827a52c6a1f93110a4552be36c82f2a95b198c9d554ab8de64f9a427c24d109d52a636f86d70e854dbe093936e85bb04fc16e811aa94f461440c84e2a94b10ac4379477078e1a3c21754a386e251dc1ab8428a943475ca38549f8ce6172a07fc10101fd526e042949aa93b132439184fea93702f405054998cee172aa4bc1c503e9525601d839f2309524e1d78082a9231ce439f9128a91f01348f647878f0e5236401843ea9171fd4031548987b20282a43c08728e5521604380c923a251caa41c6a90c514d8e2c98815829213fa218c11108620e0a270c4e126c62052a40c14b0e820c62a3fc35306fd51f61db8374a8f70ec41c9547982961d041de84faa8ef0d541d58370a8eb0ed427b547381920f940505471810e0282a37c243010551b630886730d6551ae9ca811c85cb0b9417586eea8d303c408e5467847a44529bac04d26e9519600c801f0105518e0e682ba802f005c00e8082a7174e2c0845461809a0d4c956545f84861892a2ec45523ed516e34785e4a8b304bc9b2408d811a023c32e5457895a51429b8c3b726e1500e11894028eef00dc3bb5455806e04cc1d28776a8a70d4c2ea8380a8a30504988544f882a107c32e47ef872e0d4c1bf83670fca1fbaa26c42b078e10a49bd94278d26509a8f4c6f30ea9479e8f391e8a89719cc8af51e9a3d214dc29c8bd6a89309c413c865ca71303a4245938887e3036c1f8808f0151511e07482bf020951162e181e8a8870504256811ca8831de43e9830083f31ec40fc51f3820e47cc26f543f896a03f408e543d81f24642878c07b21e150ee1e88522a873084c01380b8a86f08740e281e0a86b19d420750f981c243e2a19c49719b950c60489154a85f33cc2bd8cf0a85b01440299360a84715ec6b4541b817e328a603ccad0266343a602c5f3184d2cce2d68b3328360d946038c038bde3012599c5f90be2300c1b28c2c965f16ac2d68b2f166617cc59851dba846476c697542b826e04bc65e542981a2509e04480b8a84b16ac2d893589673051427f4b3796722cdaa11c2290446346aa10c0c5019a31f26aac40306ed350e6cf857b1b5134d669a8d55043e350a69ac22d044634d29b3c3af26cd507e65e857b1975507607491f4a83716ac2d68c31185f30ac2f78c2ea8332f845ee85f117b52ce62f78b38a6af16ac2d8935698c3506462d85f918c150662f885f318b9358e6b38d6307ca31e2684c5b51a11505e026804919a5303e0659226981b16ac2d68c0f0be23032a0ac6dd0dd2131420b84c2a82736fc6d5872f1add445ea088d11222e343aa08d4110af615e46d254119b3215dc6cb540f8b5616c411e81eaa4e719ac1b29272a81b36142448daaa81734242448d0ea80316ac2d78374a6cf16b42d784a90725471e6d58da10af6345a8c1c3f507660dca898c2cf1991445e2ba8d0ca2230ecc06d83f908cd369e2d585ad00da01ac31143fd81b60ff241fc83f0531336e30d86b0936f1b7436a83bb238d266e38185b50585242e6838d01057e32b2481cd8f1b4e125c66d48f58b5616b4471c07f00fa188a449c15502a600c22f0c67f0e1a1d8a2efc3b111c5015e02480571c89171e89884de85171904324828a85cf05042588059875e13ea02bc04b1cf2015c16f8e8505ce013474991371c56016474e814109620ebc27d90a50e0e1cec74881e90bc23a9a02cd1371c56012c73c805705be3a14173804d1d26171c2448e91075601622e3c04b1cf223d415f8e7503d2170c3838ea70e5e26a202cd1371c560b9c02685c71d25015e173804d1d26177c2588e9d00b244dc71580571d22171e85283550fd217042e38ea680af44dc7158059009a3a4c2ef84b11d3a12e4752849105ce012c73c8489112623d448180570b6607a473a85b5057e3a9c742873d270d240e02885710ade39bc74b813d01be020c88e82311d0a0afc73a48e3846e460a3f4c35506e901660268e930bbe12c474e84b91d4a12440258e7907120ec41d683ab22223a9c74b8e911cea15bc2da8057091244dc71540578012015c02c84df06d61fa440c45df8bbe01fc09045df91c63a740268e93009639e47e18ea702460b9c0268e93005a00ac07883931c56177c2e3c2e7009639e49c38e850e5e26a44858489057e3a4473a85c706e9177e0268e93009639e42ef86d1214a1c1ca008e911cea12242da899a91c70134749804b1cf23f0c75382e702820ebc08f84fb01e2429439f87071c563a4474281e90bc339d415f85b512050b9e0258e79009a3a4c6558ca911c6050425883af09f60b9c08f802d272a17841c942e780a20bb417382df0e8a177491f44bd87a210ba25bc4b7097a1bba471c04b1cf201347498cab1952238c25b84bd0dde4e5417381d1136e085403e9404936f01341c88e9291c73a740258e79009a3a4c4db85dd0bc2501c753911705d20b7c1078e8b1d0a1cbc19b88e2a22f32a465589efa72a048a4dbce9d0096)) (q (ReplayFast.packedGroup 6 0x3fa415e95c2aba32eb48e48b1c89b7133c83542ff8dee136c17f8734aa275444a89851ca4db49b4ae7c47107a2158c89e55cd8be22132ae5c52721a1572623685312b5548661258671243149b6acd926d0dee1564591870d23930cc415994ed23924eaa936c6f72b9214c40a8926d2acd5726591870d06620acc3b294ed11061dac9d555c78bf2316aae2c2b316594afe38884cf08d62044413849b257e21b2ae1d33314314a7e159929f2755570687592f6ab7f0cb492655bd8a7649baaa0c2b72a8156ee4429100ab73035c0d9550d84965432adbd199237556d6267855b213156ce29d8b50ab630ecc214513da27a1472ad7c14f219956b61c887270d1e450a8acd15910d556ae0a8855921761432619c55b186556a677a9097091241f2ad3d3ef16f556968c9849b17860dec31046cba17e1b2aad1c55510fd56863438762aa8f4584aa38522ab3f1ca47e253b38cfe198ca7f53b18bf24ecc2428730a5ab4ec443846cfa5aa1b3c42e91ad110a42f296ac63b25a953c6a7890b8ab3b05ac0b3840cab372edcaccc70d2b2f156443f5595876a13faac9c6d709915306a6087d4ab2319d4021803d2b0d563e23f8876ab1b133c53246cb8d96216aac5c3cb0a8213948b0954788ee11e4aa3865cab1319d42259372ab0f112cac2c3c70815560e1d98378ab03548c8a14629a9ce0ef431453458e224d14436557f876a0de2abec47909c955ee1e5840caaf31cc424285b6aaef1ca417855758c060bdaab9c4cb091955c632986eeaadf14fcaa4556d8d1e178a365c63b0d960c6aab5c3d10a4155a621a859aa69f1c8c9a753b784164edaab3c53125e114462988510aacb1c1ca8f47858fa61e12ab1c7210bc5558636c86e10e91557e33b94dcaabb1cc423e93b2aab7014c02a85ea9ef719f47bd55598be621b2aabc1c905e9555633e85f30e1e1762aa9c0e90209554601b803b091d553e2f9870f0e65553655293071559552e0a7954987a2157c2905203805a00bc901554784a2093c01855458cda16daaa1c4710ddd0fb629783ecaa830ae4018486d8dee21b222fc69307a2157ca8a824f08bd549e37b9526a31f1a4c8c7553f86ea1042a9ec20f05e137fe349842890db1c444364dfb9bfe0f8c6fd553b80fe18a603e8628a94f07c417d82f0a0ab03cc0855049903e209442e91ad0c760c8a23fc6f708fd3f561da83709e3f04cca534ed5a0923b5482a4e6d9faa39b40d28f1eaa7310441d5840888f711ec0ab43db87b61a82969c71125a554de0168156a0a303fc0ab4e01a0a20f9470051198cea4462a9ac0d901513f367e884871f9954ce07c82dca0934154243848b209154c67348f1b034a3f4276aced5090a3b627d0c1931c653b8e7718fa09ef717cc34e45039ef6406428190169dc73dec0c49018880b122c77143f387e6101432e552f8c82193c203435786ae0ddaa96c3b506e954ae340869caa531814a46c7210bc917a6a4680628b971c1c30285e90b96173c1d583550cee0dc2a93c711099e1cd2a92c1450215548e02a838f006154860a0811c85f31ca417c445f88be147282ad0551db61224825451188da14429ffd3ff0c4e437a23dc02908f5547e2e893ff03cd5476107872905ee0bc42f682fb0e654ede3488287276e1792a8dc5ed0d39546633486fb0b71545e29f9515aa22224c28f852108f2544e1eb8030aa2311dc1ea851caa1f16b44d0915488bf1ba432e445988be1162a86c755233246a2a85c68b0abe10ba9d6c67f0cc217842fc93acaa131a4417b820f0bda465a8e4d4ff10e218dc8e451b78ab205443b387650c6e18d436291b6aa0f1d548a29300aa0b432c8a292faa79311c49e447df878214cc3ef48218d0e0934197884b0fb6208419186cd0a21540e1248293219648c4a80c7b910f953fe95e8762a3bf118c8ef524da49a4eaa9dcc2b3277130162fc8c04a9e70bf43898732a5af0ef496b53a38c364e8a9d7c707275d21a62d68868870b198c1c254df8cc653ca270c13309c151861cb9460a71b04c49c64b878dc22e1a91fc055247d439e38c90e6a9ab04e4a6f54ab875253522e9c6fd0ba54d7e38694aaa5ab18cc9af492d8e3e4b522a4c549125917de2ac85f6a7e319fc9f84109826204224e4c0511391511e0989446a8a70e8ca2954fd825e041a0fbc22303ed4e661139398a6ef090c9bb54fb8aa64c02968c55925a145362af914ca37314c48dc49318e1e24c2a7cc3b509f551a609d9468a903090ca4053b38cc24ecaa7bc14302154f1e33993c6a64b1ca499240b1817a02c29a0c0c326814cfe067933ea66b04fc99a52cf8cc64b3a979c66325e5213638a884c8eeb1c543ba4273846609caa13c0d1284d4ed611893b480af011c02b47e987561fa2a7ac3b52801037632280dca1cf0cac87391a8870b0e149f854f3a57a4fc28f9c13323e553c68d6887d0ead53be3388a58a1c7438c3b454ed8c5618c49ae54eb8c221c1c45e54e98e5217aaa73c3bd09fd470611f91c08bcf1a442f3549986e252641ba54e5874a033c3b854e3877213eaa70c6930365537e3978306a9bb1c1c2e554db8c8e10baa6cc4e90981535e349842ca67303a40999338a9ab08bc1b3c1390db5002601d87e70db600241b354d381aa06caa68c6510cb610ca084c2bf0211533e11e85c503d600bc9b854cd8f821e92a65c14901be) (q (ReplayFast.packedGroup 6 0x598624c9088acbf0c3c3928746acbb11b4b2885c8acb717b498156598a9621fab2bc541177559562a596538ece46e444156518a7614c45cb93c91775593e11981cf04de0842b26d307167d592e090811b0e464e52b24c73f094e1bbab23d0351da6122481456459f823f3c2448ec4ac870f1cb20c44b080d5466a8c881706f91f0e3e18298ac7719d4b1d563f81ce1dda8dbc331236d57a62d595e8aa17114ca8554d5845e5352974c74f25d14bbe38092eeab7b1bf4ade55878cea561a8a5c70122954c0e3369302a6ef0ef49bb47c98cda4c0c0ee87c8ac7b19d435953e388ba1034208937b079251f49f1563b88ba1adab1cc4490b3d49ae22e854324d558de0c78f5aac6b19c496a56338c061732b18c4851dd558be2ae847107a243449e98591153d43fe03d90feac5b20ac2be562b8cfa1a6a8c3c4d710ee21ec413876d2472461c2be5201856a4802b14c24d063558063939600ac4f306c2a58c2286e70d541b94513a17e457428956258d1610b2b11c6831095588633f869aac3f154c2be561d878e103ab0dd2c50af94bb634592ecac330f44292518f8e9e463ab0bc7f5070158562a3961388a6167ab08c4530b41583e0df9608a9e70f442af8524a7a3193c20750d5a7722c9a364c6f929e5142636485090496199c42545998dea4f42289c5130c7a435202cc1b90a7e0f442af868b08a64d2421480590b314a5694a8768ac1b4d4ca9a83d3085d582622995faa36f207486091b68fbb46b444587dd104611bc2aa87690c6a144aaccc45d2b31581638986f32be957ee29f95faac030e4426451818d164602afdc55f0b3d57d615a832b29da1d54afa95f6abf3178c0a5859cabb7108c32e55b38c8e193c35955998cea45c22f1c59d29c6167a1c4c6090e4e1a241c485e2aad3150c22e859e909f1a1c42752e78ac24b9aa91c3352a45456e398869b099655a25bdc0a5079a103226dc67722b6136c018413b8276047a456c53f21a1136e1b68406857b22b415e9599115a0af426d83250dee1c345a18b7b16ca11acafd86ce96f70af445684db064a2dec5be85e111061dacaed55a788e249b2accd59916dd2dee15e88ad0e1a136c19286f72b4e2d44ad9866f0ea658045bd55a7864a576c43890a10eca42ac2a395a6aabb209c37b85a72ab957dea7694fe8c5b11b431655f590e218dc87591a8aba30934abe555daaba2172974c5ad25d156ee87590b8ab4b1a2ca6053b18dee4ec2acdc01f2c0955f696e831aa5ab4b7441b4d738d125692194c557065118b62988d730c5a18cc96a875a915b22b4afc84db064a1c4c37b959b21e657d2a91c92d0ab62044add54df8a7657fa456c8ad0e26136c19286f725322f148e48b2ca53319fca6f5119824645dcabe48ad89b60af437b952309b60c9445682bd22321c4c26d83250dee582438986f72392574494c95f6ac132e4c5d6853b0cde156c97555d18e261bdc49695d0aa470c9496996090a7619bc3a996012a4544662a0959122320ceab05c689257d548e5e1952314f1446633a868d0e9e4464ac548ad92a2548c456511982aa054c33a83cb0d1a1d3c8aa911904fe093c449844b080e0d54a6b560997262934a91c2b52be517aea9185eaac0f198c3ad560580d2042ab01c077055957f612b8e18abef56f458255818e4e5602974c47125d1439e12590e6a76f0504a73492d8ab624b226dc4db06624eda971c87710e221748be92e2abb74ccc515518188964602ac6c33516854ede15e8b43066a136a6bec24f276d136eac684db2b1a35f437b95db178642ac441876b2b7a4b4c5c955dbac0635f2ac6d58d1af9569633995daab1b57dcad2872d098e57ccac6906aab4b57dcad295fcabff19fc1c255a58e261bdcaf995a50a7657fab01c2bd2c0311c42b195f121995696ad295ff88e229342b1926cab4b49bc43890a121d61d8c31b95a4abfb57fcafbc2bd056a57ea6bed5fd0dee580438995f7176e11b42988d7d1ae557deafe95f32c021c4cafb8a6eac0357f415e8b432bff0af4af98a2aabfb57e4afe44db8e5a131c26d8bacabfb0af45a182bd2bf70acc57555f9856a0ac457b55f78a6211b437b90f6abeb57cc537555d8dee17e4aae55f384964ccc8cc831aa5371bdc94d55f18e4e0e449e9943d099143ce2ac8328a09308dc10b432986520ad423681512092144c31e863921e643526b9c85b10ba220c43b8d72a0930ca415a81512091175e2f985d6abdf1c348bf52078cfe481aaf6c2b3268b1bdc2359344abd70cb485c55e98b5a187c6df556d8e5255b2af3c3370ec5579619893b8abc71a2439492bea2e30a948b852b38ab64aca9aec2b30e1a0cbc343824d26b957862ac8760a2b31a1c2ac9158abbf1fc421f481f90ba207c28547f78b521a0c3fb55dda1d620caaedc6030d6557660ee87c4abaf06bc1a755d5ab6e4c62ae9c30d036e0d3aae1c2a505095696ad78322aa4f11b4ad55349a1a2057c86642bd857a1c34192833926922aa457b86870ec6220c3b590cb14794d2638686f723922a34343876311061dacae152d38a824342936c54127d93fa610482f09ae74d243ad42bda4da1c3437b95d108d6133c2ad82bd06620cdc57b8aa9147a432c43b887110224284ad242bd899e11ac396926d098e1c3437b8d730eca22144418811104e21743b592d32a4e043417d82ef2806) (ReplayFast.packedGroup 6 0x151c00f801d009e01442af815712923f6c34196a30ed22f0c442881125655a8e0c681871e0d5a86345864708261ac2b4ec3af077210a2ab1c6072ac558ae338962aa8cf0104a33569980a20154264561785620bf423f55f38a7a112420855f18aa62f12ab8c7750a91524e2ad8bb2a8931cac15b86ee9863512404a4bd380aa524a289c51317a52e2e1158c0e8a2730c4ab888712142144c2a98b8aaae346d45c545138662144a62cc4712be116ee44190bf110a1f1c44387b71b5a19b412582b30e06077498191a904b20b0cb4082c70b760e8c116922297172f4c1938b8b236e3162a86c3c7089210b2937d61700c509a63428268a167092c1978c698d0e44ea624c53324dd2e2e29f9549029e2f4c5c590d118912e2e198855b0e2e1d9444190bf0ed642ca56fc1851d111f76993834e8a271d9c880876521561a1c5c5871718d22b7c8bd8c488647155423787dd0a260c8c44186370ed10eb61d68392a6b70acc37f957ca54b1b043aa4f1f8e9e55c42924c65856657ca631c6712a19317e10694e8987f11b49524c2581923c7a5e3c0a5081d1dbe3b78320863f093418f4a7d8b5a16ac3124327864e19c453e4b7fab7a205c9774327ad3a0c9a56dcdad26050c9e5e38a7d064e2dfc15a95f318490c9e9ad868318c61a1c56d832718ca55d48bd8c5f187e1bec2ad9698a6b72f1c89d824b14f90c9e1938a7ca27744ecb5086c126b50c9eb5188830ed60c9ab51cbc7049619fc331969d2d431d8c35e913aad3f0cac9f8569d86622f1ab4dc6630ea942f615990bca4031b0419051fb8e2e156c3b44327a6663092134c327240207cc8fd8268ad334af43b3876523264404343871718c62dfc56d917b187d14368be90a10a1e143431a86c50ed15a5e0458030a65f19a499755438e9e550ab4ac339050e4a1c08b830d05dd5a4e1c894e8ad233a1479e818b1f6117f61b185fd0b6d4bde0a892f70d9a1432b47c871242d43a638890e8ac73150cb1c568d8cd24d0c405562fac5e101a9eec70f27b95a2e12b8c0eac5f05fc2055263879619d4931513f8e2244faae6c53f23994ede98393d32c5e4edcb00493190f221dc42188272b9a0b2c4985689866253fa2e9c4cf0ba5202e298837c8ba70d94ade880b0ba55a1e19995fe96b72e84b028b5aad0b15642ad8c08ad071a2c214568184ba031c12c52c9a2fa4b22b3fcb3b0a762cf25abd60516ad59f626b82bcaaf319a438685f12326221c44288831b5a209c3b5957906f9542e1e8950aacf7158425f4295852e0a54a205679a0da064474f5677a60e1522b3ac877274d59ce19890c6acbb154c97d5657a28a1d9ab28c669274d0c7e196831eac57092442455e7ac020e4454f9325023245b261ccc39260e315a3cbc45d0f2d0ca638f83288a5f11acaf3448f88da0d94297848e8f33039c0938798abcf133424655b78a7e06fc2cf55a38e2e568aaaac7152b2d54f633f8766a94f17bcb1553db8e3257d22ecc877104e21e4421870f0de21b6436885d9294e1cca9d8c6872bcd4ac633193a6a52321cc3ab525b8d1e4f6a8d2c6d90da254f2871d5b7266530be0f8826c985b114c35c4c058a8e49b21c5c38b09912f462af925a979f154c8c94bc98e1e198c2f993de901b198caaa880d0eb52f0e2aa90e32349016602c960897770cd45a54bb1985230c42f88c2c974b30146174b9790e2428497e4b478c221ae257cc70d27612ab68698764948310dc8724549979e2f0c2a9854925222e945e78bc30a6e4adc93b833517622f445a3830f236a1c8c43c887b1b5a1db42bf84cb0e8e1d2c57c87070bda2f249818a408a934a445e78bc3174a2ab48388549236a21c48be90a10ece18d42b18bba8a932e945e78bc30a6e41bc24d8b9717621524b2b4aad974a2f3c5e191b510e242845564bbba14e2eea948d2b1174a2f3c5e1853709362e5c948857b110659442a09097213659748378aada6024bec5a38339155959760c3818d1f2a515c7ad5651a522220c5d28bcf178614dc5dd91b510e245f485392f10c6a061c3b352b1974a2f3c5e18537256246d4438917d2ca22eec85392f10c6a061cb2a5651974a2f3c5e19291105643845d8849b25a62e5a9fbc1911d414a465e78bc325222e92958cba5179e2f0c29b858110564a463b591b4a4ef14dc37e84d70e1a49da5e7cba509362e5c5e78bb10ab61c5c43f8bbb230f06fc8a64bcf89362e5c9e48bbb174a594437e855910fe59748dc871917a2220c5a384e925f62ab4187959906721d2c5e785ed0cfe454c148929089372e94ade887122fa126c5dd855910d5126e8c388ad1762461c5d295bd10e242842af849b0ab61c5c8bf8bcf08a6424a24dd1870abe2ec45d295bd10e242844ab8959086a126c26584cf17a24fdc5e7919f8cfe467a24dc435230e157c1e88ba5176211acade8871214221dc408855b0e2e1d8424d867b256159c62149667875e0e4a8c3cba52b7a21ec3b68877100e14ec37e8bc32b9e2ec4235855121c21334246843706ca2f3c5e4868b2cce19cc5e88711230d0826104824f050d59be947822b045a1cca963c66f0a561b1435e92672501455e4398580a1b30264828482f905e455c963876710461af431590d8acdb03e4b35c09102ad51be1dd946eacd33a940c58f5eac7306fcb1c566786c20d943fe8bc8accb153cb31c71722fd))))) (q (q (q (ReplayFast.packedGroup 6 0x36123fdd411035e192c32185a3246e0c9c35887fb1b7d5c1e2d585b103d550ce09b81351ad1506e066941a9abb30842f88c1e9a6f1b7437585ad0b62084c10a828105e52cde6d494331b212cd669b97071ab92cbe2d68b2f166e5c242fc8b34a91352241bb54ab8dd21bac0b38102815702ac68b8d8529ea3614b918d852e5a32a4b8d81bf29552cde2d68b37165d52ae2d585af084a5cbc0af817102ea52acb98c3d906ed52ae1d48d931b4236ac6df8c8919fa330c0268035019251c409987810db652ac1168d6f069a3562b97c6430c961ac491b8dab1b4236fc6da85752c815c6e0df86430c961ac491b8dbf2e365902b96d7271b095b9632585ab0c8616b430f96e50d6d4896336922481573614b938d850156192c329971d08595cae2d585af090e0ddc6cc83d90806526c63e563f824e58fab94c64b0ca610b2929c5ab0b5a494a1b3c39b06cd5c9e1d99400a4a71abc929572585be5bdab91c5ab0b5e51f2b90cda5092e3362b8fc5ab0b5e0ddab61cdbf2d863682b8ec5ab0fd15c6e6d08dbb0ade36aa481c9032e36124c24a8cd2ae37362c24c8cd683bf014407c81deae33194c325842eadb30ebcb6c47878f0e526ab8bc6dd0dd25a5e0288055098959063fd8326a5bf013c96f5103877213da630c3b909f91fee2d585ad18c10eb607891548603194c321964081e7013c07941e18b5a16bc1d641df8b6216bc01e9696821308cc13a910281d7021c063809e800b1e8c3e787a10f4e1e340988037044e0afc084810506120c04002801101da03ac38986f70db6077c0f0877b0cda20cc2fe466b8cd61feab8ac27703655c4e329864302fe101c9a9401583ee175400a8382ae23162c27b56df8096088c3b9400d801a027ab64c0bf0196326a9d1c64b0c865b7c9d196c90d654e8e9d1864311ae45c4b87c2372d6d4e8e15286dd0daa5c343a296ff06724e8c1a7570d861e5bdab85c6dd0daa5af43a257098be217bc2895703ae06060c0c28c8eae0f0b4c66856bf8dba16ac2d686d52d7e1d12b82c5ad0b6208cc10a5131a262341ab81ccc9032e324a079c03f0b6216bc04880f300615c06125957cadff16b42d8823704295bf66668cdd0baa334a898d1311a0509966a282651afd5bee3258655068e0cf414356f9adf6362299dd6f91a150ea699d83a9074e365a99dd33b1b51460e2d585af23055bee6cf85d51a795be668185d51a295bceb798dbeadef16b42d89408adeb16b42d7856307255bce6a285d51b25502ea058cacade336fc6c285b51a615bbe6848d14addb330ca0e8cfcadd7507467551cf8c96194c8e7426584ca3562b74c7b904b9577698195dd27715b9e1de96e5848229f2692cd2718e60f9469251cb8c96190c8e556c18b5616bca0083770a865b02a06d40d1985331e6388d0504ae3402648ccc71922062c672542d846e084a9d1d42d0dba1bac17982f1027a192c2d586430b5a1adc35983bb01be08dc9d18624adc73544695825719015b86113822b1a395b7e2d685b105520a9410956dd8c96190c35b51bf867246fab6dc6dd0daa1d1a101c20304895b662d685af09620e4a9b0c6dd0dd616b42d882f304e64d82684cd091a015b5e15f938cadab00e411391ec978f194c3218bc6a8cf08f4a33938f877a4e3ab62c5b10b5e5b12b69c2bf1a515b4636e86eb05e64d8419c96c8ad9f0acc16156cd9a62356412b8c88ad9734c46b782bf19855b2611b9102ad8f16ac2d6807b00f2188ab62c89322c15b0e34c8d58ad83194c2d586430b5e0ecc2068376ad7f1d1c1de9252a86303e4a1856bd8dba16ac2d686d50c3e08dc3a396bb877a188ab49c68f2d255ae619c834ead6f0eec53e56b58c92194435956b38772477c27f51c38772470a9a6d34d10ed5ac67ce8ded04ae3eaab57c2bd064d5ab67e990910ae6426ab54cfd3212e15ec84856a7a0663fdc12b8e14a9b71904a6d56a1857a264ab30c03d008257f67fe95fd207158b62bc8577211d528e1db94a2a93b59f439a50ddaa8243729a5c46f26954fb62ac8a3b21a2156c51c52b38c3618740414a418da21b5cb4c4065948225440328055009e4acc224842aa56729044a8806500aa013c49c842b0b224acc84d853b12794ace5208951009e019402a842b0b2e164402892b3129214cc963cea11eb6062c7e952b380aa0144868893d128214ecb308f5aa5031bcc5e4526188e24fb2520c56700ca01a402a805100da29044a4926108e25272930c5672d4929062a58a41127214b40328055009e132c21583c7086a10cc2be868f2d5220a2520c06500aa013c21584cb086a152c4aac52d250258b2032c4cb0a8e4acc4a896a7129214b4b568939258e290426592b312a25a9c4a496ad127214b42a3805500a6007c00e80650042013c8a49281105615f421a8437085a25844aa887122fa49844a084ab0bd625968c9854892ab14b493e837d12ca255430896a0a50345743b592810d7e3122b56c52d0a8e015402783c72d5a10b421a857d105646e449e56ad8d1e152438a96abacb224f2b53d2b300d201b4b5356a9a79e1522520c67b0d161d845208960ad4f158c27b56a580da01a427b518d8d16015402783c723194ace959855f129214c449e56a380d201b427d5243a4863f62959c58d0b0a01a403684cb0ac2157c4a0894908de4acc2a4868f2ab61c8427d52b38e36) (ReplayFast.packedGroup 6 0xc8c0ef834d19910c8e11c8cf301e650540f08c89017a077c36e85ad0daa4d843a497050646162466b8cdd19a25bf43978b888b134d84b8286dd19e61b543a4941503c216b4a098b8916da34fc24b8903083a3282191d3612e0a44c41918ce1059e3512191d3612e0a0d1459a42398b123222079cc890192368411c8c89018e02f464d84190b1e05241dc80f3102508e62c780f3191202f405d8239083232a211cc34d047233cc9b097051702329c65085d5193108e667983b906460d3411c8b8182920ee4409c6dd0dd2107426484f684734d8405585ab0b5a323c6538c99193a0b3c4958b81125216d48ea823919290c8e05585ab0b5a04241918ca7008227942da8c948b1f322406380bd03be324c682841d0832077c6798109267634546858cc901560d8436e86e90b5616b468984c90932137e62094251a1103ce64480c7017a03240ef80ab06c2194c32185ad01e6137c2c4859703c216442c58cc9192634146858d111a2633cc084849907d24cec2078be68b1303246d044df9b421b7437485970b16324c20c84c881e71b7437480f30ac2130a079cc89018e02f40ef80ab01e616244098c6b09be33242c785951206303466c4c6b815616b46878ca51a9e163c2ca8cf30212240c6d28d3f07d22f9a409c0ab06c2194c321840f0b2a345a26fc567018e02f40ef805b00be02ac2d585ad18d6324c6828d0b19e604241a9849726760e0c5f38c410fda0d9440984de98d702ac2c78595120630346da458981e6322406481df01560d8432586530c86102c6868cd51b12365c24b8c6b0b1210a2635cd9701563664606c3e9090a2f52079cc89017a032405585ad0b5e0784a3d8cd51946365c6cf84251b3612540cd8cf101e632ec2448c0c83ef43448f341df818a02fc0fb942118d6077c636841d031e320a0efc0c503ee077ca108cf3190e02fc635810918ea106463d85d518e6013ca188c6e98e702ac2d585ad008231cc4f24c6f83ee031405f8c6b284231bc20e8189190531ce2da8c7283ef02ac1b081f72e26506a191c0532e0a47049b041f7817e32a40b381f684ef1c6415a832283ef02240ef8cf3083a31fc0fb818919f507de2d881df0b564d64044841d083231fc05d8189021202ac2d68ce919ce33bca2981c504ee17543f98ced0a921ec419781f684ef09dc05c4c7f83be02ec63f8cf699e70eec9294c7f830e02e413b8d7883bf032cb9096c9019a35340ef818f083a354a0efcccf03be107467581891aa531e6116822f045231fc6a447fb8b5616c410d822503d634aa1d4d31728e10dde1cc918481573614a7a8d852e4602aa16dc5ab0b6234d49ac91da81570ddc1d4822318f202ac3fd8377075208a463c821b2e4a0b6a63fd3571a390b6eb7b82db01565c1c690818d19951fee63f8d35199a060c674818b031a32643fd8d3898ff5c949ab91da87530ddc63c935707511fee06a9714875302ac8ed96f705b60b7c6bd818d19b90dde6c285ab0fd231e417d8d371aaa0ddc63f80ab1b0a1fec8c18d97019a0ea46a1923707b235a4679818328e2335c3c086db226e50aa6b4c16b0ff50dde6c287fb230602ac0d791c706ed359ea50877286ef36142d585af2e621fec6c29183075231e4a178d43015604dc17d8d852306010c2d585af28020ddc0368403284235543b9806323ae200c21f8d8918fa51c467880a1293644246518497286233526aac039006a5cca6a1cd3b2e4a505a69bcd850ff616ac2d78d5498f336143fd85ab0b5e350c69b8c791aaa321a6b2c0e90eed31e66c287fb1a8634dc36e86d50e9202ac8c185ab0b5e0ddc2018c7f18fa31e4397857b0a860c9a6a1c5ab0b62086c6a1822f045207ac68f4d43843616ac2d88d6d044e34be0f58d2e9a6f34dc05594331b0a1fec8c183a91a8602ac06280351b0a16ac3f4948f1b21350e6c287fb2306350c69b80ab018a00d4a1983a92e3a523c6b24d439a6e02ac06280350dba1b543a494331b0a1fec2d585af1a86359c65e83770fd20f646c593750f0244726b3c72f064e36142d585af0a860dda6a1cd370156027436e86d50e9250cc6c287fb23060ea4b8e8d430e5e5b041934d439ace362a69bc0ab286636143fd9183075216ac6a192b9283e34dc6b48d670fd2362a6b3c22f0156031401a8d85009a4dd43c080350ee61e342d585b10b5e50041bb808107b20284005810503d65b4a69bc0ab1b0a1fec8c18d432572507c06280350dba1b543a494330752010c37485ad0af6359c397822f284650bc6c4804d26ea1dcc3c0878d26de1334b959401194601b404094311a6e1314b7c8c46a6df192c329936f19aa0144a18842ca85f5c746c25423815636143fd9183018a50bca11971d1b11508e04380350b5616bc9ba878129114ae605580c5006a50cc6c287fb230616ac2d783770fd20f640b2942f010e02843c092b926ea362c2bd8d88a5735cbc1179422a23b0284a4d8087194a03cc67942358c9619542d685b1046a084c10a911d05b6038495c573398e64d5c63c572f845e08a46b393571a4d303636e86d5181a1d0c609572d8b5616b42fc85f313cd0eb602883ac8ff736142d585af28fa1feaa66c1b5299a0a62b93c04d073647b23fdcd852e4e1feab90c0cb018a31dab8fc1370252335ab8dc4970b8d1fee3fd80aa9a7701340258d3aa8235c846c65237ae3e)) (q (ReplayFast.packedGroup 6 0xbdcb2d899888fb00cc33f868313a2483c4e642ff809258fa162c2c5006601c40378041008601cc03a891713321ff438385cb1346173c2e8910d0cc619fc2f686410c92228c47990cb0dfe21e494c8835064a465a162c2c5242d0b5e37d9270858b21c485082c5122e263498042c5858a151c43890a1122e1c6416b83350ec50b5e019867b0cfe1a0c4d1899f242a181c22986b10d72191c13a842e858b21c48509301122d0a56980855b0aa626c2019c93500660a5448b960512750a5601982c500e201bc0398075086232ec43c88711b5a42848c98c99133d00ce16289ed126a1bcc038806f007a010c0398075006610c465d957910f221c46d690a12bde0a542f682f713e2561c4be8365216e241214ac93500e601c40378075006610c43868cbb10e242843b2832510ee209c43c8dad058a1bccabc85a713da5514398847d090a2174157951d190d00ce16289ed0ce224d4379870d04be00cc16b8891121e4ccc43c88771b5a1edc41385fd05fe124c4899591125e19fc2fc8af90b321ccc8a981390529124e6d685d30efe4a6c48d85ed260e24a217fc5fd104e092c38682b303ba48c417f955d2d0259ba23fc03d00860f2c2a0943485af24d4162870d13da169c16b960511d10b5e86582fd0562563a162c9350de61c34038804300e626d465d8877104e0c6416b8999124e240417e82c50e690b5e4da8cbb10e243ac4f6893505ae5814af288e485af32ec43890a110ee209c3e58493136a24d43798041008621342e785cd0da21b5c320867305ae11fc3ba88e488ff32ec43b8827136a24d4379870d08fe328c39a447f936a01cc0388319197621dc49a86f30e1a010c48782c58f8e0bf4158847f058a12246b042d78e1a245c4cf88f31346179417e82b12bde07c439a854705ae132c086849509862622426ccbb10ee209c49a86f30e1a17b439989b5109a328e17e890e909b32ec49a88712142124c4da88e5120a180c3bac907066a1782249c9ed0ce224d437992bd13da19c449a86f30eaa24d44da870d10ee124c3ba89272c0a254a249c9b509251dd62d48041008617b42f985cd0ce624bc4d19617120d124e43b882710f2210c49a90ab2326151c03886f30e1a006439987310eea2134265837b09260b2c48d811b098126d6038806f00e601d42188cbb10e242848c9807300e201bc03a8431126a32ec43890a12bde21dc41386f30e1a329465185ed0e6226d43399575133e59f4152920c936b24d4039807100de01d42188cbb10e24284af78ca30bda21dc413899913ca21b48bd89b4997727b433891e912693296039807100de01d421889350e1a57bc3b08ca3134627c431985ed22f625744de95ed120d328e020804305ee27c44f286730b9927b64f688a29937565c45449ed913e24d4b02889b126a1bcc386807100de01cc03a843113da326c64ec67f0cc64f9a64dc9350e1a21fc379803d0086228445488b5079619d4acc840b081e5a84b3e84350a4e586a4f6c07300e201bc03a8431126a1bcc386866f0a760cc497549359172269c37e807100de01cc03a89ed086224d438c95f512c527b633889ed126a269c37e950693db19c44d386fd0eaa21e44388dad2142464c4fa82f70bda242498189ed2aea144cb31917b1381326617b85ed11464c0c4794c95807e01040218ff11d8d323e2aa926885870bf415882c2990f22cc4828c7f83ba54624cdc99b216d126e8c9849b22f64c044874c7b8b4e477263ac6630eb11f7e33787de98e7067c0cb8f1c98df39ac0cd8e2e98db3d9c9908f1298d705ac8664589807a010c2c44c0d826a3b625f3c70106512f262f685cf13312e263348671115d2e06338970094830a2c8b849cb8e0249ca481c9770a9625ca453d67d17911eb615987050a7619bc4e544318862020c3d6890314820f44ae68b810f5a10c404188a712052e0621880830f5a240c5208b890ab62e044b74b89807a010caf948a78ab60f4452085470a7e14840a7893f0662229c29d95d497031eb41e884310106240cae68a40966b0c3c1a74a418a8e156c2a989b108e2433486888fd0e0a290493689769483149c0a7866f129a0cc415989cba5ba0c724c9c4712279240e2188083120626362a98992920710c404187ad07a2156cae689888f5b10c404185590f59204e33187528f5b156c4d6917b139a1a0c38a88fb131a1c144a2874986620accafb458f88a64aba2c4c4490a86104226fc053009e196c327828e886301543108053009e01442a3869321da0f441e394d1246a191c1478291064a10c439584c9251a151c5208055009e10ac02885590aa6271c22994d927fe274c4eb93ad139510c62ad8559135d0eae1a980630fea4da41bf437387560dca191c0d5046609d41564239a7321eb4a2341f98ce25a2202fd60515e10046008817900bd03ce581853115fd017e008805f02ce05cc0ef970319c9017e00894ab00b700f42d885af25bd00460ef8c89018e03cc11c941503c200446a58d05199e353c24b817701560d843298643081e30346a84011847203cca0a81e103be02ac1b085ab0b5a33cc191801105925c141a68cc91a1e345499d8d0b092e137a008c323191202f40ef801102120d346494011864608e467980f3282a07840ef805b00be01740558589069a343c681933b1a160d4c24b838308621fcc00881f88b13) (ReplayFast.packedGroup 6 0xfc0218b7f06ca1dfc4bd81db1dd641342f6938d0e9603b4ab94075924e226c4bd88e480e7006403a80730e1a23844849591130a56f443890eb2bd6258a03ac03d0086220c85f876b2b7a561c00c88c511de57ac49b4073803201ccad090ab0eca23642a380192b2e156c46788cb08e24eda039c01927620cc446040338dfa22d400c88dd2432257200dc01b0066144cb02895c8067006400d88dd22e6220c3b595bd242e240200dc01b006501c602080432c6500ce00c86fd27b6230200dc01b006645cc441876b2b7a00f4021958711dd00ce8b988830ed61c64164807100e6432c03a8319006622e203ad17311061dacade90cb048e01be33a88a08067221441386fd007e010c17e8735099659f429f8ed4803700cc00d806f13aa58144a2406f859201cc03883190e32006401e80432cb25abc03788e111760bf42299587209a380c82983e5118901be38c86fd066618b415882b511d100ce38c86fd003223744e88033120d006e39680730032006c16482110dfa4854123865f0cea01d423685310eb621c4850917311760ac403740758dfa006446789cd12e60ccc29d875280df01cc00c801b0592084438c887725c64b2c63d855500ea01bc4e095ad13e901d600c801b137a56b44f8406f80861ff490a89e480670ccc158862c80330064162806f0066326a037c06f00671c5438c871700660a5403a891b12424b9c4944075852a01d44d8917b13b901d62c4803280df11f4019847f07b20064162806f13a2205c236853125c221dc63d82b312b901be3388019058a1bf4038806f00e601d433f94ff27ce10c424983351239124eacb82c488fb00cc14a8019058a23ec47e95a311f24b9caaa890480670b14249847d259a00ca1c2c2b118f500ce23e8493052a0b14019887f2b461c2c38a848312ee244c4b7897d06720c3c1c244838a621bf4337926710d511f6249801912e6120c48e801908fa00cc18783390e4a0a544e282c52b7a21c485091930ec2273438b91a5278626b2241c2c5003225cc29d84930dfa0b2438c848313a217968bf849ba28a581a249c019058a1bf4038806f00e601d421884930ab225cc48e853b05a1124e00c84930ab22742249c07300e201bc03a84310ab2120e02180330ffa2e2400c82c50dfa25cc48e88a90a764b544a242958032159c14a84830a962744249847f0a89120e14a8019058a00f402184832b0e2744ad19659137a1c6438a892f22f642d2241c2950ace006416280330a8a124cad1965916aa120c38a8981234e25f2249c295058a14dc00c89d1054a5984454447f8bca00ca14ac2c5256221c4850966510f220d4331867f0ace006423f84930bda1a6c21b890312de464c8ba897d22f60a52249c47f058a4ac443890a12cca00642a9919309064c1c4e68b5512f9120e00c82c5135a2d544b7447f878e00f4021847f0816192416292b110e2428443c88350cc619fc29b86fd0aa60b448c98767064a0cc4487950912ad11fe16292b110e24284b328879106a198c33f84352c4217b42a987670662006449f8945260e0a662ac896480330b1437e801908fe581c43890a121d60a64249848325a65994426893e89270b1437e801908fe581c43890a121d60a6424196650cfe154c3b38331126e126c49f448391fa22acaf2894c853311fc01985fd058a097c01f803d0082010c2b381bf0a7e3ff4ad48db31c323f4c062812f036a1e9400287c120b60c3c1a394812cc240e484e822d053111fe162853b08fe4884450877511dd11fe16285fd091614dc2938071007a010c03a83cb0822103c33b92d3089213dc47e88ab13b2077464a438589d246943a342d18cfe0cd41c24295924210dc48940198f5a0b140198043131a1ff4152847f17120a5400c82d1274e21c4241884d113d120e0bb966085a30a5416288ab11fa25dc4ec836509250a56162853b0a6e25da00cc033131a27843d68295008600cc3fe8b89058a1bf43ad887700e2006408d82a50bfa01bc0398075136a05ac886907d1eb659848098483113622cc16892ca852b00cc4c6829513c30a9419c8b34852b1eb44c689b5008600cc3fe8b89058a1bf43ad887121d6428412386490c8e0a94346807100de01cc03a910d050e0c9419e90cd09ee20f489e8547052a431c48749b58066091c32382a50d1a01c403a87212ac6181c7e286b9082e469c89e84f70dae501a4c6c7ad058a1bf44f08907116a257429b82b3131319c412583312af91eb6162803f007a06fc29f8181029e583c48388b512ba0acc125833106421eb487595d9102d25ee1b2853b0925205e0198817120327a44c087070ba5205e01980430ffa091c33a897a8bfb17f4019803f102e14fc480889f11d207744a987070ba6488477a4901902e06fc01f803d0a7e06040a780330ace0b14038803f007a00640218dd71dea3bac762853b090a031477884e9023a3ac409481b50f42475c051833121c5205e2fe82c5102e240444f91b5126b2134438490180660b1437e86710eaa21c4850884d11d2154c98081dd2326243c4a98891a9721522426d0eb2142154cb394817858a253445588fd0eeb0cc463245fd808200fc76545e58cea091a2e9c0410086166633b85d0892b19fc34e4493a5c2205c85b42c580660b14039807100de01d421888f31146432c43c88711b5a42848c9899f2972))) (q (q (ReplayFast.packedGroup 6 0xb121b3c04d06cd241637d968c92070af45ad49018e2e2f0a47ec6fd21e523ee2d8944891f3158c62c448f8e02123a406c6f31019003e2a7800e8013049c00448f3872e51fa2e9c3d30ba523be10e949691d3050c0a2874a91cb19d49f1462d8dfa18b23fbc7150fed2386a00911e91531c9c92d47c98e061f22452c6ff29e10f8601d9460820b2ccc055400f8a6e4ada004c0e70209000e1f280090f020284001800f07c1215616f92a086ef03341bb47ad87ca1eb229ac5351f6e3f5c0d48e6e8a6b14d483881911d4914d60ca81931d1514ae3b590bf05664eac318831a8a53013c02a842b0a8e232c294856507a210b4a6b868b0d1e14ac4f188df137e4e9419b90d7110a220c403876b0a6a215437e89a490ab49c44c1840706c214bc4d245358a6e2692295c52900aa013c215856507a210b434794d70a5614d44d988d313be20c4924453580aa013c215852b0a6a151c8c9883191061dacb4d45358a520154027842b0aca0f44216868f13765994441876b25622682295c52b0dfa265a295c055009e10ac35e854722fe220c3b592b10dfe23da294c855106214a48688975132214d4034801f003a013c028806d02ae2524198852b09fe275cb3e8f8d1d32065c7aa452ba1a226444ba87230dfa486c4e7868f2ab514a642a8831114a14ac294896c914b20c442a804f00aa10ac2a388a50782120c454893c91bb464c980892a91ab3d6c0cb8ea09193061471f48a982a242ec2a648a592720544ad590bb258622a242ac83121a2013c02a842b0a8e271c4bc885513c61a2c21688c913be229446983372489229632d82a52469215686889c7009e015421585470cfe229434994d709be0c9446489df0e2a21543b448c98e4e556a452c01921a2271c029801f003a008446988a513be1a3cb499580914b1c548ac89969063235402a804f078e10b4347867b29ae4634868842b0a8e20c44e988df274a0cdc86b888322ba42fc4308960906320c444391930ece0cdc46d483191ba20c44e789a108da56ac4ac4831a326220c3b592b111920cdc46488350f7a019c02a806b055a22943338293106240ac2ea869c91bb271c46989df066e435c441915d217e21844a848d5a1a2235446cc9c70a62265a46ad0d1119f14b429b899091971904323842c918f1b4436b84c4918b37ac7e483e51f79230619a8331122122ee09b81350e6922e66ec83e71e8d22d602a805108e25322435c449251610aca13937a907321ac41c914a91674ac48a296648603092c90087548483460422583c70d1616bc2d680ab28f60d8421483010a864cda11cc01923021f54120844b0d160f1c8b58429298203541d891150daa1ba436e8a7d09de487426141c5838a08e2457c4272bb522ae256927885c304fca1f82e10236048425d939491530cc436286cd25fe1d92451c675242a16b406e920b27d2593c1e393fa9143182c904489f803243f244dc01928dd0dae1a9839706d5225e1cf803b019a04d43b94895806a02f43b84847803207048de483b85de4be417948178e1a1c5462b47eb8de61bf460e47b98de61bfc8bc47ad818a51c2342c037006a374231fc66704920a4c12c45fd84960acc0ee87030cda21e443b88711b5a1edc3e390eb216e0964b4096cf058e0c841d1822b026235922ecc2b105fa01ba2e9c251016e026a2e5c0190106470412087448b13006407090f923821d12249c691297254a4a0185ca88ff19cc30894dc84e70bcc13982f488fb006402891f888631bf429892670a210f8601d83e5073e4ab21eec18b1b850b1637f95d0852b41f42da8ffc84d31bfcb03425d8cc656fa123d2bf2ce903b61248685006501c6126826880df1c0c97a40438d16114c2af93ca80830f9c811401ba1424ec200cc06f00e2006c33180410032465444f401980322254020c01b0cc619fc00c80411182092c198913a808301bc038801b0cc619fc020804324320a4c47487552a0621e44a988350cee546c2e640718de21bf437d85d3133101be00c806f118a230445d83310032231cade887121d64ee444a406f803601bc038893b2442243c37e968680e3006c331832f249a23bc00d88e511e61bf4a6f406f8036198c01f807100de25349108337003624ecade887121421bf433187530bc2451c2a489630e2e24fc274830f0e9617b4302877f12a501c600d8663126e00fe197803e80df006c33f806f0cc601040218887110620d43b592b112d210dc93882d70d361bc45e4406f8036198c33f80192cca597446288c7119610dcade8879106a1a6c2f680190aa6464c98388d8807b14e421b90908037006c03740338cde169c0ee8033216e00f497088790f6e091c425403d87ba0fa4b74863e806719bc419883b0fd6211c3dc887704ba0f84970401b807a19bc00d80190082010c01980ed0ffa19cc2e6807111e6269c46388a30ba217b44cf90cb0e1a1a1ca7f83250666176448b424787be0972076c01b0032231c4518999244a24ea03ac7170a9e4f9a01ec01b007a01ba039c6892ac501be00d89a2807f0934634403d807a010cac3896880671bfc479401b80321bf400d803300e6091c33a803f00de231490c8936807f01cc02187fd007e01d418780ed112e22bc5bf83651dd60afc82640ed80e6010c3fe8075061e1bf400c80ed11aa48644a940edab7a21dc403853b0dfa) (ReplayFast.packedGroup 6 0xa6f9c3b308cd328e1258671254a0c6a3dfc15122fa43ac3df90a2937b17cc9ee48419946118c2328859113e0aa41a747e789d247ba3f1c6ff243509de0a882768f07092c89d438190e243ac41b41e58ce242ca0f1c84122e5017602789bc801b0d4c3f187e706d20e02004c0090f221e0c3d581e503c601740064def8396079a6f5c133026e04e475e4ddd804a02e200ac7af0fda00526ecd39527c1375e0a484f69ba31a44a944c73830a31ca6e1c07d2c05367e7248f6303163bf2690cd210cb9272e26585ed1395366e26696650a9e43926c2c10d1fb6060c0c58e569af73eec1f48de89af348fc52d83929adb095c0e24b698e321c5438b8b689ad315ec7c54d6595c60ad45774d618af63bba6aac0d5010530ce2a98c329a973ec482b857b20a5034e06980d5069d34e61e3868f085934de028805305dd34860e98253004a0aea68ec3252bad185e2b0861699f71c5461f4cf7a2f61522678c053046e020a1b9c3732b620de2674c1ef277e0c543a54ce7a1ca54f20e6c1cd03d9335e5398c512bba2ef266ac455089e020a619c5591865333e9bf90928b731c042dc4aed95f60cac5764cbb80f602041564c999efe3e2c34c8f98992b15cc2b8908e953b00ec01c80351bdd0cce54e8aa906662d0a54ec32f06562a72540c335152929fea0181ef053e0a1a53bc1af0afd0b5638c82d494e3207c2a4499b856657749dc85ed0fb61f643a58dad0f8e0bec4cd4a6793fe452c5004a5b805a00bc15d4a4f810201f427b4a3f947e16d481f4a3f9dce0afc8214a2d96760ac45774a1b95ea0ac45a0475184fe105432e42418c5e1afc3a8850a847308e412095a4940f1c5c2ad8764916322c451f494d8dfe4f6a458c54d064a286c37f852b11064f6c51688b10672281a458c54d064a1a1c12692fb234621c464c48a58aa654f22a6ca3f0a9a2a0452d88a514361c3437e875710e2428487583312179153652d86fd114a15344a681bf061e0d3c50d8291061e22c43ab887121d657ac50389e1053e0a8c53f892f0cfe4cac8a948a5914a29c42988a5a914b149c2a68c95149e4f2453b8a670e2e0cc44528764992b14ec52d4a778a8e49842ad8a668a9b29dc64a8a3f14ee1534198906e914b220c2958a1a905f0cc42a98151105d15364528a81147e1bcc38685270aa60cc485892eb0c5e19bc2a68a4f0a8229c2452c527114a4bcc3ac8935147d2296293894d02ee286c4f08a3f140e0cbc4524ca58a6e0b424a6ca2d147e296c37e93da8387070c0e0894d135a13c42cb86ba929b070c0e0894d135a118c9fa4ca388ca118c44f874b0d5e0d3a64dc22b23d921ce2c088730eb132662ac85530ab629c453b8a672792293cade8a5a992b14dc52d4c878bde4c0a39ac6f729391c4e17e87130e6931ee2af897298d3114c2d1428f81220a3a62cc07f24a1315e6f68fc107ca3f2a5e9c457054e02d446586b68937126cb3249f7aab627da1acc3b706b20dd207bc52301ee042a47cc0e92dad0f6e332883507b6212a45dc0c928e1207e23890cd0ac6266447c4441819a1cd439888bb088118d631a8633103d1f86a3983e50fc12dfe2d587070ddd208e2a58b7f0eca1d9c411930e97930514a3a4bc3865e4c8a5c4c7210c0a1c1c3a24b558bda2d525bfc88910f6152c296930c96b727c42a44b5595f6290c9818bca966b0bdc8bd85ed1886452c5f549f593ea2aba599cbcd15fa4c0c5224af98d0e2a9455891a7155d27d65a4917b176527c63418f68811b023405449ef840e182cacf49ed8776119a1e9c7290d1e556cb498391260e083411b89990dca24f41e98a9f08660eec06b8093010602549c1922b0cee520a4ccd3072d2608dc10683910e521a3caad8999097e580408c8141125226f421949e990de10b24f2c2932a55100e01a8039007600dc7648dd308063b1a4eec1bb036e26b24ecc66322ca59924ebc6110d6127062ad810f220a27024eac0d9055927468949524927317147ce46178e0e13a439187430e8e185c30c830f062e274402a89391241274639184e923c127362a1859e927324e494e49c98c22512a4e2c2fb0e95211e339856108a6457c9068613108e4f1449549c18ab643ea404c6fd0a6211b4aa888090ff200d401d866f07d903ae063821f23a203aa11ad08307ca384200cc01904690eb600c83ac937b00648e149b580325b124d8c0192d6526b600c92b2934f00645e949a3803243724cfc0192d29266600c95e68d77006435d498d80324bb22f5c0190bd5136e00c84da930b0064aa049818032544a4bec0192a8d25de00c958a92e70064a8b44598032116222fc01908bd25be00c951492d30064a8749638032477a4aec0191391256600c91c092af0064a2e48938032224a4a9c01921f1253600c93f2928b00649f2493f80324eba49ec019247924ee00c9286927300649094937803248ea498c01924510c4e00c8312925f00648fb485980322162495c019237924a600c916c924f00648aa492180324452018c0190061020e00c8082923b04b4b8d491b8d0e2402020c91b008240c41f2902480830fa4020491b9bee37d41f18df2922f0f946ee43ab872e0eaa37ac6690dea0df4498875292271ba436f86e50dae27ba488d6572d35243e00c83b9235d242692c81a303223c82483c7232c910dde0268376860319c418042c58566)) (q (ReplayFast.packedGroup 6 0x6141cb8e92a1f354bc21650f3824e04c479e4e539ca640f281fd691201604d41f08fed9cba060c7a74fa58682060249bc6d50dd61ba449b4c91ae06324279dcf3b1f33032c7cc4f53825204d479e4f059ec23cd434c8f529ca7401c2ea902e9c7b1a648394c6f8c824f42058cc6f016138867108e3d030a3c1271ece53030638f25f8c03b00723fb246ac5451f490aee81f852d17e1074e4bc8533138d07460e882bb03a60a222e5c8d51f29036606c85caa1c73d8c64c81831d66361434c8f60a1bf08ec95d50dd9df23dd479081991f6d42f66fc8e1d0d32385277ccef91f0a06347854ef9830e4a4a27ec06d00d213f2777ceef1da530c62118c309ddf3be434c8eee9fb706147454fa5a3ce398e84890390d324272727ce631c73393c0c281831c713db681c8ed3091640a278cce3320153c1e1dc84669c2337540c18e111bbe3b547a64e339c66397672d818b1e1538ce0c281831c89367e6cf8e5d030a060c7194e5d9cba065c7874e6581aa172a710cf191cca065c7b64d859c423dfa464cf071b0a23247ed4fa38c1e020a7b1d1131f553c6e78d81a31cd13aee7b18fa51f464e2475d50b387a20f1c2a24eb788224e141e383b511c20d542144ea3806e47b2721ceb71d46390a858c08b01512daea7a8406879b104401483cd16d5428e28b8544a12b0adc0e79354a11f0f3404d4bf18be62fc2846c56d1c45101e3218653080d42163218653081d249e37586e9124d04ee078813a9c77012471d4ea3831e3a8a83ac08120e93c5e02680491e2d420e03d807709f541d603e84fa9e0f36147835057aa2240c208fc141023d402680484109d5f4d9cb944bfd85d208522fcc5f90be62ff26aaceaf1aa9414e12282870397072c0f64017a8ca005c0ab504d82a21f7a821c1cd28c62dfa2dbc7030b6e56ec4194ecf825e3b3a81fc52d0a722fd2767c1351d9d3b5e09781351dad409e3c0949a9f7726143774f458cc64f54a564e77809a012c0238e769bd3009c8134dd5806e00ec01a8dd49bcb37946f44e3b809a38ea79dc41d03793af61158fba9d570e641cf8f449aab3554755812b1d793cde49484289e633cdc09481351e621a6479d4de5819637926f4cde5019e031c6f44dd3806e00e401a8dd2a06300a4a9b41d183a20b8c15d502d877203847ef500987723f7a004c2bf001131ce1e3842c870322c45958b7917820e0486542d3859a0b4c8044c6d98e631b2815c253204f00ac0ab4f37825204d479b49278206249a781c5af240538c60248e309c9f393c0c58f029e5310bc21583cf07253b7601d80cd1db939fe0248f2898df032c73f4c6d98da31bc72381a31df502c60588e7ea04b060c0c6818f1f05408e06594cc9d5f04bc7574fbb859a23e2058c0cf1f75027e0238085810a00d436d80b10f020a4c04f5021a042409c1cb902ca0430e8c1ce9020a02f026401841cd839a07b42d886ee9fc3089c1178fe09dbb0e7c8f64ecf9d9e1a6476e4895844e0afc75440b181622252794c04d00963ca2718c04b008e38c21eec18307b93ea6029823301053e9e212902e9d6b3a0c7bf81971e6938b67d58e8303163cd2710cfab03063cd2667cebb1d6a0614712490992123a2c7db818b1e85325664a8cce9c3f387c7104c0d9bd63032711cfa9064d3556098812f024e3c423c4c04f1aa902c63c480b09c3f388c0c281831c3d388e75581971c4531ce6378c73032206347164305859e0c126facdf5212a0e748424df5874e0e648464de59bca03140668df49bcb37940648fa6837b06f472e80bd1bc9371680b90230192030c6e250239bd202f47325017818a033405f8dcc802b0e7400a500b9eea39bc0cb8f209d03062c0c78e80a00b3a5c0c58f529d5f04d40948eaea007013c06880829cff4d0499f8e7e9f5317ccae34dc79cba3c3c0d28fa88a9b198c3508853217e1dac90b969b0a9a1bcc1808bcc837b031405f8dc6837306e40de80829fe315e48194fe59efe3cd40cd903a8ed32da43b44fdfac3a119a7e4c6450cae10327e2d2170df64d0a7cfc1c51f3d038e05a80e29d6304ac7584fbd84563aa27c5c6912ab53ace7c58fcb03063d4a754c13127160c22710ce211d66062c754436786ce1e027ddc0c11cc93c160c58f049c77011c71d4f998182031c6e24f8d81ce044248ec04912393d767b0818b1d4d3ade0c9818b1eb9389e75b8eaf032e389a7b4c0d71be5047e07c811e9eab036c23348978f1a225a7a3c6752c853bf638390de91af235c152828a9dcf050427b4a9b86560cbc54d4ed987c64e2276ac39f29093b2e3a785649d93190c329840a9d8f479c6db4e999d32405c1128fe49d33089c1158fde9d1f3a3c74c822d043e402a74cce8f2006088c80d4e8f844208bc11590048f2b403410f901c86d71e541b54e7d826a5b52739c141134d3906119821093831c5c4e04e37866e0cd454b4c739e023d9c0c58e4c98df31bc0ce8187033238ba637cc6d030a060c71b47e1802631cc0c181891c81004e0098c7318dd004e7238efb034a3dca005d1f50912002c00987e09c0f0f9c1f28e8e9b9739cc73e82571b952f9e5ff8bdf17d22fcc5f38b98846b10d4703823520e9381e1f383e31c0d384610f822b1e4d1dde09887769c07380c7088e1907c6383a708c3e507ce41f2701d0791c2a0fa48484df7844e08ac7f14003873e) (q (ReplayFast.packedGroup 6 0x25f21e6c74f12ed0a2e3a7845e84631c9c2f540859f920f344e890510301018639184ed00c243446da85ab0daa1b8c37481cd0e5a233c8f39183089a05e444f80ab1ab25b2c66191bd1add0186276869521a2021402884ad00c2035c783889f226e59b41458173068208c420ad09b06a33e540d0906e846313b402880d7113e13bc02e90d12cda107c9d091370e46236410d84ad09de0f14118873b047a0b041ff8c8b06a20b24b2543ff9bc6095c7bb43518342411477488f91fd508c61e29019260e414c9a8823106a10f1680f8f7f034240ea1a8d3a120320dfc10185ef0702154c160ce1b04ae3ffa145c41f0516091668c8cff031236f2057d09b1fa606247ca4061810a12c425690d1086a1c8c27784ed0e5a1a548cb82d9226e09140b994c502ba0d044ae83d9078e086c46c843321da459433d91ff0d1e54b48e1802f06a20b240f68dd300c202b682d8ef51f2a23e47fe4061a7424d4480c8ac10b5209241ff80ad015e0b0403085f50d3e214c3da884904b602843c0877d0f9e0f14183850287ff39ec7128e4911f239c2160c047015a3b440d4819f1ef9091627690d1010a12c4256919705b213bc391872d069e4e743a293070e0e091414b8167287a40c46f482e9067254b40f691c0848b0c9489b805123ce4e841ec844d078e020c876821b20322b0419d824905920ba473b824503ae07b431f802f1bd21ecca968ccf1dc61eec8108037026252ec89980bf1d750a5e7508fd3030a3e52042d0d10e4613bc2768695010a013c20a80d7083e017420e84191e0e227c46c847309921b5c37284750e8a2744b358cf1047a0a2c0b98341081e379c75e90191fc90a2e06b834f03020ffc3a84085858205bc1a4817301be05741a085cb21a21c8c27784ed0922233c0418f4d0db21cec1799307010a4d420fec0350db61e04050949b010e442472840858dae1b64081821b2742233c34a8eb515320a5c34985d3050a0a2c0fe82311fbe00c46e990a506a20dfc2fa808521e63ac4713437fa002095c70e408580ae018c3fa837f1c2602147494f4d8e8a33c414290191d690b0616092c698df54c48ea8f588583434421a84ed0e5a1a5446791e7089a227c1a7832518de44440bc81671c9e367c70f848b0cfe5a448aa8fbd0a8e0b044884c6f89da4344467889f069e0c9439184ef0106236410d91e7274206f463786d30de21cec98393510cfa3d340b190311bd23554a9681ed1baa3d4c72185f500ae5ac48f6856d12213d4e2a391de9e9b0f6439184ed0302004c87d9525095200ac0f68e4f007606f4b589691207e3d4c29b8f4c98df233c44f834f064a020c46c93a10cce479c34a87450bda33c430793510cfa47d4818952d18de4024324828920322b046e3869f0a8e214485090d6a3eb06046cf89d12032193432c8288a3d307b41224e3d9c7a54c40ca818f1e7d47862a5871510fd477e7168f5d0d2e0c9448851dd9e5e062c73c4a81866e0cc454051d5831e064c71f51c3ac964644383802d2a5940669d0829315813b4676892232031470614a95fd26a22b041498e529c7b59e47e849079c7a419a16cc73f09de241c16c964aa37b122c7de493f927e0084a8f51af89de46ba0ffc1ff05e946be028964b094e268a8d1d4e709fe0ee41da841111a92b362b68ef70ada04bc81d908b20fe032c1f04ac1959a2b042968abe953319fc54c50439e06410a8cbc64d0cae10ca8cac44d0105460ea7a908491b31c1c30c874488e754b43f484730991233e46788d8a1031b44ac94cab9a32338c0c58caaa0f3122c796490392060c9a54cd3a105262b3454c4f2da10241e481442cd859a0b2c7964acd8a6e14c45664a999532439c5514eb7a6e64dec3228eb6a2f33b147ba8fc727123f0275ecef520b640e47ad906f1f2a3af47fe43a981920ea276bd09326f240ea767c65b03aa24a2600c2ef19e222f2300c3a70c0117e67678ed687e717e4600428386c202ac141827f07e5411eb028b709af716bc2d686530c9659c2462cd7b118937ee6fd83e707d2411a6f3c6410c920a1a6bdcde71af545d64c29576a2db198c9af4f599d3e3f440c58f58a1f30f1c87c49e99a7227a276dc12f1db545ae01b9222a29f453c35051658cc2199c45849e9878e4dec4f48410a2ab447c7ba8f2103363f5a88fd11f030606247af4c039bda0fa47e04c019806300287dd0fb2a4a44c601683748e9b4d4c3a680a8a20b064c0c78e448187030c0678e829f4300a41ba4f339f2a3d6c0c18fd29cdb06fc2634e439c8639b20d2cf211fae069473747518ea202523bbc0e501ce03a40ab8f0a85ff0bfc3bb8f3c9d0344148084dc79d02371a0decf9903793a067408fa11e653d360da87a123ae38ec7168f4d045647b4898839707d2526c74951319e9a0e5c7094edf87460e7483b47e1825e04d476f401380261f8488fcf0b031e3e5a88ec3b90821379e1f383e31bcd44566f7865ca1b3104433b85c12af643626e6cddb031637327aecf5d1fb1362605591ed1dba0e5c6c45113829613da886c0bf018a373a14ad3a1052a22c2882c2cf1e9d0a5614a909c9e9b3a440c58f4c88f7146423d50fd887649ba802d0051f9543ee383912929ee1d12821d043293141e634c90789cbb397487d4f79839e084272ed00b2d223de472e82cf030a391287dce3b20165a4472e8df72266) (ReplayFast.packedGroup 6 0x5f4004874109de3acc8aa84a903fa3b147d88f751f3a5ac47cf41fda2aa149c11e8403046e086c03c83bd1df207f4200947d005202e413f80a1115d07f673f8d851aaa38447c483ab1f0d002633b800d0c321cec27783bd002a00241fa85d100ba113404180511956069495d9124816735543428fcb1f563b147d88ded1eea3c8445d822b00921e0476a878f1f82511c49c4009802a05fc33b800d0c3216cc39d84ef077a0f1c20585c506da002402884ad0962020c214842b016619348d74009802a05ac0bf817d001a1d0478c81fd1d8a3ec46f68f9d2d62002479041fd801a00540b5817f0e7613bc1de804f0106038c0598ef922aa128c050804f13460cea050ccff0306338a006c0a1001a005434a83b921fe119c1fa83d909fe0504092936307fa12440b5823b037a015c7ae837f0026367c71c829507ba12a411683a303f908ee20e9154814300540b581771221003600a817709de13b400a82c10962028416c817d0d2a3d8c1fe83d907ea08ec7df8ded1fb23f1c7e08e6f001a409a11dcf6300ba086c7df86851bda3b147ec8fab1f8e3f04063800d07561e040988fb1014608ecb584369809a1dcc03187e50fea0da20f4c229045e3a3c0f48fdc875701341d540a1802a028416ccc6b0a89028634a84ed002a0f141fe82c1096212b40be849107b20fec1fa85f505b21b9c0508d5b2076064c0ca8e830956407a373cdc1213e064c0ca8ea7095641ca050cedf01410b6609787e1198a0b62050c22d019601346ea93750ee21dcc3c087ed0fca0da47079109014117d66ca908b0326065474990650957035c20f875086d30d4c1b48382878b00540b58910858300540b582c11ec60dfe8aa841d20150b0600a84ed0d2a244414a8183031e062c72d80d7083a107c233902519f20fec3a842959e16061488f841d1c890a0e8668544848b129c258835f235d01863738d20802b1a5400a80612d86369c0558361080e03d64248db480c3005405583610d2a0ee403080f502e64214a6240f581561a546ac8db51a2e57a411681df2c8215b40d885370a7236ec1f084a91b25021681c8e191dea3e547fe905b1ada404a00ac085002a0ef440a80f502ce021400a824529ce05048aa424581ea059c2568015077a021434a94e700fa052c313834f1e3250a41409166834b09140d240f58d2a021400a828301ea0ef4a73862900fa05140a581410b66189c0c08727052903d607a83bd21fe539c233807d00d205140a58141078e19dc3138181069e5804434868f0dca0262141c085002a0a0c25584ad0d2a539c314807d028a052c2d98181052b0a548688de923ce079c7ad90391c323bd482d8ffd04ae002214acfc926f64362141c4a9095a0054042869501ea1a5420e83bd21fe539c233814502960f1c20d867703020d3c65592d722461972122d1052cd108567ff82bf1ded005600a821502e6059c4884215810a09140a48214848b0054122807f028a060486888d5115219dc9b94245810a085686891a2802b021487f86950772119c27f90d1260e05140a4814b028200548888167014a45546c284a9083a38ec2e5900b2d22490c70f8e4f26a2032c11585f50eee122c17f4015810a0ee427f814902960d3c0a08145024a01a403e90ff0d2a119c98383c721a206048188de903ce374c00a82150832371c6378f5d27424d442f982c10aa60c9a10ad30721a2085404881b3127a0a0426486d12932173c14a96b1048a3d6c0c7909a848b4d44729837f211a0b0210ad0ed1b8e40646374015869e4c1c86884910952107479d8e3b1c5a3d74b4892c7045a4e8480c93512d620a4c19c85f30bea08543b8913323ba005474041f7a13658dc7e940f58c3e4c1411b9166810b13b439184ef00c20914042873b0e820d3c0fb8051095a05cc0b7815d037644ac041821b047a03d48f38db72c960b2405640f599e21d049bd938501ea0a1c16480ad20320f120fbc245010a1d041a7873b00c213bc276817302ba06ec60081f720de3d6c0cc8f9483ef13b439184ef03ee03d639d84111f9214a4041861906b23c0ca964085848a01840428283095a12c43f4834f02ba06ec895944d11a9021612284ef0e4605bc085834f01ea1cfcaa180848507091414187e9a1a2021639f834900c21c8c27688d51222059c042428380c213bc39184ed069e1d140b9815d03761c1c8688c991dde398c46a88cf27420f6420880830fd254b410d802f03da42f401b8f0521e65a9c6fa80490192474445d4245a1a225dc39d834100c21c8c276824502ce02148f38db7273a03fcb3592c6848b13b43918061068225dc39d897d050612b4122939c85070d0419e806105063c624bec17913a20214763428389de13b40c09353200650a411e8d551d6645546c280cf09523ccc1ec897d1a320a0c8bc497d8af206d43d087a50f1a1fc421f83991dda413c7c494471fe925de1a0833d00c21c8c27687450e0e244486888a911a924467b18c9921c606242568ed69153059c818953e914f26141794849936a479a001c0c9000520be33f89108a070e64281428b8a7e0a2a3ddc99911511ed60978c0c84ef0cac13b47b38cd23f123c3c52d105d1df63468bd28e93199c4f246f79d5e5c6236dc1271f191a7e1158fe08bd708ec0f34589877216222e9c6f7114d140e064878688e71bfc3a4445f8e9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x305c52b8b9f161e263c4d6927f0bfa4272201d1b510f61db4b0f4401960a2fdc15981dd0f8a43ac41b95eb16a2278455b43fd97262bdc51e897b17810fee43c85fd15b50f265ed8ab30df627849ed8b4c85770b6486840f7886a002426582d921a2479c96780f70576313c5968c2314f62fec37f82b325c2120c5c088770ebe36cc61f42bb926a1d6207bcbbd01262f12042c7d50109034e19782c4812714b42a582bb079220a435f86bd2591021621a87230012132c04280d306924d249838745274a1bc438386830e2a03dc1e48093078b0cc45de40f7978a17dc62740d3a5a6021421a80090996034c18780f715da1bfc1e283c9178a0cac5be43c98a5a4a4415d43c5977a0cac5ba42bb8a9614b42be40f780120214069830f067a03dc5e28c4f165a308c53d8b7d0dfe14c4b1a40f78e7e1c8c6c089d1012619dc77e94dd07ea0fe42f58de90301024e97980930dfe1bec59840d38e461d141a786f10e0e0c949798093178a313c5968c2314f6092c298935a81271d5443890a121564c1c85a408589de1cec15d8085299e4efc33b83c7127d021615d87410bda13bc39184ed001203dc0ae81bb02e60d049a4816f19e20f1c04993a5078a103c1b0808511b2532c4d289e323c2274a042c0d3010a0cc45e24085810a1ecc29b8c28878b379c33b80d3010a0cdc56040f785761d04277872300120d3c19283c501ee236430293a521a20c942269189134a278c4e986832ca903de2f680f6878b1cec2cc83250bda002407bd0d101a7034c07b83af8a6e14b460d42bb8e821cec2f684ef0e4613b4004852707f60fd40bb8541069e0c9407b88d92a3e00848ca40f781a64bcc3ac88712142208c66b8b2681a72f145968a7b2bba3172004c00901a61a541a396bf01560d84a1286530b56190c2d695e9165e388cb65814502c605f40bc80f71b6a3224816840d07d20aea13cc27908190da60278e64855b198c01f4279879254fa069c369078a002419f834b01a60b6486891e71fa641bc13c84ad031a3d6a13ccfd3032a426a069c009067e0d2c96980d3095a09e4156816721b90ab69b984110cee0ed41ba88a9005a54940c0427982d64372069c009068e0d2c19f86950646034c02782791d6e0f74a269429284e0ebc138899f127613bc48142798d2a00240b5817f22aa0f1c2598141096210a413c939119760ab405c959511b23e821e2c3c506d200241a5833f07fa12b448443fd885612c4636816b21a2479c71e43c580120da41e3834b07fa12b4254842d078a3c621fec00906d20f1c1a5842b085e12c41e2801287df061c83843ddad5a0f747e5856d21250f762b585791fad0f1632786412b390dfe331881a86d30f141b4837f02d61a54004834b067e13bc1f78dc30d2a0ee434990d1029e10d414890311bd242b429a84190646420496b91672932173c0fb93510cfa15321bfc3c506d20dfc004833f06960f741f7c41d12110f761dc90d101c2005c14f94d303490f161b4837f0d2a00241dc937d095a498419f834b075759b429a437f82d60da61b48009067e0d2c1b643698012050402883b912760da419f834b226e12b40c094290a690da6004833f06960da41b6d155083a31b21b4c69500120ee49be83fb068e0d2c19f84ad028201444a9893b09fe12cc3a28535083e1b4ca5e41c5833e398200ad62f0a89002600a800902ee07140b58cfd1a2e060c67041c580120714b61801502ee1a541dc80ab007653d43258653092212b4b6c817d273e0f646ac8dbf1a2e330c6c980cb18f23b7c097836883fb1b7437486eb0daa3c7c0fe8544838b00540b581c48477107449b41fd8dba194c37486e30c8613240be817f2c5e106449b41c58d2a005400485ad11ea0ef4b638cf10b56192ca33937702fa05fc6b78d451a6233f466196cd0389002600a81770011028605080b3816606640ce8e448167396c0d18f0a81433a2c7a181971f09002600a816b002a05fc004400d872234e2004c015050600341de800916721a541b686290b7a17040fe94e702960d3c03e862702820f640598f1922aa02848929167047622ba1b6c1fd001a002434a8629002a0a0c33b958483fb003400494e702960d3c34a83bd00fa189c0a0862921fe005478391670d1e19dc1fa94030ba21b4c3a881fc858338bc1338f0c852b08f495d4009802a05ac004427b925237fa004c00905060052122c7ed070508ee171827b1ef1024e8b3844d19e10026004800d077a13bc049823b00a2465211dc009012600540b584ef00ba07f6719837e8127005400483f50d2a00341de83fd02fa05ac1f783fb0e761d0411e823703fa08ec25884ad048a024ca68809a8477351c67f8cc51ae234cc64581c48127513c049824483fb003434a8009046e08f400a83f5077a0ff40be8dd502d60fec3a0872d1aaa07f40de91551c9e12a472e41fd80f21d04391841d083e106426486e50ea20d3a004c009001a0ef434a81fd0c4608ec25692e4847700540be800d0e8235540fe817f1bca05ac00483d90d2a3acc8aa8d851e3212a411d86851f6237b47ba8fc71e2e08aca38839923a108ee1de84ef009e020c8aa84a90c461cec77c80a1224a459c34780e305c62e1a0fec00d001200540bf807903fa12b4258842b078e10a49c8869322d251f20fec01502d63c640068237047a00540bf8de502d6) (ReplayFast.packedGroup 6 0x2b0604b902a94f72f5426b8bea8adf15bc53d4ab79ad23dd254ccded0af638522b7cc950add29ee64a8fce8c2b1854309808287df0fbc7eb4a7787664a3250dc051027e0c4c09049e984a2423a3c4d4030f111fee4be87fa93cb181ca1641ff8dbe1bb40ff49e38a6e14e44b6426f839e09bc12949a39232043c4c5499f933e061c56f499f9f06064472c497d92fa409478481951e0115be7eb856f1f95066e0cd81a11e25265e26984cd17c1263e7ba8e6f033a3eda3fac6a70fe925f60c381831e8125de838818d1ebd24fe7448f4103163ed2217c42f143524e637f82d092230cdc373490387763d5246ac6f32a0d234e198958c881310244f448a99e6247b2434c2b125b120ee37e882e880b101482f482389163bc240dc03b00723e6a40ad0971eb6125c84447fb9ee6066478e47f58d5a1a123f4c6fd0ead1f8e392883a8f67083c17747899bde0a223bbc335028d1dd65b487648ebf1bf437d86ff16251d5e38684d72c350b6633882d8861b0c3418580828dcf1bcc98546419b6a36ac2bb8d168aeb15d4b54456d8ada1902369d0bf0ed6328a35fc46108b6020a320cfd3212e15c484d4575ac5a3f3c2ba8fca8adb15b4320468581b60232320cfd70aee42622b6c5690ada3f3a314c6470c9e1ada311c0ab06c234c46a296cb2de250da2ccc68b089616643ea40858662021230cce2b04ce3b322fec0ab07d20f8c63e45f79e9e3d842ea8f2e8beb37a481880f9202d13d677f8e4b03163d92254c4a91e363eca254c4a9031a062c74344a99e7e064471f44a39c8a099c79742bb8d1610ca150c1452b2908ee1de83b90d7107361da911c824f02ac1d183971b2103de38686f929f60bf49554033932e276c1b28978802b03dc0198015274613b4a00864b0caa1bac32184ef0e46049c15d86b30d6e1d0430e805d0512073425682f50faa128c19d91e700ca0cc46bb41cd8066190c00a864b05761acc374872309de5a6425141278a8a05fcac34015802a03de01986530ac6264a00ac0330e46002400a85ab0dd21b8c36a9315039a34c200ac033002a01c61a396be802b00cc37487230b561b8c36a81cd09da50042d6800909224e9438a86830aa601c425684a9002a22dc46784f4802b505c055803b002a03dc0b1816702ba42148f38d511a5633646c68cbf1a2232043fd8397024e5a2a07bc0f702de05e484281fda3ce336467a81831a2103dea0b8011015600ec4938bc723ce354466c8d8d197e1fec1cb88f3024e522a00ac6530dc6190c0be816b02fe08ec00a407189da00cca0080ab0dd21c8cb4c8d531a5a08940388daf23ce0f648428bc702f2059c0b989271982344cb6c848b159901c639180330dd25a642769401001205f40bb816b02fe07f4b6c80ab0076354c6968cc11b1e344c6418225025e01341cb968a806713b4277803301ee0a841488347067e0aac49582a51a6e3ea4032892511a6485403889de854303dc00482a1006613bc2768bc513c624ec56c8a7b066e19c459695cb05891666a5f842c854313b42778033054216622f5d1ad296d170602780550855083610680308b33002407b8c23006613bc2768c4f178a14c437e95c513c624ec53d8ad9065e2e022b5c68b18e503de07b8033057713b427782a786960cfc4958051009e2422150c34b067e0aac49582a9002e01440278c6c853f0a84153808281ef00cc27784ed001215ac00484ed09de00cc1a5833f01ee158c00484ed09de00cc1a5833f01ee569c15d40f781ee0a8c14f893b002e1e240288c6c81ef14dc8da8871214203da2b5cba7134a24ec56281e514bd09063ac82410ead153637f8b1086b71c541ad9192895745248c944a38a0a26b2076cb8d15e228dc5d1854901da2a8a217c2b505662ba2200cb9114762ee44bd8af487fb43045e143c9a28a27c216cc6691161024e3ba8a7a810b0cdc55740338066021435c8b470bda1d043ea8093069e0c9416c83c9162229645d095dd183d0f261fe83c9080629321e4c6710496100429d877f26b62caa16cc6b90e820d3c19287d50c0e2d1c16c842f0792291c50987e314b90f26338824b03ca1e0c1e486830a724d6c58a442f971a2bc43f1854885b31ae430387d50e820d3c19291b510e2428487590ab0a92431c2a382d907b9100e3bf88b0812705dc29489dc810b00240428093178a2cb46118a7b17f61bfc159853b1311024e004809317be2e9c29c893524fd024e00491b510e221345cc82bb177a152c2414085806600240428bc5165a308c53d86ff05664b4c62785311311021600484cb010a2c5c52f8ba70dfe0acc338824b27b61dbc01f875516be053c562887b061e4ea419c876d1836589c1a7852d14ed02162768009099646d437e853710e221ec85090eb0eda4b4c201808527b6024c2178325069e06bc0bb81730afe151c75b442f90464354539408592c22ef444f854b010a208a201d0a10376029c07180f7909a2ef455783371045024e1878933113d021668e857e806713bc2658435010a03dc34591a705b2115c15d946d23ce024c2018b1114b22f645d08c1f1842092c341803288070ff42018a19116229e453782b30b4e0df438a8c3f10ed100e338824b263221e443b87f9080610bc6258c5b078216a4b11442f92f60d94a618b2288072c145fb8bed17f20acc2d38cfa8127024c201899117ae)) (q (ReplayFast.packedGroup 6 0x190c2d69425047a1adcb5d41fd8286002c0fe85ad0b5e102c00a96670212103a257c6dd0dc613dcb528141126d103e0558d171b4234c46618cfd1ade089c44b9446881707f400583bd0dba1b54279858506d2345c6dd8193195107f60a1800b077a192c32186b719ea23d40fe8265802a13da0fec1432e16002c2d685af09d2599c69d817f03f9050e0b5814282cb02ac1b085ab1989050e00581430b220ee400a91128287002c3a093570b5a16bc0a180152cce350c0bf81651902476c0fec0ab0076345c6d08cc319fa32240978ed482cb002c3a0864b0c861ac405585ab0b5a5b0c6988dbf0b6a319cb8696f28287002c27485851af5042665081091a75002eb6d800b028641540fe84af001644dcacd80ab06c2194c3218265081e45840a181650dba1b543a1889b23ce035c46441fd8016058c005816501560d84329864304ca102c2579161226e07f2257c17d001509960bc800a843f36c42bb8da88017099410f800b02ca190436e86d50e8633cc32180ab06c2194c2d58167081e00cc4da91e71b4a32fc244940f2dc62962132c16b043f12bc32093572e1a002c60381650dba16ac2d686d502fe0cf41a38743136e467434a87d51a8a012c6ac821f103202ac01d86dd0dd21bac36a85451e3e5bd41a18265251d25c6b77933b184d20660ef8d05018e31c2257c1652e1a0c3c19e96fb066632d2005c16501560d846898819080e445c2578167001617f45ec8485091632f2257c81922c202ac1b0840702ca1cb48f384ae903305ac1a387ad2dba344c39686dd0daa1d0c8e3824311ea5b1cb86892126ae350c65788188f5b077c68680cf1a09140e05585ab12e2262c1b289b882cb1b7436a874702ca1b742d586430b5a1b543a189b719e648348ce434398fa02aa0b2c6dd0daa05943a3417b81560d846868c71118a342c2818c9282cb341c0bd81650b4505ee0bd8d070ace4d5c68985ad0b6244dc0088cc9061e50246718d0119d61eb41a18ccb031a060c6764ccb999608746664d01815600ec3b991ed23ae3434672948718e105ee683817b0b4533ae680821d1a0531de698821d1a891eb6055803b036a47b43d0821f23ae31dc6a687ad19d5341e2b38d070b4605a4396856701565bb46d54819980e1cb4055803b230a47b440c8d0f19f647c2657c0ab043e353cb758cae99eb33d4b7082251a3d3326b8f8cc8994301340238ca09a2702ac1cf83a11b2d320636e86e300a60424b928936980f50ac603400b8e5a02ac6d28d99197e002c6404d07815636ac1d0872d015636ac6d08cc30016322267dc0ab06c2502a67cca5f0efe120c6284a5f974e297c42f8c1a996b1cb40558d75196a50746764cf5adc23522664cd0f025a3322671c04b00923332670cd3d043a349a10fc225043e346a66bc06d00ce119a668c327057a3572667c5d51375276e19389db0be2277a662d6f12d9a22c2660c06d00d629f265dc23705e932ae6558d0702563322655c129026a334243ac68d10e932569e38c8297e342848804ad98c52589240dd0670af641aa01cc03b00722fc440d857b1fdd1f067658c9484231afc50741cf8c92073c108429b8fa21f0414d451b8e9e146a3cacad90f29099e133900c931f263c0c881871cb532568b7856488271a2c32e84130d6d13d627a8c951cbe065c7884c95830a060c71a4ab7956e3e42645c8c91c9e0f8c710431980fe020418c4c838d724e0435b4c7d872e0e846c54c79823a048401580fb279931ce01b803b1dd52cbeaf496cb165d09ae343826a95332a6470b44c58e4620f42624c5d89d2478a10cc01523c5084610c8210941f19248fe48a18d16536c35b42199142086249ec39b074241da169c5dd28590b3616982cd1e711ffe3ff81351db51ffe7d781311d811ed637684c4871700c449e838a89871b4436b84c2895f02ac65f8cf5283a3692252c4af09491ea662e8b28887f1ed46f58c72800f10fc2f487ff0096012400387a91e463ab49cc8f26941b283c50f9605141931ce7d684ef826204d475f44e3874a10fc8e984e287a716b41e944ed89de13b4041460d8c1a3e8a271c3a509c531ae9df823d0cee445262ecaf52c0a2ba22f5c32f0bd658a261fc2f70bda43a2389c6f90e2530a638686f30bc9275e33989d69847013c02a82ba982f0ef427b4c0d805e0e4a5e9c71717a5300666a8f36841b1ca4ab6945b071a08325e9c71917a52fee343837297db3074b028b5884b7199c149824904b5183e529960514450d6e2d4835a86e71c5c2aa929484031c84307820128b5081e390860f040d0816102860f29190d5e1ab83729627182458947318de61cc25f5c13f272d2f4e3868b6c97471c3438b8bb4821b188408682f8970f411c6294b7d85661c149a34b578e1a568226fcb571825128637e86fb17450f5e3708746821b043425043d587ae0f5426f803096bf1a34152946c9663485c3aa867111612c5637f929e8a9b1bf42a64b13870e55b2576c71f056a21721fec32f07fa42e232dc65b03a9078632581e10865081e103945a8c9f191c32786b092fb1b843a2469f8dae1b7c3a241e98d3e07a47f382252035241e483901e8ff71fec4be8fb495bf066c7b381a71df52b6e57981511635229e69b88a695b308841159006959b443405e8e6e83d308b40f44a7b81560d84764447b820211ea4cbc99714f5) (ReplayFast.packedGroup 6 0x33040288cdd009e062c6534011800e330402a812700a200440298045000602ac01d8cd91a8236346d8812904460d4c2ea82450ee1016e00c8003000e02ac1b0806300b6101c1dc8b390006016c0558361178e018c20383b9210a006400384ff0282059c49340638006006400385ad0b56018c3208cd080c7018c0018019015600ec2d586430b5a36c468a8da903be087c1d08485026e307c4ca89b5182a479c29993a10136171c1f08557092236442108db8813716ac2d8821b03b634ba031c003000e02ac1b085ab0b5a187c7a3805b800603d400cc0d900b6006432580550ca6013c2c584328033001c660805500a2159cb8b80e1003211740318503166e14ec00f801d000e16ac4b489ab0be2267200cc0e1000e330402a805300a202ac36e864b02060b6c00c809b2e5a121469f89f68033049c00880ab007636a466e80191b210386b8b8007198201540298051000616b46d88d411b1a504466740d9a39e016a031c05500a2001c66097170a062cdc02985ad130e25fc0a184cf1a7d016e075806300b6042408286430c961acc06c83b912561b7437585ad0b6205140a0942504e65c140704105800602ac1b086432316162c32986e900061474003810481d7001c2d685ab0c3e190c02d96e72419018e031864b0c861ac4084800301560d84203800701d6041608295e880c7016c00396e700c5050e00385ab0b5a5062082c0070b56026c082853b0a622fba075c0031369016e00185a308a602ac084805b000e03aa084c0031b69040eb8b80071982015402885ab0b5a26fc4f589f32e122cda001c17700050386055803b1a2e36fc6a2862303be102c1d187a72dbd000e001816b1a2e36ec0c48cfc800705dc001816b067e345c67e81871afd036607083b912b1000e0be8103000603640bf800702ca4a5cb8341038006001c06c83bd252e29f206cc64b0c860364359810281b3001c32585ab0c8616b430f86b7082e05fc0bb8819000e16b42d5861f180e192c32186b72d6e08f410d970f0d2a02ac01d83431a763564b669226800705f4001810919e6190c8af80d8821305f40018643241a03662c88102800705fc53d864b0006001c05585ab0c8616b408496e70d6236fc6d08c89020a0f9406c410982fe192c00186430f3a001c2d685ab0c3e16c40f68164800706fc0be80028207001c0558361281a03ae04d95e880c7001c32585ab0c8616b435b861e800705fc2b380070c96190c0759425068e040c6038d13000e02ac2d585ad2dca187c1d88695274604240318d0d18e233ec675800280c702ac1b081df00c6349473e8d6282071ac459740eb82fe16ac2d881ed000e192c2d586430b5a1adc30f81648137001c2d585ad174a026a06cc3f317fd018e0318ceb036a1e943f8844519c1018e055803b00c647b440184451a19026e00385ab0b5a2ec2038c1d323d614e44ba4033ae2e015402880ab0b56140c01989e32821016e2428daa8033121448e4007800e016c0a480150032165c88140198dba1b5403880190e8901c602d8015000e0ef46eb858d1af5016eb6d80198692001a005c5910505001e0558361028601c400c80070dba1b548e2800b002a016c0388145182d016e0058071028a1b7436a800709e20da402d81630caa194c04d83ad192101c6003814300161b7436a807116d633cc8e240718286002c00a80712d4a03d2038c6dd0daa01c406c91cb0e890366005800700b6050c0c084f30dba1b5427883690ace16b42d780152cce0424a1280ab00761d04679859f02f63714a2b840b26c25c1463b8d8880e301c4003405b89e213cc36e86d501b20074a9a401982f24212003c01900160054003805b0772051427b40198016050c02d83b9000e0054b5284f7028200640558361210a059c5e389268033002c00a800702865a94424801880b700640a18007001602ac1b08407002a5a944244019828636d2003c6dd0daa001c00c874502f24d5c0b240198016001c0b185670b5a16bc00a9667015600ec3a0940f19ea05e440c91371956505cb6896ff003234146858ce518e2331c681839701d50066a0b80ab007647b41cb8cd3030633ba003c00b09e213cc2b381430b5a16bc00a966701560d8436e85ab0daa001c02d874526ae049c6a180191a6a36d4661848b12e202ac01d81df025e47b202dc00b000e050c32184f10ace00543a0940f03fa4834a07858b0ace16b42d796672d8e5af469d844919ea194c374851d0b5a16bcb3380ab0c9607843a6818110325144b358d5501ca016c656890b198e122c509405b815600ec8f681b5072e1e8465c878d091653f2003c0070dba1b543a2935700b6059c0b2405b8286002c00386dd0daa1d14278801503021ba437586f701a2016c50d8102800f050c2cf864b0c861adc00584f30ace00543a0940f2d8e5af42d685af2cce34ec67a87ad01560d8401d81fd081e515c0b38d550bfa36247dc8d0d198e001a207c0ab06c2101c01d81810152009408e8d551b1234346568ce51db2342a0fec5a51a2235ac65f8d2b0ffe077c00281b4828705f40a1401589d200520a1c1430dba1b543a2800b03fa164400a840f02fe05ac1dc859101560d8432986e9095e107489e95870a89103e2c885ab0b5a293cb5d41fd83fa1b7436a81430e89102e0978135196107f6005840b02d607f2205c64b0b56))) (q (q (ReplayFast.packedGroup 6 0x120c13d4273861e03744f086fd26aa0d3c4f286ab0eb642541e78871077e493a102c74d08021bf4102832d24f62e0443886c721422f0a0f9c6730c2a1ac2084d2690fbe05445ce410588ea082c08440e383fa038c29f8527020a1b7422992af0ac207cc9a584df173907ce5b08ba904ee304a082c1fd01c614fc2a18527020a07cc139840386622eea139c46d0caa17220f9c46d0dfa07cc152840308a6483495786b90ce6151c2b085ed0b9209cc5e986350cd60ad45c2440388da1bf4229920d255e1ae433985470bda17245cd866b179907ce0f98453255e151c241827390be183a0f9c46d08a64abc2a385610b922f4c55891591735041637e8771020a1c343ad887121421954975930106622d02082cbbf16ee58d453a40e383fa14fc2a1852701c610bc082868d054a51b43af81f30802262410285ed185908162018a4a83e72d645cf963514ad04163b8842f06521bf44e484010e9a2a6c1628b81142d038e0fe961103fa04142a185270b0e151c15291710d72197c30380e30a8e120c2b086fd08da08142a48b3b145a4b62071c2a50d72181c30d80e30a1e0f040f98549146e2bc413989f08a1f2e3442f8a4683e7054442f850f25a22892071c32514820d3c9a980e3113d04160fe833b03e604142d041f38a86149c2c381f3296a181c1a386b883e7151c0f986fd08da151c2b08b69090638dc37586870ed22214441915d217e429c31c885d10c228b20f9ca810f06217c2a48aa303e62e323c1ca4714ba07cc50047718ce219bc525474d956a2b3c501897b15151bae54b8ab910d22a120f9c687078216a44f88887110a220c42187cb22ba58ac92f8a250d9a07ca194cb9f157e034c58742058dfa10c45718329160107f6375853f0e9a306c37e854317e619bc2938bbd06621dc410285132b7a1d4c38681fd2b6a21c462a8c3721424ec498e47718ee21c9418786ef0e8e17b4383877f18a11dc65de86fd028e1d46b1a8a728e9b1bac29f85270e9a1facb038871214221e441a86630cfe467c3a885470b4210d434d85ed0ee20c940d08195034e14d47ba966d1e411dc6b038871214217844098c388ea357bca9e8331177d1d36331874d0dfa581c43c88350ea20c3c37785ed2c42125421a8291255e0d3c2a38325105d1d46b0388712142467c1688b4116c60cc440986e316e51d3633f8b9f0662006452b47338d1e2a7c9e9839118be11d449446eb8a86149c375874d0e662e64a938bde8e67198c399846d0dfa568c3ad887121421564ad592fb23262e3c67b8aa08e9b1d340a38b9917be1c6447e474d8e6611b437e82d12b562cea399cb8d0def05440ef46eb8dd6156424146ef861e1d2a375c66f078215640558ba702a20cc4883443182a21bf4159875b086221c431e95c08cd70f041b288390cd6151c21a92ae8dd31564b2946e38fce158422a844f0722227c14646dd97da2e7a36ac68325291b162f685f32ced18d623686352529183e3078a348d0b2e345cd84cf171d19762ad89f08cab151cb0846538366069214ec22b053a0c1a325cb871771146e2f68f448007000c28d464380061f02209c003082519060018c6a894b000c252462380062faa172c00305c9187e00187f48b33000c2cc45fd80061a122fac0030be917ae001946a80c3000c03045d780061d422e3c003186116d60018dd8811b000c04645b180062742170c00305c116be00188ae8b5b000ca5f45ab8006592a2d2c0031319026600180988a17000c8c740ff800603fa281c003289d13f6001949089df000c9fd44b7800612da257c003272911160019404881f000c890440b80064e72203c00327050fce001939a812b000c04a43e1800644a21ebc003225d0f3e001865c878b000c37742d58cc658820f9d21f03e617b44e282d4840b081428943ada28a54f21c1cc1b161e24e45ac435386a60e0a1bfd60704d21bf4587436980061a4c2158429016e195c1e78fba86871af4b0343058c92194435842db972e4b82141c33527e109ee4ff8ab510be2a82139d14525c1091634185f127b9089e0a8891a843f19cc35a421986620cdc558420596ea58145de41fd8a4e151c1e286e683d7156405541e18cfe595c63a41df8ab20dfa0edc67d0bad074e850919e81eb1fec07a8adf204a3c020e7c70d0e65072e386934c838b065456f41a9838a072c0d081950352391a0e5c1c5133e3dcc0ce8e6a838b072c0e781c51ecd073e0c481931c99072e4cf8fb4833708ac8a9417b8db20f5a022c39f00890596192898e8287317410c41278d0e17aa084c5c104f504160e188408207593c0e740f58312066a04ec09d15990046095801081d7154494440e1827213ba06cc691040902ae299914922fe1af41e086c5188a142a04dc43d21f9018e0e58a7e80b719fc57c40339a6e45d200cc6710f0500461108304800f089c47c4003800e016c0368069003213fc02d80e10006006400880ab06c200cc467908502b6458202dc109000626d400c801101560d848f38173210901161f280c928e647642224019837e004600380ab06c216ac2d685b100b601ac02980551982004499d8d1513ce07ac684401180b6001c034806b00da00642d585ad0b6201144ed80110aee079c27f80071982015402980ab0b5616b46948d3f0b6a279a008c05b0032001c0708011092213f2022c05b000e) (ReplayFast.packedGroup 6 0x9fc3ca945511c2591a0f6c0f1005a356c25784df0a1a591c383947d0e95064e81a83a501e23b4c072802d1ab6124425d856123e612bc15e9647064e138c3839730800b18540a086350c72001480f901d28ae510c25688ab287e3dfc01580fb01e20bac17481851da61e5474180371ab610742129033205e0ddc3c894471fc6079c0f68b7f20e905a606680c5883a40ca002c635203e18e40a0903b032606247418f7f01f2492c988936b05d244dc0b48df9018a00120b4c16921a259aa002ced30f2a40ec80e8037205e013430a8d570ae606d48f68005073a0e5c7f1903d299e40a22b9c1891efe064c741857320660ce4adc46398c6a407c99a9533095a3dfc0c4903a8c6b061c0ca8f7f28ae40ea30ac135025204bc80e8f351da603c4a7b45999ac23bc22c3c68f22ce0f3c8b18f788aa315448d5434d8d5e168a11fc4e90e4616646c386d72d2e1d2c11f86b908c6119444f423f869a13a42cc874b047e1c8c6c386d72d2e1bbc18b80e312c6161a1a6c4e90b321d2c1a685991859183e89b85f5030117ae33785cf8ebe1d6a2ccc5610c36166430e81b909d258422ccc4e90ac20d922c7d26b0b1e460430e918d014e24ba2c7d1810c22150c47245878e960d342d1454d9cf20b3c722450f895e4642286c327091f0af426f448da43a17aa1f6c0e30b35096633890c92a0209621b2c051245908a643b880710f21fe46d6846d0a7619bc37e836525de452c24794c307da123411483a71849139e5bf87070b9e437cab043eb87b20d84a3b83eb077e10cc7b484288797112c33a83cb27d208e42cc92630ac621ba26fcba11622139ca7793ab10e2428419884de89cf0acca778c1502a215343b7824b14b1137e8558c21103e281c605442f974214c45db420daada01541064401a626582c44243ef8de61c349d943c187822fa433f8b8f0662006452443c1971e0f048db8be28783583c5808be5171e0e0e2a98331109a14ac43890c486ff15e4350419f833e0dfc1c181891cd2121c73343839d3e121c74d437f9cae121c72a419f833e06140c98f8f090e3e4a0cfcfcd033e3dc42438f6e86d338a40c28eb885cf114c06982e723de0cb627384eb12550b9e22982e723de034a173c5910c52161406c968302d60b9c8aa42898de64f7a113ca0f051108160a082e709f65a0c1de864e81a705ac06c822701a607f42c885850a7e150c102915521060b9ca908ddd0855081619c907501ea0504173952129f213ec01580fd077a079c34984290c8e173438483690e16081413bc3ef1f2d08163dc82df0ab2156cb42867f080207e453140d388a6089c19685a1040a0b6c9e382d90a8e14fc06c852704ee034a16dc2a522e20ce41078de684ef0cb42d085470a860364293827705b50cb611380d90b220cb4841858506fe51440cd437f8b220cb4841858522aa0504a9084fb1bba08ec19f81a8865b46fc15294790d7109ce82e8fb1031e3cf2113c0e30b0a49e40b591548337194c8aa40d984e607f427884f301b20c3c1948585059213a42c885670a4e150c29f872d044e19fc19696851fae424c82e80cd026a06d43d187cf06060c1c37f822f03350cb637e960710e242848cf832d175607ac5c7432d8dfa581c43890a1233e19fc19880192a7a15645314227810a0cb460d8ba71822089c562432d865a2ecc5de8aaf17f62e62196c2df065a30dc5f48ac902a219bc1e091590d862082196c717065a4bf4441915d217e42e44308b26865b1bf45688c8f15750ca649d96b88627063c76b40d98a7e09cc0fe84e90b0a036493c852722aa053c0ef837f070621c437e90a105a2467c5b140d984e607f427492790a7e161416f80d902d603d206cc52704e607f427485430a7e164427884f306261ddc0a392790b0a0cec49d80d9125e0ca4140927500250ca63488dd1291a2f9c2f68cf886271ddc0a3871d05be297c37e831311fa1d42189c54917321b545de42df8ab2156c61b427ba0e23edc0c78f4284e709cc30382df0dde09cc30382df04f61644232846306261d2a16fc2730c0e038c2c8827b89e213cc35d41c58db20bc207ac7fb038a03d2139c27b0b0a13cc27884e90b2224ac35d873b0e821cdc1a78325168e18a406e85270a8614fc1398d792d0509ce3af82d90eb621c487580dd13c209cc3af82d90eb621c4875868b085248fc15782df080258a43a642df8ebe0b643ad88710ab211b485087bf16b509ee102858e84e70ca440e80ec840b151c07181fd0a7e150c293820504e609ec16dc5430a4e1ee42a382db269615840848bd485b72f848268ba884f71fac60c8bd7102e1a0c33792c084e7151c4f089c90ebe0b6407683290eb60cc443881510a1908162b085270a8614fc0fe80e30b0e08142a3827304ef11b437e827722e2197c3ad887122fa43ac2e490a70c7a4bdc13d427788da172410c827704f61a1c0a8885f120229b213dc483173509de2418abc84e7149c2a1853f03fa038c10285470ee209cc19c80d284e7150c29f85870ee2151c29380d3237e0a948b88de702d60b7c86e40d381a609cc19886e684e7244455340d3977e2ca40698ad2840b151c4f089c9061e1bbc0bd85ed0d160b641028273064a09dc13d843110be285213dcaf3171e28e44bd8bae84ef0b6413b843110be28445fd89f884ef152438d827722b22bbc16d8a3484ef)) (q (ReplayFast.packedGroup 6 0xcc40c785130cfe07220c9c1930a262bf433f83310393006450f419383222ca41938afd16422434198855303262a4c3468a1f0fae21340a78871079a2c2c994419395fa079450f419195fa572458c418f87a2542c34585ad241905a63ed8887218d05860e9887082b307f42cd413f826a04f60658c9a825708ac117869c8223206c7db40a186820282077cfb71fb63e12061c50f096649e205bc0dd07961592052d17b07a502761fd93aa80771caca84820f0c421a446be8251071e08c44c2811905f1008605b80a513d1004600880211d09008e1b5810680430d2473780111d0a0144722833d031a3a2a008c05300a239142a680110042008c09e8e2a80470144722802302da058473781831cb5008e6e7803500220154749802300760274061839d072e3a9c7489371027e39d2061c02100a601442a68e79044239140958057288100ee010801100a601442a68e450256056472d80ef02221e6c3e9911b00750086010806b02d2079c73a403b833200141a28e8a8023014472280551d2601a40368491092e126474e8ea52e2200440288e4500aa3a4c24b8e9d0922014c2a68e79044204ac034806d03221f4427d872d060d00460288e4500aa3a4c24b8e9d09225a8c0c7801100a20bec02980230e5a1c9417a959b0db238ac3a282bf007639d49b88e908023063c06180511c8a015474984971d3a12440298e79031e06443e880110e5a5a8a0c8c0551d263a5c1cc805300a215344478e4509323a9424b8e9d1cf20884095805706ee4614737858d124a10f421c89330ad62452061c0511c8a015474984971d3a124474b96a300aa3a4c1cc805100a60bec1778e451cf2088409580570e5a00443e8888d0186461201dce9700a2014c17d82ef1c8a01547498e79044204ac02b803b032200443e8949501870ddc06183451cdd064602882fb00a60bd40b482951ce905a615f8168831f015474980511c8a125c74e806d00d2124424c97111d4904fe02980511c8a153409f8169ab3638aa09fc2bf027b1e6436d4131a1fe005487840918c9e5a0a002c0051f56024479a81311efe06640b44131800a05747d54123854200545e4411b84ca13fa06fc3b105a61774606409182ba05bc76980910262037a048c09101bf0d2480e40bd89c217c41a9409182de3b4c7bf80e9027e40cc17d81230f261f4c048839507720eec1d990352c8e40f492094d509c20b24248932681233dfc091878b0fda04fc81980df027a01440488083017a40a408d8a4f092212c4479902e823702f4814813d00a204fc81980df01063dfc09187930fa60bec0b78ed301d240d4b2383a102360b24993849109c249046789007059605a61a0901e817b04f4028813f2066037c0418f7f02461e4c3e9816f1da605a481a80bd02420b2408dc00729aa3f8c11e903c817b05a47bf8491206a04f4028813f2066037c041821b02461e443d582fb02de3b4c0748037031e07b425c902f009a461405e9039090e1384920823d19e23f8c8038007057e50dc16485b32262046a05ec41d02ea02f4741418fa06a024481d818f0a1a15a481c83f527820dc40169126831f1c8c3a390a5051905a609e8051027e40cc06f8083012203c4527412382de3b4c074813f206604f4048810702ee40e47b693390766048c81a413f82de3b4c09e809102ba3dfc0748349203a04c40b981771bf240e41f388bb0f021e3c08393391eda40d41da81239bae03c600a84fe817b02f46fc40c58ab62c6a05fc3bb19e102460df8fab000b06bc0028e2d1e6a063c81d841d206602440b48615018a40e47f880bf036a37e43d283e72bbd031600281af02d6361205fc005035e059c6c2409187323e9a002c005012240ec0c48f7f02c63b4c81a903b0ae206bc0b590390b3a121c26f4091800a40d40628f7f03f6001481a8091097240bc89b8ed3006e02fc1cd804d0c2a03c48f640bf819a02fc819841d1d0503c604884b5097603c46ad8123203a1e541178df7207a511422283c5022e518a091c0f11ab60b8442a9007043a088c7f1903d0b864faa062c005012212e481784bb01e206140c38e83203e0b7409f80c5226e3b4a062c1851d0640d4091857b0189048e81a86150246031209fd01d04361e541178df703922ff414082e9207a176c8a14123819a00dcb934091812240cc20e8005206a024481981ed28d203c408e813f1da6048c02b8e83017e06140c88f7f203e0ba43ca819303f715dc0b5903883db0e6c20b902e832700dc30a91ec812351a4078811d027e048c00290350c2a15ec1d28091005200bc0f680571d06064480f82e90f2a064a0f6d035074a15ec066813f203a51a4769803700ee01f403f86151ab602e4212902f0c4201340f6827d05da16bc0c9822f1bee40f4a2285bf091a18920f6d02f009a188412f9035074a01f403f82c9200e1e543bc84430f621a540fd88ef1ca63f8c47186270b8a16fcab2409181e2047403b812300a207b480f818703223dfc741809129c206cc104803083db001481a83a50af603c408e813f28d2048c30a82e9200e1e540258193819a3a8c76940f1800a40d40288615035e00b401280e501e203e47698f7f006e06140c38e83203e05a4213841d084a40cc817857b009a064c99a82bd02420bac17481ed0f2a168c0fe869508850af676990351ab601fc03b80b90502) (q (ReplayFast.packedGroup 6 0x1aea0fac0110b49076e00884da838f00444c241ab802226020d1c01108bd04e60088972826f004422c412b80220a2a059c01112dd020e008896280e300444ab406d8022224a035c01112a501a6008894480cb004449d4055802224c2029c011125d0146008885880630044018404f8022020a00fc011113d007637986630eb621dc4138879106a210c2d4867d0be62034940870f1ef6553c00e812b0d3604e41df94e510961ebc13081c703e9007633e85f303b64f6434d40178d160f4421940118022005c03581bf009e014400f82a118da25840a78331116e46ec8d6888b0039007e008801700ca0c9419c806d12c224ccb028513046227cc4f88883217e20dc45b401d80e21c5c03287648023013c008801700a60a5421a806500e21c5c331801f00aa19fc3b08887106a58842f685e7045a220c3b590bf04be01ac0df856700a200740d2858b255202cc0c590230bee0c042a4401f8cfe453a00bc07100ca01ac14a8449002e007c05595a312d9007e00e801700d60a54224845300e2237c4c183370a66246a00bc017003b053c03581bf06c9005e0d18295086a198c03280710e2e45fc44388352c4217b403581bf003e00740278051026e005c0ab8f18802f01ac0df801700d214fc2af8bd10dae22f42f141a380d60a542248453037e013c028898313a614fc2af8c6f0a76269209bc33b00d60af42af806500d606fc0278051118224fa059c129026e3d5a038c06b037e013c02881a5002e0194035829508a611242af83c1137e02ac4d7406d852a114c03540658ab2156c2a3806b037e005c0278051135e14fc0328c6e80d7005c0368071068a01b400b80b300d626ba059c0b30f0e01c2035c07100da01ac14a82dd086a273c8c988890eda43844c840b380e201b405987172d562522059c017128101c600b89b300da271c2aa846f00d60b744ef86830b521c5c4a888ff0dfe2202036c06d09be01ac03686fd002e26cc235855b05ba277c34185a90e2e254444088fe80db0f44036854f0e2e005c14a843500aa013c02896a500e20bb44f1843305a6145c78c80b3035e4cb43b2407180da0a5403582dd086a112c03881a31342366c85a41a38a9e1c5c00b8295086a1a0c8c983531106133410d876b04d223da038c2950896150400b96a500da153c38b806b05ba10d429b89a1134a464c3318887110a222441a88110f3e529cb10899d0bda1c1c89a891913460cd403885770356053ca5490da80e3014c0288f2b0baa127a036c01700d60b744dd871500aa013c1e8806d184643b44df898b119a154c33185370dfa0cdc975406d802e01ac16e89bb0a8e464c441876b236a262a035c0170a1a0a5421a806b0a8e01b44c58067138501b603580170e2e151c286822300d20a546308435009e01440088f570316068c556858280d7005c286822300d20a5463085532131019e37e85370ead005e0288017009e019c0df81a480cf01540288017098201a4036826505d6019c03591932602277c17c892480d7019c4e388832372137a033c05500a2005c26084cb052a10d40338053009e01b42a9806b08ce0f1c8b3843321da19ec0388715119e0d4a038c553052a10d485a89cf11b614b419b8ce680d7154c02a8051002e13042658295086a014c8b3918d00e215f48698295086a09f200bc295086a014c2a3836b035e06fc00b806b0996158c105918d00e20ddc2c08829214209f68c989cf12aa25fa035c56300a60dac0df805500a2231c13e806b002e06bc2a38295086a463403883770b0220a4850919325f6237446d872b06723c521bbc9c712f212ac4ef406ba5d2082a00bc36b037e013c035806900da0a54033846725a6005c02880a086d70d9400e801f0ac6055a1b2c04f00a23c621a9d0e50ec10d162a7854b135d0be602a80530d1e53a216ec68f05b90bb63458cd685bb015402992da80cb149c14a844905ba019429d898b21a22642032c97500ca0f02175c5590aa6271a16ec5330a6225b2169c05500a2205214ac2d30a52170414a81770a510a560278051052a3c62169c051009e06fc78c81a500d2019c035806d0abe005a165c53b09bd0af64a4891f109e2342150c053009e570a14ac01f003a481213ec05500a21b843da4265916a13fa032c05500a253641b284712792019426489872c0a1cac48a423d8cee55ea118c7211f15088e11189ab09a6262a111d67d099a270a10dc9bf099a2692105d1670ac90826932875883f711c43a7872316fd040e7db8f85031241c2061c7270d1e459c983955b046e0ef406184eb0412335404192110852035431440c3820658040a0930729ce1a3c9839167046e040cb00814103f61cec105805d232e030a105c4290cae16aa081d30702060054a734103894e11d437291670e4e1a3caad81fb00ee052408184290856191c494820b0129040e88786e5260e459c40f821b27de1aa4081821d8a8a479c63741038a0609f4081421b8dca1b5c98391670d1e54ec62c83c70cee10cc1e7827d0b0d08260fd9307077a459c11b87270d1e556c274928b09d64c1466a8083085210aca518647016a1eec9da86d70ba107ee9839167046e1c9c347955b264a2664052847509d630020f6d30722ce08dc1b2811719aa1cca0e9c0db015107268da96ae832717b4aa641918d0e47ea0c7c19303222ca43a78afd1642) (ReplayFast.packedGroup 6 0x45622282a905560bac3a586ab0d4a0374152834b022a02540d441158696111415583cd05520baca5a82a50e96412435586af04361a940bd8723246633a411f80dd0b8e31b42b18115052a0e72222c2a506760f3619f830f06961c9415482a505560f34352821b0d5e1aac30d86070fc6487408b8141038a50e4a169095071e190c79443cd861e1c9415482a5055622f43a583cd028200544d3807318f1110e5bf8645250510ee198833700b510c67cb8ef720ba001c7ff43c387960f0a035c06b04c21d2a166c2cd086110e6822906b0e5e41ca0e2c6d10389107e20f839a88670514a7c4431a01e0b3479f82cf208110b639180150e8d0fee0fe859c87530ea49b243f1a3ae21121f6c69518b103c61f38597029203c2046c65101190f9e1dc85971bad0f861dc936c879750ec2b243c38a3e30cc8f3906c868721e4443834322fd0efe6ef8dcf031637b202ac05303fa0152123c45d0d71090615987c4844f14c4218421f8ac2030c9e940c58ab203120efc5590aa6313a09cc611043d03de10d8457016a1df47e182268137053c0d781851df2061c7459279083a044202dc05b02722aa4541809b154a134c1238aaf03be152412080f71529077e09c8aa901362a942a781df2325091e09c8aa901362a94b3288830ed64ac4551424182722aa404d8aa50a9e016c12088852bc62a8a120c6890e5204e4554809b154a153c02d87110ec218ac551854f048d064e2968240827304e42af809b154a016c5538aa30a624d2a09cc09b154a064c09c8557154d04e61df809b00b61cb40df95b7027214fc2ce85e3005654940a083c30a420fc40c043c3ab7231ba1dfcaa30a76461c550419381362a9402d872d03262a9c1df8aa127f22a8c2679099210651440df819a877f026c552805b077e426c06985932b6a2a8a1dfc53b1545064e04d8aa52b462a8a04dc49100b6026c5578663077e2aa45518537274e174c43b88270e1a064c91c43bf9546026c557867f00b61c343799597154e4f242ae8471154256f429d887910ee0b444218827152a1cac4de8a708137026c554856101362aa40df83bf1556124402d956915462a843bf85ed0be255321dfc09b04fa2aa204dc05b0e1a026c55396591545026e04d81df91061dac8da8aa28137207c5e7854880b72ac402d8aa301362abc11f858f03862a940698aa108d614ec22989c9071e0dac4e58aaa81372a8c04d887910e2210c8508283233e2a545528725061e1584274874b107a12fc3dd85ed06f655c204dc6fd2b7a581c5508531037e4534553405b95462ac455485530dfa016c55785370bca1c542a482d1152a0c3c33f8663274e21c4850876709362a9443d876d22fa21e441a8dad118622fc40f8391260e1a3c55385ed0c0a077c85391532c422aac0c383bf078610d421d843d0b7215fc216822509b250a404d9133107e095c6fe405b95622aa41e5805b152a2a8c2a9930111061dac9d3867113f9016e558855329d62aac55184a10cd24e9c29b887125d64cbc85087170a92016c3b343cb81ba154c540830f29d62aac3348aa3274e14dc1f08871030e45f49788aa713fa2a0c1e5897b15410f8600793a7154a21c400a90a1296a25921e9c5310eb90f3e2a380a518650f3636894ae878b0cc445243b38986105c463439f848611f21cec56509725892085c3e102150e6e06b85d6871f034c2d141f995fe1bfc0e081f9169a082e19a929883f3070433181f9156619fc19c8b8d08e60cc438a871704162f7401d83c087171c54239416182c2581a156c3310031082e295885283f32e3415681c184162f8437981c117ba1c3c3418b8d03f2291a105cb8d04162f7c11f8bd5038607045ee83310ab627c444190bf07162d344f08ab321722bfa1c5c1c117ba082c5ef823f17aa156c19889f1110642fc41b8a468417082c26f41c197be070410584df07130e24983860b0372030c1bbc45323dd082e57f8383171907061bb8be117aa2bfc0e084df132e291c37c8671219601d443b8687104e2acc87487130bda0bdc5a641c186ee2f8457f8453278e07045238bdb219621e443b8dad0f8e4c0c2ec85ed169a2c4c10541c18382049403e807f0ace0ddc5f08aff12ce25ac9e38a4717b607bc1bc90cb03ba21e47f98ff71f3a36b41cf80cd260617fc2f4437780e651dc3fe8bdb171a2bfc334896b27560fec523436b83861ae42d182ab0552014a126cb9f06d62e7c126837716b109361268c1b161e52b443890eb2bca295a126c24d161e0e2c60e870d0dfe47221c5c1c313c1093655f832f0d0e093458795eb235a222c5ab91fb183a08fc604424d849a1a1c1978c1b0cc644ea1bbcb9f161e1bfc6318a5683db0e442b080c303da13021b5c4df07062c3a1b2c84d2d1d030e2b0839101850d4e328864901ae02521a2c2ab04350566a90945108f253ca008c01102b100ee008803a865b00441f643298022183a186c0110dc50b9e00882e683e700440f9430180220ca217cc011065907f600881fc81c7004407140d38022034a06cc01101b10846008821085db004430642eb802213b216ec01107150b4e00886be857b004418642a1802217d214fc011053d0a560088ece837300440dc41c38022070a145c01113b909f6008884684cb004463d42618022243a118c0110b11088e00889b0843700444d6420b8022))))) (q (q (q (ReplayFast.packedGroup 6 0x156c442826d1022065c24e401380d60c94031801b008a009c11d84cb00260c3c3928a8d15ee005458e8ee703221c5c2ad88851106204485f9629063e1b34157849d05ea065c617406b804e011411d830f069e00540e18dd680c70114013823b061e018c2f686b92b661a7c03b801501e213dc03581410d1201ccb1e8419022501ae187872500c617b400d801300ee137c022807f004e56cc35c823b29d60f9c27b90f1149e050447481ef05ea084ca1c802f06ea0e4c99e809b00b628f45e0806b12f619d45c9409b828238eca75872d0136281456a8ad7158e16ec32e409ba1721a1c8d6888b057647ec2a389f1187901de03185ed004e30b2031c045004e01dc031808d8c0e27bc02886b880ef018c01380450476181c4f780730d72106409880f11ce6105c7214063804e011411d801b002653ac031828b01e21ae2031c06300b601dc56a95dd140901de02d858f01b201dcb0a89f1110e220c6d690bf2bca299c458407795862ae4504897b15b9018e00a82d900c60b1485c8527235a222c03b9615011901de0c88a652bba30ea031c54900c628f45e08bad00ee4c0a031c5490b1e0364076806313e249249f68baf12f60f02031c887110636b43b595bd146a4c0c5ca4045861e1d2c145806300890236af583fd0fb61c5438b8dad18824c0c53440878a761dfc5c088b080ef48bc9244063847e114c1c74045861e009c3a5828b069e0c9400d85ed107a52d400994eb09be018c02287d500ed011626f80871782316c16c82c5044e1c5429d804507fa30145fb408789be169c0438a3d14f21c5416c82c516fa12042db408789be266c981854910661dfc63f90a1172610bc60289f080c7016c56a8a0513362a3200dc68d13c20ce4a758027061e574c14580630d721bbc46b820300b9004e0138005010e006c04d856701ba53ac34a830f05921cb406f874b19d21874145834f01c21aa435180130736015c0bc8df7011a105c26282e9226e045c30c82d3043600dc75493bd2c8a04e405d87e1226502360138df700ae1aa400280dd0c86105c282821b024a02dc04693bd153a3e6409c944082f35a4474282e904cd04e649e907b072e421a070c0050aea352c0b5817d02fe03841818ab71bca1f3414e878d2d62554c2cc40df804e001406e94eb0d2a0c3c164872d047600540988dd7149e13dc03581ef024a05140a086470c9219d40cd957f18e604e4203817901be10943ca861909465a44073938c82f300144659429287206cc6f28e7f0f2a05e47c08fb103063cf20bcceb328820a747dc8eab03060ffa09cc6b903d2105c20e8e3b2d223c647ae81671dbe06f4a204115a3ce426a089c417227a087200dc08701361bfca7582d9007e2cc42a488710e2a006a04dd4eb0ace009c18786070d1201cca5a86b92b661a7cb1e84cb086a105c89e83cf23ce0452043c0870706016a04ac5a70dfe0acc235877b0481021e02d94eb06ca2a3a03bcb050efe2caa009c30f00d61d2c013801302860a3408b85051241004e03594eb03de009c282830f0e9620f40bd8027069e037412f821b012a01dcb0c830f059230cc009817d0861004e2b684df0026067c89b83691d8501de0b1816b029a0ba40898077158237a40fa40778356196c89e406ba9d607bc013830f0e4a037412f823b002a3b9c04d8077024a051404a806b02d6021c82b839302720bd410980171bd104e606e82b70572071c04b81f4810f03742b286430a320554b5a83f3056e094a035c25f01ba02541878027069e08ec00a8ee729d60b2434a872d0026159432180b7141e5ad40468379082e3e9428a83f305c638ec54e81bd09ea367c727808724ae0e5c6e58fed1ed6065c035411585b2082204ac68b0129026e013823b0a0a013a043c4f5053a367a035c2c11e1d01165378bb71646266c625402785520d2c15580dd079a0d1c14a8115004e02dc11c4027804e0d2c15583cd05520d1c14a82a501ba0114a63806b0e96050485984ef02720cfc0b58c6c808b009c08a834b05560f341548347052a0a9402282a7068a1a7c327874b060a47944d383b50a8a01cc3fe821703de01fc0ea806d067e021a026c04d00964042043c34b0242437203fc6d912f9011619f807f055205e423f8379054a0f341a580271502045434a817f02d6418c70281031f0a3edc8338087013601120bcc1e724aa00bc1b887fc80c3109c030408d8c92023209dc6f9058504e632c835281830f1c204409f8182027a047c1391929018606a85c6804f0aac15283cd022a04ec013921504f2037403080a926a6187c014808f2cce5892030cf4707f244b433a80dd0d1646044eb806106b20fca013ce412216009c45180a8827709e409d834b022a0f340c0811f067e0aac1528179036612a20bcd58904f204ec1a3834b022a0f340c0811f067e0aac1548295054a479c0aa80b9121104ee19f827906960aac15483cd068e0a5408a82a5027605145e4834500d6269c34f864f00e6058c0bc94350a46442c8f382cd1c062d4454b8ae316762da41fe854f078109e61a582ab05520f341a38295054a1d2c35785750666184430d86ab04361a9408a833f107a037413c814d012a45dc1e581a884f30cfc0b1817904f20f0a14ac05301c60d343a54115868e0aa415582eb01ba0d2c3a586a504361aac08a816702c605ac0a690d10651) (ReplayFast.packedGroup 6 0x28d415b8b9315de1cb486588770f8e209c09d86c90e26075c2f684cb05ce2e64339949f0b9a1a1436886d728ee59ea173c72d0d8a1a1215bcaef05fa1c642b38a35219621dc413873503f10a565c888ad078109e6235816183f209e42748161078109e634a8279037e157c1fd42798d2a2e44ad183c10ac209e20b0c1f90dfa0584ad18b910abe1d3c33f86950922149c86781bf04ca56dc36b86df07f6123422a844f099601c400f89c103fe59fa144c03b0a9109de0df82e6823300b40128119114d087e7a889171e91045661981cd022907ae0df80e2814b07b405241a1877a052c027419f8dfa2cc20cac195033e41842438ee0833f12242428ee4832b10148344103820609dc0ca81a11ee9017e15b955680b301643888043056611ac382805f066243d202fc0590e22010c159846b27562c54438863b21d60cc418d405980860acc23587050e2e100c3674043831e010c02f8ae48087063c0218ae100b2548c5794059831e010c47588e715c21c3437983352b2e1ea4456850d2cfa14dca7d85532bfe1fa402892768087063c38686f32c0a010c19895970f5222b457585370aa64bac3388a0c8087063cb028ae706621c342ad876511061dac9998a0c801f003c5158043033e28c403481eb00b228a20f5c3330085067e0cf8a2703d6598c441876b001e28ac51295a32b7a28a48c38a2283d7067c2ad8a26833f010c0078a2b115a0ccc51440438086087c0cf4043801e28ac14484491446010c51888ad03d628a2144c04314620a2414a819f833e289a14ac295043f220c3b5821e852b0a540078a2b040628bc38a832c852b010c518800f14560a5451388ad145204145178715043e21c4850855922fd087e021821f14610a560218a31033e0a26441876b043f0ca4b03419f8086467c5184105843e459c1c885610209010e0078a2b033e114c3418a2f0c56010c15286b90bda181c304860b146606e438680e309960a220cfc043001e28ac0cf95991445067e0cf8a270e2e28948d095bc833f003c51588ad047e28a451986f30e1a067c5118c49052a21c20cfc00f14565664021c9fb0d0e010c5148337033e003c0df8a2a833f003c515845305ce167c2b08a27068a2402021c00f145622b4513871713f6156c97e88851022010c2af8453144a0dec03b913f038628ca007c00f144e067c5148a2106620d4c1a685411446289433786fd0ea6207c517434d833e28a400790d1144d067e3c38a20801f0d34518854f0e2e226444e8353144a1bf4266800f033e4b140d5857d0a5e20441b084f9031a1d94975805105b21ff451943538a6e28921a6c8b314490d160a88a20866714c4512432da76227ea194c6fd14490c7e346821b053e1aca184d30304110c162b1934e860741ac83885711f6d0a6e14d830885eb11ac3808aec83470f4434981a280df01bcaee42f384921edc1ed825a83b716a438a87f706b621740ed42eb83ba36b43db93030c7e17b417b805a85c70adc0e38253071a1882163c2b306620c72037c1dd0cda1c0c12582b30fb61f646d687b70f8e42dc918968100de0b1c1d1822b22d50b36195883721824402162d0a124ba1dea161c46d08de2c32160c14529c50aeea2f8cbb0c490a760b78ef6852b4284af040ed81da56a4411907a851b37ec700904a80d7156c2ac806a850b4c44a3481808137037c04d4279837e0fea136c1bf1399099ea28859c834f069c4bb8fd6834f069c0ca8f2080cb0194a69424180a6167211cc009098d087661595dd14c1085e51d8a752c0a28a205fc28511ae02fc520421387aa1492104c20916f2085c5c1821d170a08fc5b3855b0b1e2d4c034821316e211bc92f8825235a2d141988151237622c210ec2130e1a2dc42ac821c8427090411c8212848315642ad8b71115a2d9a11cc14f248e2d1210ec87f16b9085e33f88b1055a2d12109c2092ade2de2104cb45042e2d4c1048212842f1e1c5b883310aa64b4c5b387170eca220c85f876b194622c2109c93524e1082637e8b5c840715840f691670722030cad6842b09824e4c19640e381c6168a0fac4530ac9059610d86b881df059407741f1831639d20edc7d90a0e0c82080d3c90abe04020d5c877110a42ba080c3d10e9e14f433b93f9101e462c4358449081a5444045810106de103c0ed94a5049e50a20cfc805100e428443b90ae832f02dc3a54183856e3fa20bcc72b26620bca060c0c106e104e629d8533049904c6013834e81ab03547d4411383fa168a076c0ed2b5103c62ad83c0816f070c05b846508c6007a034c527038631a429380e10386009cb098069069e004c11f84f30d1603dc19d40e1838608fc18b831501c2020ca3c80b681db121cb1840e1862e020c1b540df8b26036205bc5a30137004c071408d886613f4a92406b80d60b7c61984530a8e06fc03b406b8cfe01ac1568baa80ef034c2cf406b8ab2156c5314063850250e2028c6f3110a220c413876b24fa1102022c5910b2a07f200dc44b2b05004e187802729d6006c022806b064a018c00981c3047e163c046805115222a1c5448a850ab60f24ade40518b1e08fc19284cb01ba1c9404d91ad016e01dcb1481f1055e0bd420595210d7200ac8f48050816f2bbc5798af12b7a45140c8409b90fa222c0c88b0d00ff56f41e04077ac520c7c36686c700ee582456d40778322)) (q (ReplayFast.packedGroup 6 0x118c35386ad0d5e0cfc15280990542157400191771bde094c137802f038a0dc4a4f817b087610e20bdc2a5004e0cfc0c78219032a3fac51f8c2a82f3064c5df8373175105a627481fd2399041e274856107f5032634a89d4817b07c4792400181920f94000402382661224083878b0fda008c1d080bc818701d41a74091a7ae1f7203ac34b067e0d1c03a813102d202442a3829102f2077c5218afb02f6541402d82a30185077e2a3882f0d7a078a0bcc34b067e0d1c03a813102d202442a3829108760cd415180c30a8e077c0f187170e2a2cfc0bc854883c7198c33f93e70dfe1bf457840c394862bec5a490cb02f221c49e793a480eb05a40488547067e078c21d8337066a0a9403a8513178a290c57d8b490e1a1bcc865867127ce21dc34188270a9230fc4fa4075887619fc1118327031e100c33186ff295a01d49f3887903ae1c5406142238cfe45b20f1c1690122151c11181e32a7a4c4c28942238a8e0a9402d92fb03c7220c3b5822282d302440b480618a8e0cfc1a583312626220c3b58d8103c61b043eb8755029e197c03080ee83c74c4c44190bf0e1a53b418d863726bd05a60f183310122151c101818f0122151c1988169106a080c1a3833f069604c419f834b1f6e02442a38291143a286433f81e10cc60dfa0f1c3310122151c36981e2844714343dc91b5219228da0efc663002a10b43a586f10bda5a6c8a8849482f71c640bd8a4315f619c486586ff10f24f9c3db86370d0648c49d28b89179505ee166894d143905e639282f70f66469490e82ec829300543a541439212515c07740918122088c0a1834b029251440bc4149867e05220bcc16b0ad9050e0a18091067e0d2c0d393110205050e19f834b028605040d341438a1a0d1c0bd883d06960cfc048814302f245dc0d34179868e1d2c1a5833f0262597c38388e3234a370a0a1c34b067e0d1c09881a902861c9419182f082870cfc048961911a630cc8384091867e02440a181498696040a048c26b067e0d2c04881790012077c1d78149213505e61a5833f0ada05260b58102812309ac1a3833f06960a94048856d0ade0c0c1498a81054e045c0bc409182920aa41558027067e0d2c048814101e9024613089a729ce0242149c45b0a89088e19f834b034d052619f834b034e050c1548027069605ac2b6814104460f720a1c26b067e0d2c1d583470286143208ac1bf029213dc0ae81bf098e0ef41a4817702e61a7c1e5943b0229087e13e821e851315946198ed684fb22e41f483e31bb509ee6f2841d037902de3a080b6834f069c13d42798ece594c8a481f884d70f444c9425d960a07e49588b0884b70eb49584259ab7a312412642498a6e14b41264245a74e28f2120ca8d15ee079450c42378b4e0bd2106c5531851080e29581e39106431c8cc90c28333066450581e31489080619f80048333066419b818f03b3092434082930cce432c37f950310f253fc12c87b70f7a20d4361871503b2096c13587490d420bcc10041998332016a100d49b07e218020f1c25d031d075e5da8a6d0326144c0ccc67f0559064e5368bb503ca2b2c0c982a51ae6311c34182ac832729b45da81e515960a945368bb5055a310c90b88791b5a2ed437d93db16da29b40f28acb0d06311c3ea8b3518250586198919a80ef151c03b413ba2ba1dac0c94105920e32640cc8f04808b3f4c9fb906e8023041409d83c114e21a0c082813b078211c40228b3b0e5600445cc801317361bcc38690d10ac6149c98d887910ee21c44218827214209143b08b950aa609f45c9413b808a2cec0088b9900262e6c379870d0ab604ec2a4868327ce19c451a413b82c217b42ad8045167600445cc801302762e6a0b0c55b008a2cec0088b9900262e6c0eb854902c2180c5ca85a703f21ca42ad870d08d621b49a2840110ca0abc19283371002043402d41d7a3262214413886d03f105862ad80111732011459d813b8e520bdc02d8337080207e2082cb9103f211b429880111732011459d85590b92004c5cd4011802207e2061c8350511004606183c1233e221441380110a920414aac8b9a820b030c1e088b304f22e4a008c0c3078222cc5c995a317221bf48cf88830ed6581c29390cf0dbe55240aa81530abe02cc4428811110e20d42ad87170d2a011459d868f264a083495f837b070e17b45cd914105aa0804265843503720042061c0c30a4e14c40eb40c38dfa581c43890a10186011459d81ed0a92464c2ac88ad1721030e37e960710e2428443c88350cfe198c0228b3b172622942a9965d064a464c144805a808b04ec5ca86fb052a0cb40fc8295008a152409d8b950bde078c02d8693040622b45c8853108da1bd40b08b9a808b0a5434a813b0d1e080c2b08391260e030c8b381050776130411b92a7008a11544ae824084070a5433f813b172a1bec16483c104062e442af8bd103f20d5c234891305a2156c08789c1090a3d2a101d5a303f104160828202852b0b9c5cd813b172a0adc5c983450ab6156414a43458cd22352173cb9905ce45cc02d833529f64c048558b930a8e15242298105038601da173c13b172a220c3b5837d00d22e4cb2881f8827704ec5cd82e717321a2c199c02728d90b9e57786ff02762e6c173832d972632940fc43298a9614b42f242e78c2e05841e0846b03f1075e8688b908277) (q (ReplayFast.packedGroup 6 0x3b7c09f4027837e157c147817905ea13cc147844902f211545e886d70dbe08c4038956f07a206fc08b9451089e09942af801f004e0d3c0ff833a851f06fcafd41f583c60a3c03940f781ee067c14f404f83ea07c4027432180220acc6b2431f8006046218dc27f03650a6e115829a859714e4165413382660ea20acc55f05ea0564841819a84fb154c373404b90a621443b590a1228e1af4b4d40498096012479742359dde0462110c907023106360ef841e82c31c541e78c4c825313a417a40cd9fa63d6c0c6906e804f0f44349969d0256009c00f95b700e223640b04047808e37247048399084a08d2023ce0d025238242bc80cd008e06140c58de104fa45dca289469266a0ba47058dd5051a37c41d2822123d904a609a8129051a4cd413e43099b9a0c240c58e8d07d23a52184c27d1ea109161228a3685bb151cb1c428f882e04620e3c309001d025e42b81c7012e0a3a0aad0cd0ac6055416e430d8006070c129407f871201fa05bc0b700fd000e001807e84ef09dc03f425d8d2a0972181d60f00fd0be618f807e85eb1a541fd409b813601fa034c06900fd0386070807e826304c403f41138d2a044a05fc0bf00fd05960b2807e832f065c03f42f390ea01fa00dc01b00fd004e009807e802f005c03f410f821e01fa084c10900fd03de07b807e80ab1a5402a42e796be01fa11fc23f00fd0b7e56c807e85b71a541f542d3a37e01fa0f9c1f300fd0b3616d807e858f5a0c03f4211842201fa162cc8300fd023e047807e8587190c03f42b78d2a240a15ac41300fd0aae450807e85530ccc03f42a78c5201fa152c2d300fd0a7e14f807e847708ec03f42a38d2a531214ac6951e0d0a4e34a938e85231a546f9428b91ae01fa137c28b00fd09b634a89ec84d756cc03f4261ad6a01fa10dc21b00fd01ce039807e84a758ec03f42478f2e01fa041c08300fd090ea36807e845f1a54888422999b601fa113d1a700fd088e906807e84331f5403f40dd81ba01fa102c61300fd07f6308807e83eb182c03f41f18c1201fa0f1c60700fd077e354807e83bb1a8c03f41c58d1a01fa0e1c68b00fd070633a807e835719cc03f41a18c3a01fa0cfc61b00fd0656230807e8327117403f419188ae01fa0bdc45100fd05e6229807e82d3116c03f41618d2a19e20a6c6b700fd051e35a807e82331ae403f4117847e05a2087c09b06d5043639581188137070c04d41098006091a083c243034103d63a791e681d72024114409589060422049c13517150216274830c80ff021403f91b7174d0216042809300fe2c5c5d3809500fe15741c184de812b01fc5d38b1708e249b40e095af0cde0acc37f8160812701fc126408580fe30445d383310ab6080c58b407f810a01fc49a91b500fd021603f85672be2257c4ad80950126051c0758085148601fc2b385370dfa49ec43c88711b5a42848c993a529722d5417b40eb80fe159c29b86fd148619c493d92eb0ea621c438b93a5214259744fa409580fe14dc2b386fd0a2659f4386806724ee06ac0d781b1104e1cc439a83a705f608bc0618325067e1b9c0028671181d024e164807f0a6e1bf43bb855329f61c64442965925d620445de866f01d600449698bb280ff024c04a807f05be568c07a410189e213cc18040f5964e2ef4079c3310405024e04a807f01e630da03fc09501262ecc38b846b01ea016ca49807f0dfa0ce4083887710e220448508100820f4ccc5214101858a464c157810d0a91024e04987170ab60cc4101876511061b4c50e4093812a0cc45358c65163d01fe04a877700fe2ecc2359493028e1c6437e9309110a2044496851315f64c7c1c2854922722f2a03fc093037e051c37e81010fb246b443e888b00fe11ac8fd863315d901fe04a8093229a01fa080c093028e14fc04a88370202220c0838b1f2a960b1a083d1fb0c6e46a2080c147056a1c6404a86fd0ed6040403f846b0d9504060a38719012a446453582b50dfa11ac0878cdf10b503d607a8107066e0644441876b012604040cf40f5812603d408383370322220c85f853f0ed6157cab5814f237656f4528410781ea02540f28a6a81eb02545d980930abe024cab783370322220c3b5825f012614fcade8b99229a11240ad93fd26f612f2079cbb301322c7a04ac093037e0254298846d0ab2172408385128133054411382b30c6218bc19091b30a21025604c80f306620252079c093115a2ef204cc093115a2c9a04ac093115a31945394093965a024c5e2406183ba0252013c0b508aa536a001c07501e6000c33a82a505560d2c03a845d04da150c2d18b7b017219d434591812a1a462c21083550c0654b2001c34b067e009c15280750006026408b80f50a8e583c37f814d02f20ff40308193157a323c56941798e1a1c5c0c9414d80b60044343866f26be08640bc40f588a6168410280f4822f01d4079c2f906960dda04cc33f00ea0d1c15280270696063c04c82f9087610e435791ee8133009c0c78075054a583c04c82c301e615642e440f38a6603ca04ccaf5142e07945454059802207e402c83c0800701d40b5816300060be4152945129a60cfc1a5890880070cfc03a8347054a0aa41a5859d0b461abc0418463029a000c3a781f51bd240c408b90ad06e22a046af8439196e065444a8d22800701d41a5859d068e0aa42d18083029a) (ReplayFast.packedGroup 6 0x30cc0cd820120ba06947af915504560a040b18de92cd6405477b81e701ca0b3c10a938c802f00a4396802f0386000c10c82430476004c19d809b04be293c27b81ef024a051400b8c330aca15148f38fd11de640dc7fd905901960afc14d4017805e00a406e83d1005644f423b869f03c651ec00b818d058d00ae01481c30006090c10c801301360044192854703ea2da433782cb0ebe4baa003d52101f600a493c872528d251440a0802f022a004c02084f10602001c1a782f10466035406481a90b0a0602003c115008200ac014927900260cfc0038f631a32102a015d521004a0504224859103a60a12003d279022a05040178029008213c418080132a4200b439280070a860a14a1480a700aa081c46c96672a5a43e2003c02f005251a493c8013067e014c17481150282010427883012a420094015802d059251440088fd5000e01e410380b90152599c21585851f49014e09781350bf232cc205400780a602ec0f38567036a1e843c6805d081619143269565052633fc0c48185000e03442128c851b3a0f946c14007993e32340038c9680bb3cb464c82350312516476b848b0b0a398a020d27928d200a4009802f022a548407d80fd004a00ac39294510282293c87880c309ee01d473981e705d20ce41ca83b5077a0ee4221828903d24cf405c8f63193213940588e770bf247b40c28011086e3a5a014ce6d00ba131c013804100520b74034c3250f7220ba014c4c7002200a4a7185910b160504023c13903ed00a6263908301a6011c01e843300523f52023d0b101524d4c01295211e3100a6014903101523e92020c4c7005e017419f8e6d20ea070c0bc830d047613ec0478125028a0504abf80d302f2070c19f81ff267a0c3400881190ace167c0348c8b05be059c2ef821f051a23140208e3103160c24115813d1c0e3b740234069a6a600f202ec4c7210600bc08a811700ba050493c9451023a0ae40778ddd0f720d3c08182750a8e0bc43858c9c80bb242401390dd206206cc34990dd069e059c0d3816b04e2162c01e83b51faa3f24470403d88220722017c02f029651e401e802f28f20c7c017805d02960d241dc83e109ee162c03480ae80bb00bc0a5834900ba01c41dc83e109ee020c2c580690622047c0fb4071805e51e418f405d805e052ca3c803da9c60c7a017c02f007a131c1a480d2807b00bc06f830f0e7e1ce40a5802f07c20d24a3c803d0a8a1d3c31183471ec63c1418990a321c500f60a5802f07c251e42a08347051100be02e802f00e2444c1da83b9007901c618a830f0e7e1ce40a5834928f207e427881370b3e029c7e48411011a060423d80ff208501760a584fb076a538c017803d868e080a017c14b005e13ec1da94e30022380c1a484c728f20c6401e833f266a0ce47318f2d28520f8c802403d8022380c1a4859f26a601c2017c14b06920c5401783b900ba13dc2c5833d0a6900be1a38315061e1cfc39c803d002251e473180f503f213c40f28f2d2afe3f5401782210c8a079ca6e4221a51a3c0a0f2d47906923d8c1f483e3217a034474b8da30c46062c78240f5a8f2137c88980f5076a16c40f2403d8022159c87882950079080e208947906923d8c19e81670442061c64c41f989e2007a0f2d079046907267018010832f070c9a9960d055505d60cf84f1032d029657480a51649054612691b715e1048e2b38181024615b2093ca392b4628da087c2f72c9903de331966326be075a078c435213215bc266817502e2057c70d8ef702663e5a033c179023101460e182a88023019c113801100a2004c33f8663007e0ab44ff405180a2019c00880f101ee0acc0938abd004e1c3455a887f03f103de028826501e200440338a85065e1a1c13c40f180a2009c0788559160503c60088051004e019c0788559156903c60f2935d14a5019e02880670a8e089c0df80f7021e04a4078410f844e0144033854701ee009c008855906620fbc5fa40f7867206fc0e280130006045cae9830b01061684166823b0589019e008806702a242ecab381f880cf004402880f304c90146008833100a2004407b8203160a07e4113825b0025014600880f70406063c98988830ed61c3458288ed11e207e412e806724ee135c02840f78aa603dc1e08011021e2fe485588830a562c12087c547014a089a07bc55b0e2e1d94441876b03f207240fc8011044e1c5c3b288830da629344598012813705e411f81c3037e026c08781eb01c213cc07b4227802208c44a6823d044e5a7c441876b04b9089e0088231129a08f45829605031e1c64133822700e60f041bd854f2362221440890ef03f1099e0088231129a2c1c34190e7142108f60088231129a08f4132c027160508f6008823106561c64190862d03f108c60088ae304620e0c5a84231a36e009c5a741ff829a04640d593be82b3070420640f781ee0cea0a3ce1704ae3fe20a1c003028d04fe208823d28f904ae32081d4822f000c1a740e181c204c2038c14302250166731811880971ee43aa4049a58e4c4414b40278e9e157c1e8956f0a7e2f44ae686d70dbe01240df80270abe069a024c5b504cd009e19f81bf064a2f441e895cd0a7e009c181956f0abe159c0ac95fb2c72178cafc859d000a04ac19c843514ee050413982c10cbe07dc0d2816700b231cc14084190096300c33f80490d36)))) (q (q (ReplayFast.packedGroup 6 0x55a011c15b02da3e5477a80e9004500d60068011086e19940048547006a06bc0dd834b000a01142488029212236cc70c8581082e10741368291018e20b48448ea1213a41f4116869707be23cc42587f304c609543e14045806a0d2c00281bb001a004421b8009000e15941e894b30052424470c90971eb61074151826d025a3a841ca909d045a027a01ac029001a004421b8009212238641f68035083a0a5a01ac00d1fa606c4004841d008a3a84963833f2a66492ca2b800520b60ce484b822b0332137404f402985960042004c02900be002401a81af008d00d602c800c8053002402f805d2ad63e5c01a802922aa44dc0c0402987b2386c1a58005018e51c43c0878f036e426c014909926720a7201ad09b1c360034008843707d2424c83f812303760a42004c05d00be386c01a800d0a4e0024003909900c20f640b58f970cfe198c106834303ae20d42a880f109a21354b1086a1135208b402b40618012017c0b5800d002210dc84983ed02ee3e5c7eb810322aa0614090811d1d4a0ce406b8ddc8013018402f800d0a8a0194004806f07ea05f495a406f82ee15ba032c0610a8a017c02e800d00120f6470d909902d63e5c03290930ade04cc0b88ef680cb3e5c1ec849107ea41fc3f7908b08323a940c281771fad018629395cf001a08344ec81d680bf154c006405d82e600340bf80598ada00240034057818e359a02ac00300260c5c0b28119290206ec2ba40518382071414f82f9032a0532023c15d1fad00c61a4869e8053479c0e684fe8033464c2a481e1185219fc07b832500762d2a006c047001a137c0018559090600c2006c047005200640288661129e252c33f80550a1a137c247842f2b46202c5d680eb10f2004441a93070bda1254a8c890505aa08941b18435019e17a4006812505da1ba419b80b500b5015601485490e2a011cacb84de808f00a400c8bb68053014437d93db0032137c01495c916dd00a626f80290a625abc37b8012805300a400c8b2280535abc0098019013219fc239816101e5006602880550032011c01480590cda015c5b289230e2e018404e405980aa00a40288703008e4f6c007402989be011c00c805500a22bac58e8a19005220da023c04709be19fc02a80510e02006419893b3055a1c5c532401988e2015428684df0e460164009830f00be0ce40868183066219fc02e80191431017602a80510e020acc02e831d029e20bc2a3821280bf0154120843b00ba4ee4af58a0480bb46b443e888b2b7a54f4602801080b30154469848f00a2015c4918aeb001e01bcaf2405780aa137c028870127b5015602a805116861c6457b805700b20a0c442838509be4b4c2358bac80b3015c001821880af004457b805109be25ec51e405595ee14340288013147a432c43c8dad05d6321c2a4405180a21434009830f0e4a198c02a86ff0eaa21c485080570e9e0164383805d147a017c19c818329720f5c1ea85492326151c8cf89931759017e009872d00b610ec0ec405d80a21434009866300aa1bfc3aa887121d600fc02e95e514090176286805900a2004c02a867f297201741c58a7880bb014428680550026198c37f875510e243acaf2405980a21434009866300aa1bfc3aa887121d62f04af288b080af014428680130cc6015437f875510e243ac8508879106a19fc02b8bc11162312c159803f04960064433920715aa0c942848c3b0076076c62d405780a21434009866300aa1bfc3aa88712142015c5db8a3d0ab254148c9889100b5015e8db80510a1a004c33180550dfe1d5443890eb2bca29ba02ac0510a1a004c33f8af7055a2862028c50d07020154028867f00ae1bfc469929880af28648738af680ab003c028867f1686234c00c40538e9e1c94383847103f623ec17282b902a9011e009850c807b14e48ab927c80630864008402d9f4a44dc78c4029846e1f62003c007022a00a4018802d034d00a60038115005243742a38046805300c401e8115005e159401484f109e6151c032834f008f0c9401880411076093201ec1150062159401484f10b16161478c903102ce030401e4031822a014c01880071e3100c60038031022a014c8aa4031822a00bc01380c3064a01d402980470e9e151c2118427083a001c87187370e7616c4018852703c100c63a7943b1f4a1bb423c8477011250a49a98031050209fc0954053804e43c4527802f008e0454a28805303660f4434980c300ea058c0b3816b06360a04285805504f610742128e7f00ae3a3c7828f63046a016407380371bea22a429b82fe80af0a4c2de803c80ab44f405986ed0d3e07542df93be80a70454017945102a654946aa8027149e011c396807502ce05ac02982c90e4a01740de8005258e5a441df805504560c1c3c2805680bb017c0f340578596028a029c027005e045403a8167037a030ca2881532a4a35548788a4f008e0cec029800500ae5a447ae83bf04561a6434990050f120a54aaf83d900aa22c42fd886280ab0efc0028257017a5ac2029c027005e04540a9807501860cec0299451008e1d3c1f9847b0349014e34981d0808f009c2634041805e0104280806b236e011c0a895a315e5011e33f81150cc61bfca82882f27ce541c02d83250e2e2e8c0618101167d01068db8126805b001c0159639002245540b58046805700bc0038a4f21e2) (ReplayFast.packedGroup 6 0x7c41db8009010207bc1ca807b0432004419e843f1a96018c0038003000a08ac6f28039009a315c54c80930ee6166412b81472d4e475c3f280011fe5002e005833d000e002c00a83150026000c01182f3000e0c5c00180b5003e05ec0b2401580160d24003800d00160c5c18a801500aa0a94008853900260064540906e80330cf40054015800e002c18a831701ba000c00a81c10a820a9410882b502321d040194015800e00540058317002603742a280190e821cf42d583048033001c00a85450006002c08c826b1326428c20e833d01dd00560038003002a151400c826b005244f4003800300160c5c00a80130242006a00cc0070006002c18b802f002a004c090821b0032006e851833d21b90066003800d032215ba00ac0070431002e00a801b000e0054001801d036e06ec137815f003205943a5800b07cd007600382e705b200742a380150a4e004c0018131064a173c43890a1043207d42a295cf0ee900760038015003a00ac0988003043242cc2a2913d1326005c41e402b800e000c0db826f02be00c400c826b0a4a151200ec015003705dc0038013067604c200ac007001a006c00a826f0ada067c08d814107ba04c406e818d034900563a58015000e006c3a5800304d61a7c28e811907ce00ac098401b800e000c0fa801b0e9600540038003003604643a583e70262001c00b401b800e004c06e800d04de006c00e841728f615d452d835d07e50076003801b04de003400a842d09720ecc2ba401b800e09bc09880dd001a006c00a84c50aea07740ef841d003a573c150401d800e00342ba80dd000600b410c85fc8037001c137813103fa004c01a800703be1594161833b07a2005c00e801b049e068c1af806c806b001c1378131001a005c2ba4033800e00342b7856d054a1512014d4a9005e1a7a011c0070006078c039811908320a2a010c6f3039642a200ec007001a15b42ba856503be14640d14019800e07140e0805102d208a2004c0070356070c0bd82050285001e0048663000e19fc2a9801d274e22cc29b86fd04b621e42f282d1064a10ec19888350e2a006459f401d8cfe001c00e8383055a284a00ec67f000e00242b3801d233e220c3b58663048a432c578401d973a0ab452a4009800e00243918023064a00849f88887110620d43b5801d002214e421b93bb24e217b437887430996154c673401da5a6001c011832500424fc4441876b25620074126402180460c94003801d0aa6096c1268023064a001c45288830ed6002401092d300a600443af92708043008c1928007114a220c3b58887106a1fe42a9866306764b4c008802105ae0822011c0232b9e198c003801d049a4e9c43890a108762292011d5cf000e154c331801d0cfe093412486fd04b60d0c16885e5066220d438a8b41003300642a4402188e21d3c0048723000e159c34990d10ac64b4c2938011086e4eec16d8ce70bda132c2734007801a009c0068007003a19fc156802101e6285a010c009001a06fc2a3812900d5001e0138007003a2bd45d586ff233e00a40104007801206fc00e867f09d2009c0898af5086a1bfc1058b410a36001a010c01111061dac12c400780120c3c3778149000d00762ac80ab0022007401092fb11061dac01191b700520034296826915e100a60038028804715640558011004600cc00640238ab2008497d813b110500862ac80ab002200848c98883004600cc09d800c80671584b1c40238ab202ac008800700460034014c1bf08920e3a011c5590275008600e802100461c6401491b700b500a68db8559015600440048549005200341948493094100a600481bf0892021402080e280431564055801100120c3c39291b70a92016c19c820f0c421a448bd838d0066025c01040238cfe003c1568b3c803b1564331867f001211b4acb95a307a614c4b2991b90e321c5443c95ab064a0cdc01a88531b5a152408785ed0c0a00640e38ae080330024187820f2a124d5412882e2801300643dc8037001220c4386867f0cc606fc14185e12bde0cc42a385590046009c4a38a3b15ea2d04035917b0d261b14865854910f221dc00e8835104e149c8ad40198f7200dc33f8663001200a4156969b10f221c441a90a10506467c00c8b4b03ae0c94013803b05322efa014c7b9148a0cc401440378f7200dc19b8028806f00a401ac33100b500a641880188047009c4a140198cfe0024141953d0ec617848cf855903ae009c5bb81ed102d002600480230a4e151c0068c7510e2428443c88350f72198c4179507078a006421d4023801200a42b1800d0492002401485630922008c1e3800d1b6e01d411c8005006e111c20e841b1d42011401a8297258e058c81882a101da1924470404586820574837819d1f2900de84b83d9212215d421e816f02e605741a48ef51c3254e47ca905b006e22ec844822b06cd00d66db83d90aea105c20e841b21120a5c96387ef05420fdc83e40298012159401183c700520d2ca59834102e6057427280a108ee107409f81048053008c0048007001a15d403a8447089a1074014834f12120af404840298012151c0344023801200d401180290aca0f440068011086e42441f6841d296201240ad85ca804700d40068011086e002424885630052424406d822f056e105c20e829520fa4274844909700464b1c14b80f90116)) (q (ReplayFast.packedGroup 5 0x2c37f800d001e323c5dc400f8002001c00981bf001e314c010803f05f60b4c567400f80021bfc0df849100ee49a2006c77f0dfe323c126400b8002001c0018223035606fc0bc8005004e17b40f59481022e0c9404d800b001e082463f95dd0a662d02005c6ff0016323c325400b85621c7c37f800b2bba085c237853321ed002e37f800b191e28ea005c2b118fe1f2429982fd177d00160008007000a002c004c30d002100160038001000a05e411f8175034200240dc80e3002e0382005c001000e19bc00281790bda000c0f581bf04460a9c26594810c8a06ac08b83250096002c43c88771b5a209c38981c68017001c00086ff004e05e40e181d70ac204e438485eb085221e42528dad055e2ccc043821c800b001c00180048013001c000817503720362002c007000205e40e1825304460a9c00080070356004401385ed000a01ac3af8095049a1dfc61a40058002001c0d58645004e05e40e1823f0ac201fc3958709032e536c21483b10bbe1894a2f807d0216001415c966b00120bbc13b8fa48013001c00081790ac212c495740058002001c1d8872b047e06ac32284b705750006003800b000600340e18219002200040d781b7037600140048015086a04640f985ed009e22c43bf82d710e242848c98a5c802b14e401e8581148a20ac41483310ed6428493886bd0ec9002600380030432004429c8014800b0014006800b003100160038003000206ec0db81af04320044337800d0a72070c00580050012154c00d8435023207cc0278549066a4cbc3738bcc80370b2429c803d0b0220a42018bf08013001c00680030432004429c8001035e19bc0e18009086a21cc00ac34102ba05dc1a84009800e000c1a4816f02ba05dc0ff8e99015900160038003000a06ec0db81c3069205bc1a0815d02ee1ee405f905b082a318c115841d03fe02b2000c0070002000c10c80110cde003429c800b0f721d6c43890a100120ce442680148033001c0018219002219bc29c87b90eb621c442680070432004433785390f721d6c43890a1002b597402d4009864a002c337800d0a721ee43ad887121420024426866f0a7209f45a54009a9f60032000c00700060d3c000800903220af410c8011001a14e400a816b2546033200ac00700060d3c000800903220af40e1800b06da4e1c1cf92a104c2009414380b901dd00260038003069e070c005800d029a19140d580090aea15bc0b590dd0e120b82004c007000600040059285069d0006003817b000608ec0068001022215d40b58ab702fe04641db82190022061c62b4001800e000c0e1817b029a04641d888cb001a08ec2ba817f02fa) (q (ReplayFast.packedGroup 2 0x1c000800b00220bec2f680b70f72063c01381cf035a0962005c00f0002000c00381090a86064c12382a70016041a009c0130135003e0df8000801b151c00280c50ab20292001c007000500160038001000a000c033400b800e029c0ac40058002001c0048001000e001401381790bda000c111865f0356) (ReplayFast.packedGroup 1 0x400380090002001c009800f000600140008007044606ac0058117064a1d7c01381390cde063c02186e705921d4c006400b800e00040018067000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32468 : (runProg 6 (evenMask 217) (s32468,get4 s32468 0) p32468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6048 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h62 h63 h64 h78 h94 h96 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s32468 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3692,(R (R Z7566 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z947,(R (R Z5063 u86 86) u106 106),Z947,Z947⟩,⟨Z1967,Z5695,Z1967,Z1967⟩,⟨Z2690,Z6835,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z173 68),Z3881,(R (R Z7817 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1172,(R Z5180 u86 86),Z1172,Z1172⟩,⟨Z2141,Z6014,Z2141,Z2141⟩,⟨(R u53 Z2810 53),Z6979,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4290 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1415 u32 32),(R Z5354 u90 90),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2295,Z6294,Z2295,Z2295⟩,⟨(R u57 Z2954 57),Z7179,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4498,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1788 u39 39),Z5494,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2478 u64 64),(R (R Z6600 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3375,(R (R Z7352 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3738,Z7660,(R u65 Z26 65)⟩,⟨(R u4 Z978 4),(R (R Z5088 u86 86) u93 93),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2014 103),(R Z5769 u106 106),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2714,Z6885,Z2714,Z2714⟩⟩,⟨⟨(R Z250 u14 14),(R Z4142 u86 86),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1215,(R Z5223 u93 93),Z1215,Z1215⟩,⟨Z2215,Z6074,Z2215,Z2215⟩,⟨(R Z2883 u64 64),(R (R Z7033 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z544 u79 79),Z4342,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5387 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2345,Z6366,Z2345,Z2345⟩,⟨(R u121 Z3027 121),(R (R Z7201 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4572 u106 106),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u4 Z1833 4),(R (R Z5544 u93 93) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2505 u128 128),(R (R Z6670 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3470,Z7423,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3787,Z7701,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5110 u86 86) u93 93),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2053 u39 39),Z5802,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2737 117),Z6914,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4198 u93 93),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1304,(R Z5270 u106 106),Z1304,Z1304⟩,⟨Z2237,Z6158,Z2237,Z2237⟩,⟨(R u57 Z2918 57),Z7078,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4388 u93 93),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5423 u93 93),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u78 Z2383 78),Z6434,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3098,Z7262,Z3098,Z3098⟩⟩,⟨⟨(R u96 Z803 96),Z4610,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u53 Z1879 53),(R Z5566 u93 93),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2600,(R (R Z6712 u64 64) u128 128),Z2600,Z2600⟩,⟨Z3548,(R (R Z7467 u64 64) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3841,Z7772,(R u4 Z156 4)⟩,⟨Z1130,(R (R Z5154 u86 86) u106 106),Z1130,Z1130⟩,⟨Z2072,Z5843,Z2072,Z2072⟩,⟨(R u53 Z2754 53),Z6937,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4242,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1377,(R (R Z5313 u90 90) u93 93),Z1377,Z1377⟩,⟨Z2266,(R (R Z6230 u64 64) u128 128),Z2266,Z2266⟩,⟨(R u121 Z2938 121),Z7137,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4408 u93 93),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1712,(R Z5470 u106 106),Z1712,Z1712⟩,⟨(R u103 Z2432 103),Z6501,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7292 u64 64) u128 128),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z888,Z4658,Z888,Z888⟩,⟨Z1933,(R Z5669 u106 106),Z1933,Z1933⟩,⟨Z2659,Z6771,Z2659,Z2659⟩,⟨Z3613,Z7510,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3712,Z7584,(R u1 Z11 1)⟩,⟨Z954,(R Z5068 u86 86),Z954,Z954⟩,⟨Z1972,(R Z5753 u106 106),Z1972,Z1972⟩,⟨Z2698,Z6857,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z202 65),Z3885,(R (R Z7829 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1178,(R Z5199 u90 90),Z1178,Z1178⟩,⟨Z2151,(R (R Z6026 u64 64) u128 128),Z2151,Z2151⟩,⟨(R u117 Z2833 117),Z7006,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4302 u90 90),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1420 u32 32),(R Z5359 u90 90),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2313,Z6318,Z2313,Z2313⟩,⟨(R (R (R Z2998 u90 90) u106 106) u126 126),Z7185,(R (R (R Z2998 u90 90) u106 106) u126 126),(R (R (R Z2998 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4554 u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1799,Z5500,Z1799,Z1799⟩,⟨Z2484,Z6630,Z2484,Z2484⟩,⟨Z3382,(R (R Z7382 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R (R Z7666 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R Z5094 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2024 103),(R Z5775 u106 106),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2718,Z6898,Z2718,Z2718⟩⟩,⟨⟨(R Z277 u86 86),(R Z4158 u86 86),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u96 Z1226 96),(R Z5228 u93 93),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2220,(R (R Z6098 u64 64) u128 128),Z2220,Z2220⟩,⟨Z2897,Z7037,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z551 4),Z4350,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u15 Z1565 15),(R Z5394 u90 90),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2349,Z6382,Z2349,Z2349⟩,⟨(R u121 Z3040 121),Z7220,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4579 u106 106),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u4 Z1838 4),(R (R Z5548 u93 93) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6682,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3491,Z7431,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3803,Z7707,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5129 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2058 103),Z5811,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2741 117),Z6920,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4216 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1341,Z5281,Z1341,Z1341⟩,⟨Z2241,Z6174,Z2241,Z2241⟩,⟨(R u57 Z2926 57),Z7091,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4392 u93 93),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5427 u93 93),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2402,Z6450,Z2402,Z2402⟩,⟨Z3102,Z7268,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z840 65),Z4626,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1903 117),(R Z5572 u93 93),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2607,Z6723,Z2607,Z2607⟩,⟨Z3568,Z7475,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3860,Z7787,(R u68 Z161 68)⟩,⟨Z1151,(R Z5160 u86 86),Z1151,Z1151⟩,⟨Z2083,Z5863,Z2083,Z2083⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6942,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4258 u90 90) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,(R Z5319 u90 90),Z1384,Z1384⟩,⟨Z2274,Z6242,Z2274,Z2274⟩,⟨(R u121 Z2942 121),(R (R Z7144 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4474 u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1735,Z5476,Z1735,Z1735⟩,⟨Z2455,Z6514,Z2455,Z2455⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7299,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z913 u86 86),Z4678,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1942,Z5676,Z1942,Z1942⟩,⟨Z2663,Z6787,Z2663,Z2663⟩,⟨Z3637,Z7534,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R (R Z7617 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z964,(R (R Z5076 u86 86) u90 90),Z964,Z964⟩,⟨Z1976,(R Z5757 u106 106),Z1976,Z1976⟩,⟨Z2703,Z6865,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z212 65),Z3915,(R (R Z7839 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1182,(R Z5203 u90 90),Z1182,Z1182⟩,⟨Z2189,Z6038,Z2189,Z2189⟩,⟨(R u117 Z2845 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z517,(R Z4316 u93 93),Z517,Z517⟩,⟨Z1429,(R (R Z5375 u90 90) u106 106),Z1429,Z1429⟩,⟨(R Z2320 u61 61),Z6334,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u57 Z3002 57),Z7191,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4560 u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u103 Z1808 103),(R Z5524 u93 93),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2491,Z6646,Z2491,Z2491⟩,⟨Z3417,(R (R Z7391 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,Z7674,(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R Z5098 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2028 103),(R Z5783 u106 106),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2725 53),Z6904,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4168 u86 86),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u57 Z1239 57),(R Z5232 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,Z6126,Z2224,Z2224⟩,⟨(R Z2906 u128 128),(R (R Z7052 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4355,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5404 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u62 Z2354 62),(R (R Z6398 u64 64) u128 128),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R Z3073 u64 64),Z7227,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z765 15),Z4594,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1854 68),(R Z5554 u93 93),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6694,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3505,(R (R Z7443 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3826,Z7719,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5134 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2062 103),Z5824,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2745 117),Z6925,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4224,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1355,Z5288,Z1355,Z1355⟩,⟨Z2247,Z6190,Z2247,Z2247⟩,⟨(R u121 Z2930 121),Z7115,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4396 u93 93),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1659,Z5447,Z1659,Z1659⟩,⟨(R u15 Z2408 15),Z6478,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u62 Z3175 62),Z7279,(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨(R u65 Z851 65),Z4634,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5578 u93 93),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2611,Z6733,Z2611,Z2611⟩,⟨Z3585,Z7483,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3873,(R (R Z7795 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1158,(R Z5166 u86 86),Z1158,Z1158⟩,⟨(R u121 Z2121 121),Z5970,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6947,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4267 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,(R (R (R Z5330 u90 90) u93 93) u106 106),Z1389,Z1389⟩,⟨Z2285,Z6270,Z2285,Z2285⟩,⟨Z2946,(R (R Z7166 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z691 78),Z4480,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1760 u106 106),Z5482,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2461,(R (R Z6532 u64 64) u128 128),Z2461,Z2461⟩,⟨Z3351,Z7303,Z3351,Z3351⟩⟩,⟨⟨Z917,Z4694,Z917,Z917⟩,⟨Z1954,Z5682,Z1954,Z1954⟩,⟨Z2668,Z6810,Z2668,Z2668⟩,⟨Z3645,Z7542,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,Z7640,(R u65 Z21 65)⟩,⟨Z969,(R (R Z5081 u86 86) u90 90),Z969,Z969⟩,⟨(R u103 Z2010 103),(R Z5763 u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2707,(R (R Z6880 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u65 Z219 65),(R Z4129 u86 86),(R (R Z7847 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R Z1203 u32 32),(R Z5212 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2207,Z6050,Z2207,Z2207⟩,⟨Z2878,Z7027,Z2878,Z2878⟩⟩,⟨⟨Z535,(R Z4332 u106 106),Z535,Z535⟩,⟨(R Z1444 u90 90),(R (R Z5379 u90 90) u106 106),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2334,(R (R Z6348 u64 64) u128 128),Z2334,Z2334⟩,⟨(R u63 (R u57 Z3012 57) 63),Z7196,(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4566 u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1825 4),(R Z5528 u93 93),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2501 u128 128),Z6658,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3424,(R (R Z7397 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3782,(R (R Z7684 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5106 u86 86) u93 93),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2045,Z5793,Z2045,Z2045⟩,⟨(R u53 Z2731 53),Z6909,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4178 u86 86),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1277 121),Z5253,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2233,Z6142,Z2233,Z2233⟩,⟨(R Z2910 u128 128),Z7065,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4376 u93 93),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1584 96),(R Z5412 u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u62 Z2362 62),Z6414,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3088,Z7244,Z3088,Z3088⟩⟩,⟨⟨(R u78 Z797 78),Z4600,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u68 Z1862 68),(R Z5560 u93 93),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2582,Z6702,Z2582,Z2582⟩,⟨Z3534,Z7461,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3833,Z7727,(R u4 Z147 4)⟩,⟨(R Z1098 u30 30),(R (R Z5150 u86 86) u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2067,Z5832,Z2067,Z2067⟩,⟨(R u117 Z2750 117),Z6929,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4234,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1370,Z5294,Z1370,Z1370⟩,⟨Z2255,Z6218,Z2255,Z2255⟩,⟨(R u121 Z2934 121),Z7123,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4404 u93 93),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1694 65),(R Z5465 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6490 u64 64) u128 128),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),Z7287,(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z875,Z4650,Z875,Z875⟩,⟨Z1924,(R Z5665 u106 106),Z1924,Z1924⟩,⟨Z2635,Z6756,Z2635,Z2635⟩,⟨Z3593,(R (R Z7488 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3877,(R (R Z7807 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1165,(R Z5173 u86 86),Z1165,Z1165⟩,⟨(R u121 Z2128 121),Z5986,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2805 u86 86) u126 126),(R (R Z6970 u64 64) u128 128),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4278 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,(R (R Z5335 u90 90) u93 93),Z1393,Z1393⟩,⟨(R Z2291 u106 106),Z6284,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2950 57),(R (R Z7172 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z4488,(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R Z1764 u106 106),Z5488,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2469,Z6590,Z2469,Z2469⟩,⟨Z3357,(R (R Z7331 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z941,(R (R Z5057 u86 86) u90 90),Z941,Z941⟩,⟨Z1963,Z5688,Z1963,Z1963⟩,⟨Z2677,(R (R Z6828 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3675,(R (R Z7560 u64 64) u128 128),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3696,Z7567,(R u1 Z8 1)⟩,⟨Z948,(R Z5065 u86 86),Z948,Z948⟩,⟨Z1968,Z5698,Z1968,Z1968⟩,⟨Z2693,(R (R Z6838 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨(R u68 Z174 68),Z3882,Z7819,(R u68 Z174 68)⟩,⟨Z1175,(R (R Z5194 u90 90) u93 93),Z1175,Z1175⟩,⟨Z2145,Z6018,Z2145,Z2145⟩,⟨(R u63 (R u53 Z2817 53) 63),(R (R Z6981 u64 64) u128 128),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨Z436,(R Z4291 u90 90),Z436,Z436⟩,⟨(R Z1417 u32 32),(R Z5355 u90 90),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2299,Z6298,Z2299,Z2299⟩,⟨(R u57 Z2955 57),Z7180,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4500,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1789,Z5495,Z1789,Z1789⟩,⟨(R Z2479 u64 64),Z6620,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3376,Z7367,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,Z7661,(R u65 Z27 65)⟩,⟨(R u4 Z980 4),(R Z5090 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2018 103),(R Z5770 u106 106),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2715,Z6886,Z2715,Z2715⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4150 u86 86) u106 106),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u96 Z1216 96),(R (R Z5225 u93 93) u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2216,Z6078,Z2216,Z2216⟩,⟨Z2891,Z7034,Z2891,Z2891⟩⟩,⟨⟨(R Z545 u79 79),Z4343,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1473 u61 61),(R Z5390 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2346,Z6368,Z2346,Z2346⟩,⟨(R u121 Z3028 121),Z7202,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4574 u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1834 4),(R (R Z5545 u93 93) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2506 u128 128),(R (R Z6672 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3471,Z7426,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3789,Z7703,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5111 u86 86) u93 93),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2055 u39 39),Z5804,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2738 117),Z6915,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4199 u93 93),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1310 u30 30),(R Z5272 u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2238,(R (R Z6166 u64 64) u128 128),Z2238,Z2238⟩,⟨(R u57 Z2920 57),Z7079,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4389 u93 93),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1637 96),(R Z5424 u93 93),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u78 Z2389 78),Z6442,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R Z3099 u128 128),(R (R Z7264 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),Z4612,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u53 Z1888 53),(R Z5567 u93 93),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2601,Z6715,Z2601,Z2601⟩,⟨Z3550,Z7468,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3854,(R (R Z7775 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1132,(R Z5157 u86 86),Z1132,Z1132⟩,⟨Z2073,Z5844,Z2073,Z2073⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6938,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨Z384,Z4243,Z384,Z384⟩,⟨Z1378,(R Z5315 u90 90),Z1378,Z1378⟩,⟨Z2267,(R (R Z6232 u64 64) u128 128),Z2267,Z2267⟩,⟨(R u121 Z2939 121),Z7140,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R Z4410 u93 93),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨Z1726,Z5473,Z1726,Z1726⟩,⟨(R u103 Z2438 103),Z6502,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7295,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z889,Z4660,Z889,Z889⟩,⟨Z1935,Z5672,Z1935,Z1935⟩,⟨Z2660,(R (R Z6778 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3620,(R (R Z7511 u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3713,Z7586,(R u1 Z12 1)⟩,⟨Z956,(R Z5070 u86 86),Z956,Z956⟩,⟨Z1973,(R Z5754 u106 106),Z1973,Z1973⟩,⟨Z2699,Z6858,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z206 65),Z3886,(R (R Z7831 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1179,(R Z5200 u90 90),Z1179,Z1179⟩,⟨Z2154,(R (R Z6028 u64 64) u128 128),Z2154,Z2154⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7008 u64 64) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4303 u90 90),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u96 Z1425 96),(R Z5360 u90 90),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2316 u61 61),Z6322,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z2999,(R (R Z7187 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z710 15),(R Z4556 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u103 Z1802 103),Z5503,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2485,Z6634,Z2485,Z2485⟩,⟨Z3412,(R (R Z7387 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,Z7669,(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R Z5095 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2025 103),(R Z5776 u106 106),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2721 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z281,(R Z4162 u86 86),Z281,Z281⟩,⟨(R u96 Z1228 96),(R Z5229 u93 93),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2221,(R (R Z6100 u64 64) u128 128),Z2221,Z2221⟩,⟨Z2898,Z7038,Z2898,Z2898⟩⟩,⟨⟨(R u4 Z554 4),Z4352,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u63 Z1566 63),(R Z5397 u90 90),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2350,Z6386,Z2350,Z2350⟩,⟨(R u121 Z3041 121),Z7222,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4580 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u68 Z1848 68),(R Z5551 u93 93),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6686 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3493,(R (R Z7433 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3806,Z7708,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5130 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2059 103),Z5817,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2742 117),Z6921,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4218,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1346,Z5282,Z1346,Z1346⟩,⟨Z2242,Z6178,Z2242,Z2242⟩,⟨(R u57 Z2927 57),(R (R Z7094 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4393 u93 93),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5428 u93 93),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u63 Z2404 63),Z6466,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨(R Z3103 u128 128),Z7269,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4628,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1905 117),(R Z5573 u93 93),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2608,Z6724,Z2608,Z2608⟩,⟨Z3575,(R (R Z7478 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3861,(R (R Z7790 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1153,(R Z5161 u86 86),Z1153,Z1153⟩,⟨(R u57 Z2086 57),Z5954,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2759 53),Z6943,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4259 u90 90) u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1386,(R Z5320 u90 90),Z1386,Z1386⟩,⟨Z2275,Z6246,Z2275,Z2275⟩,⟨(R u121 Z2943 121),(R (R Z7151 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R Z4475 u106 106),(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨Z1736,Z5477,Z1736,Z1736⟩,⟨Z2456,Z6518,Z2456,Z2456⟩,⟨Z3331,Z7300,Z3331,Z3331⟩⟩,⟨⟨(R Z914 u90 90),Z4680,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1945,Z5677,Z1945,Z1945⟩,⟨Z2665,Z6789,Z2665,Z2665⟩,⟨Z3641,(R (R Z7538 u64 64) u128 128),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3725,(R (R Z7629 u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z966,(R (R (R Z5078 u86 86) u90 90) u106 106),Z966,Z966⟩,⟨(R u103 Z2005 103),(R Z5758 u106 106),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2704,(R (R Z6868 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z213 65),(R Z3935 u106 106),(R (R Z7841 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1186,(R Z5205 u90 90),Z1186,Z1186⟩,⟨Z2194,Z6042,Z2194,Z2194⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7021 u64 64) u128 128),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z522,Z4322,Z522,Z522⟩,⟨Z1430,(R (R Z5376 u90 90) u106 106),Z1430,Z1430⟩,⟨(R Z2321 u61 61),Z6338,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u57 Z3003 57),Z7193,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4562 u106 106),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1815,(R Z5525 u93 93),Z1815,Z1815⟩,⟨Z2493,(R (R Z6650 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3418,Z7392,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z35,Z3775,(R (R Z7677 u64 64) u128 128),Z35⟩,⟨(R u68 Z1002 68),(R Z5099 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2029 103),Z5789,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2726 53),Z6905,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u103 Z311 103),(R Z4170 u86 86),(R u103 Z311 103),(R u103 Z311 103)⟩,⟨(R u57 Z1242 57),(R Z5248 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2225,Z6128,Z2225,Z2225⟩,⟨(R Z2907 u128 128),Z7053,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4356,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u63 Z1571 63),(R Z5405 u90 90),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u62 Z2356 62),(R (R Z6400 u64 64) u128 128),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R Z3074 u64 64),Z7235,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z767 15),Z4596,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u68 Z1857 68),(R Z5555 u93 93),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2560,(R (R Z6697 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3527,Z7457,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3827,(R (R Z7722 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5135 u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u103 Z2064 103),Z5825,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2747 117),Z6926,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4228,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1358,Z5289,Z1358,Z1358⟩,⟨Z2248,Z6206,Z2248,Z2248⟩,⟨(R u121 Z2931 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4398 u93 93),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u1 Z1663 1),Z5448,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6482,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7282 u64 64) u128 128),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4636,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5581 u93 93),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2613,Z6734,Z2613,Z2613⟩,⟨Z3586,(R (R Z7485 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3874,(R (R Z7796 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1160,(R Z5168 u86 86),Z1160,Z1160⟩,⟨(R u121 Z2123 121),Z5974,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2780 117),Z6952,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4274 u90 90) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,(R (R Z5331 u90 90) u93 93),Z1390,Z1390⟩,⟨Z2287,Z6274,Z2287,Z2287⟩,⟨(R u62 (R u57 Z2947 57) 62),Z7167,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z4482,(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨Z1761,Z5483,Z1761,Z1761⟩,⟨Z2463,Z6581,Z2463,Z2463⟩,⟨Z3352,Z7304,Z3352,Z3352⟩⟩,⟨⟨Z935,Z4696,Z935,Z935⟩,⟨Z1957,Z5683,Z1957,Z1957⟩,⟨Z2671,Z6821,Z2671,Z2671⟩,⟨Z3649,(R (R Z7545 u64 64) u128 128),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,Z7641,(R u65 Z22 65)⟩,⟨Z970,(R (R Z5082 u86 86) u90 90),Z970,Z970⟩,⟨(R u103 Z2011 103),(R Z5764 u106 106),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2709,(R (R Z6882 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨Z225,(R Z4130 u86 86),(R (R Z7850 u64 64) u128 128),Z225⟩,⟨(R Z1207 u32 32),Z5214,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2210,Z6054,Z2210,Z2210⟩,⟨(R Z2880 u64 64),Z7028,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z540 u79 79),Z4334,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5382 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2336,Z6350,Z2336,Z2336⟩,⟨(R u57 Z3013 57),Z7198,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4567 u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1827 4),(R Z5529 u93 93),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2502,Z6662,Z2502,Z2502⟩,⟨Z3428,Z7403,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3783,(R (R Z7686 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5107 u86 86) u93 93),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2047,Z5796,Z2047,Z2047⟩,⟨(R u53 Z2732 53),Z6910,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z334,(R Z4190 u90 90),Z334,Z334⟩,⟨(R (R Z1282 u90 90) u93 93),Z5254,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2234,Z6146,Z2234,Z2234⟩,⟨(R Z2911 u128 128),Z7070,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4382 u93 93) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5419 u93 93),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u62 Z2365 62),Z6422,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3092,Z7246,Z3092,Z3092⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4604,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u68 Z1863 68),(R Z5561 u93 93),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2585,(R (R Z6706 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3536,Z7462,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3835,(R (R Z7729 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R Z1100 u30 30),(R (R Z5151 u86 86) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2068,Z5838,Z2068,Z2068⟩,⟨(R u117 Z2751 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4236,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1372,Z5295,Z1372,Z1372⟩,⟨Z2258,Z6222,Z2258,Z2258⟩,⟨(R u121 Z2935 121),Z7124,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4405 u93 93),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1698 65),(R Z5466 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6492 u64 64) u128 128),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u62 (R (R Z3183 u30 30) u61 61) 62),(R (R Z7289 u64 64) u128 128),(R u62 (R (R Z3183 u30 30) u61 61) 62),(R u62 (R (R Z3183 u30 30) u61 61) 62)⟩⟩,⟨⟨Z877,Z4652,Z877,Z877⟩,⟨Z1928,(R Z5666 u106 106),Z1928,Z1928⟩,⟨Z2646,Z6758,Z2646,Z2646⟩,⟨Z3594,(R (R Z7500 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3878,(R (R Z7811 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1166,(R Z5174 u86 86),Z1166,Z1166⟩,⟨(R Z2131 u106 106),Z6002,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2806,Z6971,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z427 65),(R Z4282 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,(R (R Z5336 u90 90) u93 93),Z1394,Z1394⟩,⟨(R Z2292 u106 106),Z6286,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u62 (R u57 Z2951 57) 62),Z7173,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u78 Z696 78),Z4490,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1765,Z5489,Z1765,Z1765⟩,⟨Z2472,Z6594,Z2472,Z2472⟩,⟨Z3359,Z7332,Z3359,Z3359⟩⟩,⟨⟨Z942,(R Z5058 u86 86),Z942,Z942⟩,⟨Z1964,Z5689,Z1964,Z1964⟩,⟨Z2678,Z6831,Z2678,Z2678⟩,⟨Z3677,Z7561,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3707,Z7576,(R u1 Z9 1)⟩,⟨Z950,(R Z5066 u86 86),Z950,Z950⟩,⟨Z1969,Z5699,Z1969,Z1969⟩,⟨Z2694,(R (R Z6855 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨(R u1 Z176 1),Z3883,(R (R Z7822 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1176,(R Z5196 u90 90),Z1176,Z1176⟩,⟨Z2147,Z6020,Z2147,Z2147⟩,⟨(R u53 Z2819 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4294 u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1418,(R Z5356 u90 90),Z1418,Z1418⟩,⟨Z2302,Z6302,Z2302,Z2302⟩,⟨(R u57 Z2956 57),Z7182,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4502,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u103 Z1796 103),Z5496,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2481,(R (R Z6626 u64 64) u128 128),Z2481,Z2481⟩,⟨Z3378,(R (R Z7369 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,Z7663,(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R (R Z5092 u86 86) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2021 103),(R Z5771 u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2716,Z6889,Z2716,Z2716⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4152 u86 86) u106 106),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u96 Z1217 96),(R Z5226 u93 93),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2217,Z6082,Z2217,Z2217⟩,⟨Z2892,(R (R Z7035 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨Z546,Z4344,Z546,Z546⟩,⟨Z1553,(R Z5392 u90 90),Z1553,Z1553⟩,⟨Z2347,Z6370,Z2347,Z2347⟩,⟨(R u121 Z3029 121),(R (R Z7214 u64 64) u128 128),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4576 u106 106),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1836 4),(R (R Z5546 u93 93) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2507,Z6674,Z2507,Z2507⟩,⟨Z3472,Z7427,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z88,Z3794,(R (R Z7704 u64 64) u128 128),Z88⟩,⟨Z1018,(R (R Z5112 u86 86) u93 93),Z1018,Z1018⟩,⟨Z2056,Z5807,Z2056,Z2056⟩,⟨(R u117 Z2739 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4206,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1311 u30 30),(R Z5273 u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2239,(R (R Z6168 u64 64) u128 128),Z2239,Z2239⟩,⟨(R u57 Z2921 57),(R (R Z7081 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4390 u93 93),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1640 96),(R Z5425 u93 93),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z6446 u64 64) u128 128),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R Z3100 u128 128),Z7265,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4622,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1893 u39 39),(R Z5568 u93 93),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2602,Z6716,Z2602,Z2602⟩,⟨Z3563,Z7472,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3858,(R (R Z7781 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1134,(R Z5158 u86 86),Z1134,Z1134⟩,⟨Z2076,Z5847,Z2076,Z2076⟩,⟨(R u53 Z2756 53),Z6940,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z387,(R Z4254 u90 90),Z387,Z387⟩,⟨Z1379,(R (R Z5317 u90 90) u106 106),Z1379,Z1379⟩,⟨Z2268,Z6234,Z2268,Z2268⟩,⟨(R u121 Z2940 121),Z7141,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4412 u93 93),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1729,Z5474,Z1729,Z1729⟩,⟨(R (R Z2450 u79 79) u127 127),Z6506,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7296,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z890,Z4674,Z890,Z890⟩,⟨Z1937,Z5673,Z1937,Z1937⟩,⟨Z2661,Z6781,Z2661,Z2661⟩,⟨Z3633,Z7518,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3716,(R (R Z7587 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z958,(R (R Z5073 u86 86) u90 90),Z958,Z958⟩,⟨Z1974,(R Z5755 u106 106),Z1974,Z1974⟩,⟨Z2700,Z6859,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z207 65),(R Z3910 u90 90),(R (R Z7832 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1180,(R Z5201 u90 90),Z1180,Z1180⟩,⟨Z2157,Z6032,Z2157,Z2157⟩,⟨(R u117 Z2836 117),Z7010,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z493,(R Z4304 u90 90),Z493,Z493⟩,⟨(R u96 Z1426 96),(R (R Z5373 u90 90) u106 106),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2318 u61 61),Z6326,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u63 (R u57 Z3000 57) 63),Z7189,(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4558 u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u103 Z1803 103),(R (R Z5522 u93 93) u106 106),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2487,Z6638,Z2487,Z2487⟩,⟨Z3413,Z7388,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,Z7671,(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R Z5096 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2026 103),(R Z5779 u106 106),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2722 53),Z6901,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4164 u86 86),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1231 u86 86),(R Z5230 u93 93),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2222,Z6110,Z2222,Z2222⟩,⟨Z2901,Z7040,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z555 4),Z4353,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u15 Z1567 15),(R Z5399 u90 90),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u62 Z2351 62),Z6390,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3052,Z7223,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z729 15),Z4590,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u68 Z1851 68),(R Z5552 u93 93),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6688 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3495,Z7439,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3809,(R (R Z7711 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5131 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2060 103),Z5818,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2743 117),Z6923,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4220,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1347,Z5285,Z1347,Z1347⟩,⟨Z2243,Z6182,Z2243,Z2243⟩,⟨(R u57 Z2928 57),(R (R Z7106 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z595,(R Z4394 u93 93),Z595,Z595⟩,⟨(R u96 Z1649 96),(R Z5444 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u15 Z2405 15),Z6470,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3104 u128 128),(R (R Z7271 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4630,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1907 117),(R Z5574 u93 93),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2609,Z6725,Z2609,Z2609⟩,⟨Z3582,Z7480,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3866,Z7791,(R u68 Z163 68)⟩,⟨Z1155,(R Z5162 u86 86),Z1155,Z1155⟩,⟨(R u57 Z2089 57),Z5962,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2760 53),Z6944,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4265 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1387,(R Z5323 u90 90),Z1387,Z1387⟩,⟨Z2276,Z6258,Z2276,Z2276⟩,⟨(R u121 Z2944 121),(R (R Z7157 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4476 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1744,Z5478,Z1744,Z1744⟩,⟨Z2458,Z6526,Z2458,Z2458⟩,⟨Z3337,Z7301,Z3337,Z3337⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4682,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1949,Z5680,Z1949,Z1949⟩,⟨Z2666,(R (R Z6792 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3642,Z7540,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3726,(R (R Z7631 u64 64) u128 128),(R u1 Z17 1)⟩,⟨Z967,(R (R Z5079 u86 86) u90 90),Z967,Z967⟩,⟨(R u103 Z2007 103),(R Z5761 u106 106),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2705,(R (R Z6873 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z214 65),(R Z4122 u86 86),(R (R Z7842 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1195,(R Z5208 u93 93),Z1195,Z1195⟩,⟨Z2196,Z6046,Z2196,Z2196⟩,⟨Z2859,Z7023,Z2859,Z2859⟩⟩,⟨⟨Z523,Z4324,Z523,Z523⟩,⟨(R u96 Z1438 96),(R (R Z5377 u90 90) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2322,Z6342,Z2322,Z2322⟩,⟨(R u63 (R u57 Z3010 57) 63),Z7194,(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4563 u106 106),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1818,(R Z5526 u93 93),Z1818,Z1818⟩,⟨Z2495,(R (R Z6652 u64 64) u128 128),Z2495,Z2495⟩,⟨Z3420,(R (R Z7394 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3778,(R (R Z7681 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5103 u86 86) u93 93),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2030,Z5790,Z2030,Z2030⟩,⟨(R u53 Z2728 53),Z6906,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u103 Z317 103),(R Z4174 u86 86),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u57 Z1248 57),Z5250,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2228,Z6134,Z2228,Z2228⟩,⟨Z2908,Z7056,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z563 4),Z4358,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5408 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2359,Z6402,Z2359,Z2359⟩,⟨(R Z3075 u64 64),(R (R Z7237 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4598,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1859 68),(R Z5556 u93 93),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2576,(R (R Z6698 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3528,Z7458,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3829,Z7723,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1079,(R (R Z5148 u86 86) u106 106),Z1079,Z1079⟩,⟨(R u103 Z2065 103),Z5828,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2748 117),Z6927,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4230,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1363,Z5292,Z1363,Z1363⟩,⟨Z2249,Z6210,Z2249,Z2249⟩,⟨(R u121 Z2932 121),Z7120,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4400 u93 93),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1689 65),Z5450,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2413 63),Z6486,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),Z7283,(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z859,Z4638,Z859,Z859⟩,⟨(R u117 Z1914 117),(R Z5663 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2623,Z6740,Z2623,Z2623⟩,⟨Z3589,Z7486,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3875,Z7799,(R u68 Z167 68)⟩,⟨Z1161,(R Z5169 u86 86),Z1161,Z1161⟩,⟨(R u121 Z2125 121),Z5978,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2782 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4275 u90 90) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,(R (R Z5332 u90 90) u93 93),Z1391,Z1391⟩,⟨(R Z2289 u106 106),Z6278,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2948 57),(R (R Z7169 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4484,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1762 u106 106),Z5484,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2465,Z6582,Z2465,Z2465⟩,⟨Z3353,(R (R Z7306 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z938,Z4698,Z938,Z938⟩,⟨Z1961,Z5684,Z1961,Z1961⟩,⟨Z2672,Z6823,Z2672,Z2672⟩,⟨Z3651,(R (R Z7551 u64 64) u128 128),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R (R Z7642 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R (R Z5084 u86 86) u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2012 103),(R Z5765 u106 106),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2710,(R (R Z6883 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨Z228,(R Z4131 u86 86),(R (R Z7851 u64 64) u128 128),Z228⟩,⟨(R Z1208 u32 32),Z5215,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2212,Z6058,Z2212,Z2212⟩,⟨(R Z2881 u64 64),(R (R Z7030 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z541 u79 79),Z4338,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5383 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2342,Z6354,Z2342,Z2342⟩,⟨(R u57 Z3014 57),Z7199,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4568 u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1828 4),(R (R Z5542 u93 93) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2503 u128 128),Z6664,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3430,(R (R Z7410 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3784,(R (R Z7687 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z5108 u86 86) u93 93),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2050,Z5797,Z2050,Z2050⟩,⟨(R u53 Z2735 53),Z6911,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4196,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1290,Z5255,Z1290,Z1290⟩,⟨Z2235,Z6150,Z2235,Z2235⟩,⟨(R u57 Z2914 57),Z7071,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4384 u93 93) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R Z5421 u93 93) u106 106),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2376,Z6426,Z2376,Z2376⟩,⟨Z3093,(R (R Z7247 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u78 Z799 78),Z4606,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u68 Z1864 68),(R Z5562 u93 93),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2598,(R (R Z6708 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3540,Z7464,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3837,(R (R Z7731 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R Z1101 u30 30),(R (R Z5152 u86 86) u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2070,Z5839,Z2070,Z2070⟩,⟨(R u117 Z2752 117),Z6934,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4238,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1373,Z5298,Z1373,Z1373⟩,⟨Z2259,Z6226,Z2259,Z2259⟩,⟨(R u121 Z2936 121),Z7126,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R Z4406 u93 93),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨(R u65 Z1700 65),(R Z5467 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2428,Z6498,Z2428,Z2428⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),Z7290,(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩,⟨⟨Z882,Z4654,Z882,Z882⟩,⟨Z1929,(R Z5667 u106 106),Z1929,Z1929⟩,⟨Z2649,Z6760,Z2649,Z2649⟩,⟨Z3595,Z7501,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3879,(R (R Z7814 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1167,(R Z5175 u86 86),Z1167,Z1167⟩,⟨Z2138,Z6006,Z2138,Z2138⟩,⟨(R u53 Z2807 53),Z6975,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4286 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1398,(R (R Z5337 u90 90) u93 93),Z1398,Z1398⟩,⟨Z2293,(R (R Z6290 u64 64) u128 128),Z2293,Z2293⟩,⟨(R u62 (R u57 Z2952 57) 62),Z7176,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),Z4494,(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨Z1773,Z5490,Z1773,Z1773⟩,⟨(R Z2475 u64 64),(R (R Z6597 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3372,Z7334,Z3372,Z3372⟩⟩,⟨⟨Z944,(R (R Z5059 u86 86) u93 93),Z944,Z944⟩,⟨Z1965,Z5693,Z1965,Z1965⟩,⟨Z2680,Z6832,Z2680,Z2680⟩,⟨Z3690,(R (R Z7563 u64 64) u128 128),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3710,(R (R Z7577 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z952,(R Z5067 u86 86),Z952,Z952⟩,⟨Z1971,Z5702,Z1971,Z1971⟩,⟨Z2697,Z6856,Z2697,Z2697⟩⟩,⟨⟨(R u1 Z180 1),Z3884,(R (R Z7826 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1177,(R (R Z5198 u90 90) u106 106),Z1177,Z1177⟩,⟨Z2149,Z6022,Z2149,Z2149⟩,⟨(R u63 (R u53 Z2821 53) 63),Z7005,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4298 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1419 u32 32),(R Z5358 u90 90),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2310,Z6306,Z2310,Z2310⟩,⟨(R u121 Z2974 121),Z7184,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4504,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u103 Z1797 103),Z5499,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2482,(R (R Z6628 u64 64) u128 128),Z2482,Z2482⟩,⟨Z3380,(R (R Z7376 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,Z7665,(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R Z5093 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2023 103),(R Z5774 u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2717,Z6890,Z2717,Z2717⟩⟩,⟨⟨(R u78 Z269 78),(R Z4154 u86 86),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1218,(R Z5227 u93 93),Z1218,Z1218⟩,⟨Z2219,Z6094,Z2219,Z2219⟩,⟨Z2895,(R (R Z7036 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z548 4),Z4346,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1564,(R Z5393 u90 90),Z1564,Z1564⟩,⟨Z2348,Z6378,Z2348,Z2348⟩,⟨(R u121 Z3039 121),Z7216,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4578 u106 106),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u4 Z1837 4),(R (R Z5547 u93 93) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6678,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3489,Z7428,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3801,Z7706,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,(R (R Z5128 u86 86) u106 106),Z1023,Z1023⟩,⟨(R u103 Z2057 103),Z5808,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2740 117),Z6917,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4214 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1313 u30 30),Z5278,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2240,Z6170,Z2240,Z2240⟩,⟨(R u57 Z2922 57),Z7087,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4391 u93 93),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5426 u93 93),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2401,(R (R Z6448 u64 64) u128 128),Z2401,Z2401⟩,⟨(R Z3101 u128 128),Z7266,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u1 Z823 1),Z4624,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5569 u93 93),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2606,Z6719,Z2606,Z2606⟩,⟨Z3566,(R (R Z7473 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3859,(R (R Z7786 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1135,(R Z5159 u86 86),Z1135,Z1135⟩,⟨Z2082,Z5853,Z2082,Z2082⟩,⟨(R u53 Z2757 53),Z6941,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4257 u90 90) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,(R Z5318 u90 90),Z1381,Z1381⟩,⟨Z2273,Z6238,Z2273,Z2273⟩,⟨(R u121 Z2941 121),Z7143,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R Z4473 u106 106),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨Z1734,Z5475,Z1734,Z1734⟩,⟨Z2454,Z6510,Z2454,Z2454⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7298,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4676,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1939,Z5675,Z1939,Z1939⟩,⟨Z2662,Z6785,Z2662,Z2662⟩,⟨Z3635,Z7520,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3718,Z7601,(R u1 Z14 1)⟩,⟨Z961,(R (R (R Z5074 u86 86) u90 90) u93 93),Z961,Z961⟩,⟨Z1975,(R Z5756 u106 106),Z1975,Z1975⟩,⟨Z2701,(R (R Z6862 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨(R u65 Z208 65),Z3914,(R (R Z7836 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1181,(R Z5202 u90 90),Z1181,Z1181⟩,⟨Z2161,Z6034,Z2161,Z2161⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7012,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4314 u93 93),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 Z1427 96),(R (R Z5374 u90 90) u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2319 u61 61),Z6330,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u57 Z3001 57),Z7190,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4559 u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1805,(R Z5523 u93 93),Z1805,Z1805⟩,⟨Z2489,Z6642,Z2489,Z2489⟩,⟨Z3415,Z7389,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R (R Z7672 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R Z5097 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2027 103),(R Z5780 u106 106),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2724 53),Z6902,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u15 Z295 15),(R Z4166 u86 86),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1235,(R Z5231 u93 93),Z1235,Z1235⟩,⟨Z2223,Z6122,Z2223,Z2223⟩,⟨Z2904,Z7042,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z557 4),Z4354,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u63 Z1568 63),(R Z5403 u90 90),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2353,Z6394,Z2353,Z2353⟩,⟨Z3072,(R (R Z7226 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z758,Z4592,Z758,Z758⟩,⟨(R u68 Z1853 68),(R Z5553 u93 93),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6690,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3498,Z7440,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3823,(R (R Z7717 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5132 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2061 103),Z5819,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2744 117),Z6924,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4222,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1349,Z5286,Z1349,Z1349⟩,⟨Z2245,Z6186,Z2245,Z2245⟩,⟨(R (R u57 Z2929 57) u61 61),Z7107,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z599,(R Z4395 u93 93),Z599,Z599⟩,⟨(R (R u96 Z1657 96) u128 128),Z5446,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u63 Z2407 63),Z6474,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7277 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4632,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5577 u93 93),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2610,(R (R Z6730 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3583,(R (R Z7482 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3868,(R (R Z7793 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1156,(R Z5165 u86 86),Z1156,Z1156⟩,⟨(R u57 Z2095 57),Z5966,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R (R Z6945 u64 64) u128 128),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4266 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,(R (R Z5328 u90 90) u93 93),Z1388,Z1388⟩,⟨Z2278,Z6266,Z2278,Z2278⟩,⟨(R u121 Z2945 121),(R (R Z7162 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),Z4478,(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨Z1750,Z5481,Z1750,Z1750⟩,⟨Z2459,(R (R Z6530 u64 64) u128 128),Z2459,Z2459⟩,⟨Z3341,Z7302,Z3341,Z3341⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z4683,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1952,Z5681,Z1952,Z1952⟩,⟨Z2667,Z6798,Z2667,Z2667⟩,⟨Z3644,Z7541,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,Z7639,(R u65 Z20 65)⟩,⟨Z968,(R (R Z5080 u86 86) u90 90),Z968,Z968⟩,⟨(R u103 Z2008 103),(R Z5762 u106 106),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2706,(R (R Z6877 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4126 u86 86) u90 90),(R (R Z7845 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1198,Z5210,Z1198,Z1198⟩,⟨Z2198,Z6048,Z2198,Z2198⟩,⟨Z2866,(R (R Z7026 u64 64) u128 128),Z2866,Z2866⟩⟩,⟨⟨Z529,(R Z4330 u106 106),Z529,Z529⟩,⟨(R u96 Z1439 96),(R (R Z5378 u90 90) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2325,(R (R Z6346 u64 64) u128 128),Z2325,Z2325⟩,⟨(R u63 (R u57 Z3011 57) 63),Z7195,(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4564 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1822 4),(R Z5527 u93 93),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2498,Z6654,Z2498,Z2498⟩,⟨Z3422,(R (R Z7396 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3780,Z7682,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),(R (R (R Z5105 u86 86) u93 93) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2044,Z5792,Z2044,Z2044⟩,⟨(R u53 Z2729 53),Z6908,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4176 u86 86),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u121 Z1276 121),Z5251,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2230,Z6136,Z2230,Z2230⟩,⟨(R Z2909 u128 128),Z7057,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4374 u93 93),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5409 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u62 Z2360 62),Z6406,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3086,Z7242,Z3086,Z3086⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4599,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u68 Z1860 68),(R Z5559 u93 93),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2581,(R (R Z6700 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3531,(R (R Z7460 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3830,(R (R Z7726 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z1088,(R (R Z5149 u86 86) u106 106),Z1088,Z1088⟩,⟨(R u103 Z2066 103),Z5829,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2749 117),Z6928,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4232,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1365,Z5293,Z1365,Z1365⟩,⟨Z2254,Z6214,Z2254,Z2254⟩,⟨(R u121 Z2933 121),Z7122,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4402 u93 93),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u65 Z1692 65),(R Z5464 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u15 Z2414 15),(R (R Z6489 u64 64) u128 128),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R Z7286 u64 64) u128 128),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z864,Z4640,Z864,Z864⟩,⟨(R u117 Z1917 117),(R Z5664 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2634,(R (R Z6747 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3591,(R (R Z7487 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3876,(R (R Z7802 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1163,(R Z5172 u86 86),Z1163,Z1163⟩,⟨(R u121 Z2126 121),Z5982,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2785 117),Z6964,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4276 u90 90) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,(R (R Z5333 u90 90) u93 93),Z1392,Z1392⟩,⟨(R Z2290 u106 106),Z6282,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2949 57),(R (R Z7171 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),Z4486,(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨(R Z1763 u106 106),Z5485,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2467,Z6586,Z2467,Z2467⟩,⟨Z3355,(R (R Z7319 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z940,Z4700,Z940,Z940⟩,⟨Z1962,Z5687,Z1962,Z1962⟩,⟨Z2674,Z6825,Z2674,Z2674⟩,⟨Z3661,(R (R Z7556 u64 64) u128 128),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R (R Z7659 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R (R Z5085 u86 86) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2013 103),(R Z5768 u106 106),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2713,Z6884,Z2713,Z2713⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4134 u86 86) u93 93),(R (R Z7852 u64 64) u128 128),(R Z249 u14 14)⟩,⟨(R u96 Z1213 96),Z5218,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2214,Z6060,Z2214,Z2214⟩,⟨Z2882,Z7031,Z2882,Z2882⟩⟩,⟨⟨Z543,Z4340,Z543,Z543⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5386 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2344,Z6358,Z2344,Z2344⟩,⟨(R u57 Z3015 57),Z7200,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4570 u106 106),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1831 4),(R (R Z5543 u93 93) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2504 u128 128),Z6666,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3465,(R (R Z7422 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3786,Z7697,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5109 u86 86) u93 93),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2052 u39 39),Z5799,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6913,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4197 u93 93),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1302,(R Z5269 u106 106),Z1302,Z1302⟩,⟨Z2236,Z6154,Z2236,Z2236⟩,⟨(R u57 Z2917 57),Z7077,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4386 u93 93),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5422 u93 93),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u78 Z2378 78),Z6430,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3094,Z7261,Z3094,Z3094⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4608,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1871,(R Z5563 u93 93),Z1871,Z1871⟩,⟨Z2599,(R (R Z6710 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3547,Z7466,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3839,Z7771,(R u4 Z154 4)⟩,⟨Z1129,(R (R Z5153 u86 86) u106 106),Z1129,Z1129⟩,⟨Z2071,Z5840,Z2071,Z2071⟩,⟨Z2753,Z6935,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z378 68),Z4240,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1375,Z5307,Z1375,Z1375⟩,⟨Z2264,(R (R Z6229 u64 64) u128 128),Z2264,Z2264⟩,⟨(R u121 Z2937 121),(R (R Z7127 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4407 u93 93),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1706,(R Z5469 u106 106),Z1706,Z1706⟩,⟨(R u103 Z2429 103),Z6500,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u63 Z3230 63),(R (R Z7291 u64 64) u128 128),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z885,Z4656,Z885,Z885⟩,⟨Z1931,(R Z5668 u106 106),Z1931,Z1931⟩,⟨Z2658,(R (R Z6763 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3596,Z7508,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3880,(R (R Z7816 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1169,(R Z5179 u86 86),Z1169,Z1169⟩,⟨Z2140,Z6010,Z2140,Z2140⟩,⟨(R u63 (R u53 Z2808 53) 63),Z6976,(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4288 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1410,(R (R Z5353 u90 90) u106 106),Z1410,Z1410⟩,⟨(R Z2294 u106 106),(R (R Z6292 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7177,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),Z4496,(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨(R Z1787 u39 39),Z5491,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2477 u64 64),(R (R Z6598 u64 64) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3373,(R (R Z7342 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z945,(R Z5061 u86 86),Z945,Z945⟩,⟨Z1966,Z5694,Z1966,Z1966⟩,⟨Z2681,Z6833,Z2681,Z2681⟩,⟨Z3691,(R (R Z7565 u64 64) u128 128),Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32468 ok32468)
